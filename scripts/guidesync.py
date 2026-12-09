"""Check / rewrite the Lean blocks of the module guides against the compiled Lean files.

Usage: guidesync.py check|fix  LEANDIR  GUIDE...
Chunks of a lean block are split at docstring / declaration starts. A chunk whose declaration
exists in LEANDIR is compared with the source text in one of three styles:
  full : docstring (if the chunk has one) + complete declaration text
  sig  : docstring (if present) + text up to the top-level ':=' (theorems) / full body (defs)
  sigby: like sig followed by ' := by' and a line '  ...' (or ':= by\n  sorry'-free ellipsis)
"""
import re, sys, json, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).parent))
from decls import parse

HEAD = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*'
                  r'(theorem|lemma|def|structure|abbrev|instance|class|inductive)\s+([^\s:({\[⦃]+)')

def load(leandir):
    decls = []
    for p in sorted(pathlib.Path(leandir).glob('*.lean')):
        decls += parse(str(p))
    by = {}
    for d in decls:
        for key in {d['name'], d['full'], d['full'].split('PWExtremals.', 1)[-1]}:
            by.setdefault(key, []).append(d)
    return by

def chunks(block):
    lines = block.split('\n')
    out, cur = [], []
    i = 0
    while i < len(lines):
        l = lines[i]
        start = l.startswith('/--') or (HEAD.match(l) and not (cur and cur[-1].rstrip().endswith('-/') and all(not HEAD.match(x) for x in cur)))
        if start and cur:
            out.append(cur); cur = []
        if l.startswith('/--'):
            j = i
            while '-/' not in lines[j]:
                j += 1
            cur += lines[i:j + 1]; i = j + 1; continue
        cur.append(l); i += 1
    if cur:
        out.append(cur)
    return ['\n'.join(c) for c in out]

def split_chunk(c):
    """Return (doc, decl_text, name, trailing_blank)."""
    lines = c.split('\n')
    doc = []
    i = 0
    if lines and lines[0].startswith('/--'):
        while '-/' not in lines[i]:
            i += 1
        doc = lines[:i + 1]; i += 1
    rest = lines[i:]
    # strip trailing blank/comment-only lines
    tail = []
    while rest and (rest[-1].strip() == ''):
        tail.insert(0, rest.pop())
    m = HEAD.match(rest[0]) if rest else None
    return '\n'.join(doc), '\n'.join(rest), (m.group(2) if m else None), tail

def styles(d):
    doc = d['doc'] or ''
    body = d['body']
    if d['kind'] in ('theorem', 'lemma'):
        k = body.find(':=')
        sig = body[:k].rstrip() if k >= 0 else body
        by = body[k:].startswith(':= by')
        sigby = sig + (' := by\n  ...' if by else ' :=\n  ...')
        return doc, {'full': body, 'sig': sig, 'sigby': sigby, 'sigby2': sig + ' := by ...',
                     'sigeq': sig + ' :='}
    return doc, {'full': body}

COMMENT = re.compile(r'\s+--.*$')

def strip_comments(s):
    return '\n'.join(COMMENT.sub('', l) for l in s.split('\n'))

def classify(c, by, prefer):
    doc, decl, name, tail = split_chunk(c)
    decl = strip_comments(decl)
    if name is None:
        return None, None, 'nodecl'
    cands = by.get(name, [])
    if not cands:
        return name, None, 'missing'
    if len(cands) > 1:
        pc = [d for d in cands if d['module'] == prefer]
        cands = pc or cands
    d = cands[0]
    sdoc, st = styles(d)
    for sname, stext in st.items():
        if decl.strip() == stext.strip():
            if doc and doc.strip() != sdoc.strip():
                return name, d, 'doc-differs:' + sname
            return name, d, 'ok:' + sname
    return name, d, 'differs'

def render(d, style, with_doc):
    sdoc, st = styles(d)
    txt = st[style]
    return (sdoc + '\n' + txt) if (with_doc and sdoc) else txt

if __name__ == '__main__':
    mode, leandir = sys.argv[1], sys.argv[2]
    by = load(leandir)
    headby = load(sys.argv.pop(3)) if mode == 'fix' else None
    total = bad = 0
    for g in sys.argv[3:]:
        src = pathlib.Path(g).read_text()
        prefer = pathlib.Path(g).stem
        parts = re.split(r'(```lean\n.*?\n```)', src, flags=re.S)
        newparts = []
        for part in parts:
            if not part.startswith('```lean\n'):
                newparts.append(part); continue
            block = part[len('```lean\n'):-len('\n```')]
            cs = chunks(block)
            newcs = []
            for c in cs:
                name, d, status = classify(c, by, prefer)
                total += status not in ('nodecl',)
                if status.startswith('ok') or status == 'nodecl':
                    newcs.append(c); continue
                if mode == 'fix' and d is not None:
                    hname, hd, hstatus = classify(c, headby, prefer)
                    if hstatus.startswith('ok:'):
                        style = hstatus.split(':')[1]
                        cdoc, cdecl, _, tail = split_chunk(c)
                        lastc = COMMENT.search(cdecl.split('\n')[-1])
                        new = render(d, style, bool(cdoc))
                        if lastc:
                            new += lastc.group(0)
                        newcs.append(new + ('\n' + '\n'.join(tail) if tail else ''))
                        print(f'{g}: {name}: rewritten ({style})')
                        continue
                bad += 1
                print(f'{g}: {name}: {status}')
                newcs.append(c)
            newparts.append('```lean\n' + '\n'.join(newcs) + '\n```')
        if mode == 'fix':
            pathlib.Path(g).write_text(''.join(newparts))
    print(f'chunks {total}, not exact {bad}')
