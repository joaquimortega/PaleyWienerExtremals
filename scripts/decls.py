"""Extract declarations from Lean files: module, kind, full name, docstring, signature/body."""
import re, sys, json, pathlib

KW = r'(theorem|lemma|def|structure|abbrev|instance|class|inductive)'
HEAD = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(private|protected|noncomputable)\s+)*' + KW + r'\s+([^\s:({\[⦃]+)')

def parse(path):
    lines = pathlib.Path(path).read_text().split('\n')
    ns = []
    out = []
    i = 0
    doc = None
    docstart = None
    while i < len(lines):
        l = lines[i]
        m = re.match(r'^namespace\s+(\S+)', l)
        if m:
            ns.append(m.group(1)); i += 1; continue
        m = re.match(r'^end\s+(\S+)\s*$', l)
        if m and ns and ns[-1] == m.group(1):
            ns.pop(); i += 1; continue
        if l.startswith('/-!') or (l.startswith('/-') and not l.startswith('/--')):
            j = i
            while '-/' not in lines[j]:
                j += 1
            i = j + 1
            continue
        if l.startswith('/--'):
            j = i
            while '-/' not in lines[j]:
                j += 1
            doc = '\n'.join(lines[i:j+1]); docstart = i
            i = j + 1
            continue
        m = HEAD.match(l)
        if m:
            mod, kind, name = m.group(1), m.group(2), m.group(3)
            # body until blank line at top level
            e = i
            while e < len(lines) and lines[e].strip() != '':
                e += 1
            body = '\n'.join(lines[i:e])
            # signature: up to ':=' / 'where' at top
            sig = body
            if kind in ('theorem', 'lemma'):
                k = body.find(':=')
                sig = body[:k].rstrip() if k >= 0 else body
            full = '.'.join([n for n in ns] + [name]) if not name.startswith('_root_') else name
            out.append(dict(module=pathlib.Path(path).stem, kind=kind, name=name, full=full,
                            private=(mod == 'private'), doc=doc, sig=sig, body=body,
                            line=i + 1, docline=(docstart + 1 if doc else None)))
            doc = None
            i = e
            continue
        if l.strip() and not l.startswith('--'):
            doc = None if not l.startswith('@[') else doc
        i += 1
    return out

if __name__ == '__main__':
    res = []
    for p in sorted(sys.argv[2:]):
        res += parse(p)
    json.dump(res, open(sys.argv[1], 'w'), ensure_ascii=False, indent=1)
    print(len(res))
