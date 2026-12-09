"""Regenerate the implementation ledger `blueprint/STATUS.md` from the Lean files.

Usage (from anywhere): python3 scripts/mkstatus.py

* The declaration lists, the import lists and the totals are computed from `PWExtremals/*.lean`.
* Difficulty and plan notes, source overrides and the header text are in `status_data.py`.
* The column "Direct imports" of the module table and the topological order in
  `blueprint/README.md` are rewritten in place from the `import` lines.
* `scripts/imports.json` is rewritten with the computed import lists (for other tools).
"""
import collections
import json
import pathlib
import re
import runpy
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
from decls import parse  # noqa: E402

DATA = runpy.run_path(str(HERE / 'status_data.py'))
D, SRC, PAPER = DATA['D'], DATA['SRC'], DATA['PAPER']
HEADER, NOTES = DATA['HEADER'], DATA['NOTES']

LEAN = sorted((ROOT / 'PWExtremals').glob('*.lean'))
GUIDES = sorted((ROOT / 'blueprint' / 'modules').glob('*.md'))


def lean_imports(path):
    out = []
    for line in path.read_text().split('\n'):
        m = re.match(r'^(?:public\s+)?import\s+PWExtremals\.(\S+)', line)
        if m:
            out.append(m.group(1))
    return out


imports = {p.stem: lean_imports(p) for p in LEAN}
(HERE / 'imports.json').write_text(json.dumps(imports, sort_keys=True) + '\n')

SHARED = ['Basic', 'Objects', 'Inputs', 'Interfaces']
GROUPS = {
    'A': 'Competitors TailEstimate LocalMaximal BetaIntegral SimpleZeros',
    'B': 'CauchyTransform DifferentialEquation LocalCauchy Univalence PowerIdentity',
    'C': 'ImageDomain BoundarySurjectivity ConformalImage Uniqueness',
    'D': 'PeriodicMap CorrectionLimit PhaseMap',
    'E': 'Amplitudes FourierContinuation Positivity',
    'F': 'ZeroExpansion MassDerivative Monotonicity',
}
group = {m: g for g, ms in GROUPS.items() for m in ms.split()}
order = SHARED + [m for g in GROUPS.values() for m in g.split()]
assert set(order) == set(imports), set(imports) ^ set(order)


def topological_order():
    """Kahn's algorithm: shared files first, then alphabetical among the available modules."""
    done, out = set(), []
    while len(out) < len(imports):
        ready = [m for m in imports if m not in done and set(imports[m]) <= done]
        assert ready, 'import cycle'
        ready.sort(key=lambda m: (m not in SHARED, SHARED.index(m) if m in SHARED else 0, m))
        out.append(ready[0])
        done.add(ready[0])
    return out


decls = []
for f in LEAN:
    decls += parse(str(f))
decls = [d for d in decls if not d['private']]
INTERFACES = {'TailBound', 'LocalBound', 'RealSimpleZeros', 'IsLogBranch', 'PowerIdentity',
              'ConformalImage', 'UniqueExtremal', 'PeriodicImage', 'CorrectionLimit', 'IsPhaseMap',
              'LaplaceRepresentation', 'LogAxisGrowth', 'EnvelopeBound', 'ImagAxisPhaseStatement',
              'HasBoundaryCorrespondence'}
interface_decls = {d['name'] for d in decls if d['module'] == 'Interfaces'}
assert interface_decls == INTERFACES, interface_decls ^ INTERFACES


def kind(d):
    if d['kind'] in ('theorem', 'lemma'):
        return 'thm'
    if d['name'].endswith('Statement'):
        return 'stmt'
    if d['name'].endswith('Input'):
        return 'input'
    return 'other'


NAMED = {d['name'] for d in decls if kind(d) in ('stmt', 'input')} | INTERFACES


def idents(s):
    return set(re.findall(r"[A-Za-z_][\w'.]*", s))


def split_sig(sig):
    """Split a theorem signature into its binders and its conclusion."""
    m = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                 r"(?:theorem|lemma)\s+\S+", sig)
    i = m.end() if m else 0
    pairs = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}
    while True:
        while i < len(sig) and sig[i].isspace():
            i += 1
        if i < len(sig) and sig[i] in pairs:
            depth = 0
            while i < len(sig):
                if sig[i] in pairs:
                    depth += 1
                elif sig[i] in pairs.values():
                    depth -= 1
                i += 1
                if depth == 0:
                    break
            continue
        break
    assert i < len(sig) and sig[i] == ':', sig[:80]
    return sig[:i], sig[i + 1:]


def body_of(d):
    b = d['body']
    k = b.find(':=')
    return b[k + 2:] if k >= 0 else b


def code(x):
    return f'`{x}`'


def refs(doc):
    if not doc:
        return ''
    doc = doc.replace('\n', ' ')
    out = []
    pat = (r'(Lemmas? \d\.\d(?:–\d\.\d)?|Theorems? \d\.\d|§\d(?:\.\d)?(?:–\d\.\d)?|'
           r'\(\d\.\d+\)(?:–\(\d\.\d+\))?|tex lines? \d+(?:–\d+)?)')
    for m in re.finditer(pat, doc):
        if m.group(1).startswith('§') and 'guide' in doc[max(0, m.start() - 20):m.start()]:
            continue
        if m.group(1) not in out:
            out.append(m.group(1))
    return ', '.join(out[:4])


def short(name):
    return name.replace('PWExtremals.', '')


# discharge map: statement -> theorems whose conclusion mentions it
disch = collections.defaultdict(list)
thm_hyps = {}
for d in decls:
    if kind(d) != 'thm':
        continue
    hyp, concl = split_sig(d['sig'])
    thm_hyps[d['full']] = sorted(idents(hyp) & NAMED)
    bare = re.sub(r'^@\[[^\]]*\]\s*', '', hyp)
    if re.search(r'[)}\]⦄]', bare) and not bare.rstrip().endswith((')', '}', ']', '⦄')):
        print('CHECK split', d['full'], repr(hyp[-40:]), file=sys.stderr)
    for s in idents(concl) & NAMED:
        disch[s].append(d)

guide_text = {p.stem: p.read_text() for p in GUIDES}
lean_text = {p.stem: p.read_text() for p in LEAN}

lines = []
tot = collections.Counter()
for m in order:
    ds = [d for d in decls if d['module'] == m]
    th = [d for d in ds if kind(d) == 'thm']
    st = [d for d in ds if kind(d) == 'stmt']
    ip = [d for d in ds if kind(d) == 'input']
    ot = [d for d in ds if kind(d) == 'other']
    tot.update({'thm': len(th), 'stmt': len(st), 'input': len(ip), 'other': len(ot)})
    gtxt = f' (group {group[m]})' if m in group else ' (shared)'
    lines.append(f'## `{m}`{gtxt}\n')
    imp = ', '.join(code(x) for x in imports[m]) or '`Mathlib`'
    guide = f' Guide: [modules/{m}.md](modules/{m}.md).' if m in group else ''
    lines.append(f'Imports: {imp}. {len(th)} proved, {len(st)} statements, {len(ip)} inputs, '
                 f'{len(ot)} other definitions.{guide}\n')
    if th:
        lines.append('**(i) Proved theorems**\n')
        lines.append('| Theorem | Conditional on |')
        lines.append('| --- | --- |')
        for d in th:
            h = thm_hyps[d['full']]
            lines.append(f"| {code(short(d['full']))} | {', '.join(code(x) for x in h) or '—'} |")
        lines.append('')
    if st:
        lines.append('**(ii) Statements**\n')
        lines.append('| Statement | Paper | Status | Diff. | Uses (in its type) and plan |')
        lines.append('| --- | --- | --- | --- | --- |')
        for d in st:
            n = d['name']
            assert n in D, f'no entry for {n} in status_data.D'
            diff, note = D[n]
            uses = sorted((idents(body_of(d)) & NAMED) - {n})
            pr = disch.get(n, [])
            if pr:
                status = 'proved: ' + ', '.join(code(short(x['full'])) for x in pr)
                hyps = sorted(set().union(*[set(thm_hyps[x['full']]) for x in pr]) - {n})
                if hyps:
                    status += ' (from ' + ', '.join(code(x) for x in hyps) + ')'
                diff = '—'
                note = ''
            else:
                status = 'planned' if diff != '—' else 'predicate'
            u = ', '.join(code(x) for x in uses)
            plan = '; '.join(x for x in [u, note] if x)
            paper = PAPER.get(n) or refs(d['doc']) or '—'
            lines.append(f'| {code(n)} | {paper} | {status} | {diff} | {plan or "—"} |')
        lines.append('')
    if ip:
        lines.append('**(iii) External inputs**\n')
        lines.append('| Input | Source | Used by (Lean or guide) |')
        lines.append('| --- | --- | --- |')
        for d in ip:
            doc = (d['doc'] or '').replace('\n', ' ')
            cites = re.findall(r'\[([^\]]+)\]', doc)
            cites = [c for c in cites if not c.startswith('ξ') and len(c) > 3]
            src = SRC.get(d['name']) or '; '.join(dict.fromkeys(cites))
            pat = re.compile(r'\b' + d['name'] + r'\b')
            users = {k for k, t in list(lean_text.items()) + list(guide_text.items())
                     if pat.search(t)}
            ub = ', '.join(code(x) for x in sorted(users - {m, 'Inputs'})) or 'this module only'
            lines.append(f"| {code(d['name'])} | {src} | {ub} |")
        lines.append('')
    if ot:
        def is_prop(d):
            b = d['body'].split('\n')
            return re.search(r':\s*Prop\s*(:=|where)', b[0] + ' ' + ' '.join(b[1:3]))
        props = [d for d in ot if is_prop(d)]
        rest = [d for d in ot if d not in props]
        if props:
            lines.append('Predicates (`Prop`-valued, neither statement nor input): '
                         + ', '.join(code(short(d['full'])) for d in props) + '.\n')
        if rest:
            lines.append('Definitions: ' + ', '.join(code(short(d['full'])) for d in rest) + '.\n')


def esc(row):
    if not row.startswith('|'):
        return row
    parts = re.split(r'(`[^`]*`)', row)
    return ''.join(p.replace('|', '\\|') if p.startswith('`') else p for p in parts)


lines = [esc(x) for x in lines]
summary = ['| Module | Group | Proved (i) | Statements (ii) | of which planned | Inputs (iii) |',
           '| --- | --- | --- | --- | --- | --- |']
planned_total = 0
for m in order:
    ds = [d for d in decls if d['module'] == m]
    st = [d for d in ds if kind(d) == 'stmt']
    planned = [d for d in st if not disch.get(d['name']) and D[d['name']][0] != '—']
    planned_total += len(planned)
    anchor = m.lower() + ('-shared' if m not in group else '-group-' + group[m].lower())
    summary.append(f"| [{m}](#{anchor}) | {group.get(m, 'shared')} | "
                   f"{sum(kind(d) == 'thm' for d in ds)} | {len(st)} | {len(planned)} | "
                   f"{sum(kind(d) == 'input' for d in ds)} |")
totals = (f"Totals: {tot['thm']} proved theorems, {tot['stmt']} statements "
          f"({planned_total} planned), {tot['input']} inputs, {tot['other']} other definitions.")
out = HEADER.format(totals=totals) + '\n' + NOTES + '\n## Summary\n\n' + '\n'.join(summary)
out += '\n\n' + '\n'.join(lines).rstrip('\n') + '\n'
(ROOT / 'blueprint' / 'STATUS.md').write_text(out)
print(totals, file=sys.stderr)

# README: topological order and the column "Direct imports"
readme = ROOT / 'blueprint' / 'README.md'
txt = readme.read_text()
topo = ', '.join(code(m) for m in topological_order())


def wrap(text, width=100):
    words, cur, rows = text.split(' '), '', []
    for w in words:
        if cur and len(cur) + 1 + len(w) > width:
            rows.append(cur)
            cur = w
        else:
            cur = (cur + ' ' + w) if cur else w
    rows.append(cur)
    return '\n'.join(rows)


txt, n = re.subn(r'(A topological order is\n\n)(.*?)(\.\n\n)',
                 lambda mm: mm.group(1) + wrap(topo) + mm.group(3), txt, count=1, flags=re.S)
assert n == 1, 'README: topological order paragraph not found'


def fix_row(mm):
    cells = mm.group(0).split(' | ')
    mod = re.search(r'\[(\w+)\]', cells[1]).group(1)
    cells[-1] = ', '.join(code(x) for x in imports[mod]) + ' |'
    return ' | '.join(cells)


txt = re.sub(r'^\| [A-F] \| \[\w+\]\(modules/\w+\.md\) \|.*\|$', fix_row, txt, flags=re.M)
readme.write_text(txt)
