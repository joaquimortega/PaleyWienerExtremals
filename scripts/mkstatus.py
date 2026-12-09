import json, re, sys, runpy, collections
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent) + '')
from decls import parse
import glob, pathlib
ROOT = '/home/quim/cloud/IA/kristian/lean'
D = runpy.run_path(str(__import__('pathlib').Path(__file__).resolve().parent) + '/status_data.py')['D']
imports = json.load(open(str(__import__('pathlib').Path(__file__).resolve().parent) + '/imports.json'))
decls = []
for f in sorted(glob.glob(ROOT + '/PWExtremals/*.lean')):
    decls += parse(f)
decls = [d for d in decls if not d['private']]
INTERFACES = {'TailBound', 'LocalBound', 'RealSimpleZeros', 'IsLogBranch', 'PowerIdentity',
              'ConformalImage', 'UniqueExtremal', 'PeriodicImage', 'CorrectionLimit', 'IsPhaseMap',
              'LaplaceRepresentation', 'LogAxisGrowth', 'EnvelopeBound'}
names = {d['name'] for d in decls}
def kind(d):
    if d['kind'] in ('theorem', 'lemma'): return 'thm'
    if d['name'].endswith('Statement'): return 'stmt'
    if d['name'].endswith('Input'): return 'input'
    return 'other'
NAMED = {d['name'] for d in decls if kind(d) in ('stmt', 'input')} | INTERFACES
def idents(s):
    return set(re.findall(r"[A-Za-z_][\w'.]*", s))
def split_sig(sig):
    # skip "theorem name", then the binder groups; the next ':' starts the conclusion
    m = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+\S+", sig)
    i = m.end() if m else 0
    pairs = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}
    while True:
        while i < len(sig) and sig[i].isspace():
            i += 1
        if i < len(sig) and sig[i] in pairs:
            depth = 0
            while i < len(sig):
                if sig[i] in pairs: depth += 1
                elif sig[i] in pairs.values(): depth -= 1
                i += 1
                if depth == 0: break
            continue
        break
    assert i < len(sig) and sig[i] == ':', sig[:80]
    return sig[:i], sig[i + 1:]
def body_of(d):
    b = d['body']; k = b.find(':=')
    return b[k + 2:] if k >= 0 else b
def code(x): return f'`{x}`'
def refs(doc):
    if not doc: return ''
    doc = doc.replace('\n', ' ')
    out = []
    for m in re.finditer(r'(Lemmas? \d\.\d(?:–\d\.\d)?|Theorems? \d\.\d|§\d(?:\.\d)?(?:–\d\.\d)?|\(\d\.\d+\)(?:–\(\d\.\d+\))?|tex lines? \d+(?:–\d+)?)', doc):
        if m.group(1).startswith('§') and 'guide' in doc[max(0, m.start() - 20):m.start()]:
            continue
        if m.group(1) not in out: out.append(m.group(1))
    return ', '.join(out[:4])
# discharge map: statement -> theorems whose conclusion mentions it
disch = collections.defaultdict(list)
thm_hyps = {}
for d in decls:
    if kind(d) != 'thm': continue
    hyp, concl = split_sig(d['sig'])
    thm_hyps[d['full']] = sorted((idents(hyp) & NAMED))
    if hyp and not hyp.rstrip().endswith((')', '}', ']', '⦄')):
        print('CHECK split', d['full'], repr(hyp[-40:]), file=sys.stderr)
    for s in idents(concl) & NAMED:
        disch[s].append(d)
order = ['Basic', 'Objects', 'Inputs', 'Interfaces'] + [m for m in
  ['Competitors', 'TailEstimate', 'LocalMaximal', 'BetaIntegral', 'SimpleZeros', 'CauchyTransform',
   'DifferentialEquation', 'LocalCauchy', 'Univalence', 'PowerIdentity', 'ImageDomain',
   'BoundarySurjectivity', 'ConformalImage', 'Uniqueness', 'PeriodicMap', 'CorrectionLimit',
   'PhaseMap', 'Amplitudes', 'FourierContinuation', 'Positivity', 'ZeroExpansion',
   'MassDerivative', 'Monotonicity']]
assert set(order) == set(imports), set(imports) ^ set(order)
group = {}
for g, ms in {'A': 'Competitors TailEstimate LocalMaximal BetaIntegral SimpleZeros', 'B': 'CauchyTransform DifferentialEquation LocalCauchy Univalence PowerIdentity', 'C': 'ImageDomain BoundarySurjectivity ConformalImage Uniqueness', 'D': 'PeriodicMap CorrectionLimit PhaseMap', 'E': 'Amplitudes FourierContinuation Positivity', 'F': 'ZeroExpansion MassDerivative Monotonicity'}.items():
    for m in ms.split(): group[m] = g
SRC = {
 'BernsteinInput': 'Bernstein inequality: Levin, *Lectures on entire functions*, Lecture 28; Boas, *Entire functions*, Thm. 11.1.2',
 'ReproducingInput': 'reproducing formula `f = η ∗ f` of Paley–Wiener theory (Paley–Wiener–Schwartz theorem), tex line 297',
 'PlancherelPolyaInput': 'Plancherel–Pólya, Comment. Math. Helv. 10 (1937); Levin, *Lectures on entire functions*, Lecture 20',
 'CartwrightLevinsonInput': 'Cartwright–Levinson: Levin, *Distribution of zeros of entire functions*, p. 129; *Lectures on entire functions*, Lecture 17',
 'MontelInput': 'Montel theorem for entire functions; no literature reference in the docstring',
 'HopfLemmaInput': 'Hopf lemma in a disc (from Harnack inequality); no literature reference in the docstring',
 'MultiplicityBoundInput': '[BCOS, Lemma 3.2] (corrected; proof via [BCOS, Lemma 3.1])',
 'OrthogonalityInput': '[BCOS, Lemma 3.1] (first variation), orthogonality relation (1.2)',
 'ExtremalExistenceInput': '[Levin–Lubinsky]; [BCOS, §2]',
 'UniquenessOneLeInput': '[Levin–Lubinsky] (strict convexity for `p > 1`, Hörmander–Bernhardsson for `p = 1`)',
 'ExpTypeBoundInput': 'Phragmén–Lindelöf, [Levin, Lecture 6]',
  'HadamardPartialFractionInput': 'Hadamard factorization, [Levin, Ch. I, §10]',
}
usedby = collections.defaultdict(set)
for d in decls:
    for i in idents(d['body']) & NAMED:
        if i != d['name']: usedby[i].add(d['module'])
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
            short = d['full'].replace('PWExtremals.', '')
            lines.append(f"| {code(short)} | {', '.join(code(x) for x in h) or '—'} |")
        lines.append('')
    if st:
        lines.append('**(ii) Statements**\n')
        lines.append('| Statement | Paper | Status | Diff. | Uses (in its type) and plan |')
        lines.append('| --- | --- | --- | --- | --- |')
        for d in st:
            n = d['name']
            diff, note = D.get(n, ('?', ''))
            uses = sorted((idents(body_of(d)) & NAMED) - {n})
            pr = disch.get(n, [])
            if pr:
                status = 'proved: ' + ', '.join(code(x['full'].replace('PWExtremals.', '')) for x in pr)
                hyps = sorted(set().union(*[set(thm_hyps[x['full']]) for x in pr]) - {n})
                if hyps: status += ' (from ' + ', '.join(code(x) for x in hyps) + ')'
                diff = '—'
                note = ''
            else:
                status = 'planned' if diff != '—' else 'predicate'
            u = ', '.join(code(x) for x in uses)
            plan = '; '.join(x for x in [u, note] if x)
            assert diff != '?', n
            lines.append(f"| {code(n)} | {refs(d['doc']) or '—'} | {status} | {diff} | {plan or '—'} |")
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
            users = set()
            for f in glob.glob(ROOT + '/PWExtremals/*.lean') + glob.glob(ROOT + '/blueprint/modules/*.md'):
                if re.search(r'\b' + d['name'] + r'\b', open(f).read()):
                    users.add(pathlib.Path(f).stem)
            ub = ', '.join(code(x) for x in sorted(users - {m, 'Inputs'})) or 'this module only'
            lines.append(f"| {code(d['name'])} | {src} | {ub} |")
        lines.append('')
    if ot:
        props = [d for d in ot if re.search(r':\s*Prop\s*(:=|where)', d['body'].split('\n')[0] + ' ' + ' '.join(d['body'].split('\n')[1:3]))]
        rest = [d for d in ot if d not in props]
        if props:
            lines.append('Predicates (`Prop`-valued, neither statement nor input): '
                         + ', '.join(code(d['full'].replace('PWExtremals.', '')) for d in props) + '.\n')
        if rest:
            lines.append('Definitions: ' + ', '.join(code(d['full'].replace('PWExtremals.', '')) for d in rest) + '.\n')
print(dict(tot), file=sys.stderr)
def esc(row):
    if not row.startswith('|'): return row
    parts = re.split(r'(`[^`]*`)', row)
    return ''.join(p.replace('|', '\\|') if p.startswith('`') else p for p in parts)
lines = [esc(l) for l in lines]
summary = ['| Module | Group | Proved (i) | Statements (ii) | of which planned | Inputs (iii) |', '| --- | --- | --- | --- | --- | --- |']
for m in order:
    ds = [d for d in decls if d['module'] == m]
    st = [d for d in ds if kind(d) == 'stmt']
    planned = [d for d in st if not disch.get(d['name']) and D.get(d['name'], ('?',))[0] != '—']
    summary.append(f"| [{m}](#{m.lower()}{'-shared' if m not in group else '-group-' + group[m].lower()}) | {group.get(m, 'shared')} | {sum(kind(d) == 'thm' for d in ds)} | {len(st)} | {len(planned)} | {sum(kind(d) == 'input' for d in ds)} |")
open(str(__import__('pathlib').Path(__file__).resolve().parent) + '/status_summary.md', 'w').write('\n'.join(summary) + '\n')
open(str(__import__('pathlib').Path(__file__).resolve().parent) + '/status_body.md', 'w').write('\n'.join(lines))
