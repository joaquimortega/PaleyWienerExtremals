"""Regenerate the implementation ledger `blueprint/STATUS.md` from the Lean files.

Usage (from anywhere): python3 scripts/mkstatus.py

* The declarations are read from `PWExtremals/*.lean` (statements, inputs, scaffold theorems) and
  `PWExtremals/Proofs/*.lean` (proofs). For every `...Statement` the ledger records the theorems
  concluding it, their hypotheses, and a status (proved / conditional / open / predicate)
  computed recursively from the hypotheses; see the section "Conventions" of the output.
* The section "Main theorems" lists the theorems without hypotheses of
  `Proofs/Unconditional.lean`, and the hypotheses of the final theorems
  (`Proofs/FinalTheorems.lean`) and of the earlier assemblies, read from their signatures.
* The files of `PWExtremals/Literature/` imported by `PWExtremals.lean` are read separately:
  their theorems `...Input_holds` prove literature inputs, nine from Tau Ceti declarations and the
  others by new proofs (column "Proved in Lean" of the input table; the Tau Ceti declarations
  and the methods of the new proofs are listed in `TAUCETI` and `OWN` of `status_data.py`).
  Their other declarations do not enter the ledger.
* Header, notes, sources and plan notes are in `status_data.py`.
* `blueprint/README.md`: the topological order, the column "Direct imports" of the module table
  and the table of proof files are rewritten in place from the `import` lines.
* `blueprint/modules/<M>.md`: the section "Implementation status" (between generated markers) is
  rewritten.
* `scripts/imports.json` is rewritten with the computed import lists (for other tools); proof
  modules are keyed `Proofs.<Name>`, the files of `Literature/` `Literature.<Name>`.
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
HEADER, NOTES, MAIN = DATA['HEADER'], DATA['NOTES'], DATA['MAIN']
SUPPLIERS, EXPAND = DATA['SUPPLIERS'], DATA['EXPAND']
DATA_PREDICATES, GUIDE_NOTES = DATA['DATA_PREDICATES'], DATA['GUIDE_NOTES']
TAUCETI, OWN = DATA['TAUCETI'], DATA['OWN']

LEAN = sorted((ROOT / 'PWExtremals').glob('*.lean'))
PROOFS = sorted((ROOT / 'PWExtremals' / 'Proofs').glob('*.lean'))
LITERATURE_ALL = sorted((ROOT / 'PWExtremals' / 'Literature').glob('*.lean'))
GUIDES = sorted((ROOT / 'blueprint' / 'modules').glob('*.md'))
MAIN_THEOREMS = ['theorem11_of_literature', "theorem13_of_literature'",
                 "theorem14_of_literature'", 'theorem14_nonInteger_of_literature',
                 "theorem12_of_literature'", 'theorem12_of_literature_only',
                 'theorem14_of_literature_only', 'positiveIntegral_of_literature']
# The main theorems with the proved literature inputs discharged.
FINAL_THEOREMS = ['theorem11_final', 'theorem13_final', 'theorem14_final', 'theorem12_final',
                  'positiveIntegral_final']
# The main theorems with every literature input discharged: no hypotheses.
UNCONDITIONAL = ['theorem11', 'theorem12', 'theorem13', 'theorem14', 'formula17']


def modname(path):
    sub = path.parent.name
    return (sub + '.' if sub in ('Proofs', 'Literature') else '') + path.stem


def relpath(mod):
    return 'PWExtremals/' + mod.replace('.', '/') + '.lean'


def shortpath(mod):
    return mod.replace('.', '/') + '.lean'


def lean_imports(path):
    out = []
    for line in path.read_text().split('\n'):
        m = re.match(r'^(?:public\s+)?import\s+PWExtremals\.(\S+)', line)
        if m:
            out.append(m.group(1))
    return out


# the files of `Literature/` that the root `PWExtremals.lean` imports, directly or through other
# files of `Literature/` (files not yet part of the library are ignored)
lit_by_mod = {modname(p): p for p in LITERATURE_ALL}
lit_seen, todo = set(), [m for m in lean_imports(ROOT / 'PWExtremals.lean') if m in lit_by_mod]
while todo:
    m = todo.pop()
    if m not in lit_seen:
        lit_seen.add(m)
        todo += [x for x in lean_imports(lit_by_mod[m]) if x in lit_by_mod]
LITERATURE = [p for p in LITERATURE_ALL if modname(p) in lit_seen]
imports = {modname(p): lean_imports(p) for p in LEAN + PROOFS + LITERATURE}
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
ASSEMBLY = ['MainTheorems']
group = {m: g for g, ms in GROUPS.items() for m in ms.split()}


def label(m):
    return 'group ' + group[m] if m in group else ('assembly' if m in ASSEMBLY else 'shared')


def anchor(m):
    return m.lower() + '-' + label(m).replace(' ', '-').lower()
order = SHARED + [m for g in GROUPS.values() for m in g.split()] + ASSEMBLY
top_modules = {modname(p) for p in LEAN}
assert set(order) == top_modules, set(order) ^ top_modules
proof_modules = [modname(p) for p in PROOFS]


def topological_order(mods):
    """Kahn's algorithm: shared files first, then alphabetical among the available modules."""
    done, out = set(), []
    while len(out) < len(mods):
        ready = [m for m in mods if m not in done and set(imports[m]) & set(mods) <= done]
        assert ready, 'import cycle'
        ready.sort(key=lambda m: (m not in SHARED, SHARED.index(m) if m in SHARED else 0, m))
        out.append(ready[0])
        done.add(ready[0])
    return out


topological_order(list(imports))  # checks that the whole graph is acyclic

decls = []
for f in LEAN + PROOFS:
    for d in parse(str(f)):
        d['module'] = modname(f)
        decls.append(d)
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


assert not [d for d in decls if d['module'].startswith('Proofs.') and kind(d) in ('stmt', 'input')]
STMTS = {d['name'] for d in decls if kind(d) == 'stmt'}
INPUTS = {d['name'] for d in decls if kind(d) == 'input'}
NAMED = STMTS | INPUTS | INTERFACES


def idents(s):
    return set(re.findall(r"[A-Za-z_][\w'.]*", s))


def strip_comments(s):
    return '\n'.join(re.sub(r'(^|\s)--.*$', '', line) for line in s.split('\n'))


def is_prop(d):
    b = d['body'].split('\n')
    return re.search(r':\s*Prop\s*(:=|where)', b[0] + ' ' + ' '.join(b[1:3]))


# Prop-valued definitions that are neither statements nor inputs (predicates and bundles)
PREDICATES = {d['name']: idents(strip_comments(d['body'])) - {d['name']}
              for d in decls if kind(d) == 'other' and is_prop(d)}
assert EXPAND <= set(PREDICATES) and DATA_PREDICATES <= set(PREDICATES)


def expand(ids, seen=frozenset()):
    """Named propositions and result predicates among `ids`, with the bundles expanded."""
    out = set()
    for i in ids:
        b = i.split('.')[-1]
        if b in NAMED:
            out.add(b)
        elif b in EXPAND and b not in seen:
            out |= expand(PREDICATES[b], seen | {b})
        elif b in PREDICATES and b not in DATA_PREDICATES and b not in EXPAND:
            out.add(b)
    return out


def split_sig(sig):
    """Split a theorem signature into its binders and its conclusion."""
    sig = strip_comments(sig)
    m = re.match(r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*"
                 r"(?:theorem|lemma)\s+\S+", sig)
    i = m.end() if m else 0
    pairs = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}
    binders = []
    while True:
        while i < len(sig) and sig[i].isspace():
            i += 1
        if i < len(sig) and sig[i] in pairs:
            depth, j = 0, i
            while i < len(sig):
                if sig[i] in pairs:
                    depth += 1
                elif sig[i] in pairs.values():
                    depth -= 1
                i += 1
                if depth == 0:
                    break
            binders.append(sig[j:i])
            continue
        break
    assert i < len(sig) and sig[i] == ':', sig[:80]
    return sig[:i], sig[i + 1:], binders


def code(x):
    return f'`{x}`'


def plural(k, word):
    return f'{k} {word}' + ('' if k == 1 else 's')


def short(name):
    return name.replace('PWExtremals.', '')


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


# theorems: conclusion head and hypotheses
thms = []
for d in decls:
    if kind(d) != 'thm':
        continue
    hyp, concl, binders = split_sig(d['sig'])
    m = re.match(r"\s*([A-Za-z_][\w'.]*)", concl)
    head = m.group(1).split('.')[-1] if m else None
    d['head'] = head if head in NAMED or head in PREDICATES else None
    d['hyps'] = sorted(expand(idents(hyp)))
    d['binders'] = binders
    thms.append(d)
by_name = collections.defaultdict(list)
for t in thms:
    by_name[t['name']].append(t)
provers = collections.defaultdict(list)
for t in thms:
    if t['head'] and t['head'] not in t['hyps']:
        provers[t['head']].append(t)

# literature inputs proved in `PWExtremals/Literature/` (theorems `...Input_holds`, no hypotheses)
PROVED_INPUTS = {}
for f in LITERATURE:
    for d in parse(str(f)):
        d['module'] = modname(f)
        if d['name'].endswith('Statement') or (d['name'].endswith('Input')
                                               and d['kind'] not in ('theorem', 'lemma')):
            raise AssertionError(f"statement or input declared in {f}: {d['name']}")
        if d['kind'] != 'theorem' or d['private'] or not d['name'].endswith('Input_holds'):
            continue
        hyp, concl, binders = split_sig(d['sig'])
        # the conclusion is the input itself, or `∀ p, 0 < p → …Input p …` (quantified over the
        # exponent and the extremal function): the input is the last identifier ending in `Input`
        heads = [x.split('.')[-1] for x in re.findall(r"[A-Za-z_][\w'.]*", concl)
                 if x.split('.')[-1] in INPUTS]
        assert heads and not binders, d['name']
        head = heads[-1]
        assert head not in PROVED_INPUTS, head
        PROVED_INPUTS[head] = d
assert set(TAUCETI) <= set(PROVED_INPUTS), set(TAUCETI) - set(PROVED_INPUTS)
assert not set(TAUCETI) & set(OWN), set(TAUCETI) & set(OWN)
assert set(OWN) == set(PROVED_INPUTS) - set(TAUCETI), set(OWN) ^ (set(PROVED_INPUTS) - set(TAUCETI))
for n, (files, _) in OWN.items():
    for x in files:
        assert 'Literature.' + x in lit_seen, f'OWN[{n}]: no file Literature/{x}.lean'
for n, names in TAUCETI.items():
    text = (ROOT / relpath(PROVED_INPUTS[n]['module'])).read_text()
    for x in names:
        assert x in text, f'{x} not named in {relpath(PROVED_INPUTS[n]["module"])}'


def proved_ref(n):
    d = PROVED_INPUTS[n]
    return f"{code(short(d['full']))} in `{shortpath(d['module'])}`"


supplier = dict(SUPPLIERS)
for n, (_, note) in D.items():
    m = re.search(r'supplied by `([^`]+)`', note)
    if m:
        supplier.setdefault(n, m.group(1))
for n, s in supplier.items():
    assert s in NAMED or s in PREDICATES or s in by_name, f'unknown supplier {s} of {n}'

NODES = (STMTS | INTERFACES | {x for t in thms for x in t['hyps']}) - INPUTS


def open_deps(t, resolved):
    return [x for x in t['hyps'] if x not in INPUTS and x not in resolved]


# fixpoint: a node is resolved when a theorem concluding it (or its supplier) has resolved deps
resolved = {}
changed = True
while changed:
    changed = False
    for n in sorted(NODES):
        if n in resolved:
            continue
        ok = [t for t in provers.get(n, []) if not open_deps(t, resolved)]
        if ok:
            resolved[n] = ('thm', min(ok, key=lambda t: (len(t['hyps']), t['module'], t['name'])))
            changed = True
            continue
        s = supplier.get(n)
        if s and (s in resolved or any(not open_deps(t, resolved) for t in by_name.get(s, []))):
            resolved[n] = ('supplied', s)
            changed = True

# display: among the theorems with resolved hypotheses, the one with the fewest hypotheses (the
# fixpoint above guarantees a well-founded derivation, so every such choice is valid)
for n, (how, x) in list(resolved.items()):
    if how == 'thm':
        ok = [t for t in provers[n] if not open_deps(t, resolved)]
        resolved[n] = ('thm', min(ok, key=lambda t: (len(t['hyps']), t['module'], t['name'])))

memo = {}


def roots(n, stack=frozenset()):
    """For an unresolved node: the open nodes (no theorem concludes them) it depends on, and the
    best theorem concluding it (the one reaching the fewest open nodes)."""
    if n in resolved:
        return set(), None
    if n in memo:
        return memo[n]
    if n in stack:
        return None, None
    cands = []
    for t in provers.get(n, []):
        rs = [roots(x, stack | {n})[0] for x in open_deps(t, resolved)]
        if any(r is None for r in rs):
            continue
        cands.append((set().union(*rs), t))
    s = supplier.get(n)
    if s and s in NODES:
        r = roots(s, stack | {n})[0]
        if r is not None:
            cands.append((r, None))
    if not cands:
        res = ({n}, None)
    else:
        best = min(cands, key=lambda c: (len(c[0]), c[1] is None, len(c[1]['hyps']) if c[1] else 0))
        res = (best[0], best[1])
    memo[n] = res
    return res


def status(n):
    """(status, prover theorem or None, extra) for a statement or node."""
    if n in resolved:
        how, x = resolved[n]
        if how == 'thm':
            return 'proved', x, None
        return 'predicate', None, x
    r, t = roots(n)
    if r == {n} and t is None:
        if supplier.get(n):
            return 'predicate', None, supplier[n]
        if n in D and D[n][0] == '—':
            return 'predicate', None, None
        return 'open', None, None
    return 'conditional', t, sorted(r)


def thm_ref(t):
    return f"{code(short(t['full']))} (`{shortpath(t['module'])}`)"


def hyps_txt(t):
    return ', '.join(code(x) for x in t['hyps']) or '—'


guide_text = {p.stem: p.read_text() for p in GUIDES}
lean_text = {modname(p): p.read_text() for p in LEAN + PROOFS}
stmt_decl = {d['name']: d for d in decls if kind(d) == 'stmt'}
input_decl = {d['name']: d for d in decls if kind(d) == 'input'}


def esc(row):
    if not row.startswith('|'):
        return row
    parts = re.split(r'(`[^`]*`)', row)
    return ''.join(p.replace('|', '\\|') if p.startswith('`') else p for p in parts)


# ---------------------------------------------------------------- main theorems
def main_thm(name):
    ts = [t for t in by_name[name] if t['module'].startswith('Proofs.')]
    assert len(ts) == 1, name
    return ts[0]


def main_hyps(name):
    out = []
    for b in main_thm(name)['binders']:
        m = re.match(r'^[(\[{⦃]\s*\S+\s*:\s*(.*)[)\]}⦄]$', b, re.S)
        ty = re.sub(r'\s+', ' ', m.group(1)).strip()
        proved = sorted(idents(ty) & set(PROVED_INPUTS))
        if idents(ty) & STMTS:
            done = all(status(x)[0] == 'proved' for x in idents(ty) & STMTS)
            tag = 'statement hypothesis, proved' if done else 'open target'
        elif proved:
            tag = 'literature input, proved: ' + ', '.join(proved_ref(x) for x in proved)
        else:
            tag = 'literature input'
        out.append(f'- `{ty}` ({tag})')
    return '\n'.join(out)


for name in FINAL_THEOREMS:
    assert main_thm(name)['module'] == 'Proofs.FinalTheorems', name
    assert set(main_thm(name)['hyps']) <= INPUTS, name
for name in UNCONDITIONAL:
    assert main_thm(name)['module'] == 'Proofs.Unconditional', name
    assert not main_thm(name)['binders'], name
def input_names(name):
    """The literature inputs among the hypotheses of `name`, in the order of the binders."""
    out = []
    for b in main_thm(name)['binders']:
        out += [x for x in re.findall(r"[A-Za-z_][\w'.]*", b) if x in INPUTS and x not in out]
    return ', '.join(code(x) for x in out)


main = MAIN
for name in UNCONDITIONAL + FINAL_THEOREMS + MAIN_THEOREMS:
    main = main.replace(f'<<hyps:{name}>>', main_hyps(name))
    main = main.replace(f'<<n:{name}>>', str(len(main_thm(name)['binders'])))
    main = main.replace(f'<<names:{name}>>', input_names(name))
assert '<<' not in main
main_inputs, final_inputs = {}, {}
for names, acc in ((MAIN_THEOREMS, main_inputs), (FINAL_THEOREMS, final_inputs)):
    for name in names:
        for x in main_thm(name)['hyps']:
            acc.setdefault(x, []).append(name)

# ---------------------------------------------------------------- statement tables
counts = collections.Counter()
per_module = collections.defaultdict(lambda: collections.Counter())
rows_open, rows_cond = [], []
mod_files = collections.defaultdict(set)  # module -> proof files concluding its statements
for n in sorted(STMTS):
    st, t, extra = status(n)
    m = stmt_decl[n]['module']
    counts[st] += 1
    per_module[m][st] += 1
    for p in provers.get(n, []):
        if p['module'].startswith('Proofs.'):
            mod_files[m].add(p['module'])
    paper = PAPER.get(n) or refs(stmt_decl[n]['doc']) or '—'
    if st == 'open':
        users = sorted({x['module'] for x in thms if n in x['hyps'] and x['module'] != m}
                       | ({'MainTheorems'} if n in main_inputs else set()))
        note = D[n][1] if n in D else ''
        rows_open.append(f'| {code(n)} | {code(m)} | {paper} | {D.get(n, ("—",))[0]} | '
                         f'{note or "—"} |')
    elif st == 'conditional':
        rows_cond.append(f"| {code(n)} | {code(m)} | {thm_ref(t) if t else 'supplier'} | "
                         f"{', '.join(code(x) for x in extra)} |")

totals = (f"Totals: {len(STMTS)} statements: {counts['proved']} proved, "
          f"{counts['conditional']} conditional, {counts['open']} open, "
          f"{counts['predicate']} predicates; {len(INPUTS)} literature inputs "
          f"({len(PROVED_INPUTS)} proved in {len(LITERATURE)} files of "
          f"`PWExtremals/Literature/`, {len(TAUCETI)} from Tau Ceti declarations and "
          f"{len(OWN)} by new proofs; {len(INPUTS) - len(PROVED_INPUTS)} assumed); "
          f"{sum(1 for t in thms if t['module'] in top_modules)} theorems in the statement files "
          f"and {sum(1 for t in thms if t['module'].startswith('Proofs.'))} in "
          f"{len(proof_modules)} proof files.")

lines = []
lines.append('## Open statements\n')
lines.append('No theorem concludes these statements. *Diff.* is the estimate of the module '
             'guide (S, M, L, XL).\n')
lines.append('| Statement | Module | Paper | Diff. | Note |')
lines.append('| --- | --- | --- | --- | --- |')
lines += rows_open
lines.append('')
lines.append('## Conditional statements\n')
lines.append('Concluded by theorems that depend, recursively, on open statements.\n')
lines.append('| Statement | Module | Theorem (file) | Open statements reached |')
lines.append('| --- | --- | --- | --- |')
lines += rows_cond
lines.append('')

# literature inputs
lines.append('## Literature inputs\n')
lines.append('*Proved in Lean*: the theorem of `PWExtremals/Literature/` proving the input, with '
             'either the main Tau Ceti declarations it uses or the further files and the method '
             'of the new proof (code ported from sibling formalizations is named in the '
             'docstrings of the files). *Final theorems*: the final theorems '
             '(`Proofs/FinalTheorems.lean`) taking the input as a hypothesis, discharged in '
             '`Proofs/Unconditional.lean`. '
             '*Earlier assemblies*: the reductions taking it as a hypothesis.\n')
lines.append('| Input | Module | Source | Proved in Lean | Final theorems | Earlier assemblies |')
lines.append('| --- | --- | --- | --- | --- | --- |')
for n in sorted(INPUTS):
    d = input_decl[n]
    doc = (d['doc'] or '').replace('\n', ' ')
    cites = re.findall(r'\[([^\]]+)\]', doc)
    cites = [c for c in cites if not c.startswith('ξ') and len(c) > 3]
    src = SRC.get(n) or '; '.join(dict.fromkeys(cites)) or '—'
    used = ', '.join(code(x) for x in main_inputs.get(n, [])) or 'none'
    final = ', '.join(code(x) for x in final_inputs.get(n, [])) or 'none'
    if n in TAUCETI:
        proof = (f"**proved**: {proved_ref(n)}, from Tau Ceti's "
                 + ', '.join(code(x) for x in TAUCETI[n]))
    elif n in OWN:
        files, how = OWN[n]
        more = (' (with ' + ', '.join(f'`{x}.lean`' for x in files) + ')') if files else ''
        proof = f"**proved**: {proved_ref(n)}{more}, new proof: {how}"
    else:
        proof = 'no (hypothesis)'
    lines.append(f"| {code(n)} | {code(d['module'])} | {src} | {proof} | {final} | {used} |")
lines.append('')

# summary per module
lines.append('## Summary by module\n')
lines.append('| Module | Group | Statements | proved | conditional | open | predicates | Inputs | '
             'Proof files concluding its statements |')
lines.append('| --- | --- | --- | --- | --- | --- | --- | --- | --- |')
for m in order:
    c = per_module[m]
    nst = sum(1 for d in decls if d['module'] == m and kind(d) == 'stmt')
    nin = sum(1 for d in decls if d['module'] == m and kind(d) == 'input')
    files = ', '.join(code(shortpath(x)) for x in sorted(mod_files[m])) or '—'
    lines.append(f"| [{m}](#{anchor(m)}) | {group.get(m, label(m))} | {nst} | {c['proved']} | "
                 f"{c['conditional']} | {c['open']} | {c['predicate']} | {nin} | {files} |")
lines.append('')

# proof files
lines.append('## Proof files\n')
lines.append('| File | Theorems | Statements concluded | Direct imports |')
lines.append('| --- | --- | --- | --- |')
for pm in proof_modules:
    ts = [t for t in thms if t['module'] == pm]
    concl = sorted({t['head'] for t in ts if t['head'] in STMTS})
    imp = ', '.join(code(x) for x in imports[pm])
    lines.append(f"| {code(shortpath(pm))} | {len(ts)} | "
                 f"{', '.join(code(x) for x in concl) or '—'} | {imp} |")
lines.append('')

# per-module sections
for m in order:
    ds = [d for d in decls if d['module'] == m]
    th = [d for d in ds if kind(d) == 'thm']
    st = [d for d in ds if kind(d) == 'stmt']
    ip = [d for d in ds if kind(d) == 'input']
    ot = [d for d in ds if kind(d) == 'other']
    lines.append(f'## `{m}` ({label(m)})\n')
    imp = ', '.join(code(x) for x in imports[m]) or '`Mathlib`'
    guide = f' Guide: [modules/{m}.md](modules/{m}.md).' if m in group else ''
    lines.append(f"Imports: {imp}. {plural(len(th), 'theorem')} in the statement file, "
                 f"{plural(len(st), 'statement')}, {plural(len(ip), 'input')}, "
                 f"{plural(len(ot), 'other definition')}.{guide}\n")
    if st:
        lines.append('**Statements**\n')
        lines.append('| Statement | Paper | Status | Theorem (file) | Hypotheses of that theorem / '
                     'open statements reached / plan |')
        lines.append('| --- | --- | --- | --- | --- |')
        for d in st:
            n = d['name']
            assert n in D, f'no entry for {n} in status_data.D'
            s, t, extra = status(n)
            paper = PAPER.get(n) or refs(d['doc']) or '—'
            others = [p for p in provers.get(n, []) if p is not t]
            also = (' (also ' + ', '.join(code(short(p['full'])) for p in others[:3])
                    + (', …' if len(others) > 3 else '') + ')') if others else ''
            if s == 'proved':
                lines.append(f'| {code(n)} | {paper} | proved | {thm_ref(t)}{also} | '
                             f'{hyps_txt(t)} |')
            elif s == 'conditional':
                lines.append(f"| {code(n)} | {paper} | conditional | "
                             f"{thm_ref(t) + also if t else 'supplier'} | open: "
                             f"{', '.join(code(x) for x in extra)} |")
            elif s == 'predicate':
                sup = f'supplied by {code(extra)}' if extra else '—'
                lines.append(f'| {code(n)} | {paper} | predicate | — | {sup} |')
            else:
                diff, note = D[n]
                plan = '; '.join(x for x in [f'Diff. {diff}', note] if x)
                lines.append(f'| {code(n)} | {paper} | **open** | — | {plan} |')
        lines.append('')
    if ip:
        lines.append('**External inputs**: '
                     + ', '.join(code(d['name']) + (f" (proved by {proved_ref(d['name'])})"
                                                    if d['name'] in PROVED_INPUTS else '')
                                 for d in ip)
                     + ' (sources in "Literature inputs").\n')
    if th:
        lines.append('**Theorems in the statement file**: '
                     + ', '.join(code(short(d['full'])) for d in th) + '.\n')
    if ot:
        props = [d for d in ot if is_prop(d)]
        rest = [d for d in ot if d not in props]
        if props:
            lines.append('Predicates (`Prop`-valued, neither statement nor input): '
                         + ', '.join(code(short(d['full'])) for d in props) + '.\n')
        if rest:
            lines.append('Definitions: ' + ', '.join(code(short(d['full'])) for d in rest) + '.\n')

lines = [esc(x) for x in lines]
out = HEADER.format(totals=totals).replace('<<MAIN>>', main) + '\n' + NOTES + '\n'
out += '\n'.join(lines).rstrip('\n') + '\n'
(ROOT / 'blueprint' / 'STATUS.md').write_text(out)
print(totals, file=sys.stderr)

# ---------------------------------------------------------------- blueprint/README.md
readme = ROOT / 'blueprint' / 'README.md'
txt = readme.read_text()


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


topo = ', '.join(code(m) for m in topological_order(order))
txt, n = re.subn(r'(A topological order is\n\n)(.*?)(\.\n\n)',
                 lambda mm: mm.group(1) + wrap(topo) + mm.group(3), txt, count=1, flags=re.S)
assert n == 1, 'README: topological order paragraph not found'


def fix_row(mm):
    cells = mm.group(0).split(' | ')
    mod = re.search(r'\[?(\w+)\]?', cells[1]).group(1)
    cells[-1] = ', '.join(code(x) for x in imports[mod]) + ' |'
    return ' | '.join(cells)


txt = re.sub(r'^\| [A-F] \| \[\w+\]\(modules/\w+\.md\) \|.*\|$', fix_row, txt, flags=re.M)
txt = re.sub(r'^\| — \| `MainTheorems` \|.*\|$', fix_row, txt, flags=re.M)

BEGIN, END = '<!-- proof-files:begin -->', '<!-- proof-files:end -->'
ptab = [BEGIN, '', '| Proof file | Statements concluded (module) | Direct imports |',
        '| --- | --- | --- |']
for pm in proof_modules:
    concl = sorted({t['head'] for t in thms if t['module'] == pm and t['head'] in STMTS})
    byz = collections.defaultdict(list)
    for c in concl:
        byz[stmt_decl[c]['module']].append(c)
    cs = '; '.join(f"{', '.join(code(c) for c in v)} ({k})" for k, v in sorted(byz.items()))
    ptab.append(esc(f"| [`{shortpath(pm)}`](../{relpath(pm)}) | {cs or '— (helpers)'} | "
                    f"{', '.join(code(x) for x in imports[pm])} |"))
ptab += ['', END]
txt, n = re.subn(re.escape(BEGIN) + r'.*?' + re.escape(END), lambda _: '\n'.join(ptab), txt,
                 count=1, flags=re.S)
assert n == 1, 'README: proof-files markers not found'
readme.write_text(txt)

# ---------------------------------------------------------------- guides
GBEGIN = '<!-- implementation-status:begin (generated by scripts/mkstatus.py) -->'
GEND = '<!-- implementation-status:end -->'
for g in GUIDES:
    m = g.stem
    st = [d['name'] for d in decls if d['module'] == m and kind(d) == 'stmt']
    files = sorted(mod_files[m] | {pm for pm in proof_modules if pm.split('.')[1].startswith(m)})
    groups = collections.defaultdict(list)
    for n in st:
        s, t, extra = status(n)
        if s == 'proved':
            groups['proved'].append(f"{code(n)} ({code(short(t['full']))})")
        elif s == 'conditional':
            groups['conditional'].append(f"{code(n)} (open: {', '.join(code(x) for x in extra)})")
        elif s == 'predicate':
            groups['predicate'].append(code(n))
        else:
            groups['open'].append(code(n))
    parts = []
    if files:
        parts.append('Proof files: ' + ', '.join(f'[`{relpath(f)}`](../../{relpath(f)})'
                                                 for f in files) + '.')
    else:
        parts.append('No proof file: every result of the module is proved in '
                     f'`PWExtremals/{m}.lean` or is a predicate.')
    labels = [('proved', 'Proved'), ('conditional', 'Conditional'), ('open', 'Open'),
              ('predicate', 'Predicates')]
    for k, lab in labels:
        if groups[k]:
            parts.append(f'{lab} ({len(groups[k])}): ' + ', '.join(groups[k]) + '.')
    if GUIDE_NOTES.get(m):
        parts.append(GUIDE_NOTES[m])
    parts.append('Details: [STATUS.md](../STATUS.md).')
    block = '\n'.join([GBEGIN, '## Implementation status', '', wrap(' '.join(parts)), GEND])
    t = g.read_text()
    if GBEGIN in t:
        t = re.sub(re.escape(GBEGIN) + r'.*?' + re.escape(GEND), lambda _: block, t, count=1,
                   flags=re.S)
    else:
        k = t.index('\n## 1.')
        t = t[:k] + '\n' + block + '\n' + t[k:]
    g.write_text(t)
