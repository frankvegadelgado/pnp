#!/usr/bin/env python3
"""Upload the pnp goal theorem to Prove2Me: definitions bundle, theorem stub, solution.

Usage: upload.py --platform prove2me/platform [--public] [--execute]
Reads the API key from the environment variable P2M_API_KEY (never printed).
Without --execute it only prints what it would send. Private by default.
"""
import sys as _s
if hasattr(_s.stdout,'reconfigure'): _s.stdout.reconfigure(encoding='utf-8')
import argparse, json, os, sys, time, uuid, urllib.request, urllib.error, urllib.parse

BASE = 'https://prove2.me/api/v1'
ap = argparse.ArgumentParser()
ap.add_argument('--platform', required=True)
ap.add_argument('--public', action='store_true')
ap.add_argument('--execute', action='store_true')
ap.add_argument('--skip-definition', action='store_true', help='reuse the definition bundle already published under the same name')
args = ap.parse_args()
private = not args.public
sha = os.environ.get('GITHUB_SHA', '<commit-sha>')
repo = 'https://github.com/frankvegadelgado/pnp'

goal = json.load(open(f'{args.platform}/upload_goal.json', encoding='utf-8'))
DEF = goal['definition_name']; THM = goal['theorem_name']; SLUG = goal['slug']
defs_src = open(f'{args.platform}/Definitions/Def_{DEF}.lean', encoding='utf-8').read()
sol_src = open(f'{args.platform}/Solutions/Sol_{SLUG}.lean', encoding='utf-8').read()

paper = f'{repo}/blob/{sha}/doc/paper.tex'
meta = json.load(open(f'{args.platform}/meta.json', encoding='utf-8')) if os.path.exists(f'{args.platform}/meta.json') else {}
DEF_NL = "Formal model of clauses of three literals on distinct variables (Clause, Distinct), the gadget instance Xi(Phi) that replaces each NAE clause by four MAX-XOROR clauses with fresh variables (xiBlock, Target), the number of satisfied clauses and the optima for both problems (naeVal, xiVal, NaeOpt, XiOpt), the guarantee of an assignment-producing algorithm for MAX NAE-3SAT (NaeRatio), and the reduction of the MAX-XOROR Gap-Hardness Hypothesis on F (GapReduction)."
THM_NL = "Under the MAX-XOROR Gap-Hardness Hypothesis on $\\mathcal{F}$, $\\mathrm{P}=\\mathrm{NP}$.\n\nA MAX NAE-3SAT instance $\\Phi$ is a list of clauses on three distinct variables, and a clause is satisfied when its three literals do not all take the same value. Replacing each clause $\\mathrm{NAE}(x,y,z)$ by the four MAX-XOROR clauses $a\\vee(x\\oplus y)$, $b\\vee(y\\oplus z)$, $c\\vee(z\\oplus x)$, $\\neg c\\vee(a\\oplus b)$ on fresh variables $a,b,c$ of arbitrary sign gives the instance $\\Xi(\\Phi)$; the family $\\mathcal{F}$ consists of these instances, and each of them has three distinct variables in every clause. The optimum satisfies $\\mathrm{OPT}(\\Xi(\\Phi))=3m+\\mathrm{OPT}(\\Phi)$, where $m$ is the number of clauses of $\\Phi$.\n\nHastad's inapproximability theorem for the predicate $x_1\\vee(x_2\\oplus x_3)$ applies to this family. The predicate accepts 6 of the 8 triples, so a random assignment satisfies a clause with probability $3/4$, and the accepting set contains the four odd-parity triples, which carry a pairwise independent distribution. Hastad's Long Code verifier therefore shows that for every $\\varepsilon>0$ it is NP-hard to distinguish MAX-XOROR instances with $\\mathrm{OPT}\\ge(1-\\varepsilon)|\\Xi|$ from those with $\\mathrm{OPT}\\le(3/4+\\varepsilon)|\\Xi|$. The theorem needs two structural preconditions on the instances, and every $\\Xi\\in\\mathcal{F}$ satisfies both: every clause acts on three distinct variables, because the three source variables of a clause of $\\Phi$ and the three fresh variables $a,b,c$ are six distinct variables, and every literal may have either sign, because the signs of the source and fresh literals are arbitrary. Moreover $\\mathrm{OPT}(\\Xi(\\Phi))=3m+\\mathrm{OPT}(\\Phi)\\ge 3m=\\tfrac34|\\Xi(\\Phi)|$, so every soundness parameter on $\\mathcal{F}$ is at least $3/4$. A gap reduction into $\\mathcal{F}$ with completeness $y$ and soundness $n\\le\\tfrac34 y$, in particular Hastad's parameters $y=1-\\varepsilon$ and $n=\\tfrac34+\\varepsilon$ for every $0<\\varepsilon<\\tfrac{0.227}{1.977}\\approx0.1148$, satisfies $n<0.977\\,y$, and so meets the hypothesis below.\n\nThe Brakensiek--Huang--Potechin--Zwick algorithm returns for every MAX NAE-3SAT instance an assignment of value at least $\\rho\\,\\mathrm{OPT}(\\Phi)$ with $\\rho\\ge 0.908$. Extending this assignment to the gadget variables gives an assignment of $\\Xi(\\Phi)$ of value at least $0.977\\,\\mathrm{OPT}(\\Xi(\\Phi))$.\n\nThe hypothesis supplies rational constants $0\\le n<y\\le 1$ with $n<0.977\\,y$ and a polynomial-time many-one reduction from Boolean satisfiability to $\\mathcal{F}$: satisfiable formulas go to instances with $\\mathrm{OPT}(\\Xi)\\ge y\\,|\\Xi|$ and unsatisfiable formulas to instances with $\\mathrm{OPT}(\\Xi)\\le n\\,|\\Xi|$. Hence the value $V$ of the assignment is at least $0.977\\,y\\,|\\Xi|$ exactly when the formula is satisfiable, and testing $V\\ge 0.977\\,y\\,|\\Xi|$ decides satisfiability in polynomial time, so $\\mathrm{P}=\\mathrm{NP}$.\n\nThe formal statement is the decision step of this argument: for every input $f$ there is an assignment $\\tau$ of $\\Xi(\\Phi_f)$ such that $f$ is satisfiable if and only if $\\tau$ satisfies at least $0.977\\,y\\,|\\Xi(\\Phi_f)|$ clauses. Its hypotheses are the ratio guarantee of the algorithm (`NaeRatio`) and the gap reduction of the hypothesis (`GapReduction`)."
EXPL = "`nae_gadget_value` shows that the four clauses of a block have maximum value 3 when x = y = z and 4 otherwise. `xiVal_le`, `exists_extension` and `opt_identity` give OPT(Xi(Phi)) = 3m + OPT(Phi) and the extension of an assignment of Phi to Xi(Phi). `ratio_on_image` (with `family_ratio`) turns an assignment of ratio rho >= 0.908 on Phi into an assignment of Xi(Phi) of value at least 0.977 OPT(Xi(Phi)). The distinct-variable and free-polarity preconditions of Hastad's theorem for the family are `gadget_distinct`, `xi_distinct` and `distinct_polarity_free`; `floor_three_quarters` (3m = 3/4 |Xi(Phi)|) with `opt_identity` gives OPT(Xi(Phi)) >= 3/4 |Xi(Phi)|, `ratio_three_quarters` and `hastad_threshold_iff` give n < 0.977 y for n/y <= 3/4 and for y = 1 - eps, n = 3/4 + eps exactly when eps < 227/1977, and `hastad_gap_decides` combines this with the algorithm ratio. If f is satisfiable, completeness gives OPT >= y|Xi| and hence value >= 0.977 y|Xi|; if f is unsatisfiable, soundness gives value <= n|Xi| < 0.977 y|Xi| (`decide_gap`). Both directions are nlinarith steps. The theorem is stated in doc/paper.tex on the branch p-versus-np (https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L157) and the formalization is available on the same branch at https://github.com/frankvegadelgado/pnp/tree/p-versus-np."

def call(method, path, token=None, body=None, form=None):
    url = BASE + path
    headers = {}
    data = None
    if token: headers['Authorization'] = 'Bearer ' + token
    if body is not None:
        data = json.dumps(body).encode(); headers['Content-Type'] = 'application/json'
    if form is not None:
        boundary = uuid.uuid4().hex
        parts = []
        for k, v in form.items():
            if isinstance(v, tuple):
                fn, content = v
                parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"; filename="{fn}"\r\nContent-Type: text/plain\r\n\r\n{content}\r\n')
            else:
                parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n')
        data = (''.join(parts) + f'--{boundary}--\r\n').encode()
        headers['Content-Type'] = f'multipart/form-data; boundary={boundary}'
    req = urllib.request.Request(url, data=data, method=method, headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            return r.status, json.loads(r.read() or b'{}')
    except urllib.error.HTTPError as e:
        return e.code, {'error': e.read().decode(errors='replace')[:2000]}

definition_body = {'definition_name': DEF, 'definition_title': meta.get('definition_title', "MAX NAE-3SAT and MAX-XOROR instances, the gadget instance Xi(Phi), optima, NaeRatio and GapReduction"),
                   'definition': defs_src, 'natural_language_statement': meta.get('definition_nl', DEF_NL), 'source': paper,
                   'tags': ['pnp-maxxoror'], 'private': private}
THM_NL = meta.get('natural_language_statement', THM_NL); EXPL = meta.get('explanation', EXPL)
problem_body = {'theorem_name': THM, 'theorem_title': meta.get('theorem_title', "P = NP under the MAX-XOROR Gap-Hardness Hypothesis on the gadget family F"),
                'formal_statement': goal['formal_statement'], 'natural_language_statement': THM_NL,
                'preamble': goal['preamble'], 'source': paper + '#L' + str(meta.get('source_line', 157)), 'tags': ['pnp-maxxoror'], 'private': private}

print('mode:', 'EXECUTE' if args.execute else 'DRY RUN', '| visibility:', 'private' if private else 'PUBLIC')
print('definition:', DEF, len(defs_src), 'chars'); print('theorem:', THM); print('solution:', len(sol_src), 'chars'); print('source:', paper)
if not args.execute: sys.exit(0)

key = os.environ['P2M_API_KEY']
st, r = call('POST', '/agent/refresh', body={'api_key': key})
if st != 200: sys.exit(f'refresh failed: {st}')
token = r['access_token']; t0 = time.time()
def tok():
    global token, t0
    if time.time() - t0 > 2400:
        s, r = call('POST', '/agent/refresh', body={'api_key': key}); token = r['access_token']; t0 = time.time()
    return token

def wait_job(job_id):
    for _ in range(120):
        s, r = call('GET', f'/publish-jobs/{job_id}', tok())
        if r.get('status') in ('PUBLISHED', 'FAILED', 'ERROR'): return r
        time.sleep(10)
    sys.exit('timed out waiting for job ' + job_id)

if args.skip_definition:
    print('submit-definition skipped (reusing the published bundle', DEF + ')')
else:
    st, r = call('POST', '/submit-definition', tok(), definition_body); print('submit-definition', st, {k: r.get(k) for k in ('job_id', 'status', 'error')})
    if st not in (200, 202): sys.exit(1)
    job = wait_job(r['job_id']); print('definition job:', job.get('status'), job.get('error_message', '')[:1500])
    if job.get('status') != 'PUBLISHED': sys.exit(1)

st, r = call('POST', '/submit-problem', tok(), problem_body); print('submit-problem', st, {k: r.get(k) for k in ('jobs', 'errors', 'error')})
if st not in (200, 202) or r.get('errors') or not r.get('jobs'): sys.exit(1)
job = wait_job(r['jobs'][0]['job_id']); print('theorem job:', job.get('status'), job.get('error_message', '')[:1500])
if job.get('status') != 'PUBLISHED': sys.exit(1)
theorem_id = job['theorem_id']; print('theorem_id:', theorem_id)

st, r = call('POST', '/verify', tok(), form={'theorem_id': theorem_id, 'proof_type': 'prove', 'explanation': EXPL, 'file': ('solution.lean', sol_src)})
print('verify', st, {k: r.get(k) for k in ('submission_id', 'status', 'error')})
if st not in (200, 202): sys.exit(1)
sid = r['submission_id']
for _ in range(180):
    s, r = call('GET', f'/verify?submission_id={sid}', tok())
    if r.get('status') != 'PENDING': break
    time.sleep(10)
print('final status:', r.get('status')); print(json.dumps({k: v for k, v in r.items() if k != 'solution'}, ensure_ascii=False)[:2500])
sys.exit(0 if r.get('status') in ('ACCEPTED', 'SKETCH_ACCEPTED') else 1)
