# car — bipartite experiment

Empirical study of **yeshua** (`yeshua.algorithm.find_independent_dominating_set`) on bipartite graphs. Every instance is bipartite, and the package rejects any graph that is not.

The algorithm colours the edges with `Δ` colours, builds the occurrence graph `B(G)` (maximum degree at most four), takes the greedy maximal independent set of `B(G)` and decodes it by decreasing number of occurrences into an independent dominating set of `G`.

## Run

```bash
cd car
python run_all.py                 # car_bipartite, sizes 100 .. 2000
python run_all.py --quick         # sizes 100 and 200 only
python car_bipartite.py --max-n 10000 --milp-time-limit 120 --timeout 600
```

Requires Python ≥ 3.12, NetworkX, NumPy and SciPy. The scripts add the repository root to `sys.path`, so they work whether or not the package is installed.

## What it reports

For every instance the exact minimum size `i(G)` is computed for reference only by a SciPy/HiGHS MILP (closed forms for paths, even cycles, complete bipartite graphs and crown graphs). The result is `optimal`, `suboptimal`, `certified` (equal to the MILP lower bound after the time limit) or `open`.

The script also reports the size of the maximal independent set of `B(G)` and the size of the greedy maximal independent set of `G` itself, and checks that every result is an independent dominating set with at most `Δ` times the optimum.

## Outputs (`results/`)

- `car_bipartite.csv` — one row per instance.
- `car_bipartite_summary.csv` — one row per family.
- `car_bipartite.json` — rows, summary and environment.
- `run_all/` — the log of each script and `summary.csv`.
