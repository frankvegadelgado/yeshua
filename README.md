# A Conditional Route to P = NP via Independent Domination

Repository: Yeshua, https://github.com/frankvegadelgado/yeshua

PyPI package: Yeshua, https://pypi.org/project/yeshua

Prove2.me theorem: https://prove2.me/theorems/f53889ed-9681-5810-b037-f2687c7c9154

Lean 4 formalization and manuscript (`doc/paper.tex`). A proper edge colouring of a bipartite graph `G` of maximum degree `Δ` with `Δ` colours defines the occurrence graph `B(G)`: the vertices `(u, c)` for every vertex `u` and colour `c`, and for an edge `u - v` of colour `j` the edges `(u, j) - (v, j)`, `(u, j+1) - (v, j)` and `(u, j-1) - (v, j-1)`, in either order. It is bipartite with maximum degree at most `4` and `Δ n` vertices, so every maximal independent set is a `4`-approximation of the minimum independent dominating set. The decoder visits the vertices of `G` by decreasing number of occurrences in the chosen set and takes a vertex when it is independent of those already taken. It returns an independent dominating set, and it returns `D` when the set contains all occurrences of an independent dominating set `D`. If the algorithm (colouring, maximal independent set of `B(G)`, decoder) returns a set of size less than `δ Δ` times the minimum for a large `Δ`, this gives P = NP by the hardness of Chlebík and Chlebíková (Theorem 5, *Information and Computation* 206 (2008)). The constant `δ` is taken in the range `2/5 < δ < 1`, an additional hypothesis.

Lean proves the structure of `B(G)`, the ratio `4`, the decoder (`Mids.decode_ids`, `Mids.decode_lift`). The main theorem `Mids.pnp` states P = NP from the two named hypotheses `IDSHardness` (hardness with `2/5 < δ < 1`, an additional hypothesis) and `ReductionRatio`. The existence and computation of the edge colouring, the running times, the hardness theorem and the consequence for P = NP are not formalized. The running time of the Python package Yeshua is `O(n m + k n log(k n))` with `k = max(Δ, 3)` (Section 6 of the paper).

## Repository layout

| Path | Content |
| --- | --- |
| `doc/paper.tex`, `doc/biblio.bib` | The manuscript and its bibliography. |
| `doc/formalization.md` | What Lean proves. |
| `formalization.yaml` | Machine-readable inventory. |
| `Mids/Basic.lean` | `IsDom`, `IsInd`, `IsIDS`, `card_le_of_dom`, `ind_card_le`, `ids_card_le`, `exists_ids_extending`. |
| `Mids/Occurrence.lean` | `EdgeColored`, the occurrence graph `occ`, `occ_deg_le`, `occ_deg_eq`, `occ_bounded_bipartite`, `occ_ratio_four`. |
| `Mids/Decoder.lean` | `greedy`, `decode`, `decode_ids`, `decode_lift`, `exists_lift`. |
| `Mids/Main.lean` | `occ_exists_ids`. |
| `Mids/PNP.lean` | The main theorem `pnp` with `IDSHardness` and `ReductionRatio`. |
| `yeshua/` | The Python package: `algorithm.py` (the algorithm), `bipartite.py` (colouring, `B(G)`, decoder), `parser.py`, `app.py`, `batch.py`, `test.py`. |
| `benchmarks/` | Bipartite graphs in DIMACS format. |
| `car/` | The experiment `car_bipartite.py` and `run_all.py`. |
| `scripts/` | Axiom check and the declaration-graph extraction. |
| `prove2me/` | Generation and upload scripts and the platform tree. The workflow `.github/workflows/thm-main.yml` builds and regenerates it on every push. |

---

# Overview of the Minimum Independent Dominating Set (MIDS)

## Definition:

An **independent dominating set** in a graph $G = (V, E)$ is a subset $D \subseteq V$ such that no two vertices in $D$ are adjacent and every vertex not in $D$ is adjacent to at least one vertex in $D$. The **minimum independent dominating set (MIDS)** is the smallest possible independent dominating set in terms of the number of vertices.

## Key Concepts:

1. **Graph Representation**:

   - $V$: Set of vertices.
   - $E$: Set of edges connecting the vertices.

2. **Independent Dominating Set**:

   - A set $D$ where no two vertices in $D$ are adjacent, and for every vertex $v \in V$, either $v \in D$ or $v$ is adjacent to some vertex in $D$.

3. **Minimum Independent Dominating Set**:
   - The independent dominating set with the smallest cardinality (i.e., the fewest number of vertices).

## Applications:

- **Network Design**: Ensuring coverage in wireless sensor networks.
- **Social Networks**: Identifying influential nodes.
- **Game Theory**: Strategies in certain types of games.
- **Biology**: Modeling protein-protein interaction networks.

## Computational Complexity:

- **NP-Hard**: Finding the minimum independent dominating set is computationally intensive for large graphs.
- **Approximation Algorithms**: Used to find near-optimal solutions in polynomial time.

## Algorithms:

1. **Yeshua (version 0.0.1)**:

   - Accepts bipartite graphs only: a graph that is not bipartite is rejected with an error.
   - Colours the edges properly with `Δ` colours (Kőnig's theorem), raised to `k = max(Δ, 3)`, and builds the occurrence graph `B(G)` (maximum degree at most `4`, `k n` vertices).
   - Takes the greedy maximal independent set `M` of `B(G)`, a `4`-approximation on `B(G)`.
   - Decodes `M`: visits the vertices of `G` by decreasing number of occurrences in `M` and takes a vertex when it is independent of those already taken. Always returns a verified independent dominating set.
   - Runs in `O(n m + k n log(k n))` time and `O(k n + m)` space; the edge colouring is the `O(n m)` step.

2. **Integer Linear Programming (ILP)**:

   - Formulates the problem as an optimization problem.
   - Solvable using ILP solvers for exact solutions, though computationally expensive.

3. **Heuristics and Metaheuristics**:
   - Genetic algorithms, simulated annealing, etc., for large-scale problems.

## Challenges:

- **Scalability**: Exact algorithms are infeasible for very large graphs.
- **Dynamic Graphs**: Maintaining a minimum independent dominating set in graphs that change over time.

## Research Directions:

- **Parallel Algorithms**: Leveraging multi-core processors and distributed computing.
- **Machine Learning**: Using learning-based approaches to predict dominating sets.
- **Hybrid Methods**: Combining exact and heuristic methods for better performance.

## Conclusion:

The minimum independent dominating set problem is a fundamental issue in graph theory with wide-ranging applications. While it is computationally challenging, various algorithms and heuristics provide practical solutions for different scenarios. Ongoing research continues to improve the efficiency and applicability of these methods.

---

## Problem Statement

Input: A Boolean Adjacency Matrix $M$ of a bipartite graph.

Answer: Find a Minimum Independent Dominating Set.

### Example Instance: 5 x 5 matrix

|        | c1  | c2  | c3  | c4  | c5  |
| ------ | --- | --- | --- | --- | --- |
| **r1** | 0   | 0   | 1   | 1   | 1   |
| **r2** | 0   | 0   | 0   | 0   | 1   |
| **r3** | 1   | 0   | 0   | 0   | 0   |
| **r4** | 1   | 0   | 0   | 0   | 0   |
| **r5** | 1   | 1   | 0   | 0   | 0   |

The input for undirected graph is typically provided in [DIMACS](http://dimacs.rutgers.edu/Challenges) format. In this way, the previous adjacency matrix is represented in a text file using the following string representation:

```
p edge 5 4
e 1 3
e 1 4
e 1 5
e 2 5
```

This represents a 5x5 matrix in DIMACS format such that each edge $(v,w)$ appears exactly once in the input file and is not repeated as $(w,v)$. In this format, every edge appears in the form of

```
e W V
```

where the fields W and V specify the endpoints of the edge while the lower-case character `e` signifies that this is an edge descriptor line.

_Example Solution:_

Independent Dominating Set Found `1, 2`: Nodes `1` and `2` constitute an optimal solution.

---

# Compile and Environment

## Prerequisites

- Python >= 3.12

## Installation

```bash
pip install Yeshua
```

## Execution

1. Clone the repository:

   ```bash
   git clone https://github.com/frankvegadelgado/yeshua.git
   cd yeshua
   ```

2. Run the script:

   ```bash
   bip -i ./benchmarks/testMatrix1
   ```

   utilizing the `bip` command provided by Yeshua's library to execute the Boolean adjacency matrix `yeshua\benchmarks\testMatrix1`. The file `testMatrix1` represents the example described herein. We also support `.xz`, `.lzma`, `.bz2`, and `.bzip2` compressed text files.

   **Example Output:**

   ```
   testMatrix1: Independent Dominating Set Found 2, 3, 4
   ```

   This indicates nodes `2, 3, 4` form an Independent Dominating Set (a minimum one has size `2`). A graph that is not bipartite is rejected:

   ```
   Error: <file>: the graph is not bipartite; Yeshua only accepts bipartite graphs.
   ```

---

## Independent Dominating Set Size

Use the `-c` flag to count the nodes in the Independent Dominating Set:

```bash
bip -i ./benchmarks/testMatrix2 -c
```

**Output:**

```
testMatrix2: Independent Dominating Set Size 4
```

---

# Command Options

Display help and options:

```bash
bip -h
```

**Output:**

```bash
usage: bip [-h] -i INPUTFILE [-a] [-b] [-c] [-v] [-l] [--version]

Solve the Approximate Independent Dominating Set for an undirected bipartite graph encoded in
DIMACS format. Graphs that are not bipartite are rejected.

options:
  -h, --help            show this help message and exit
  -i, --inputFile INPUTFILE
                        input file path
  -a, --approximation   enable comparison with a polynomial-time approximation approach within a
                        maximum degree factor
  -b, --bruteForce      enable comparison with the exponential-time brute-force approach
  -c, --count           calculate the size of the Independent Dominating Set
  -v, --verbose         enable verbose output
  -l, --log             enable file logging
  --version             show program's version number and exit
```

---

# Batch Execution

Batch execution allows you to solve multiple graphs within a directory consecutively.

To view available command-line options for the `batch_bip` command, use the following in your terminal or command prompt:

```bash
batch_bip -h
```

This will display the following help information:

```bash
usage: batch_bip [-h] -i INPUTDIRECTORY [-a] [-b] [-c] [-v] [-l] [--version]

Solve the Approximate Independent Dominating Set for all undirected bipartite graphs encoded in
DIMACS format and stored in a directory. Graphs that are not bipartite are rejected.

options:
  -h, --help            show this help message and exit
  -i, --inputDirectory INPUTDIRECTORY
                        Input directory path
  -a, --approximation   enable comparison with a polynomial-time approximation approach within a
                        maximum degree factor
  -b, --bruteForce      enable comparison with the exponential-time brute-force approach
  -c, --count           calculate the size of the Independent Dominating Set
  -v, --verbose         enable verbose output
  -l, --log             enable file logging
  --version             show program's version number and exit
```

---

# Testing Application

A command-line utility named `test_bip` is provided for evaluating the Algorithm using randomly generated, large sparse matrices of bipartite graphs. It supports the following options:

```bash
usage: test_bip [-h] -d DIMENSION [-n NUM_TESTS] [-s SPARSITY] [-a] [-b] [-c] [-w] [-v] [-l]
                [--version]

The Yeshua Testing Application using randomly generated, large sparse matrices of bipartite
graphs.

options:
  -h, --help            show this help message and exit
  -d, --dimension DIMENSION
                        an integer specifying the dimensions of the square matrices
  -n, --num_tests NUM_TESTS
                        an integer specifying the number of tests to run
  -s, --sparsity SPARSITY
                        sparsity of the matrices (0.0 for dense, close to 1.0 for very sparse)
  -a, --approximation   enable comparison with a polynomial-time approximation approach within a
                        maximum degree factor
  -b, --bruteForce      enable comparison with the exponential-time brute-force approach
  -c, --count           calculate the size of the Independent Dominating Set
  -w, --write           write the generated random matrix to a file in the current directory
  -v, --verbose         enable verbose output
  -l, --log             enable file logging
  --version             show program's version number and exit
```

---

# Experiments

The folder `car` has the experiment `car_bipartite.py`, which runs Yeshua on bipartite graphs against an exact MILP optimum. Run it from the repository root, with or without the package installed:

```bash
python car/run_all.py
```

---

# Code

- Python and Lean implementation by **Frank Vega**.

---

## Compiling the paper

From the `doc` folder: `pdflatex paper`, `bibtex paper`, `pdflatex paper`, `pdflatex paper`.

---

## License

Apache-2.0 (`LICENSE`).
