# D37 — Shallow stack compiler for unrestricted native H

Status: hand proof with actually executed finite checks (seed707). Unrestricted H, UH and flow Burnside remain open. No Lean certification, independent review or priority claim. No main/manuscript edits.

Sources: [D35](ternary-normal-form-H.md), [D36](single-reflector-normal-form-H.md), [D33](address-certificates-H.md), [D34](fixed-height-complexity-H.md), native Part III 977e7271. Uses elementary finite straight-line stack operations; no claim of novelty for stack machines or clause compilation. The claim is exact preservation of universal native partial matching solvability by a bounded-syntax compiler.

## 1. Theorem

Polynomial-size effective reduction from arbitrary finite programme P to Q preserving H and UH, where selected syntax is constant-free, maximum argument height THREE, maximum clause arity THREE, exactly one nonlinear template literal E=[e-((z,z))], all other arguments linear, and each variable occurs at most three times per clause. Multiple heads allowed, not simultaneously D35's single-head restriction.

For constant-free source P0 let S be maximum total syntax-node count of all selected arguments of any one clause (set S=1 if empty). Put J=2S+3. Then H_d(P0) implies H_(d+J)(Q) and H_b(Q) implies H_b(P0). For general source P apply D35's constant/head encoding first, which gives H_d(P) => H_(2d+K+2)(P0), H_b(P0)=>H_b(P), so H_d(P)=>H_(2d+K+2+J)(Q). K from D35; S,J measured after prepass. Syntax height is fixed but this uniform-solution-height conversion depends on the programme. Not a decision algorithm for H. Discard empty clauses; empty programme may use isolated E only.

## 2. A shallow finite instruction set

Use ground machine state ((A,r),B), where A is environment stack, B construction stack, r temporary register. Stack cell x followed by tail a is (x,a). Write F(a,r,b)=((a,r),b). Each instruction is one clause with one negative input state, one positive output state, and optional third port. Distinct fresh head per consecutive pair of instructions of a source clause; initial instruction has only output, final only input. All pattern variables in the following schematic operations distinct unless shown repeated across ports:
- Initial: output F(a,r,b), all free.
- Push fresh environment value: F(a,r,b) -> F((x,a),r,b).
- Move top environment cell onto construction stack: F((x,a),r,b) -> F(a,r,(x,b)).
- Reverse move: F(a,r,(x,b)) -> F((x,a),r,b).
- Read top environment value: F((x,a),r,b) -> F((x,a),y,b), with additional e+((x,y)). Attach fresh E to enforce x=y. Old register discarded.
- Push register on construction stack: F(a,r,b) -> F(a,y,(r,b)), y fresh (discard/reset register).
- Build pair: F(a,r,(y,(x,b))) -> F(a,r,((x,y),b)).
- Emit port: F(a,r,(x,b)) -> F(a,r,b), with additional external argument x, original sign, fresh head specific to that original port.
- Final: input F(a,r,b).

Expanded patterns all have height <=3, including the two-cell construction pop and environment-cell accesses. All state patterns linear. Read step shares x across three arguments, no variable occurs >3 times per clause. Third ports linear; E is sole nonlinear literal. Distinct variable names between actual instances; letters reused in schematic instructions mean sharing only within that instruction.

## 3. Compile each source clause

List its distinct variables x_1,...,x_m in fixed order. Starting from free initial state, push m fresh environment values in reverse order so x_j is stored at depth j-1 from top (0-based). To place any occurrence of x_j onto construction stack: move j-1 environment cells onto construction stack; read exposed top into register, enforced by E; reverse exactly j-1 moves (preserving register), restoring both stacks; push register onto construction stack. This works regardless of arbitrary tails below the occupied cells, and preserves any partially constructed terms underneath the moved cells. It does not presume nil at a stack bottom in the reverse direction.

Construct each argument by ordinary left-then-right postfix traversal: variable occurrence executes the above read sequence; pair node executes build-pair after both children. Then emit its top construction cell at the associated external port, popping it. Proceed through every original argument in order, finishing with final input instruction. No loop or choice in the instruction chain: the compiler unrolls every operation at compile time.

With ALL internal state links and read caps present, every solution of this chain produces at its external ports exactly the original argument list evaluated with a single assignment to the m values pushed initially. Proof by induction on instruction sequence: environment operations preserve the m stored values apart from temporary transfers; each read returns the indicated original value; postfix evaluation preserves the order of children and constructs the correct term; emit restores the construction stack to its original tail. Arbitrary initial tails and unused register values do not affect these claims. Conversely any source assignment extends by choosing both initial tails and otherwise unconstrained register values nil, pushing its actual variable values, and evaluating the finite instruction sequence. No need for a syntactic bottom marker.

If original selected-root height <=h, every pushed variable and every constructed source subterm has height <=h. During a read, temporarily moved environment cells add at most m entries to the construction stack. For any argument the number of other construction entries is at most its syntax size <=S. The environment stack has <=m<=S entries. With nil tails and registers chosen as above, any stack has height <=h+2S, and full state <=h+2S+2. Extra equality pair and adapter roots are <=h+1. J=2S+3 conservatively bounds the height overhead, independent of how many clauses are instantiated.

Number of instructions O(S^2) per source clause (each variable read uses <=2m+2 instructions, one build per pair, one emit per port); constant-size syntax per instruction apart from label names. Total polynomial.

## 4. Preserve original partner eligibility

As in D36, compute original finite-term partner table R before compiling. Every emitted port p has private head b_p and original sign s. For every ordered original partner p~q create adapter [b_p^(-s)(w), c_{pq}^s(w)] with c indexed by unordered original pair. Reciprocal adapters match at c; all other namespaces disjoint from state heads and equality head e. Original link expands through two adapters. State links connect only consecutive instruction types, all separately compatible (state patterns linear constant-free). External and adapter links, and read-cap links, exactly as advertised. Thus making emitted arguments variables does not create any extra source partner choices. Even unmatched original arguments are emitted and retained for height.

## 5. Arbitrary partial gadgets

Forward expand every original instance into its whole instruction chain, attach all read caps, expand every original matching link via its two adapters. By sections 3–4 this is equisatisfiable with the source matching, and h<=h_expanded<=h+J when soluble.

Reverse: take ANY legal partial matching of Q. First attach every adapter lacking its emission-side link to its own fresh instance of its designated emission instruction. Next consider components of actual state links only. They are intervals of one source instruction chain, since each piece has at most one predecessor/successor and indices increase. Complete each interval to a separate full chain with fresh missing instruction copies, never merge intervals. Attach fresh E at every still unmatched read cap port. Every adapter now has its own associated emitted port; collapse actually paired reciprocal adapters to original links on the completed source clause copies. An unpaired adapter leaves that original port unmatched. Legality/disjointness follow from private heads, original R and at most one emission of each source port in each completed chain. Self-links and parallel links are legal. Isolated reflector instances receive nil. The completed matching is exactly equisatisfiable with its resulting source matching; dangling adapters take their emitted values. Any solution of completed matching restricts to the original partial Q matching. Thus H/H_d of source imply H/H_(d+J) of Q. Full expansion gives reverse H/H_b. Do NOT assert arbitrary incomplete chains equivalent to their completion: missing state links or caps may strictly relax constraints. This is a universal-quantifier argument.

## 6. Consequences

General H and H=>UH reduce to height-three syntax, arity-three, constant-free, one-reflector programmes. D34's coNP-hardness transfers to H under all these restrictions. This is NOT coNP-hardness for fixed solution height d and fixed arity: D33 gives polynomial time there. The compiler introduces potentially long stack values even from shallow source terms. All finite failures in Q are occurs failures since rational trees always solve constant-free equations. No reduction to syntactic depth two established; no impossibility claim. No preservation of exact minima, weighted execution, measurement or counts.

The important consequence is conceptual: even the unbounded depth of *patterns* is eliminable. Remaining vertical growth arises entirely through chains of finitely many shallow operations and persistent partner identity. A depth bound on input syntax alone cannot resolve the unrestricted conjecture without resolving it in full.

## 7. Executed verification

Ran /mnt/data/d37/check_H_shallow.py with PYTHONPATH=/mnt/data/d31:/mnt/data/d35:/mnt/data/d36, seed707. Independent D31 quotient and corrected D36 native table helper with both roots checked. 80 random constant-free programmes, 1–3 clauses, 1–3 ports, depth<=2; all compiled restriction checks, max134 templates. Full expansions:69 soluble/11 insoluble, agree with source, all applicable height inequalities hold. 160 arbitrary partial comparisons (deleted-edge expansions and fresh random partial graphs), completed source cases150 soluble/10 insoluble, exact completed-gadget/source equivalence, all applicable height bounds; three incomplete soluble cases with insoluble completion. Verified original and transformed partner legality/disjointness for tested graphs. Explicit growing self-link and depth>2 repeated-read control passed. An additional random constant-elimination-prepass stress test (seed708, eight intended cases) timed out; no completed counts claimed for it. General composition with D35 rests on the proofs of the two reductions, not that unfinished test. No proof of general H or UH, no Lean certification, independent review or literature priority audit. No main/manuscript edits.

Next: avoid further normal-form refinements unless they directly enable a decision or undecidability proof. Shallow syntax removes a possible source of complexity but leaves unbounded values and repeated reflectors intact. Consider switching to another open gate in #671 if the general pumping problem continues to resist.
