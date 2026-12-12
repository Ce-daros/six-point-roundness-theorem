---
session_id: session_b24df929-c985-4a00-90c6-dc1a2545eb03
exported_at: 2026-12-12T02:54:35.068Z
work_dir: /home/ame/文档/ChatGPT/math
message_count: 148
token_count: 253580
---

# Kimi Session Export

## Overview

- **Topic**: 仓库内目前证明到什么情况了？
- **Conversation**: 8 turns | 68 tool calls

---

## Turn 1

### User

仓库内目前证明到什么情况了？

### Assistant

<details><summary>Thinking</summary>

The user asks in Chinese: "What's the current status of proofs in the repo?" I should explore the Lean project. Let me look at the files, check for sorries, axioms, etc.

</details>

我来看一下仓库的整体情况：先列出文件、搜索 sorry/axiom 等未完成证明的标记。

#### Tool Call: Bash (`ls BaoFour/`)
<!-- call_id: tool_oQDgtcZUHDoDoXa0rW0gLDIr -->
```json
{
  "command": "ls BaoFour/"
}
```

#### Tool Call: Grep (`sorry|admit|axiom`)
<!-- call_id: tool_Ro8tMqpYpAr4ptJHSapLOoKv -->
```json
{
  "pattern": "sorry|admit|axiom",
  "type": "lean"
}
```

<details><summary>Tool Result: Bash (`ls BaoFour/`)</summary>

<!-- call_id: tool_oQDgtcZUHDoDoXa0rW0gLDIr -->
AntipodalScore.lean
AreaPolynomial.lean
Basic.lean
BoxCuts.lean
CenterAlgebra.lean
CenterBound.lean
CenterGeometry.lean
CenterReduction.lean
CenterTheorem.lean
ConjectureAssembly.lean
Continuity.lean
Covariance.lean
FaceSeparation.lean
FirstVariation.lean
FiveDimChart.lean
GlobalBound.lean
GlobalIdentity.lean
GramChart.lean
GramRealization.lean
GramScore.lean
GramVariation.lean
HTaylor5.lean
LocalFrame.lean
LocalJet.lean
LocalMinorant.lean
LocalNeighborhood.lean
LocalOctahedron.md
LocalUniform.lean
LowVolume.lean
MatchingCounterexample.lean
Matching.lean
MatrixCore.lean
NearVolume.lean
Octahedron.lean
OppositeEdges.lean
PhiHorner.lean
ProofCore.lean
Reduction.lean
Relabeling.lean
RepeatedLabels.lean
ScoreBounds.lean
ShapeDeficit.lean
ShortChord.lean
SOSCert6to4.lean
Sphericity.lean
TetrahedronBound.lean
TightFrameBound.lean
TightFrameClassification.lean
TightFrameComplement.lean
TightFrameGeometry.lean
TightFramePhases.lean
TightFrameTheorem.lean
TM5Kernel.lean
TM5SWAR.lean
VolumeCut.lean
WhiteningAlgebra.lean


</details>

<details><summary>Tool Result: Grep (`sorry|admit|axiom`)</summary>

<!-- call_id: tool_Ro8tMqpYpAr4ptJHSapLOoKv -->
BaoFour/TM5SWAR.lean
BaoFour/HTaylor5.lean
BaoFour/FiveDimChart.lean

</details>

<details><summary>Thinking</summary>

Let me look at where sorries are and get a count, plus check the main assembly files like ConjectureAssembly.lean and any README/docs. Also check git log for recent activity.

</details>

#### Tool Call: Grep (`sorry|admit|axiom`)
<!-- call_id: tool_Je9ykgOrTK1vUvWxEMUnSuZz -->
```json
{
  "pattern": "sorry|admit|axiom",
  "type": "lean"
}
```

#### Tool Call: Bash (`git -C /home/ame/文档/ChatGPT/math log --oneline -15; echo ---…`)
<!-- call_id: tool_avFMgpjYMjAaxGvj92kwmdb0 -->
```json
{
  "command": "git -C /home/ame/文档/ChatGPT/math log --oneline -15; echo ---; git -C /home/ame/文档/ChatGPT/math status --short | head -20"
}
```

#### Tool Call: Read (`/home/ame/文档/ChatGPT/math/BaoFour/ConjectureAssembly.lean`)
<!-- call_id: tool_3kpZhI2NlbExQjKqr6iVZZeK -->
```json
{
  "path": "/home/ame/文档/ChatGPT/math/BaoFour/ConjectureAssembly.lean"
}
```

<details><summary>Tool Result: Grep (`sorry|admit|axiom`)</summary>

<!-- call_id: tool_Je9ykgOrTK1vUvWxEMUnSuZz -->
BaoFour/TM5SWAR.lean
BaoFour/HTaylor5.lean
BaoFour/FiveDimChart.lean

</details>

<details><summary>Tool Result: Bash (`git -C /home/ame/文档/ChatGPT/math log --oneline -15; echo ---…`)</summary>

<!-- call_id: tool_avFMgpjYMjAaxGvj92kwmdb0 -->
4d43652 Initial import of BaoFour Lean project
---
?? BaoFour/ConjectureAssembly.lean
?? BaoFour/FiveDimChart.lean
?? BaoFour/HTaylor5.lean
?? BaoFour/LocalMinorant.lean
?? BaoFour/PhiHorner.lean
?? BaoFour/SOSCert6to4.lean
?? BaoFour/TM5Kernel.lean
?? BaoFour/TM5SWAR.lean


</details>

<details><summary>Tool Result: Read (`/home/ame/文档/ChatGPT/math/BaoFour/ConjectureAssembly.lean`)</summary>

<!-- call_id: tool_3kpZhI2NlbExQjKqr6iVZZeK -->
1	import BaoFour.SOSCert6to4
2	import BaoFour.FiveDimChart
3	import BaoFour.Relabeling
4	import BaoFour.Octahedron
5	
6	/-!
7	# Top-Level Assembly of `BaoFourConjecture` from Four 5D Chart Obligations
8	
9	Reduces the entire six-point `BaoFourConjecture` (both the sharp octahedral upper bound and
10	exact equality rigidity `↔ IsOctahedron x`) to four explicit 5D inequalities on the rational
11	stereographic charts `chart5S` and `chart5N`:
12	
13	1. `hLocalT1`: local punctured neighborhood around `T_1` (`(0, 0, 0, 0, 0)` in `chart5S`),
14	2. `hLocalT0`: local punctured neighborhood around `T_0` (`(0, 0, 0, -1, 0)` in `chart5S`),
15	3. `hBulkS`: exterior of both local neighborhoods in `InDomain5S`,
16	4. `hBulkN`: all of `InDomain5N`.
17	-/
18	
19	namespace BaoFour
20	
21	/-! ### 1. Exact Octahedral Values and `S_4` Symmetry of `tetScore` -/
22	
23	/-- Full `S_4` permutation invariance of `tetScore`. -/
24	theorem tetScore_perm (x : Fin 4 → Vec3) (σ : Equiv.Perm (Fin 4)) :
25	    tetScore (x (σ 0)) (x (σ 1)) (x (σ 2)) (x (σ 3)) = tetScore (x 0) (x 1) (x 2) (x 3) :=
26	  tetraExpression_perm tetScore tetScore_swap₁ tetScore_swap₂ tetScore_swap₃ x σ
27	
28	/-- Exact `tetScore` at `chart5S 0 0 0 0 0` (`T_1` representative) equals `G_oct / 12`. -/
29	lemma tetScore_chart5S_zero :
30	    let P := chart5S 0 0 0 0 0
31	    tetScore (P 0) (P 1) (P 2) (P 3) = (6 / (2 + Real.sqrt 3) ^ 3) / 12 := by
32	  dsimp only
33	  norm_num [chart5S, tetScore, tetDet, tetDoubleArea, faceDoubleArea, Vec3.cross, Vec3.normSq,
34	    det3]
35	  have h : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity
36	  field_simp
37	  ring
38	
39	/-- Exact `phi4` at `chart5S 0 0 0 0 0` (`T_1` representative) equals `G_oct / 12`. -/
40	lemma phi4_chart5S_zero :
41	    let P := chart5S 0 0 0 0 0
42	    phi4 (P 0) (P 1) (P 2) (P 3) = (6 / (2 + Real.sqrt 3) ^ 3) / 12 := by
43	  let T1 : Fin 4 → Vec3 := ![⟨1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]
44	  have hT1u : ∀ i, (T1 i).normSq = 1 := by
45	    intro i; fin_cases i <;> norm_num [T1, Vec3.normSq]
46	  have hdot : ∀ i j,
47	      (chart5S 0 0 0 0 0 i).dot (chart5S 0 0 0 0 0 j) = (T1 i).dot (T1 j) := by
48	    intro i j; fin_cases i <;> fin_cases j <;> norm_num [chart5S, T1, Vec3.dot]
49	  dsimp only
50	  rw [phi4_eq_of_dot_eq (chart5S_unit 0 0 0 0 0) hT1u hdot]
51	  exact phi4_T1_eq
52	
53	/-- Exact `tetScore` at `chart5S 0 0 0 (-1) 0` (`T_0` representative) equals `0`. -/
54	lemma tetScore_chart5S_T0 :
55	    let P := chart5S 0 0 0 (-1) 0
56	    tetScore (P 0) (P 1) (P 2) (P 3) = 0 := by
57	  apply tetScore_eq_zero_of_tetDet_eq_zero
58	  norm_num [chart5S, tetDet, det3]
59	
60	/-- Exact `phi4` at `chart5S 0 0 0 (-1) 0` (`T_0` representative) equals `0`. -/
61	lemma phi4_chart5S_T0 :
62	    let P := chart5S 0 0 0 (-1) 0
63	    phi4 (P 0) (P 1) (P 2) (P 3) = 0 := by
64	  let T0 : Fin 4 → Vec3 := ![⟨1, 0, 0⟩, ⟨-1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, -1, 0⟩]
65	  have hT0u : ∀ i, (T0 i).normSq = 1 := by
66	    intro i; fin_cases i <;> norm_num [T0, Vec3.normSq]
67	  have hdot : ∀ i j,
68	      (chart5S 0 0 0 (-1) 0 i).dot (chart5S 0 0 0 (-1) 0 j) = (T0 i).dot (T0 j) := by
69	    intro i j; fin_cases i <;> fin_cases j <;> norm_num [chart5S, T0, Vec3.dot]
70	  dsimp only
71	  rw [phi4_eq_of_dot_eq (chart5S_unit 0 0 0 (-1) 0) hT0u hdot]
72	  exact phi4_T0_eq
73	
74	/-! ### 2. Global 4-Point Inequality & Equality Characterization -/
75	
76	section Assembly
77	attribute [local irreducible] phi4 tetScore chart5S chart5N
78	
79	/-- Any four unit vectors satisfy `tetScore ≤ phi4`, with equality forcing all off-diagonal
80	dot products to lie in `{0, -1}`, assuming the four 5D chart bounds. -/
81	theorem tetScore_le_phi4_of_chart5_bounds
82	    (r1 r0 : ℝ)
83	    (hLocalT1 : ∀ u1 v1 t2 u3 v3 : ℝ,
84	      |u1| ≤ r1 → |v1| ≤ r1 → |t2| ≤ r1 → |u3| ≤ r1 → |v3| ≤ r1 →
85	      (u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ 0 ∨ v3 ≠ 0) →
86	      let P := chart5S u1 v1 t2 u3 v3
87	      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
88	    (hLocalT0 : ∀ u1 v1 t2 u3 v3 : ℝ,
89	      |u1| ≤ r0 → |v1| ≤ r0 → |t2| ≤ r0 → -1 ≤ u3 → u3 ≤ -1 + r0 → |v3| ≤ r0 →
90	      (u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ -1 ∨ v3 ≠ 0) →
91	      let P := chart5S u1 v1 t2 u3 v3
92	      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
93	    (hBulkS : ∀ u1 v1 t2 u3 v3 : ℝ,
94	      InDomain5S u1 v1 t2 u3 v3 →
95	      ¬(|u1| ≤ r1 ∧ |v1| ≤ r1 ∧ |t2| ≤ r1 ∧ |u3| ≤ r1 ∧ |v3| ≤ r1) →
96	      ¬(|u1| ≤ r0 ∧ |v1| ≤ r0 ∧ |t2| ≤ r0 ∧ -1 ≤ u3 ∧ u3 ≤ -1 + r0 ∧ |v3| ≤ r0) →
97	      let P := chart5S u1 v1 t2 u3 v3
98	      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
99	    (hBulkN : ∀ u1 v1 t2 u3 v3 : ℝ,
100	      InDomain5N u1 v1 t2 u3 v3 →
101	      let P := chart5N u1 v1 t2 u3 v3
102	      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
103	    (y : Fin 4 → Vec3) (hy : ∀ i, (y i).normSq = 1) :
104	    tetScore (y 0) (y 1) (y 2) (y 3) ≤ phi4 (y 0) (y 1) (y 2) (y 3) ∧
105	      (tetScore (y 0) (y 1) (y 2) (y 3) = phi4 (y 0) (y 1) (y 2) (y 3) →
106	        ∀ i j, i ≠ j → (y i).dot (y j) = 0 ∨ (y i).dot (y j) = -1) := by
107	  obtain ⟨σ, u1, v1, t2, u3, v3, hcase⟩ := exists_chart5_equiv y hy
108	  have hyσ : ∀ i, (y (σ i)).normSq = 1 := fun i => hy (σ i)
109	  have transfer : ∀ (P : Fin 4 → Vec3),
110	      (∀ i, (P i).normSq = 1) →
111	      (∀ i j, (y (σ i)).dot (y (σ j)) = (P i).dot (P j)) →
112	      tetScore (y 0) (y 1) (y 2) (y 3) = tetScore (P 0) (P 1) (P 2) (P 3) ∧
113	      phi4 (y 0) (y 1) (y 2) (y 3) = phi4 (P 0) (P 1) (P 2) (P 3) := by
114	    intro P hPu hdot
115	    constructor
116	    · rw [← tetScore_perm y σ]
117	      exact tetScore_eq_of_dot_eq (x := fun i => y (σ i)) hyσ hPu hdot
118	    · rw [← phi4_perm y σ]
119	      exact phi4_eq_of_dot_eq (x := fun i => y (σ i)) hyσ hPu hdot
120	  have transferDots : ∀ (P : Fin 4 → Vec3),
121	      (∀ i j, (y (σ i)).dot (y (σ j)) = (P i).dot (P j)) →
122	      (∀ i j, i ≠ j → (P i).dot (P j) = 0 ∨ (P i).dot (P j) = -1) →
123	      ∀ i j, i ≠ j → (y i).dot (y j) = 0 ∨ (y i).dot (y j) = -1 := by
124	    intro P hdot hPd i j hij
125	    have hne : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
126	    have h1 := hdot (σ.symm i) (σ.symm j)
127	    simp only [Equiv.apply_symm_apply] at h1
128	    rw [h1]
129	    exact hPd (σ.symm i) (σ.symm j) hne
130	  rcases hcase with ⟨hdomS, hdotS⟩ | ⟨hdomN, hdotN⟩
131	  · obtain ⟨hS_eq, hPhi_eq⟩ := transfer (chart5S u1 v1 t2 u3 v3) (chart5S_unit u1 v1 t2 u3 v3) hdotS
132	    rw [hS_eq, hPhi_eq]
133	    by_cases hT1 : u1 = 0 ∧ v1 = 0 ∧ t2 = 0 ∧ u3 = 0 ∧ v3 = 0
134	    · rcases hT1 with ⟨rfl, rfl, rfl, rfl, rfl⟩
135	      refine ⟨?_, fun _ => transferDots _ hdotS chart5S_zero_dots⟩
136	      rw [tetScore_chart5S_zero, phi4_chart5S_zero]
137	    · by_cases hT0 : u1 = 0 ∧ v1 = 0 ∧ t2 = 0 ∧ u3 = -1 ∧ v3 = 0
138	      · rcases hT0 with ⟨rfl, rfl, rfl, rfl, rfl⟩
139	        refine ⟨?_, fun _ => transferDots _ hdotS chart5S_T0_dots⟩
140	        rw [tetScore_chart5S_T0, phi4_chart5S_T0]
141	      · have hne1 : u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ 0 ∨ v3 ≠ 0 := by
142	          by_contra h
143	          push Not at h
144	          exact hT1 h
145	        have hne0 : u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ -1 ∨ v3 ≠ 0 := by
146	          by_contra h
147	          push Not at h
148	          exact hT0 h
149	        have hlt :
150	            tetScore (chart5S u1 v1 t2 u3 v3 0) (chart5S u1 v1 t2 u3 v3 1)
151	              (chart5S u1 v1 t2 u3 v3 2) (chart5S u1 v1 t2 u3 v3 3) <
152	            phi4 (chart5S u1 v1 t2 u3 v3 0) (chart5S u1 v1 t2 u3 v3 1)
153	              (chart5S u1 v1 t2 u3 v3 2) (chart5S u1 v1 t2 u3 v3 3) := by
154	          by_cases hB1 : |u1| ≤ r1 ∧ |v1| ≤ r1 ∧ |t2| ≤ r1 ∧ |u3| ≤ r1 ∧ |v3| ≤ r1
155	          · exact hLocalT1 u1 v1 t2 u3 v3 hB1.1 hB1.2.1 hB1.2.2.1 hB1.2.2.2.1 hB1.2.2.2.2 hne1
156	          · by_cases hB0 : |u1| ≤ r0 ∧ |v1| ≤ r0 ∧ |t2| ≤ r0 ∧
157	                -1 ≤ u3 ∧ u3 ≤ -1 + r0 ∧ |v3| ≤ r0
158	            · exact hLocalT0 u1 v1 t2 u3 v3 hB0.1 hB0.2.1 hB0.2.2.1 hB0.2.2.2.1
159	                hB0.2.2.2.2.1 hB0.2.2.2.2.2 hne0
160	            · exact hBulkS u1 v1 t2 u3 v3 hdomS hB1 hB0
161	        exact ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩
162	  · obtain ⟨hS_eq, hPhi_eq⟩ := transfer (chart5N u1 v1 t2 u3 v3) (chart5N_unit u1 v1 t2 u3 v3) hdotN
163	    rw [hS_eq, hPhi_eq]
164	    have hlt := hBulkN u1 v1 t2 u3 v3 hdomN
165	    exact ⟨hlt.le, fun heq => (hlt.ne heq).elim⟩
166	
167	/-! ### 3. Finite Label Covering & End-to-End `BaoFourConjecture` Assembly -/
168	
169	/-- Every pair of distinct indices in `Fin 6` appears in some 4-tuple of `fourLabels`. -/
170	theorem exists_fourLabels_of_ne (i j : Fin 6) (hij : i ≠ j) :
171	    ∃ t ∈ fourLabels, ∃ a b : Fin 4, a ≠ b ∧
172	      (![t.1, t.2.1, t.2.2.1, t.2.2.2] : Fin 4 → Fin 6) a = i ∧
173	      (![t.1, t.2.1, t.2.2.1, t.2.2.2] : Fin 4 → Fin 6) b = j := by
174	  rw [fourLabels_eq]
175	  revert i j hij
176	  decide
177	
178	/-- **End-to-End Assembly of `BaoFourConjecture`**: the four verified 5D chart bounds
179	imply both the sharp octahedral upper bound and exact equality rigidity `↔ IsOctahedron x`. -/
180	theorem baoFourConjecture_of_chart5_bounds
181	    (r1 r0 : ℝ)
182	    (hLocalT1 : ∀ u1 v1 t2 u3 v3 : ℝ,
183	      |u1| ≤ r1 → |v1| ≤ r1 → |t2| ≤ r1 → |u3| ≤ r1 → |v3| ≤ r1 →
184	      (u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ 0 ∨ v3 ≠ 0) →
185	      let P := chart5S u1 v1 t2 u3 v3
186	      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
187	    (hLocalT0 : ∀ u1 v1 t2 u3 v3 : ℝ,
188	      |u1| ≤ r0 → |v1| ≤ r0 → |t2| ≤ r0 → -1 ≤ u3 → u3 ≤ -1 + r0 → |v3| ≤ r0 →
189	      (u1 ≠ 0 ∨ v1 ≠ 0 ∨ t2 ≠ 0 ∨ u3 ≠ -1 ∨ v3 ≠ 0) →
190	      let P := chart5S u1 v1 t2 u3 v3
191	      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
192	    (hBulkS : ∀ u1 v1 t2 u3 v3 : ℝ,
193	      InDomain5S u1 v1 t2 u3 v3 →
194	      ¬(|u1| ≤ r1 ∧ |v1| ≤ r1 ∧ |t2| ≤ r1 ∧ |u3| ≤ r1 ∧ |v3| ≤ r1) →
195	      ¬(|u1| ≤ r0 ∧ |v1| ≤ r0 ∧ |t2| ≤ r0 ∧ -1 ≤ u3 ∧ u3 ≤ -1 + r0 ∧ |v3| ≤ r0) →
196	      let P := chart5S u1 v1 t2 u3 v3
197	      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3))
198	    (hBulkN : ∀ u1 v1 t2 u3 v3 : ℝ,
199	      InDomain5N u1 v1 t2 u3 v3 →
200	      let P := chart5N u1 v1 t2 u3 v3
201	      tetScore (P 0) (P 1) (P 2) (P 3) < phi4 (P 0) (P 1) (P 2) (P 3)) :
202	    BaoFourConjecture := by
203	  intro x hx
204	  have h4 (t : Fin 6 × Fin 6 × Fin 6 × Fin 6) :
205	      tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ≤
206	        phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ∧
207	      (tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) =
208	        phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) →
209	        ∀ a b : Fin 4, a ≠ b →
210	          ((![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2] : Fin 4 → Vec3) a).dot
211	            ((![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2] : Fin 4 → Vec3) b) = 0 ∨
212	          ((![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2] : Fin 4 → Vec3) a).dot
213	            ((![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2] : Fin 4 → Vec3) b) = -1) := by
214	    let y : Fin 4 → Vec3 := ![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2]
215	    have hy : ∀ a, (y a).normSq = 1 := by
216	      intro a; fin_cases a <;> exact hx _
217	    have hy0 : y 0 = x t.1 := rfl
218	    have hy1 : y 1 = x t.2.1 := rfl
219	    have hy2 : y 2 = x t.2.2.1 := rfl
220	    have hy3 : y 3 = x t.2.2.2 := rfl
221	    have hres := tetScore_le_phi4_of_chart5_bounds r1 r0 hLocalT1 hLocalT0 hBulkS hBulkN y hy
222	    rw [hy0, hy1, hy2, hy3] at hres
223	    exact hres
224	  have hsix_le_phi :
225	      sixScore x ≤ ∑ t ∈ fourLabels, phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
226	    Finset.sum_le_sum (fun t _ => (h4 t).1)
227	  have hphi_le_oct := sum_phi4_le_oct x
228	  have hsix_le_oct : sixScore x ≤ 6 / (2 + Real.sqrt 3) ^ 3 :=
229	    hsix_le_phi.trans hphi_le_oct
230	  have hfac_pos : (0 : ℝ) < 8 * Real.pi / 15 := by positivity
231	  have hconst_eq :
232	      (8 * Real.pi / 15) * (6 / (2 + Real.sqrt 3) ^ 3) =
233	        16 * Real.pi / (5 * (2 + Real.sqrt 3) ^ 3) := by
234	    have hden : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity
235	    field_simp
236	    ring
237	  constructor
238	  · rw [meanSphericity, ← hconst_eq]
239	    exact mul_le_mul_of_nonneg_left hsix_le_oct hfac_pos.le
240	  · constructor
241	    · intro hmean
242	      rw [meanSphericity, ← hconst_eq] at hmean
243	      have hsix_eq : sixScore x = 6 / (2 + Real.sqrt 3) ^ 3 :=
244	        mul_left_cancel₀ hfac_pos.ne' hmean
245	      have hsum_eq :
246	          ∑ t ∈ fourLabels, tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) =
247	            ∑ t ∈ fourLabels, phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) := by
248	        change sixScore x = _
249	        linarith only [hsix_le_phi, hphi_le_oct, hsix_eq]
250	      have hterm_eq :
251	          ∀ t ∈ fourLabels,
252	            tetScore (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) =
253	              phi4 (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) :=
254	        (Finset.sum_eq_sum_iff_of_le (fun t _ => (h4 t).1)).mp hsum_eq
255	      apply isOctahedron_of_dots_zero_or_neg_one x hx
256	      intro i j hij
257	      obtain ⟨t, ht, a, b, hab, ha, hb⟩ := exists_fourLabels_of_ne i j hij
258	      have hdots := (h4 t).2 (hterm_eq t ht) a b hab
259	      have hmap (k : Fin 4) :
260	          (![x t.1, x t.2.1, x t.2.2.1, x t.2.2.2] : Fin 4 → Vec3) k =
261	            x ((![t.1, t.2.1, t.2.2.1, t.2.2.2] : Fin 4 → Fin 6) k) := by
262	        fin_cases k <;> rfl
263	      rw [hmap a, hmap b, ha, hb] at hdots
264	      exact hdots
265	    · exact meanSphericity_eq_of_isOctahedron
266	
267	end Assembly
268	
269	end BaoFour

</details>

<details><summary>Thinking</summary>

Now let me find where the sorry's are — TM5SWAR.lean, HTaylor5.lean, FiveDimChart.lean. Also check the overall structure: which theorems remain open (the four chart bounds). Let me grep for the actual sorry lines with context, and count theorems. Also look at Basic.lean for the conjecture statement, and check if project builds.

</details>

#### Tool Call: Grep (`sorry|axiom|admit`)
<!-- call_id: tool_Xsxogyl1QS6YAdrSsv1phcJy -->
```json
{
  "-n": true,
  "output_mode": "content",
  "pattern": "sorry|axiom|admit",
  "type": "lean"
}
```

#### Tool Call: Bash (`wc -l BaoFour/*.lean | tail -1; echo ---; grep -c 'theorem\|…`)
<!-- call_id: tool_EUov0AEulDzHaXPRj0XaeBrx -->
```json
{
  "command": "wc -l BaoFour/*.lean | tail -1; echo ---; grep -c 'theorem\\|lemma' BaoFour/*.lean | tail -1; echo ---; cat lean-toolchain"
}
```

<details><summary>Tool Result: Grep (`sorry|axiom|admit`)</summary>

<!-- call_id: tool_Xsxogyl1QS6YAdrSsv1phcJy -->
BaoFour/FiveDimChart.lean:192:/-- Every unit vector in `ℝ³` admits a unit vector orthogonal to it. -/
BaoFour/TM5SWAR.lean:12:`native_decide`, zero `sorry`, only standard Lean axioms `[propext, Classical.choice, Quot.sound]`).
BaoFour/HTaylor5.lean:6:This module provides a pure-kernel (`decide +kernel`, zero extra axioms) rigorous multivariate
BaoFour/HTaylor5.lean:7043:    function on `[-1/16, 1/16]^5 \ {0}` purely via `decide +kernel`, zero `sorry`, zero extra axioms. -/

</details>

<details><summary>Tool Result: Bash (`wc -l BaoFour/*.lean | tail -1; echo ---; grep -c 'theorem\|…`)</summary>

<!-- call_id: tool_EUov0AEulDzHaXPRj0XaeBrx -->
  34180 总计
---
BaoFour/WhiteningAlgebra.lean:2
---
leanprover/lean4:v4.36.0


</details>

<details><summary>Thinking</summary>

No actual `sorry` in the code — those matches are comments. So the codebase has zero sorry? Then what remains open is the four chart bounds as hypotheses. Let me check what's actually proven vs. what's still hypothesis. Key question: are hLocalT1, hLocalT0, hBulkS, hBulkN proven anywhere? Look at HTaylor5.lean header (mentions decide +kernel for the local bound), FiveDimChart.lean, SOSCert6to4.lean, TM5Kernel/TM5SWAR. Also check whether there's a final `theorem baoFourConjecture : BaoFourConjecture` without hypotheses.

Let me search for "BaoFourConjecture" definition and any theorem proving it unconditionally.

</details>

#### Tool Call: Grep (`theorem.*BaoFourConjecture|def BaoFourConjecture`)
<!-- call_id: tool_Zd6nzIJm7jpS235MR2VcBoHC -->
```json
{
  "-n": true,
  "output_mode": "content",
  "pattern": "theorem.*BaoFourConjecture|def BaoFourConjecture",
  "type": "lean"
}
```

#### Tool Call: Read (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)
<!-- call_id: tool_ioIg2wrmKEzKzvO4x2Ydlf0W -->
```json
{
  "path": "/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean"
}
```

<details><summary>Tool Result: Grep (`theorem.*BaoFourConjecture|def BaoFourConjecture`)</summary>

<!-- call_id: tool_Zd6nzIJm7jpS235MR2VcBoHC -->
BaoFour/Sphericity.lean:51:def BaoFourConjecture : Prop :=

</details>

<details><summary>Tool Result: Read (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)</summary>

<!-- call_id: tool_ioIg2wrmKEzKzvO4x2Ydlf0W -->
1	import Mathlib
2	
3	/-!
4	# Verified 5-Variable Homogeneous-Remainder Taylor Model (`HTaylor<5, 7>`) + 20×20 SOS Engine
5	
6	This module provides a pure-kernel (`decide +kernel`, zero extra axioms) rigorous multivariate
7	Taylor model of total degree `K = 7` in 5 variables (`792` monomials) together with a
8	20×20 weighted-box Sum-of-Squares + Gershgorin/Frobenius local positivity verifier.
9	-/
10	
11	namespace BaoFour.HTaylor5
12	
13	/-! ## Section 1: Fixed-Point & SWAR Packed-Slot Primitives -/
14	
15	/-- Bits per packed monomial slot. -/
16	def W : Nat := 256
17	
18	/-- Guard bit position inside each slot (`W - 1`). -/
19	def W1 : Nat := 255
20	
21	/-- Fixed-point fractional bits (`scale = 2^64`). -/
22	def B_SHIFT : Nat := 64
23	
24	/-- Retained bits after right-shifting by `B_SHIFT` (`W - B_SHIFT`). -/
25	def KEEP_BITS : Nat := 192
26	
27	/-- Log2 of total slot capacity (`2^12 = 4096 > 7 * 512 = 3584`). -/
28	def LOG_SLOTS : Nat := 12
29	
30	/-- Total slot capacity (`4096`). -/
31	def N_SLOTS : Nat := 4096
32	
33	/-- Fixed-point scale `2^64` as a `Nat`. -/
34	def SCALE : Nat := Nat.shiftLeft 1 B_SHIFT
35	
36	/-- Slot base `2^256` as a `Nat`. -/
37	def BASE : Nat := Nat.shiftLeft 1 W
38	
39	/-- Half-slot guard bound `2^255` as a `Nat`. -/
40	def HALF : Nat := Nat.shiftLeft 1 W1
41	
42	/-- Safe per-degree L1 bound `2^120` ensuring `8 * M_LIMIT^2 < 2^243 < 2^255`. -/
43	def M_LIMIT : Nat := Nat.shiftLeft 1 120
44	
45	/-- Fixed-point scale `2^64` as a real number. -/
46	noncomputable def S_REAL : ℝ := (SCALE : ℝ)
47	
48	-- Bridge lemmas from direct-`Nat` kernel primitives to standard arithmetic/bitwise operators.
49	private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
50	private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
51	private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
52	private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
53	private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
54	private lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
55	private lemma nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
56	private lemma nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
57	
58	lemma SCALE_eq : SCALE = 2 ^ 64 := by decide
59	lemma BASE_eq : BASE = 2 ^ W := by decide
60	lemma HALF_eq : HALF = 2 ^ W1 := by decide
61	lemma M_LIMIT_eq : M_LIMIT = 2 ^ 120 := by decide
62	
63	lemma S_REAL_pos : (0 : ℝ) < S_REAL := by
64	  unfold S_REAL; exact Nat.cast_pos.mpr (by rw [SCALE_eq]; exact Nat.two_pow_pos 64)
65	
66	lemma cast_SCALE : (SCALE : ℝ) = S_REAL := rfl
67	
68	lemma S_REAL_eq_two_pow : S_REAL = (2 : ℝ) ^ (64 : Nat) := by
69	  rw [← cast_SCALE, SCALE_eq]; exact Nat.cast_pow 2 64
70	
71	/-- Extract slot `s` (a `W`-bit unsigned integer) from packed `Nat` `x`. -/
72	@[inline] def slot (x s : Nat) : Nat :=
73	  Nat.mod (Nat.shiftRight x (Nat.mul s W)) BASE
74	
75	lemma slot_eq_div_mod (x s : Nat) : slot x s = (x / 2 ^ (s * W)) % 2 ^ W := by
76	  simp only [slot, BASE_eq, nat_mod_eq, nat_shr_eq, nat_mul_eq]
77	
78	lemma slot_lt (x s : Nat) : slot x s < 2 ^ W := by
79	  rw [slot_eq_div_mod]
80	  exact Nat.mod_lt _ (by positivity)
81	
82	lemma slot_zero (s : Nat) : slot 0 s = 0 := by
83	  simp [slot_eq_div_mod]
84	
85	lemma slot_eq_zero_of_lt {x s : Nat} (hx : x < 2 ^ (s * W)) : slot x s = 0 := by
86	  rw [slot_eq_div_mod, Nat.div_eq_of_lt hx, Nat.zero_mod]
87	
88	lemma slot_div_base (x s : Nat) : slot (x / 2 ^ W) s = slot x (s + 1) := by
89	  rw [slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
90	  congr 2; ring
91	
92	lemma testBit_slot (x s j : Nat) :
93	    (slot x s).testBit j = (decide (j < W) && x.testBit (s * W + j)) := by
94	  rw [slot_eq_div_mod, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]
95	
96	/-- If `x < 2^(n * W)` then `x` equals the base-`2^W` expansion of its first `n` slots. -/
97	lemma sum_slot_eq (n : Nat) : ∀ x : Nat, x < 2 ^ (n * W) →
98	    ∑ s ∈ Finset.range n, slot x s * (2 ^ W) ^ s = x := by
99	  induction n with
100	  | zero =>
101	    intro x hx
102	    simp only [zero_mul, pow_zero, Nat.lt_one_iff] at hx
103	    simp [hx]
104	  | succ n ih =>
105	    intro x hx
106	    rw [Finset.sum_range_succ']
107	    simp only [pow_zero, mul_one]
108	    have hdiv_lt : x / 2 ^ W < 2 ^ (n * W) := by
109	      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
110	      simpa [Nat.succ_mul, add_comm] using hx
111	    have h1 : ∑ s ∈ Finset.range n, slot x (s + 1) * (2 ^ W) ^ (s + 1) =
112	        (∑ s ∈ Finset.range n, slot (x / 2 ^ W) s * (2 ^ W) ^ s) * 2 ^ W := by
113	      rw [Finset.sum_mul]
114	      refine Finset.sum_congr rfl fun s _ => ?_
115	      rw [slot_div_base, pow_succ]; ring
116	    rw [h1, ih (x / 2 ^ W) hdiv_lt]
117	    have h0 : slot x 0 = x % 2 ^ W := by simp [slot_eq_div_mod]
118	    rw [h0, mul_comm (x / 2 ^ W)]
119	    exact Nat.div_add_mod x (2 ^ W)
120	
121	/-- Uniqueness of base-`2^W` digits: if every `c s < 2^W`, `slot` recovers `c`. -/
122	lemma slot_sum_base_lt (n : Nat) (c : Nat → Nat) (hc : ∀ s < n, c s < 2 ^ W) :
123	    (∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s) < 2 ^ (n * W) ∧
124	    ∀ k, slot (∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s) k = if k < n then c k else 0 := by
125	  induction n generalizing c with
126	  | zero =>
127	    simp [slot_zero]
128	  | succ n ih =>
129	    have hc' : ∀ s < n, c (s + 1) < 2 ^ W := fun s hs => hc (s + 1) (Nat.succ_lt_succ hs)
130	    obtain ⟨hlt, hslot⟩ := ih (fun s => c (s + 1)) hc'
131	    set S := ∑ s ∈ Finset.range n, c (s + 1) * (2 ^ W) ^ s
132	    have hrew : ∑ s ∈ Finset.range (n + 1), c s * (2 ^ W) ^ s = c 0 + 2 ^ W * S := by
133	      rw [Finset.sum_range_succ', add_comm]
134	      simp only [pow_zero, mul_one]
135	      congr 1
136	      rw [Finset.mul_sum]
137	      refine Finset.sum_congr rfl fun s _ => ?_
138	      rw [pow_succ]; ring
139	    have hc0 : c 0 < 2 ^ W := hc 0 (Nat.zero_lt_succ n)
140	    rw [hrew]
141	    constructor
142	    · calc c 0 + 2 ^ W * S
143	          < 2 ^ W + 2 ^ W * S := Nat.add_lt_add_right hc0 _
144	        _ = 2 ^ W * (S + 1) := by ring
145	        _ ≤ 2 ^ W * 2 ^ (n * W) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
146	        _ = 2 ^ ((n + 1) * W) := by rw [← pow_add, Nat.succ_mul, add_comm]
147	    · intro k
148	      cases k with
149	      | zero =>
150	        simp only [Nat.zero_lt_succ, ↓reduceIte, slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one]
151	        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
152	      | succ k =>
153	        rw [← slot_div_base]
154	        have hdiv : (c 0 + 2 ^ W * S) / 2 ^ W = S := by
155	          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc0, zero_add]
156	        rw [hdiv, hslot k]
157	        by_cases hk : k < n
158	        · simp [hk, Nat.succ_lt_succ hk]
159	        · have hk' : ¬ k + 1 < n + 1 := by omega
160	          simp [hk, hk']
161	
162	/-- Exact slot-wise addition when no slot overflows `2^W`. -/
163	lemma slot_add_of_lt {a b : Nat} (h : ∀ s, slot a s + slot b s < 2 ^ W) :
164	    ∀ s, slot (a + b) s = slot a s + slot b s := by
165	  intro s
166	  induction s generalizing a b with
167	  | zero =>
168	    have h0 := h 0
169	    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0 ⊢
170	    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
171	  | succ s ih =>
172	    have h0 := h 0
173	    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0
174	    have hdiv : (a + b) / 2 ^ W = a / 2 ^ W + b / 2 ^ W := by
175	      have ha := (Nat.div_add_mod a (2 ^ W)).symm
176	      have hb := (Nat.div_add_mod b (2 ^ W)).symm
177	      have heq : a + b = (a % 2 ^ W + b % 2 ^ W) + 2 ^ W * (a / 2 ^ W + b / 2 ^ W) := by
178	        linarith
179	      rw [heq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
180	    rw [← slot_div_base, hdiv, ← slot_div_base a, ← slot_div_base b]
181	    exact ih fun t => by rw [slot_div_base, slot_div_base]; exact h (t + 1)
182	
183	/-- Exact bound on `a + b` when both are `< 2^(n * W)` and no slot overflows `2^W`. -/
184	lemma add_lt_of_slot_add_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
185	    (h : ∀ s < n, slot a s + slot b s < 2 ^ W) :
186	    a + b < 2 ^ (n * W) ∧ ∀ s, slot (a + b) s = slot a s + slot b s := by
187	  have hall : ∀ s, slot a s + slot b s < 2 ^ W := by
188	    intro s
189	    by_cases hs : s < n
190	    · exact h s hs
191	    · have hle : n * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
192	      have ha0 : slot a s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
193	      have hb0 : slot b s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
194	      rw [ha0, hb0]; positivity
195	  have hsum : a + b = ∑ s ∈ Finset.range n, (slot a s + slot b s) * (2 ^ W) ^ s := by
196	    conv_lhs => rw [← sum_slot_eq n a ha, ← sum_slot_eq n b hb]
197	    rw [← Finset.sum_add_distrib]
198	    refine Finset.sum_congr rfl fun s _ => (add_mul _ _ _).symm
199	  constructor
200	  · rw [hsum]
201	    exact (slot_sum_base_lt n (fun s => slot a s + slot b s) h).1
202	  · exact slot_add_of_lt hall
203	
204	/-- Exact slot-wise subtraction when both `a, b < 2^(n * W)` and `slot b s ≤ slot a s`. -/
205	lemma sub_lt_of_slot_le {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
206	    (h : ∀ s < n, slot b s ≤ slot a s) :
207	    a - b < 2 ^ (n * W) ∧ ∀ s, slot (a - b) s = slot a s - slot b s := by
208	  set c : Nat → Nat := fun s => slot a s - slot b s
209	  have hc : ∀ s < n, c s < 2 ^ W := fun s _ => lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt a s)
210	  obtain ⟨hXlt, hXslot⟩ := slot_sum_base_lt n c hc
211	  set X := ∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s
212	  have hXadd : X + b = a := by
213	    rw [← sum_slot_eq n b hb, ← sum_slot_eq n a ha]
214	    dsimp only [X, c]
215	    rw [← Finset.sum_add_distrib]
216	    refine Finset.sum_congr rfl fun s hs => ?_
217	    have hle := h s (Finset.mem_range.mp hs)
218	    rw [← add_mul, Nat.sub_add_cancel hle]
219	  have hsub : a - b = X := by omega
220	  rw [hsub]
221	  refine ⟨hXlt, fun s => ?_⟩
222	  rw [hXslot s]
223	  by_cases hs : s < n
224	  · simp [hs, c]
225	  · have hle : n * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
226	    have ha0 : slot a s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
227	    have hb0 : slot b s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
228	    simp [hs, ha0, hb0]
229	
230	/-- Slot-wise bitwise AND. -/
231	lemma slot_land (a b s : Nat) : slot (a &&& b) s = (slot a s) &&& (slot b s) := by
232	  apply Nat.eq_of_testBit_eq
233	  intro j
234	  simp only [Nat.testBit_and, testBit_slot]
235	  by_cases hj : j < W <;> simp [hj]
236	
237	lemma land_lt_of_left_lt {a b B : Nat} (ha : a < B) : a &&& b < B :=
238	  lt_of_le_of_lt Nat.and_le_left ha
239	
240	/-- Exact slot-wise Kronecker convolution via `Nat.mul` when L1 product `< 2^W`. -/
241	lemma slot_mul_of_sum_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
242	    (hsum : (∑ i ∈ Finset.range n, slot a i) * (∑ j ∈ Finset.range n, slot b j) < 2 ^ W) :
243	    a * b < 2 ^ ((2 * n) * W) ∧
244	    ∀ s, slot (a * b) s = ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i) := by
245	  set c : Nat → Nat := fun s => ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i)
246	  have ha0 : ∀ i, n ≤ i → slot a i = 0 := fun i hi =>
247	    slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hi)))
248	  have hb0 : ∀ j, n ≤ j → slot b j = 0 := fun j hj =>
249	    slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hj)))
250	  have hc_lt : ∀ s, c s < 2 ^ W := by
251	    intro s
252	    refine lt_of_le_of_lt ?_ hsum
253	    have hle1 : c s ≤ ∑ i ∈ Finset.range n, slot a i * (∑ j ∈ Finset.range n, slot b j) := by
254	      have hrew : c s = ∑ i ∈ Finset.range (s + 1),
255	          if i < n ∧ s - i < n then slot a i * slot b (s - i) else 0 := by
256	        refine Finset.sum_congr rfl fun i _ => ?_
257	        by_cases h1 : i < n
258	        · by_cases h2 : s - i < n
259	          · simp [h1, h2]
260	          · simp [h1, h2, hb0 (s - i) (Nat.le_of_not_lt h2)]
261	        · simp [h1, ha0 i (Nat.le_of_not_lt h1)]
262	      rw [hrew]
263	      have hsub : ∑ i ∈ Finset.range (s + 1),
264	            (if i < n ∧ s - i < n then slot a i * slot b (s - i) else 0)
265	          ≤ ∑ i ∈ Finset.range n,
266	            (if i ≤ s ∧ s - i < n then slot a i * slot b (s - i) else 0) := by
267	        rw [← Finset.sum_filter, ← Finset.sum_filter]
268	        refine Finset.sum_le_sum_of_subset fun i hi => ?_
269	        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
270	        omega
271	      refine le_trans hsub (Finset.sum_le_sum fun i _ => ?_)
272	      split_ifs with hcond
273	      · exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcond.2))
274	      · exact Nat.zero_le _
275	    rw [← Finset.sum_mul] at hle1
276	    exact hle1
277	  have hab : a * b = ∑ s ∈ Finset.range (2 * n), c s * (2 ^ W) ^ s := by
278	    rw [← sum_slot_eq n a ha, ← sum_slot_eq n b hb, Finset.sum_mul]
279	    simp_rw [Finset.mul_sum]
280	    have h1 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, slot a i * (2 ^ W) ^ i * (slot b j * (2 ^ W) ^ j)
281	        = ∑ p ∈ Finset.range n ×ˢ Finset.range n, (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2) := by
282	      rw [Finset.sum_product]
283	      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
284	      rw [pow_add]; ring
285	    rw [h1]
286	    have hfib : ∑ p ∈ Finset.range n ×ˢ Finset.range n, (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2)
287	        = ∑ s ∈ Finset.range (2 * n),
288	            ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
289	              (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2) := by
290	      symm
291	      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
292	      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
293	      omega
294	    rw [hfib]
295	    refine Finset.sum_congr rfl fun s _ => ?_
296	    have h2 : ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
297	          (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2)
298	        = (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
299	            slot a p.1 * slot b p.2) * (2 ^ W) ^ s := by
300	      rw [Finset.sum_mul]
301	      refine Finset.sum_congr rfl fun p hp => ?_
302	      rw [(Finset.mem_filter.mp hp).2]
303	    rw [h2]
304	    congr 1
305	    dsimp only [c]
306	    symm
307	    have hbij : ∑ i ∈ (Finset.range (s + 1)).filter (fun i => i < n ∧ s - i < n),
308	          slot a i * slot b (s - i)
309	        = ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
310	          slot a p.1 * slot b p.2 := by
311	      refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
312	      · intro i hi
313	        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hi ⊢
314	        omega
315	      · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
316	      · intro p hp
317	        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
318	        refine ⟨p.1, ?_, ?_⟩
319	        · simp only [Finset.mem_filter, Finset.mem_range]; omega
320	        · exact Prod.ext rfl (by omega)
321	      · intro i _; rfl
322	    rw [← hbij]
323	    rw [← Finset.sum_subset (Finset.filter_subset (fun i => i < n ∧ s - i < n) (Finset.range (s + 1)))]
324	    intro i hi hni
325	    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hi hni
326	    by_cases h1 : i < n
327	    · have h2 : n ≤ s - i := Nat.le_of_not_lt (hni hi h1)
328	      simp [hb0 (s - i) h2]
329	    · simp [ha0 i (Nat.le_of_not_lt h1)]
330	  obtain ⟨hlt, hslot⟩ := slot_sum_base_lt (2 * n) c (fun s _ => hc_lt s)
331	  rw [hab]
332	  refine ⟨hlt, fun s => ?_⟩
333	  rw [hslot s]
334	  by_cases hs : s < 2 * n
335	  · simp [hs, c]
336	  · simp only [hs, ↓reduceIte]
337	    symm
338	    refine Finset.sum_eq_zero fun i _ => ?_
339	    by_cases h1 : i < n
340	    · have h2 : n ≤ s - i := by omega
341	      simp [hb0 (s - i) h2]
342	    · simp [ha0 i (Nat.le_of_not_lt h1)]
343	
344	/-- Replicate a `W`-bit atom across `2^k` consecutive `W`-bit slots. -/
345	def repSlots : Nat → Nat → Nat
346	  | 0, atom => atom
347	  | k + 1, atom =>
348	    let sub := repSlots k atom
349	    Nat.add sub (Nat.shiftLeft sub (Nat.shiftLeft W k))
350	
351	lemma repSlots_spec (k atom : Nat) (ha : atom < 2 ^ W) :
352	    repSlots k atom < 2 ^ (2 ^ k * W) ∧
353	    ∀ s, slot (repSlots k atom) s = if s < 2 ^ k then atom else 0 := by
354	  induction k with
355	  | zero =>
356	    simp only [repSlots, pow_zero, one_mul]
357	    refine ⟨ha, fun s => ?_⟩
358	    cases s with
359	    | zero => simp [slot_eq_div_mod, Nat.mod_eq_of_lt ha]
360	    | succ s =>
361	      have hnot : ¬ s + 1 < 1 := by omega
362	      simp only [hnot, ↓reduceIte]
363	      exact slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left W (Nat.succ_pos s))))
364	  | succ k ih =>
365	    obtain ⟨hlt, hslot⟩ := ih
366	    set sub := repSlots k atom
367	    have hval : repSlots (k + 1) atom = sub + sub * 2 ^ (2 ^ k * W) := by
368	      simp only [repSlots, nat_add_eq, nat_shl_eq, sub]
369	      rw [mul_comm W (2 ^ k)]
370	    have hlt' : repSlots (k + 1) atom < 2 ^ (2 ^ (k + 1) * W) := by
371	      rw [hval]
372	      have hpow : 2 ^ (2 ^ (k + 1) * W) = 2 ^ (2 ^ k * W) * 2 ^ (2 ^ k * W) := by
373	        rw [← pow_add, ← two_mul, ← mul_assoc, ← pow_succ']
374	      rw [hpow]
375	      have hstep : sub + sub * 2 ^ (2 ^ k * W) < (sub + 1) * 2 ^ (2 ^ k * W) := by
376	        rw [add_mul, one_mul, add_comm (sub * _)]
377	        exact Nat.add_lt_add_right hlt _
378	      exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt))
379	    refine ⟨hlt', fun s => ?_⟩
380	    rw [hval]
381	    by_cases h1 : s < 2 ^ k
382	    · have h1' : s < 2 ^ (k + 1) := lt_trans h1 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
383	      simp only [h1', ↓reduceIte]
384	      rw [slot_eq_div_mod]
385	      have hdiv : (sub + sub * 2 ^ (2 ^ k * W)) / 2 ^ (s * W)
386	          = sub / 2 ^ (s * W) + sub * 2 ^ ((2 ^ k - s) * W) := by
387	        have hfac : sub * 2 ^ (2 ^ k * W) = (sub * 2 ^ ((2 ^ k - s) * W)) * 2 ^ (s * W) := by
388	          rw [mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.le_of_lt h1)]
389	        rw [hfac, Nat.add_mul_div_right _ _ (by positivity)]
390	      rw [hdiv]
391	      have hmod : (sub * 2 ^ ((2 ^ k - s) * W)) % 2 ^ W = 0 := by
392	        have hge : 1 ≤ 2 ^ k - s := by omega
393	        have hdvd : 2 ^ W ∣ 2 ^ ((2 ^ k - s) * W) :=
394	          Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_left W hge)
395	        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
396	      rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod, ← slot_eq_div_mod, hslot s]
397	      simp [h1]
398	    · by_cases h2 : s < 2 ^ (k + 1)
399	      · simp only [h2, ↓reduceIte]
400	        rw [slot_eq_div_mod]
401	        have hle : 2 ^ k ≤ s := Nat.le_of_not_lt h1
402	        have hdiv : (sub + sub * 2 ^ (2 ^ k * W)) / 2 ^ (s * W) = sub / 2 ^ ((s - 2 ^ k) * W) := by
403	          have hsp : 2 ^ (s * W) = 2 ^ (2 ^ k * W) * 2 ^ ((s - 2 ^ k) * W) := by
404	            rw [← pow_add, ← add_mul, Nat.add_sub_of_le hle]
405	          rw [hsp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
406	              Nat.div_eq_of_lt hlt, zero_add]
407	        rw [hdiv, ← slot_eq_div_mod, hslot (s - 2 ^ k)]
408	        have hsub_lt : s - 2 ^ k < 2 ^ k := by rw [pow_succ] at h2; omega
409	        simp [hsub_lt]
410	      · simp only [h2, ↓reduceIte]
411	        have hle : 2 ^ (k + 1) * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt h2)
412	        exact slot_eq_zero_of_lt (lt_of_lt_of_le (by rw [← hval]; exact hlt')
413	          (Nat.pow_le_pow_right (by norm_num) hle))
414	
415	/-- SWAR guard-bit mask: bit `255` set in all `4096` slots. -/
416	def TOP_BITS : Nat := repSlots LOG_SLOTS HALF
417	
418	/-- SWAR lower-`255`-bit mask across all `4096` slots. -/
419	def ALL_LO : Nat := repSlots LOG_SLOTS (Nat.sub HALF 1)
420	
421	/-- SWAR mask keeping the lower `192` bits of all `4096` slots after right-shifting by `64`. -/
422	def MASK_KEEP : Nat := repSlots LOG_SLOTS (Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1)
423	
424	private lemma two_pow_12_eq_N_SLOTS : 2 ^ 12 = N_SLOTS := rfl
425	
426	lemma TOP_BITS_spec :
427	    TOP_BITS < 2 ^ (N_SLOTS * W) ∧
428	    ∀ s, slot TOP_BITS s = if s < N_SLOTS then 2 ^ W1 else 0 := by
429	  have h := repSlots_spec 12 (2 ^ W1) (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
430	  rw [two_pow_12_eq_N_SLOTS] at h
431	  rw [TOP_BITS, LOG_SLOTS, HALF_eq]
432	  exact h
433	
434	lemma ALL_LO_spec :
435	    ALL_LO < 2 ^ (N_SLOTS * W) ∧
436	    ∀ s, slot ALL_LO s = if s < N_SLOTS then 2 ^ W1 - 1 else 0 := by
437	  have hlt : 2 ^ W1 - 1 < 2 ^ W :=
438	    lt_of_le_of_lt (Nat.sub_le _ _) (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
439	  have h := repSlots_spec 12 (2 ^ W1 - 1) hlt
440	  rw [two_pow_12_eq_N_SLOTS] at h
441	  rw [ALL_LO, LOG_SLOTS, nat_sub_eq, HALF_eq]
442	  exact h
443	
444	lemma MASK_KEEP_spec :
445	    MASK_KEEP < 2 ^ (N_SLOTS * W) ∧
446	    ∀ s, slot MASK_KEEP s = if s < N_SLOTS then 2 ^ KEEP_BITS - 1 else 0 := by
447	  have hlt : 2 ^ KEEP_BITS - 1 < 2 ^ W :=
448	    lt_of_le_of_lt (Nat.sub_le _ _) (by rw [KEEP_BITS, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
449	  have h := repSlots_spec 12 (2 ^ KEEP_BITS - 1) hlt
450	  rw [two_pow_12_eq_N_SLOTS] at h
451	  have h1 : Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1 = 2 ^ KEEP_BITS - 1 := by
452	    rw [nat_sub_eq, nat_shl_eq, one_mul]
453	  rw [MASK_KEEP, LOG_SLOTS, h1]
454	  exact h
455	
456	/-- Branchless SWAR slot-wise right-shift by `B_SHIFT = 64` across all `4096` slots. -/
457	@[inline] def shiftSlots (x : Nat) : Nat :=
458	  Nat.land (Nat.shiftRight x B_SHIFT) MASK_KEEP
459	
460	lemma shiftSlots_spec {x : Nat} (hx : x < 2 ^ (N_SLOTS * W)) :
461	    shiftSlots x < 2 ^ (N_SLOTS * W) ∧
462	    ∀ s, slot (shiftSlots x) s = slot x s / 2 ^ B_SHIFT := by
463	  have hmk := MASK_KEEP_spec
464	  have hlt : shiftSlots x < 2 ^ (N_SLOTS * W) := by
465	    rw [shiftSlots, nat_land_eq, Nat.and_comm]
466	    exact land_lt_of_left_lt hmk.1
467	  refine ⟨hlt, fun s => ?_⟩
468	  apply Nat.eq_of_testBit_eq
469	  intro j
470	  rw [shiftSlots, nat_land_eq, nat_shr_eq, slot_land, Nat.testBit_and, hmk.2 s,
471	      testBit_slot, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, testBit_slot]
472	  by_cases hs : s < N_SLOTS
473	  · simp only [hs, ↓reduceIte]
474	    rw [Nat.testBit_two_pow_sub_one]
475	    by_cases hj : j < KEEP_BITS
476	    · have hjW : j < W := by unfold KEEP_BITS W at *; omega
477	      have hjb : B_SHIFT + j < W := by unfold KEEP_BITS B_SHIFT W at *; omega
478	      have hadd : s * W + j + B_SHIFT = s * W + (B_SHIFT + j) := by omega
479	      have hadd2 : j + B_SHIFT = B_SHIFT + j := by omega
480	      simp [hj, hjW, hjb, hadd, hadd2]
481	    · have hjb : ¬ j + B_SHIFT < W := by unfold KEEP_BITS B_SHIFT W at *; omega
482	      simp [hj, hjb]
483	  · simp only [hs, ↓reduceIte, Nat.zero_testBit, Bool.and_false]
484	    have hle : N_SLOTS * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
485	    have htb : x.testBit (s * W + (j + B_SHIFT)) = false :=
486	      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
487	    simp [htb]
488	
489	/-- Branchless SWAR slot-wise cancellation of `(p, n)` across all `4096` slots. -/
490	@[inline] def cancelOnly (p n : Nat) : Nat × Nat :=
491	  let diff_pn := Nat.sub (Nat.add TOP_BITS p) n
492	  let geBit := Nat.land diff_pn TOP_BITS
493	  let geMask := Nat.sub geBit (Nat.shiftRight geBit W1)
494	  let p_clean := Nat.land diff_pn geMask
495	  let diff_np := Nat.sub (Nat.add TOP_BITS n) p
496	  let ltMask := Nat.sub ALL_LO geMask
497	  let n_clean := Nat.land diff_np ltMask
498	  (p_clean, n_clean)
499	
500	/-- Branchless SWAR cancellation followed by right-shift by `B_SHIFT = 64`. -/
501	@[inline] def cancelAndShift (p n : Nat) : Nat × Nat :=
502	  let c := cancelOnly p n
503	  (shiftSlots c.1, shiftSlots c.2)
504	
505	private lemma land_pow_two_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
506	  apply Nat.eq_of_testBit_eq
507	  intro j
508	  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
509	
510	private lemma land_pow_two (x k : Nat) :
511	    x &&& (2 ^ k) = if x.testBit k then 2 ^ k else 0 := by
512	  apply Nat.eq_of_testBit_eq
513	  intro j
514	  rw [Nat.testBit_and, Nat.testBit_two_pow]
515	  by_cases h : k = j
516	  · subst h; cases x.testBit k <;> simp
517	  · cases x.testBit k <;> simp [h]
518	
519	lemma cancelOnly_spec {p n : Nat}
520	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
521	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
522	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) :
523	    (cancelOnly p n).1 < 2 ^ (N_SLOTS * W) ∧
524	    (cancelOnly p n).2 < 2 ^ (N_SLOTS * W) ∧
525	    (∀ s, slot (cancelOnly p n).1 s = slot p s - slot n s) ∧
526	    (∀ s, slot (cancelOnly p n).2 s = slot n s - slot p s) := by
527	  have htop := TOP_BITS_spec
528	  have hall := ALL_LO_spec
529	  have hp0 : ∀ s, N_SLOTS ≤ s → slot p s = 0 := fun s hs =>
530	    slot_eq_zero_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs)))
531	  have hn0 : ∀ s, N_SLOTS ≤ s → slot n s = 0 := fun s hs =>
532	    slot_eq_zero_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs)))
533	  have hW : 2 ^ W = 2 ^ W1 + 2 ^ W1 := by unfold W W1; ring
534	  have htp := add_lt_of_slot_add_lt htop.1 hp (fun s hs => by
535	    rw [htop.2 s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
536	  have htn := add_lt_of_slot_add_lt htop.1 hn (fun s hs => by
537	    rw [htop.2 s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
538	  set diff_pn := TOP_BITS + p - n
539	  set diff_np := TOP_BITS + n - p
540	  have hdpn := sub_lt_of_slot_le htp.1 hn (fun s hs => by
541	    rw [htp.2 s, htop.2 s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
542	  have hdnp := sub_lt_of_slot_le htn.1 hp (fun s hs => by
543	    rw [htn.2 s, htop.2 s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
544	  set geBit := diff_pn &&& TOP_BITS
545	  have hgeBit_lt : geBit < 2 ^ (N_SLOTS * W) :=
546	    land_lt_of_left_lt hdpn.1
547	  have hgeBit_slot : ∀ s, slot geBit s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 2 ^ W1 else 0 := by
548	    intro s
549	    rw [slot_land, hdpn.2 s, htp.2 s, htop.2 s]
550	    by_cases hs : s < N_SLOTS
551	    · simp only [hs, ↓reduceIte, true_and]
552	      rw [land_pow_two]
553	      have hp' := hp_lt s hs; have hn' := hn_lt s hs
554	      have htb : (2 ^ W1 + slot p s - slot n s).testBit W1 = decide (slot n s ≤ slot p s) := by
555	        rw [Nat.testBit_eq_decide_div_mod_eq]
556	        by_cases hle : slot n s ≤ slot p s
557	        · have hdiv : (2 ^ W1 + slot p s - slot n s) / 2 ^ W1 = 1 :=
558	            Nat.div_eq_of_lt_le (by omega) (by omega)
559	          simp [hle, hdiv]
560	        · have hdiv : (2 ^ W1 + slot p s - slot n s) / 2 ^ W1 = 0 :=
561	            Nat.div_eq_of_lt (by omega)
562	          simp [hle, hdiv]
563	      rw [htb]
564	      by_cases hle : slot n s ≤ slot p s <;> simp [hle]
565	    · simp [hs]
566	  set geShift := geBit / 2 ^ W1
567	  have hgeShift_lt : geShift < 2 ^ (N_SLOTS * W) :=
568	    lt_of_le_of_lt (Nat.div_le_self _ _) hgeBit_lt
569	  have hgeShift_slot : ∀ s, slot geShift s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 1 else 0 := by
570	    intro s
571	    apply Nat.eq_of_testBit_eq
572	    intro j
573	    rw [testBit_slot, Nat.testBit_div_two_pow]
574	    by_cases hj0 : j = 0
575	    · subst hj0
576	      have h0W : 0 < W := by decide
577	      have hW1W : W1 < W := by decide
578	      have htb := testBit_slot geBit s W1
579	      simp only [hW1W, decide_true, Bool.true_and] at htb
580	      simp only [h0W, decide_true, Bool.true_and, add_zero]
581	      rw [← htb, hgeBit_slot s]
582	      split_ifs <;> simp
583	    · have h1 : (if s < N_SLOTS ∧ slot n s ≤ slot p s then (1 : Nat) else 0).testBit j = false := by
584	        split_ifs
585	        · rw [Bool.eq_false_iff]; intro ht
586	          exact hj0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht)
587	        · simp
588	      rw [h1]
589	      by_cases hjW : j < W
590	      · simp only [hjW, decide_true, Bool.true_and]
591	        have hpos : s * W + j + W1 = (s + 1) * W + (j - 1) := by unfold W W1 at *; omega
592	        rw [hpos]
593	        have hltW : j - 1 < W := by omega
594	        have htb := testBit_slot geBit (s + 1) (j - 1)
595	        simp only [hltW, decide_true, Bool.true_and] at htb
596	        rw [← htb, hgeBit_slot (s + 1)]
597	        have hne : W1 ≠ j - 1 := by unfold W W1 at *; omega
598	        split_ifs <;> simp [hne]
599	      · simp [hjW]
600	  set geMask := geBit - geShift
601	  have hgeMask := sub_lt_of_slot_le hgeBit_lt hgeShift_lt (fun s _ => by
602	    rw [hgeBit_slot s, hgeShift_slot s]
603	    split_ifs <;> [exact Nat.one_le_two_pow; exact le_refl 0])
604	  have hgeMask_slot : ∀ s, slot geMask s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 2 ^ W1 - 1 else 0 := by
605	    intro s
606	    rw [hgeMask.2 s, hgeBit_slot s, hgeShift_slot s]
607	    split_ifs <;> rfl
608	  set ltMask := ALL_LO - geMask
609	  have hltMask := sub_lt_of_slot_le hall.1 hgeMask.1 (fun s hs => by
610	    rw [hall.2 s, hgeMask_slot s]
611	    simp only [hs, ↓reduceIte, true_and]
612	    split_ifs <;> omega)
613	  have hltMask_slot : ∀ s, slot ltMask s = if s < N_SLOTS ∧ ¬ slot n s ≤ slot p s then 2 ^ W1 - 1 else 0 := by
614	    intro s
615	    rw [hltMask.2 s, hall.2 s, hgeMask_slot s]
616	    by_cases hs : s < N_SLOTS
617	    · by_cases hle : slot n s ≤ slot p s <;> simp [hs, hle]
618	    · simp [hs]
619	  have h_eq1 : (cancelOnly p n).1 = diff_pn &&& geMask := by
620	    simp only [cancelOnly, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq, diff_pn, geBit, geShift, geMask]
621	  have h_eq2 : (cancelOnly p n).2 = diff_np &&& ltMask := by
622	    simp only [cancelOnly, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq, diff_pn, diff_np, geBit, geShift, geMask, ltMask]
623	  rw [h_eq1, h_eq2]
624	  refine ⟨land_lt_of_left_lt hdpn.1,
625	          land_lt_of_left_lt hdnp.1, ?_, ?_⟩
626	  · intro s
627	    rw [slot_land, hdpn.2 s, htp.2 s, htop.2 s, hgeMask_slot s]
628	    by_cases hs : s < N_SLOTS
629	    · by_cases hle : slot n s ≤ slot p s
630	      · simp only [hs, hle, and_self, ↓reduceIte]
631	        rw [land_pow_two_sub_one]
632	        have hp' := hp_lt s hs
633	        have hrew : 2 ^ W1 + slot p s - slot n s = (slot p s - slot n s) + 2 ^ W1 := by omega
634	        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
635	      · simp only [hs, hle, and_false, ↓reduceIte, Nat.and_zero]
636	        omega
637	    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
638	      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]
639	  · intro s
640	    rw [slot_land, hdnp.2 s, htn.2 s, htop.2 s, hltMask_slot s]
641	    by_cases hs : s < N_SLOTS
642	    · by_cases hle : slot n s ≤ slot p s
643	      · simp only [hs, hle, not_true_eq_false, and_false, ↓reduceIte, Nat.and_zero]
644	        omega
645	      · simp only [hs, hle, not_false_eq_true, and_self, ↓reduceIte]
646	        rw [land_pow_two_sub_one]
647	        have hn' := hn_lt s hs
648	        have hrew : 2 ^ W1 + slot n s - slot p s = (slot n s - slot p s) + 2 ^ W1 := by omega
649	        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
650	    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
651	      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]
652	
653	lemma cancelAndShift_spec {p n : Nat}
654	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
655	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
656	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) :
657	    (cancelAndShift p n).1 < 2 ^ (N_SLOTS * W) ∧
658	    (cancelAndShift p n).2 < 2 ^ (N_SLOTS * W) ∧
659	    (∀ s, slot (cancelAndShift p n).1 s = (slot p s - slot n s) / 2 ^ B_SHIFT) ∧
660	    (∀ s, slot (cancelAndShift p n).2 s = (slot n s - slot p s) / 2 ^ B_SHIFT) := by
661	  obtain ⟨hpc_lt, hnc_lt, hpc_s, hnc_s⟩ := cancelOnly_spec hp hn hp_lt hn_lt
662	  obtain ⟨h1, h1s⟩ := shiftSlots_spec hpc_lt
663	  obtain ⟨h2, h2s⟩ := shiftSlots_spec hnc_lt
664	  refine ⟨h1, h2, fun s => ?_, fun s => ?_⟩
665	  · simpa [cancelAndShift, hpc_s s] using h1s s
666	  · simpa [cancelAndShift, hnc_s s] using h2s s
667	
668	/-- Horizontal SWAR sum of `2^k` consecutive `W`-bit slots in `k` steps (zero slot loops). -/
669	def sumSlots : Nat → Nat → Nat
670	  | 0, x => x
671	  | k + 1, x =>
672	    let sh := Nat.shiftLeft W k
673	    let hi := Nat.shiftRight x sh
674	    let lo := Nat.sub x (Nat.shiftLeft hi sh)
675	    sumSlots k (Nat.add lo hi)
676	
677	lemma sumSlots_spec : ∀ (k x : Nat),
678	    x < 2 ^ (2 ^ k * W) →
679	    (∑ s ∈ Finset.range (2 ^ k), slot x s) < 2 ^ W →
680	    sumSlots k x = ∑ s ∈ Finset.range (2 ^ k), slot x s := by
681	  intro k
682	  induction k with
683	  | zero =>
684	    intro x hx _
685	    simp only [sumSlots, pow_zero, one_mul, Finset.range_one, Finset.sum_singleton] at hx ⊢
686	    rw [slot_eq_div_mod]; simp [Nat.mod_eq_of_lt hx]
687	  | succ k ih =>
688	    intro x hx hsum
689	    have hsh : Nat.shiftLeft W k = 2 ^ k * W := by rw [nat_shl_eq]; ring
690	    set sh := 2 ^ k * W
691	    set hi := x / 2 ^ sh
692	    set lo := x % 2 ^ sh
693	    have hval : sumSlots (k + 1) x = sumSlots k (lo + hi) := by
694	      simp only [sumSlots, hsh, nat_shr_eq, nat_shl_eq, nat_sub_eq, nat_add_eq]
695	      congr 2
696	      have hmod := Nat.div_add_mod x (2 ^ sh)
697	      have hmul : hi * 2 ^ sh = 2 ^ sh * hi := mul_comm _ _
698	      change x - (x / 2 ^ sh) * 2 ^ sh = lo
699	      dsimp only [lo, hi] at hmul ⊢
700	      omega
701	    have hpow2 : 2 ^ (2 ^ (k + 1) * W) = 2 ^ sh * 2 ^ sh := by
702	      rw [← pow_add, ← two_mul, ← mul_assoc]; simp only [← pow_succ']
703	    have hhi_lt : hi < 2 ^ sh := by
704	      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow2]; exact hx
705	    have hlo_lt : lo < 2 ^ sh := Nat.mod_lt _ (by positivity)
706	    have hlo_slot : ∀ s < 2 ^ k, slot lo s = slot x s := by
707	      intro s hs
708	      rw [slot_eq_div_mod, slot_eq_div_mod]
709	      have hle : s * W + W ≤ sh := by
710	        simp only [sh]
711	        have h1 : s + 1 ≤ 2 ^ k := hs
712	        calc s * W + W = (s + 1) * W := by ring
713	          _ ≤ 2 ^ k * W := Nat.mul_le_mul_right W h1
714	      have hdvd : 2 ^ (s * W) * 2 ^ W ∣ 2 ^ sh := by
715	        rw [← pow_add]; exact Nat.pow_dvd_pow 2 hle
716	      rcases hdvd with ⟨q, hq⟩
717	      have hrew : x = lo + 2 ^ sh * hi := by
718	        have hdm := Nat.div_add_mod x (2 ^ sh)
719	        dsimp only [lo, hi]; omega
720	      rw [hrew, hq]
721	      have hdiv : (lo + 2 ^ (s * W) * 2 ^ W * q * hi) / 2 ^ (s * W)
722	          = lo / 2 ^ (s * W) + 2 ^ W * (q * hi) := by
723	        have hfac : 2 ^ (s * W) * 2 ^ W * q * hi = 2 ^ (s * W) * (2 ^ W * (q * hi)) := by
724	          simp only [mul_assoc]
725	        rw [hfac, Nat.add_mul_div_left _ _ (by positivity)]
726	      rw [hdiv, Nat.add_mul_mod_self_left]
727	    have hhi_slot : ∀ s < 2 ^ k, slot hi s = slot x (s + 2 ^ k) := by
728	      intro s _
729	      rw [slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
730	      have hexp : sh + s * W = (s + 2 ^ k) * W := by
731	        dsimp only [sh]; rw [add_comm, ← add_mul]
732	      rw [hexp]
733	    have hsplit_sum : ∑ s ∈ Finset.range (2 ^ (k + 1)), slot x s
734	        = ∑ s ∈ Finset.range (2 ^ k), (slot x s + slot x (s + 2 ^ k)) := by
735	      rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
736	      refine Finset.sum_congr rfl fun s _ => by rw [add_comm (2 ^ k) s]
737	    have hadd_lt : ∀ s < 2 ^ k, slot lo s + slot hi s < 2 ^ W := by
738	      intro s hs
739	      rw [hlo_slot s hs, hhi_slot s hs]
740	      have hle := Finset.single_le_sum (f := fun t => slot x t + slot x (t + 2 ^ k))
741	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
742	      omega
743	    obtain ⟨hsum_lt, hsum_slot⟩ := add_lt_of_slot_add_lt hlo_lt hhi_lt hadd_lt
744	    have htot : ∑ s ∈ Finset.range (2 ^ k), slot (lo + hi) s
745	        = ∑ s ∈ Finset.range (2 ^ (k + 1)), slot x s := by
746	      rw [hsplit_sum]
747	      refine Finset.sum_congr rfl fun s hs => ?_
748	      rw [hsum_slot s, hlo_slot s (Finset.mem_range.mp hs), hhi_slot s (Finset.mem_range.mp hs)]
749	    rw [hval, ih (lo + hi) hsum_lt (by rw [htot]; exact hsum), htot]
750	
751	end BaoFour.HTaylor5
752	
753	/-! ## Section 2: Homogeneous Kronecker Monomials & `HPoly5` -/
754	
755	namespace BaoFour.HTaylor5
756	
757	/-- Kronecker base-8 slot index for `(e₀, e₁, e₂, e₃)` (with `e₄ = d - e₀ - e₁ - e₂ - e₃`). -/
758	@[inline] def slotIdx (e0 e1 e2 e3 : Nat) : Nat :=
759	  Nat.add (Nat.mul e0 512) (Nat.add (Nat.mul e1 64) (Nat.add (Nat.mul e2 8) e3))
760	
761	@[inline] def e0Of (s : Nat) : Nat := Nat.mod (Nat.div s 512) 8
762	@[inline] def e1Of (s : Nat) : Nat := Nat.mod (Nat.div s 64) 8
763	@[inline] def e2Of (s : Nat) : Nat := Nat.mod (Nat.div s 8) 8
764	@[inline] def e3Of (s : Nat) : Nat := Nat.mod s 8
765	
766	/-- Predicate characterizing valid degree-`d` slots in `[0, 4096)`. -/
767	def validSlot (d s : Nat) : Prop :=
768	  s < N_SLOTS ∧ e0Of s + e1Of s + e2Of s + e3Of s ≤ d
769	
770	instance (d s : Nat) : Decidable (validSlot d s) := by
771	  unfold validSlot; infer_instance
772	
773	@[inline] def e4Of (d s : Nat) : Nat :=
774	  d - (e0Of s + e1Of s + e2Of s + e3Of s)
775	
776	/-- Exact count `C(d + 4, 4)` of degree-`d` monomials in 5 variables (`d ≤ 7`). -/
777	def N5 : Nat → Nat
778	  | 0 => 1
779	  | 1 => 5
780	  | 2 => 15
781	  | 3 => 35
782	  | 4 => 70
783	  | 5 => 126
784	  | 6 => 210
785	  | 7 => 330
786	  | _ => 0
787	
788	/-- Explicit list of all valid degree-`d` slot indices (exact length `N5 d`). -/
789	def slotList (d : Nat) : List Nat :=
790	  (List.range (d + 1)).flatMap fun e0 =>
791	    (List.range (d + 1 - e0)).flatMap fun e1 =>
792	      (List.range (d + 1 - e0 - e1)).flatMap fun e2 =>
793	        (List.range (d + 1 - e0 - e1 - e2)).map fun e3 =>
794	          slotIdx e0 e1 e2 e3
795	
796	lemma slotIdx_decode {e0 e1 e2 e3 : Nat} (h0 : e0 < 8) (h1 : e1 < 8) (h2 : e2 < 8) (h3 : e3 < 8) :
797	    slotIdx e0 e1 e2 e3 < N_SLOTS ∧
798	    e0Of (slotIdx e0 e1 e2 e3) = e0 ∧
799	    e1Of (slotIdx e0 e1 e2 e3) = e1 ∧
800	    e2Of (slotIdx e0 e1 e2 e3) = e2 ∧
801	    e3Of (slotIdx e0 e1 e2 e3) = e3 := by
802	  set s := e0 * 512 + (e1 * 64 + (e2 * 8 + e3))
803	  have hs_eq : slotIdx e0 e1 e2 e3 = s := rfl
804	  have hd8 : s / 8 = e0 * 64 + (e1 * 8 + e2) := by
805	    have hr : s = e3 + 8 * (e0 * 64 + (e1 * 8 + e2)) := by dsimp [s]; ring
806	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h3, zero_add]
807	  have hm8 : s % 8 = e3 := by
808	    have hr : s = e3 + 8 * (e0 * 64 + (e1 * 8 + e2)) := by dsimp [s]; ring
809	    rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
810	  have hd64 : s / 64 = e0 * 8 + e1 := by
811	    have hr : s = (e2 * 8 + e3) + 64 * (e0 * 8 + e1) := by dsimp [s]; ring
812	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add]
813	  have hd512 : s / 512 = e0 := by
814	    have hr : s = (e1 * 64 + (e2 * 8 + e3)) + 512 * e0 := by dsimp [s]; ring
815	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add]
816	  rw [hs_eq]
817	  simp only [e0Of, e1Of, e2Of, e3Of, N_SLOTS, nat_div_eq, nat_mod_eq, hd512, hd64, hd8, hm8]
818	  refine ⟨by dsimp [s]; omega, Nat.mod_eq_of_lt h0, ?_, ?_, trivial⟩
819	  · have : e0 * 8 + e1 = e1 + 8 * e0 := by ring
820	    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
821	  · have : e0 * 64 + (e1 * 8 + e2) = e2 + 8 * (e0 * 8 + e1) := by ring
822	    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
823	
824	lemma slot_reconstruct {s : Nat} (hs : s < N_SLOTS) :
825	    slotIdx (e0Of s) (e1Of s) (e2Of s) (e3Of s) = s := by
826	  have h1 : s = 8 * (s / 8) + s % 8 := (Nat.div_add_mod s 8).symm
827	  have h2 : s / 8 = 8 * (s / 64) + (s / 8) % 8 := by
828	    have : s / 64 = (s / 8) / 8 := by rw [Nat.div_div_eq_div_mul]
829	    rw [this]; exact (Nat.div_add_mod (s / 8) 8).symm
830	  have h3 : s / 64 = 8 * (s / 512) + (s / 64) % 8 := by
831	    have : s / 512 = (s / 64) / 8 := by rw [Nat.div_div_eq_div_mul]
832	    rw [this]; exact (Nat.div_add_mod (s / 64) 8).symm
833	  have h4 : s / 512 < 8 := by unfold N_SLOTS at hs; omega
834	  have h5 : (s / 512) % 8 = s / 512 := Nat.mod_eq_of_lt h4
835	  simp only [slotIdx, e0Of, e1Of, e2Of, e3Of, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, h5]
836	  linarith
837	
838	lemma mem_slotList_iff {d s : Nat} (hd : d ≤ 7) : s ∈ slotList d ↔ validSlot d s := by
839	  simp only [slotList, List.mem_flatMap, List.mem_map, List.mem_range]
840	  constructor
841	  · rintro ⟨e0, h0, e1, h1, e2, h2, e3, h3, rfl⟩
842	    obtain ⟨hlt, d0, d1e, d2e, d3e⟩ :=
843	      slotIdx_decode (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
844	        (by omega) (by omega) (by omega) (by omega)
845	    exact ⟨hlt, by rw [d0, d1e, d2e, d3e]; omega⟩
846	  · rintro ⟨hlt, hsum⟩
847	    refine ⟨e0Of s, by omega, e1Of s, by omega, e2Of s, by omega, e3Of s, by omega, ?_⟩
848	    exact slot_reconstruct hlt
849	
850	/-- Monomial `x₀^e₀ x₁^e₁ x₂^e₂ x₃^e₃ x₄^e₄` corresponding to degree `d` and slot `s`. -/
851	def monom (d s : Nat) (x : Fin 5 → ℝ) : ℝ :=
852	  (x 0) ^ e0Of s * (x 1) ^ e1Of s * (x 2) ^ e2Of s * (x 3) ^ e3Of s * (x 4) ^ e4Of d s
853	
854	lemma validSlot_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
855	    (hi : validSlot d1 i) (hj : validSlot d2 j) :
856	    validSlot (d1 + d2) (i + j) ∧
857	    e0Of (i + j) = e0Of i + e0Of j ∧
858	    e1Of (i + j) = e1Of i + e1Of j ∧
859	    e2Of (i + j) = e2Of i + e2Of j ∧
860	    e3Of (i + j) = e3Of i + e3Of j ∧
861	    e4Of (d1 + d2) (i + j) = e4Of d1 i + e4Of d2 j := by
862	  rcases hi with ⟨hi_lt, hi_sum⟩
863	  rcases hj with ⟨hj_lt, hj_sum⟩
864	  have he0 : e0Of i + e0Of j < 8 := by omega
865	  have he1 : e1Of i + e1Of j < 8 := by omega
866	  have he2 : e2Of i + e2Of j < 8 := by omega
867	  have he3 : e3Of i + e3Of j < 8 := by omega
868	  have hrec : i + j = slotIdx (e0Of i + e0Of j) (e1Of i + e1Of j)
869	      (e2Of i + e2Of j) (e3Of i + e3Of j) := by
870	    have ri := slot_reconstruct hi_lt
871	    have rj := slot_reconstruct hj_lt
872	    simp only [slotIdx, nat_add_eq, nat_mul_eq] at ri rj ⊢
873	    linarith
874	  obtain ⟨hlt, d0, d1e, d2e, d3e⟩ := slotIdx_decode he0 he1 he2 he3
875	  rw [← hrec] at hlt d0 d1e d2e d3e
876	  refine ⟨⟨hlt, by omega⟩, d0, d1e, d2e, d3e, ?_⟩
877	  simp only [e4Of, d0, d1e, d2e, d3e]; omega
878	
879	lemma monom_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
880	    (hi : validSlot d1 i) (hj : validSlot d2 j) (x : Fin 5 → ℝ) :
881	    monom (d1 + d2) (i + j) x = monom d1 i x * monom d2 j x := by
882	  obtain ⟨_, h0, h1, h2, h3, h4⟩ := validSlot_add hd hi hj
883	  simp only [monom, h0, h1, h2, h3, h4, pow_add]
884	  ring
885	
886	/-- `L∞` norm on `ℝ^5`. -/
887	def normInf (x : Fin 5 → ℝ) : ℝ :=
888	  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i => |x i|)
889	
890	lemma abs_le_normInf (x : Fin 5 → ℝ) (i : Fin 5) : |x i| ≤ normInf x :=
891	  Finset.le_sup' (f := fun i => |x i|) (Finset.mem_univ i)
892	
893	lemma normInf_nonneg (x : Fin 5 → ℝ) : 0 ≤ normInf x :=
894	  le_trans (abs_nonneg (x 0)) (abs_le_normInf x 0)
895	
896	lemma normInf_le_iff {x : Fin 5 → ℝ} {r : ℝ} :
897	    normInf x ≤ r ↔ ∀ i, |x i| ≤ r := by
898	  constructor
899	  · intro h i; exact le_trans (abs_le_normInf x i) h
900	  · intro h; exact Finset.sup'_le _ _ (fun i _ => h i)
901	
902	lemma normInf_pos_of_ne_zero {x : Fin 5 → ℝ} (hx : ∃ i, x i ≠ 0) : 0 < normInf x := by
903	  rcases hx with ⟨i, hi⟩
904	  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_normInf x i)
905	
906	lemma abs_monom_le {d s : Nat} (hs : validSlot d s) (x : Fin 5 → ℝ) :
907	    |monom d s x| ≤ (normInf x) ^ d := by
908	  have hsum : e0Of s + e1Of s + e2Of s + e3Of s + e4Of d s = d := by
909	    have := hs.2; simp only [e4Of]; omega
910	  simp only [monom, abs_mul, abs_pow]
911	  have h0 : |x 0| ^ e0Of s ≤ (normInf x) ^ e0Of s :=
912	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 0) _
913	  have h1 : |x 1| ^ e1Of s ≤ (normInf x) ^ e1Of s :=
914	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 1) _
915	  have h2 : |x 2| ^ e2Of s ≤ (normInf x) ^ e2Of s :=
916	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 2) _
917	  have h3 : |x 3| ^ e3Of s ≤ (normInf x) ^ e3Of s :=
918	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 3) _
919	  have h4 : |x 4| ^ e4Of d s ≤ (normInf x) ^ e4Of d s :=
920	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 4) _
921	  have hnn : 0 ≤ normInf x := normInf_nonneg x
922	  calc |x 0| ^ e0Of s * |x 1| ^ e1Of s * |x 2| ^ e2Of s * |x 3| ^ e3Of s * |x 4| ^ e4Of d s
923	      ≤ (normInf x) ^ e0Of s * (normInf x) ^ e1Of s * (normInf x) ^ e2Of s *
924	        (normInf x) ^ e3Of s * (normInf x) ^ e4Of d s := by
925	          gcongr
926	    _ = (normInf x) ^ (e0Of s + e1Of s + e2Of s + e3Of s + e4Of d s) := by
927	          simp only [pow_add]
928	    _ = (normInf x) ^ d := by rw [hsum]
929	
930	private lemma slotList_length_le : ∀ d : Fin 8, (slotList d.val).length ≤ N5 d.val := by
931	  have hlen : ∀ d, (slotList d).length =
932	      ((List.range (d + 1)).map fun e0 =>
933	        ((List.range (d + 1 - e0)).map fun e1 =>
934	          ((List.range (d + 1 - e0 - e1)).map fun e2 =>
935	            d + 1 - e0 - e1 - e2).sum).sum).sum := by
936	    intro d
937	    simp only [slotList, List.length_flatMap, List.length_map, List.length_range]
938	  intro d
939	  rw [hlen d.val]
940	  fin_cases d <;> decide +kernel
941	
942	lemma card_validSlot_le (d : Fin 8) :
943	    ((Finset.range N_SLOTS).filter (fun s => validSlot d.val s)).card ≤ N5 d.val := by
944	  have hsub : (Finset.range N_SLOTS).filter (fun s => validSlot d.val s) ⊆ (slotList d.val).toFinset := by
945	    intro s hs
946	    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hs ⊢
947	    exact (mem_slotList_iff (by omega)).mpr hs.2
948	  exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (slotList_length_le d))
949	
950	/-- Exact degree-0..7 array stored as 8 unboxed `Nat` fields for zero-closure kernel speed. -/
951	structure Deg8 where
952	  d0 : Nat
953	  d1 : Nat
954	  d2 : Nat
955	  d3 : Nat
956	  d4 : Nat
957	  d5 : Nat
958	  d6 : Nat
959	  d7 : Nat
960	
961	@[inline] def Deg8.get (v : Deg8) : Fin 8 → Nat
962	  | ⟨0, _⟩ => v.d0
963	  | ⟨1, _⟩ => v.d1
964	  | ⟨2, _⟩ => v.d2
965	  | ⟨3, _⟩ => v.d3
966	  | ⟨4, _⟩ => v.d4
967	  | ⟨5, _⟩ => v.d5
968	  | ⟨6, _⟩ => v.d6
969	  | ⟨7, _⟩ => v.d7
970	
971	def Deg8.zero : Deg8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
972	
973	@[inline] def Deg8.add (a b : Deg8) : Deg8 :=
974	  ⟨Nat.add a.d0 b.d0, Nat.add a.d1 b.d1, Nat.add a.d2 b.d2, Nat.add a.d3 b.d3,
975	   Nat.add a.d4 b.d4, Nat.add a.d5 b.d5, Nat.add a.d6 b.d6, Nat.add a.d7 b.d7⟩
976	
977	@[inline] def Deg8.scaleNat (k : Nat) (a : Deg8) : Deg8 :=
978	  ⟨Nat.mul k a.d0, Nat.mul k a.d1, Nat.mul k a.d2, Nat.mul k a.d3,
979	   Nat.mul k a.d4, Nat.mul k a.d5, Nat.mul k a.d6, Nat.mul k a.d7⟩
980	
981	@[inline] def Deg8.allLe (a : Deg8) (lim : Nat) : Bool :=
982	  Nat.ble a.d0 lim && Nat.ble a.d1 lim && Nat.ble a.d2 lim && Nat.ble a.d3 lim &&
983	  Nat.ble a.d4 lim && Nat.ble a.d5 lim && Nat.ble a.d6 lim && Nat.ble a.d7 lim
984	
985	lemma Deg8.get_add (a b : Deg8) (d : Fin 8) : (a.add b).get d = a.get d + b.get d := by
986	  fin_cases d <;> rfl
987	
988	lemma Deg8.get_scaleNat (k : Nat) (a : Deg8) (d : Fin 8) :
989	    (a.scaleNat k).get d = k * a.get d := by
990	  fin_cases d <;> rfl
991	
992	lemma Deg8.allLe_iff {a : Deg8} {lim : Nat} :
993	    a.allLe lim = true ↔ ∀ d : Fin 8, a.get d ≤ lim := by
994	  constructor
995	  · intro h d
996	    simp only [Deg8.allLe, Bool.and_eq_true, Nat.ble_eq] at h
997	    fin_cases d <;> simp only [Deg8.get] <;> tauto
998	  · intro h
999	    simp only [Deg8.allLe, Bool.and_eq_true, Nat.ble_eq]
1000	    refine ⟨⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩, h 7⟩
1001	
1002	/-- Degree-≤7 polynomial in 5 variables, stored as 8 packed homogeneous SWAR `(pos, neg)` pairs. -/
1003	structure HPoly5 where
1004	  p0 : Nat
1005	  n0 : Nat
1006	  p1 : Nat
1007	  n1 : Nat
1008	  p2 : Nat
1009	  n2 : Nat
1010	  p3 : Nat
1011	  n3 : Nat
1012	  p4 : Nat
1013	  n4 : Nat
1014	  p5 : Nat
1015	  n5 : Nat
1016	  p6 : Nat
1017	  n6 : Nat
1018	  p7 : Nat
1019	  n7 : Nat
1020	
1021	@[inline] def HPoly5.pos (h : HPoly5) : Fin 8 → Nat
1022	  | ⟨0, _⟩ => h.p0
1023	  | ⟨1, _⟩ => h.p1
1024	  | ⟨2, _⟩ => h.p2
1025	  | ⟨3, _⟩ => h.p3
1026	  | ⟨4, _⟩ => h.p4
1027	  | ⟨5, _⟩ => h.p5
1028	  | ⟨6, _⟩ => h.p6
1029	  | ⟨7, _⟩ => h.p7
1030	
1031	@[inline] def HPoly5.neg (h : HPoly5) : Fin 8 → Nat
1032	  | ⟨0, _⟩ => h.n0
1033	  | ⟨1, _⟩ => h.n1
1034	  | ⟨2, _⟩ => h.n2
1035	  | ⟨3, _⟩ => h.n3
1036	  | ⟨4, _⟩ => h.n4
1037	  | ⟨5, _⟩ => h.n5
1038	  | ⟨6, _⟩ => h.n6
1039	  | ⟨7, _⟩ => h.n7
1040	
1041	/-- Support and L1-norm validity invariant for a packed `HPoly5`. -/
1042	structure HPoly5.Valid (h : HPoly5) (m : Deg8) : Prop where
1043	  pos_lt : ∀ d : Fin 8, h.pos d < 2 ^ (N_SLOTS * W)
1044	  neg_lt : ∀ d : Fin 8, h.neg d < 2 ^ (N_SLOTS * W)
1045	  pos_supp : ∀ (d : Fin 8) (s : Nat), slot (h.pos d) s ≠ 0 → validSlot d.val s
1046	  neg_supp : ∀ (d : Fin 8) (s : Nat), slot (h.neg d) s ≠ 0 → validSlot d.val s
1047	  l1_le : ∀ d : Fin 8,
1048	    (∑ s ∈ Finset.range N_SLOTS, (slot (h.pos d) s + slot (h.neg d) s)) ≤ m.get d
1049	  m_le : ∀ d : Fin 8, m.get d ≤ M_LIMIT
1050	
1051	lemma HPoly5.Valid.slot_pos_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
1052	    (d : Fin 8) (s : Nat) (hs : s < N_SLOTS) : slot (h.pos d) s < 2 ^ W1 := by
1053	  have h1 : slot (h.pos d) s ≤ ∑ t ∈ Finset.range N_SLOTS, (slot (h.pos d) t + slot (h.neg d) t) :=
1054	    le_trans (Nat.le_add_right _ _)
1055	      (Finset.single_le_sum (f := fun t => slot (h.pos d) t + slot (h.neg d) t)
1056	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1057	  have h2 := le_trans h1 (le_trans (hv.l1_le d) (hv.m_le d))
1058	  have h3 : M_LIMIT < 2 ^ W1 := by
1059	    rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1060	  exact lt_of_le_of_lt h2 h3
1061	
1062	lemma HPoly5.Valid.slot_neg_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
1063	    (d : Fin 8) (s : Nat) (hs : s < N_SLOTS) : slot (h.neg d) s < 2 ^ W1 := by
1064	  have h1 : slot (h.neg d) s ≤ ∑ t ∈ Finset.range N_SLOTS, (slot (h.pos d) t + slot (h.neg d) t) :=
1065	    le_trans (Nat.le_add_left _ _)
1066	      (Finset.single_le_sum (f := fun t => slot (h.pos d) t + slot (h.neg d) t)
1067	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1068	  have h2 := le_trans h1 (le_trans (hv.l1_le d) (hv.m_le d))
1069	  have h3 : M_LIMIT < 2 ^ W1 := by
1070	    rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1071	  exact lt_of_le_of_lt h2 h3
1072	
1073	end BaoFour.HTaylor5
1074	
1075	/-! ## Section 3: `HTaylor5` Operations & Algebraic Soundness -/
1076	
1077	namespace BaoFour.HTaylor5
1078	
1079	/-- Ceiling multiplication in scale `2^64`: `⌈a * b / 2^64⌉`. -/
1080	@[inline] def mulCeilS (a b : Nat) : Nat :=
1081	  Nat.shiftRight (Nat.add (Nat.mul a b) (Nat.sub SCALE 1)) B_SHIFT
1082	
1083	/-- Ceiling integer division `⌈a / b⌉` (valid for `b > 0`). -/
1084	@[inline] def divCeil (a b : Nat) : Nat :=
1085	  Nat.div (Nat.add a (Nat.sub b 1)) b
1086	
1087	/-- Rigorous upper bound on `r^k` in scale `2^64`. -/
1088	def rPowS (r : Nat) : Nat → Nat
1089	  | 0 => SCALE
1090	  | k + 1 => mulCeilS (rPowS r k) r
1091	
1092	lemma mulCeilS_spec (a b : Nat) :
1093	    ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) ≤ (mulCeilS a b : ℝ) / S_REAL := by
1094	  have hS : (0 : ℝ) < S_REAL := S_REAL_pos
1095	  have hnat : a * b ≤ mulCeilS a b * SCALE := by
1096	    simp only [mulCeilS, nat_shr_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, SCALE_eq, B_SHIFT]
1097	    set q := 2 ^ 64
1098	    have hpos : 0 < q := Nat.two_pow_pos 64
1099	    have hdm := Nat.div_add_mod (a * b + (q - 1)) q
1100	    have hml := Nat.mod_lt (a * b + (q - 1)) hpos
1101	    have hmul : q * ((a * b + (q - 1)) / q) = ((a * b + (q - 1)) / q) * q := mul_comm _ _
1102	    omega
1103	  have hreal : (a : ℝ) * (b : ℝ) ≤ (mulCeilS a b : ℝ) * S_REAL := by
1104	    rw [← cast_SCALE]; exact_mod_cast hnat
1105	  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
1106	  nlinarith
1107	
1108	lemma divCeil_spec {a b : Nat} (hb : 0 < b) :
1109	    (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
1110	  have hnat : a ≤ divCeil a b * b := by
1111	    simp only [divCeil, nat_div_eq, nat_add_eq, nat_sub_eq]
1112	    have hdm := Nat.div_add_mod (a + (b - 1)) b
1113	    have hml := Nat.mod_lt (a + (b - 1)) hb
1114	    have hmul : b * ((a + (b - 1)) / b) = ((a + (b - 1)) / b) * b := mul_comm _ _
1115	    omega
1116	  have hreal : (a : ℝ) ≤ (divCeil a b : ℝ) * (b : ℝ) := by exact_mod_cast hnat
1117	  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
1118	  rwa [div_le_iff₀ hb']
1119	
1120	lemma rPowS_spec {r : Nat} {r_real : ℝ} (h0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL) :
1121	    ∀ k : Nat, r_real ^ k ≤ (rPowS r k : ℝ) / S_REAL := by
1122	  intro k
1123	  induction k with
1124	  | zero =>
1125	    rw [pow_zero, rPowS, cast_SCALE, div_self (ne_of_gt S_REAL_pos)]
1126	  | succ k ih =>
1127	    rw [pow_succ, rPowS]
1128	    calc r_real ^ k * r_real
1129	        ≤ ((rPowS r k : ℝ) / S_REAL) * ((r : ℝ) / S_REAL) :=
1130	          mul_le_mul ih hr h0 (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
1131	      _ ≤ (mulCeilS (rPowS r k) r : ℝ) / S_REAL := mulCeilS_spec _ _
1132	
1133	/-- If `x < 2^(2 * N_SLOTS * W)` and all slots `s ≥ N_SLOTS` vanish, then `x < 2^(N_SLOTS * W)`. -/
1134	lemma lt_of_slot_eq_zero_ge {x : Nat} (hx : x < 2 ^ ((2 * N_SLOTS) * W))
1135	    (h0 : ∀ s, N_SLOTS ≤ s → slot x s = 0) : x < 2 ^ (N_SLOTS * W) := by
1136	  have heq : x = ∑ s ∈ Finset.range N_SLOTS, slot x s * (2 ^ W) ^ s := by
1137	    conv_lhs => rw [← sum_slot_eq (2 * N_SLOTS) x hx]
1138	    rw [two_mul, Finset.sum_range_add]
1139	    have htail : ∑ s ∈ Finset.range N_SLOTS, slot x (N_SLOTS + s) * (2 ^ W) ^ (N_SLOTS + s) = 0 :=
1140	      Finset.sum_eq_zero fun s _ => by rw [h0 (N_SLOTS + s) (Nat.le_add_right _ _), zero_mul]
1141	    rw [htail, add_zero]
1142	  rw [heq]
1143	  exact (slot_sum_base_lt N_SLOTS (slot x) (fun s _ => slot_lt x s)).1
1144	
1145	/-- Packed `(pos, neg)` multiplication of two homogeneous components. -/
1146	@[inline] def mulPair (ap an bp bn : Nat) : Nat × Nat :=
1147	  (Nat.add (Nat.mul ap bp) (Nat.mul an bn),
1148	   Nat.add (Nat.mul ap bn) (Nat.mul an bp))
1149	
1150	@[inline] def addPair (a b : Nat × Nat) : Nat × Nat :=
1151	  (Nat.add a.1 b.1, Nat.add a.2 b.2)
1152	
1153	/-- Helper: fiberwise diagonal sum over `range n ×ˢ range n` when all nonzero products have `i + j < n`. -/
1154	private lemma sum_product_diag (n : Nat) (f g : Nat → Nat)
1155	    (hdiag : ∀ i j, f i ≠ 0 → g j ≠ 0 → i + j < n) :
1156	    (∑ s ∈ Finset.range n, ∑ i ∈ Finset.range (s + 1), f i * g (s - i)) =
1157	    (∑ i ∈ Finset.range n, f i) * (∑ j ∈ Finset.range n, g j) := by
1158	  rw [Finset.sum_mul]
1159	  simp_rw [Finset.mul_sum]
1160	  rw [← Finset.sum_product']
1161	  symm
1162	  have hsub : ∑ p ∈ Finset.range n ×ˢ Finset.range n, f p.1 * g p.2 =
1163	      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
1164	        f p.1 * g p.2 := by
1165	    symm
1166	    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
1167	    by_cases h1 : f p.1 = 0
1168	    · simp [h1]
1169	    · by_cases h2 : g p.2 = 0
1170	      · simp [h2]
1171	      · exact absurd (Finset.mem_filter.mpr ⟨hp, hdiag p.1 p.2 h1 h2⟩) hnp
1172	  rw [hsub]
1173	  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Nat × Nat => p.1 + p.2)
1174	    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
1175	  refine Finset.sum_congr rfl fun s hs => ?_
1176	  have hs_lt : s < n := Finset.mem_range.mp hs
1177	  symm
1178	  refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
1179	  · intro i hi
1180	    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
1181	    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
1182	    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
1183	  · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
1184	  · intro p hp
1185	    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
1186	    refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
1187	    exact Prod.ext rfl (by omega)
1188	  · intro i _; rfl
1189	
1190	/-- Helper: if `x` is valid on degree `d1` and `y` on `d2` (`d1 + d2 ≤ 7`) with L1 product `< 2^W`,
1191	    their `Nat` product `x * y` stays `< 2^(N_SLOTS * W)`, is supported on `validSlot (d1 + d2)`,
1192	    has exact convolution slots, and has L1 sum equal to the product of L1 sums. -/
1193	lemma mulNat_homog_spec {d1 d2 x y : Nat} (hd : d1 + d2 ≤ 7)
1194	    (hx_lt : x < 2 ^ (N_SLOTS * W)) (hy_lt : y < 2 ^ (N_SLOTS * W))
1195	    (hx_supp : ∀ s, slot x s ≠ 0 → validSlot d1 s)
1196	    (hy_supp : ∀ s, slot y s ≠ 0 → validSlot d2 s)
1197	    (hsum : (∑ i ∈ Finset.range N_SLOTS, slot x i) *
1198	            (∑ j ∈ Finset.range N_SLOTS, slot y j) < 2 ^ W) :
1199	    x * y < 2 ^ (N_SLOTS * W) ∧
1200	    (∀ s, slot (x * y) s ≠ 0 → validSlot (d1 + d2) s) ∧
1201	    (∀ s, slot (x * y) s = ∑ i ∈ Finset.range (s + 1), slot x i * slot y (s - i)) ∧
1202	    (∑ s ∈ Finset.range N_SLOTS, slot (x * y) s) =
1203	      (∑ i ∈ Finset.range N_SLOTS, slot x i) * (∑ j ∈ Finset.range N_SLOTS, slot y j) := by
1204	  obtain ⟨h2lt, hconv⟩ := slot_mul_of_sum_lt hx_lt hy_lt hsum
1205	  have hsupp : ∀ s, slot (x * y) s ≠ 0 → validSlot (d1 + d2) s := by
1206	    intro s hs
1207	    rw [hconv s] at hs
1208	    obtain ⟨i, hi_mem, hi_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
1209	    have hx_i : slot x i ≠ 0 := left_ne_zero_of_mul hi_nz
1210	    have hy_j : slot y (s - i) ≠ 0 := right_ne_zero_of_mul hi_nz
1211	    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
1212	    have hv := (validSlot_add hd (hx_supp i hx_i) (hy_supp (s - i) hy_j)).1
1213	    rwa [Nat.add_sub_of_le hi_le] at hv
1214	  have h1lt : x * y < 2 ^ (N_SLOTS * W) := by
1215	    refine lt_of_slot_eq_zero_ge h2lt fun s hs => ?_
1216	    by_contra hne
1217	    have hv := hsupp s hne
1218	    have := hv.1
1219	    omega
1220	  have hl1 : (∑ s ∈ Finset.range N_SLOTS, slot (x * y) s) =
1221	      (∑ i ∈ Finset.range N_SLOTS, slot x i) * (∑ j ∈ Finset.range N_SLOTS, slot y j) := by
1222	    simp_rw [hconv]
1223	    exact sum_product_diag N_SLOTS (slot x) (slot y) fun i j hi hj =>
1224	      (validSlot_add hd (hx_supp i hi) (hy_supp j hj)).1.1
1225	  exact ⟨h1lt, hsupp, hconv, hl1⟩
1226	
1227	/-- Specification of `mulPair` on two homogeneous degree components with `d1 + d2 ≤ 7`. -/
1228	lemma mulPair_spec {d1 d2 ap an bp bn m1 m2 : Nat} (hd : d1 + d2 ≤ 7)
1229	    (hap_lt : ap < 2 ^ (N_SLOTS * W)) (han_lt : an < 2 ^ (N_SLOTS * W))
1230	    (hbp_lt : bp < 2 ^ (N_SLOTS * W)) (hbn_lt : bn < 2 ^ (N_SLOTS * W))
1231	    (hap_s : ∀ s, slot ap s ≠ 0 → validSlot d1 s)
1232	    (han_s : ∀ s, slot an s ≠ 0 → validSlot d1 s)
1233	    (hbp_s : ∀ s, slot bp s ≠ 0 → validSlot d2 s)
1234	    (hbn_s : ∀ s, slot bn s ≠ 0 → validSlot d2 s)
1235	    (hm1 : (∑ s ∈ Finset.range N_SLOTS, (slot ap s + slot an s)) ≤ m1)
1236	    (hm2 : (∑ s ∈ Finset.range N_SLOTS, (slot bp s + slot bn s)) ≤ m2)
1237	    (hprod : m1 * m2 < 2 ^ W) :
1238	    (mulPair ap an bp bn).1 < 2 ^ (N_SLOTS * W) ∧
1239	    (mulPair ap an bp bn).2 < 2 ^ (N_SLOTS * W) ∧
1240	    (∀ s, slot (mulPair ap an bp bn).1 s ≠ 0 → validSlot (d1 + d2) s) ∧
1241	    (∀ s, slot (mulPair ap an bp bn).2 s ≠ 0 → validSlot (d1 + d2) s) ∧
1242	    (∑ s ∈ Finset.range N_SLOTS,
1243	      (slot (mulPair ap an bp bn).1 s + slot (mulPair ap an bp bn).2 s)) ≤ m1 * m2 ∧
1244	    (∀ s, ((slot (mulPair ap an bp bn).1 s : ℝ) - (slot (mulPair ap an bp bn).2 s : ℝ)) =
1245	      ∑ i ∈ Finset.range (s + 1),
1246	        ((slot ap i : ℝ) - (slot an i : ℝ)) *
1247	        ((slot bp (s - i) : ℝ) - (slot bn (s - i) : ℝ))) := by
1248	  set Sap := ∑ i ∈ Finset.range N_SLOTS, slot ap i
1249	  set San := ∑ i ∈ Finset.range N_SLOTS, slot an i
1250	  set Sbp := ∑ j ∈ Finset.range N_SLOTS, slot bp j
1251	  set Sbn := ∑ j ∈ Finset.range N_SLOTS, slot bn j
1252	  have h1 : Sap + San ≤ m1 := by
1253	    dsimp only [Sap, San]; rw [← Finset.sum_add_distrib]; exact hm1
1254	  have h2 : Sbp + Sbn ≤ m2 := by
1255	    dsimp only [Sbp, Sbn]; rw [← Finset.sum_add_distrib]; exact hm2
1256	  have hpp := mulNat_homog_spec hd hap_lt hbp_lt hap_s hbp_s
1257	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) h1) (le_trans (Nat.le_add_right _ _) h2)) hprod)
1258	  have hnn := mulNat_homog_spec hd han_lt hbn_lt han_s hbn_s
1259	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_left _ _) h1) (le_trans (Nat.le_add_left _ _) h2)) hprod)
1260	  have hpn := mulNat_homog_spec hd hap_lt hbn_lt hap_s hbn_s
1261	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) h1) (le_trans (Nat.le_add_left _ _) h2)) hprod)
1262	  have hnp := mulNat_homog_spec hd han_lt hbp_lt han_s hbp_s
1263	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_left _ _) h1) (le_trans (Nat.le_add_right _ _) h2)) hprod)
1264	  have hbound_pos : ∀ s < N_SLOTS, slot (ap * bp) s + slot (an * bn) s < 2 ^ W := by
1265	    intro s hs
1266	    have ha : slot (ap * bp) s ≤ Sap * Sbp := by
1267	      rw [← hpp.2.2.2]
1268	      exact Finset.single_le_sum (f := slot (ap * bp)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1269	    have hb : slot (an * bn) s ≤ San * Sbn := by
1270	      rw [← hnn.2.2.2]
1271	      exact Finset.single_le_sum (f := slot (an * bn)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1272	    calc slot (ap * bp) s + slot (an * bn) s
1273	        ≤ Sap * Sbp + San * Sbn := Nat.add_le_add ha hb
1274	      _ ≤ (Sap + San) * (Sbp + Sbn) := by nlinarith
1275	      _ ≤ m1 * m2 := Nat.mul_le_mul h1 h2
1276	      _ < 2 ^ W := hprod
1277	  have hbound_neg : ∀ s < N_SLOTS, slot (ap * bn) s + slot (an * bp) s < 2 ^ W := by
1278	    intro s hs
1279	    have ha : slot (ap * bn) s ≤ Sap * Sbn := by
1280	      rw [← hpn.2.2.2]
1281	      exact Finset.single_le_sum (f := slot (ap * bn)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1282	    have hb : slot (an * bp) s ≤ San * Sbp := by
1283	      rw [← hnp.2.2.2]
1284	      exact Finset.single_le_sum (f := slot (an * bp)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1285	    calc slot (ap * bn) s + slot (an * bp) s
1286	        ≤ Sap * Sbn + San * Sbp := Nat.add_le_add ha hb
1287	      _ ≤ (Sap + San) * (Sbp + Sbn) := by nlinarith
1288	      _ ≤ m1 * m2 := Nat.mul_le_mul h1 h2
1289	      _ < 2 ^ W := hprod
1290	  have hadd_p := add_lt_of_slot_add_lt hpp.1 hnn.1 hbound_pos
1291	  have hadd_n := add_lt_of_slot_add_lt hpn.1 hnp.1 hbound_neg
1292	  simp only [mulPair, nat_add_eq, nat_mul_eq]
1293	  refine ⟨hadd_p.1, hadd_n.1, ?_, ?_, ?_, ?_⟩
1294	  · intro s hs
1295	    rw [hadd_p.2 s] at hs
1296	    by_cases h0 : slot (ap * bp) s = 0
1297	    · rw [h0, zero_add] at hs; exact hnn.2.1 s hs
1298	    · exact hpp.2.1 s h0
1299	  · intro s hs
1300	    rw [hadd_n.2 s] at hs
1301	    by_cases h0 : slot (ap * bn) s = 0
1302	    · rw [h0, zero_add] at hs; exact hnp.2.1 s hs
1303	    · exact hpn.2.1 s h0
1304	  · simp_rw [hadd_p.2, hadd_n.2]
1305	    have hsplit : ∑ s ∈ Finset.range N_SLOTS,
1306	        (slot (ap * bp) s + slot (an * bn) s + (slot (ap * bn) s + slot (an * bp) s))
1307	        = (∑ s ∈ Finset.range N_SLOTS, slot (ap * bp) s) +
1308	          (∑ s ∈ Finset.range N_SLOTS, slot (an * bn) s) +
1309	          ((∑ s ∈ Finset.range N_SLOTS, slot (ap * bn) s) +
1310	           (∑ s ∈ Finset.range N_SLOTS, slot (an * bp) s)) := by
1311	      simp only [Finset.sum_add_distrib]
1312	    rw [hsplit, hpp.2.2.2, hnn.2.2.2, hpn.2.2.2, hnp.2.2.2]
1313	    have heq : Sap * Sbp + San * Sbn + (Sap * Sbn + San * Sbp) = (Sap + San) * (Sbp + Sbn) := by ring
1314	    change Sap * Sbp + San * Sbn + (Sap * Sbn + San * Sbp) ≤ m1 * m2
1315	    rw [heq]; exact Nat.mul_le_mul h1 h2
1316	  · intro s
1317	    rw [hadd_p.2 s, hadd_n.2 s, hpp.2.2.1 s, hnn.2.2.1 s, hpn.2.2.1 s, hnp.2.2.1 s]
1318	    push_cast
1319	    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
1320	    refine Finset.sum_congr rfl fun i _ => by ring
1321	
1322	/-- Specification of `addPair` on two accumulated homogeneous pairs. -/
1323	lemma addPair_spec {d p1 n1 p2 n2 L1 L2 : Nat}
1324	    (hp1 : p1 < 2 ^ (N_SLOTS * W)) (hn1 : n1 < 2 ^ (N_SLOTS * W))
1325	    (hp2 : p2 < 2 ^ (N_SLOTS * W)) (hn2 : n2 < 2 ^ (N_SLOTS * W))
1326	    (hp1_s : ∀ s, slot p1 s ≠ 0 → validSlot d s)
1327	    (hn1_s : ∀ s, slot n1 s ≠ 0 → validSlot d s)
1328	    (hp2_s : ∀ s, slot p2 s ≠ 0 → validSlot d s)
1329	    (hn2_s : ∀ s, slot n2 s ≠ 0 → validSlot d s)
1330	    (hl1 : (∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot n1 s)) ≤ L1)
1331	    (hl2 : (∑ s ∈ Finset.range N_SLOTS, (slot p2 s + slot n2 s)) ≤ L2)
1332	    (hsum : L1 + L2 < 2 ^ W) :
1333	    (addPair (p1, n1) (p2, n2)).1 < 2 ^ (N_SLOTS * W) ∧
1334	    (addPair (p1, n1) (p2, n2)).2 < 2 ^ (N_SLOTS * W) ∧
1335	    (∀ s, slot (addPair (p1, n1) (p2, n2)).1 s ≠ 0 → validSlot d s) ∧
1336	    (∀ s, slot (addPair (p1, n1) (p2, n2)).2 s ≠ 0 → validSlot d s) ∧
1337	    (∑ s ∈ Finset.range N_SLOTS,
1338	      (slot (addPair (p1, n1) (p2, n2)).1 s + slot (addPair (p1, n1) (p2, n2)).2 s)) ≤ L1 + L2 ∧
1339	    (∀ s, ((slot (addPair (p1, n1) (p2, n2)).1 s : ℝ) - (slot (addPair (p1, n1) (p2, n2)).2 s : ℝ)) =
1340	      ((slot p1 s : ℝ) - (slot n1 s : ℝ)) + ((slot p2 s : ℝ) - (slot n2 s : ℝ))) := by
1341	  have hbp : ∀ s < N_SLOTS, slot p1 s + slot p2 s < 2 ^ W := by
1342	    intro s hs
1343	    have h1 := le_trans (Nat.le_add_right _ _)
1344	      (Finset.single_le_sum (f := fun t => slot p1 t + slot n1 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1345	    have h2 := le_trans (Nat.le_add_right _ _)
1346	      (Finset.single_le_sum (f := fun t => slot p2 t + slot n2 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1347	    omega
1348	  have hbn : ∀ s < N_SLOTS, slot n1 s + slot n2 s < 2 ^ W := by
1349	    intro s hs
1350	    have h1 := le_trans (Nat.le_add_left _ _)
1351	      (Finset.single_le_sum (f := fun t => slot p1 t + slot n1 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1352	    have h2 := le_trans (Nat.le_add_left _ _)
1353	      (Finset.single_le_sum (f := fun t => slot p2 t + slot n2 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1354	    omega
1355	  have hap := add_lt_of_slot_add_lt hp1 hp2 hbp
1356	  have han := add_lt_of_slot_add_lt hn1 hn2 hbn
1357	  simp only [addPair, nat_add_eq]
1358	  refine ⟨hap.1, han.1, ?_, ?_, ?_, ?_⟩
1359	  · intro s hs; rw [hap.2 s] at hs
1360	    by_cases h0 : slot p1 s = 0
1361	    · rw [h0, zero_add] at hs; exact hp2_s s hs
1362	    · exact hp1_s s h0
1363	  · intro s hs; rw [han.2 s] at hs
1364	    by_cases h0 : slot n1 s = 0
1365	    · rw [h0, zero_add] at hs; exact hn2_s s hs
1366	    · exact hn1_s s h0
1367	  · simp_rw [hap.2, han.2]
1368	    have hre : ∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot p2 s + (slot n1 s + slot n2 s))
1369	        = (∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot n1 s)) +
1370	          (∑ s ∈ Finset.range N_SLOTS, (slot p2 s + slot n2 s)) := by
1371	      rw [← Finset.sum_add_distrib]
1372	      refine Finset.sum_congr rfl fun s _ => by ring
1373	    rw [hre]; omega
1374	  · intro s; rw [hap.2 s, han.2 s]; push_cast; ring
1375	
1376	/-- Real truncation error of `cancelAndShift` is at most `1 / S_REAL` per slot. -/
1377	lemma cancelAndShift_real_err {p n : Nat}
1378	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
1379	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
1380	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) (s : Nat) :
1381	    |((slot p s : ℝ) - (slot n s : ℝ)) / (S_REAL * S_REAL) -
1382	     ((slot (cancelAndShift p n).1 s : ℝ) - (slot (cancelAndShift p n).2 s : ℝ)) / S_REAL|
1383	      ≤ 1 / S_REAL := by
1384	  obtain ⟨_, _, hcs1, hcs2⟩ := cancelAndShift_spec hp hn hp_lt hn_lt
1385	  rw [hcs1 s, hcs2 s]
1386	  set u := slot p s; set v := slot n s
1387	  have hS : (0 : ℝ) < S_REAL := S_REAL_pos
1388	  have hB : ((2 ^ B_SHIFT : Nat) : ℝ) = S_REAL := by
1389	    rw [S_REAL_eq_two_pow, B_SHIFT]; exact Nat.cast_pow 2 64
1390	  by_cases hle : v ≤ u
1391	  · have hv0 : v - u = 0 := Nat.sub_eq_zero_of_le hle
1392	    rw [hv0, Nat.zero_div, Nat.cast_zero, sub_zero]
1393	    have hdm : ((u - v : Nat) : ℝ) = ((u - v) / 2 ^ B_SHIFT : Nat) * S_REAL + ((u - v) % 2 ^ B_SHIFT : Nat) := by
1394	      have := (Nat.div_add_mod (u - v) (2 ^ B_SHIFT)).symm
1395	      have hcast : ((u - v : Nat) : ℝ) = ((2 ^ B_SHIFT : Nat) : ℝ) * (((u - v) / 2 ^ B_SHIFT : Nat) : ℝ) +
1396	          (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast this
1397	      rw [hcast, hB]; ring
1398	    have hsub : (u : ℝ) - (v : ℝ) = ((u - v : Nat) : ℝ) := by rw [Nat.cast_sub hle]
1399	    have hmod_lt : (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ S_REAL := by
1400	      have hm := le_of_lt (Nat.mod_lt (u - v) (Nat.two_pow_pos B_SHIFT))
1401	      have : (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ ((2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast hm
1402	      rwa [hB] at this
1403	    rw [hsub, hdm]
1404	    have hsimp : (((u - v) / 2 ^ B_SHIFT : Nat) * S_REAL + ((u - v) % 2 ^ B_SHIFT : Nat)) / (S_REAL * S_REAL) -
1405	        (((u - v) / 2 ^ B_SHIFT : Nat) : ℝ) / S_REAL =
1406	        (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) / (S_REAL * S_REAL) := by
1407	      field_simp [ne_of_gt hS]; ring
1408	    rw [hsimp, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hS hS).le)]
1409	    rw [div_le_div_iff₀ (mul_pos hS hS) hS, one_mul]
1410	    exact mul_le_mul_of_nonneg_right hmod_lt hS.le
1411	  · have hle' : u ≤ v := Nat.le_of_not_le hle
1412	    have hu0 : u - v = 0 := Nat.sub_eq_zero_of_le hle'
1413	    rw [hu0, Nat.zero_div, Nat.cast_zero, zero_sub]
1414	    have hdm : ((v - u : Nat) : ℝ) = ((v - u) / 2 ^ B_SHIFT : Nat) * S_REAL + ((v - u) % 2 ^ B_SHIFT : Nat) := by
1415	      have := (Nat.div_add_mod (v - u) (2 ^ B_SHIFT)).symm
1416	      have hcast : ((v - u : Nat) : ℝ) = ((2 ^ B_SHIFT : Nat) : ℝ) * (((v - u) / 2 ^ B_SHIFT : Nat) : ℝ) +
1417	          (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast this
1418	      rw [hcast, hB]; ring
1419	    have hsub : (u : ℝ) - (v : ℝ) = -((v - u : Nat) : ℝ) := by rw [Nat.cast_sub hle']; ring
1420	    have hmod_lt : (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ S_REAL := by
1421	      have hm := le_of_lt (Nat.mod_lt (v - u) (Nat.two_pow_pos B_SHIFT))
1422	      have : (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ ((2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast hm
1423	      rwa [hB] at this
1424	    rw [hsub, hdm]
1425	    have hsimp : -(((v - u) / 2 ^ B_SHIFT : Nat) * S_REAL + ((v - u) % 2 ^ B_SHIFT : Nat)) / (S_REAL * S_REAL) -
1426	        -(((v - u) / 2 ^ B_SHIFT : Nat) : ℝ) / S_REAL =
1427	        -((((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) / (S_REAL * S_REAL)) := by
1428	      field_simp [ne_of_gt hS]; ring
1429	    rw [hsimp, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hS hS).le)]
1430	    rw [div_le_div_iff₀ (mul_pos hS hS) hS, one_mul]
1431	    exact mul_le_mul_of_nonneg_right hmod_lt hS.le
1432	
1433	end BaoFour.HTaylor5
1434	
1435	namespace BaoFour
1436	
1437	/-- The core 5-variable degree-7 homogeneous-remainder Taylor model (`HTaylor<5, 7>`). -/
1438	structure HTaylor5 where
1439	  poly : HTaylor5.HPoly5
1440	  m    : HTaylor5.Deg8
1441	  rad  : HTaylor5.Deg8
1442	  R    : Nat
1443	  r    : Nat
1444	  ok   : Bool
1445	
1446	end BaoFour
1447	
1448	namespace BaoFour.HTaylor5
1449	
1450	/-- Real midpoint value of degree `d`, slot `s` of an `HTaylor5`. -/
1451	noncomputable def signedSlot (t : HTaylor5) (d : Fin 8) (s : Nat) : ℝ :=
1452	  ((slot (t.poly.pos d) s : ℝ) - (slot (t.poly.neg d) s : ℝ)) / S_REAL
1453	
1454	/-- Soundness invariant with an explicit real polynomial `a : Fin 8 → Nat → ℝ`. -/
1455	structure SoundWith (t : HTaylor5) (r_real : ℝ) (f : (Fin 5 → ℝ) → ℝ)
1456	    (a : Fin 8 → Nat → ℝ) : Prop where
1457	  ok_true : t.ok = true
1458	  r_nonneg : 0 ≤ r_real
1459	  r_bound : r_real ≤ (t.r : ℝ) / S_REAL
1460	  valid : t.poly.Valid t.m
1461	  a_supp : ∀ (d : Fin 8) (s : Nat), ¬ validSlot d.val s → a d s = 0
1462	  coeff_bound : ∀ (d : Fin 8) (s : Nat), validSlot d.val s →
1463	    |a d s - signedSlot t d s| ≤ (t.rad.get d : ℝ) / S_REAL
1464	  rem_bound : ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ r_real) →
1465	    |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1466	      ≤ (t.R : ℝ) / S_REAL * (normInf x) ^ 8
1467	
1468	/-- Existential soundness: `t` rigorously encloses `f` on `[-r_real, r_real]^5`. -/
1469	def Sound (t : HTaylor5) (r_real : ℝ) (f : (Fin 5 → ℝ) → ℝ) : Prop :=
1470	  ∃ a, SoundWith t r_real f a
1471	
1472	/-- Exact L1 upper bound on the true degree-`d` polynomial coefficients `∑ |a d s|` (scaled by `2^64`). -/
1473	@[inline] def degL1Upper (t : HTaylor5) (d : Fin 8) : Nat :=
1474	  Nat.add (t.m.get d) (Nat.mul (N5 d.val) (t.rad.get d))
1475	
1476	lemma SoundWith.sum_abs_a_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1477	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (d : Fin 8) :
1478	    (∑ s ∈ Finset.range N_SLOTS, |a d s|) ≤ (degL1Upper t d : ℝ) / S_REAL := by
1479	  have hsplit : ∑ s ∈ Finset.range N_SLOTS, |a d s| =
1480	      ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s| := by
1481	    symm
1482	    refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs_mem hns => ?_
1483	    simp only [Finset.mem_filter, not_and] at hns
1484	    rw [hs.a_supp d s (hns hs_mem), abs_zero]
1485	  rw [hsplit]
1486	  have h1 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s|
1487	      ≤ ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s),
1488	          (|signedSlot t d s| + (t.rad.get d : ℝ) / S_REAL) := by
1489	    refine Finset.sum_le_sum fun s hsm => ?_
1490	    have hv := (Finset.mem_filter.mp hsm).2
1491	    have hcb := hs.coeff_bound d s hv
1492	    have := abs_sub_abs_le_abs_sub (a d s) (signedSlot t d s)
1493	    linarith
1494	  have h2 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |signedSlot t d s|
1495	      ≤ (t.m.get d : ℝ) / S_REAL := by
1496	    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
1497	      (fun _ _ _ => abs_nonneg _)) ?_
1498	    have hpt : ∀ s, |signedSlot t d s| ≤ ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ)) / S_REAL := by
1499	      intro s
1500	      rw [signedSlot, abs_div, abs_of_pos S_REAL_pos]
1501	      refine div_le_div_of_nonneg_right ?_ S_REAL_pos.le
1502	      calc |(slot (t.poly.pos d) s : ℝ) - (slot (t.poly.neg d) s : ℝ)|
1503	          ≤ |(slot (t.poly.pos d) s : ℝ)| + |(slot (t.poly.neg d) s : ℝ)| := abs_sub _ _
1504	        _ = (slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ) := by
1505	            rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
1506	    calc ∑ s ∈ Finset.range N_SLOTS, |signedSlot t d s|
1507	        ≤ ∑ s ∈ Finset.range N_SLOTS,
1508	            ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ)) / S_REAL :=
1509	          Finset.sum_le_sum fun s _ => hpt s
1510	      _ = (∑ s ∈ Finset.range N_SLOTS, ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ))) / S_REAL := by
1511	          rw [Finset.sum_div]
1512	      _ ≤ (t.m.get d : ℝ) / S_REAL :=
1513	          div_le_div_of_nonneg_right (by exact_mod_cast hs.valid.l1_le d) S_REAL_pos.le
1514	  have h3 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), ((t.rad.get d : ℝ) / S_REAL)
1515	      ≤ ((N5 d.val : ℝ) * (t.rad.get d : ℝ)) / S_REAL := by
1516	    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
1517	    exact div_le_div_of_nonneg_right
1518	      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_validSlot_le d) (Nat.cast_nonneg _))
1519	      S_REAL_pos.le
1520	  rw [Finset.sum_add_distrib] at h1
1521	  calc ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s|
1522	      ≤ (t.m.get d : ℝ) / S_REAL + ((N5 d.val : ℝ) * (t.rad.get d : ℝ)) / S_REAL := by linarith
1523	    _ = (degL1Upper t d : ℝ) / S_REAL := by
1524	        simp only [degL1Upper, nat_add_eq, nat_mul_eq]; push_cast; ring
1525	
1526	/-- Homogeneous degree-`d` polynomial evaluation bounded by `degL1Upper t d / S * ‖x‖_∞^d`. -/
1527	lemma SoundWith.abs_deg_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1528	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (d : Fin 8) (x : Fin 5 → ℝ) :
1529	    |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1530	      ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := by
1531	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1532	      ≤ ∑ s ∈ Finset.range N_SLOTS, |a d s| * (normInf x) ^ d.val := by
1533	    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
1534	    rw [abs_mul]
1535	    by_cases hv : validSlot d.val s
1536	    · exact mul_le_mul_of_nonneg_left (abs_monom_le hv x) (abs_nonneg _)
1537	    · rw [hs.a_supp d s hv, abs_zero, zero_mul, zero_mul]
1538	  rw [← Finset.sum_mul] at h1
1539	  exact le_trans h1 (mul_le_mul_of_nonneg_right (hs.sum_abs_a_le d) (pow_nonneg (normInf_nonneg x) _))
1540	
1541	/-- Upper bound on `|P(x)|` over `[-r, r]^5` in scale `2^64`. -/
1542	def polyAbsBound (t : HTaylor5) : Nat :=
1543	  Nat.add (degL1Upper t 0)
1544	    (Nat.add (mulCeilS (degL1Upper t 1) (rPowS t.r 1))
1545	      (Nat.add (mulCeilS (degL1Upper t 2) (rPowS t.r 2))
1546	        (Nat.add (mulCeilS (degL1Upper t 3) (rPowS t.r 3))
1547	          (Nat.add (mulCeilS (degL1Upper t 4) (rPowS t.r 4))
1548	            (Nat.add (mulCeilS (degL1Upper t 5) (rPowS t.r 5))
1549	              (Nat.add (mulCeilS (degL1Upper t 6) (rPowS t.r 6))
1550	                (mulCeilS (degL1Upper t 7) (rPowS t.r 7))))))))
1551	
1552	lemma SoundWith.abs_poly_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1553	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a)
1554	    {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :
1555	    |∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1556	      ≤ (polyAbsBound t : ℝ) / S_REAL := by
1557	  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
1558	  have hterm : ∀ d : Fin 8,
1559	      |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1560	        ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := by
1561	    intro d
1562	    have hnn : (0 : ℝ) ≤ (degL1Upper t d : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1563	    calc |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1564	        ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := hs.abs_deg_le d x
1565	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * r_real ^ d.val :=
1566	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx _) hnn
1567	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * ((rPowS t.r d.val : ℝ) / S_REAL) :=
1568	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound d.val) hnn
1569	      _ ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := mulCeilS_spec _ _
1570	  have h0 : |∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x| ≤ (degL1Upper t 0 : ℝ) / S_REAL := by
1571	    simpa using hs.abs_deg_le 0 x
1572	  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
1573	  rw [Fin.sum_univ_eight]
1574	  simp only [polyAbsBound, nat_add_eq]
1575	  push_cast
1576	  simp only [add_div]
1577	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| ≤ (mulCeilS (degL1Upper t 1) (rPowS t.r 1) : ℝ) / S_REAL := hterm 1
1578	  have h2 : |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| ≤ (mulCeilS (degL1Upper t 2) (rPowS t.r 2) : ℝ) / S_REAL := hterm 2
1579	  have h3 : |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| ≤ (mulCeilS (degL1Upper t 3) (rPowS t.r 3) : ℝ) / S_REAL := hterm 3
1580	  have h4 : |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| ≤ (mulCeilS (degL1Upper t 4) (rPowS t.r 4) : ℝ) / S_REAL := hterm 4
1581	  have h5 : |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| ≤ (mulCeilS (degL1Upper t 5) (rPowS t.r 5) : ℝ) / S_REAL := hterm 5
1582	  have h6 : |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| ≤ (mulCeilS (degL1Upper t 6) (rPowS t.r 6) : ℝ) / S_REAL := hterm 6
1583	  have h7 : |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ (mulCeilS (degL1Upper t 7) (rPowS t.r 7) : ℝ) / S_REAL := hterm 7
1584	  change |∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x| +
1585	    |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
1586	    |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| +
1587	    |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| +
1588	    |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| +
1589	    |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
1590	    |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
1591	    |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ _
1592	  linarith
1593	
1594	/-- Radius around the constant midpoint `signedSlot t 0 0` enclosing `f(x)` on `[-r, r]^5`. -/
1595	def evalRad (t : HTaylor5) : Nat :=
1596	  Nat.add t.rad.d0
1597	    (Nat.add (mulCeilS (degL1Upper t 1) (rPowS t.r 1))
1598	      (Nat.add (mulCeilS (degL1Upper t 2) (rPowS t.r 2))
1599	        (Nat.add (mulCeilS (degL1Upper t 3) (rPowS t.r 3))
1600	          (Nat.add (mulCeilS (degL1Upper t 4) (rPowS t.r 4))
1601	            (Nat.add (mulCeilS (degL1Upper t 5) (rPowS t.r 5))
1602	              (Nat.add (mulCeilS (degL1Upper t 6) (rPowS t.r 6))
1603	                (Nat.add (mulCeilS (degL1Upper t 7) (rPowS t.r 7))
1604	                  (mulCeilS t.R (rPowS t.r 8)))))))))
1605	
1606	private lemma sum_fin8_val (g : Fin 8 → Nat → ℝ) :
1607	    (∑ d : Fin 8, g d d.val) =
1608	      g 0 0 + g 1 1 + g 2 2 + g 3 3 + g 4 4 + g 5 5 + g 6 6 + g 7 7 := by
1609	  rw [Fin.sum_univ_eight]; rfl
1610	
1611	lemma Sound.evalBound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1612	    (hs0 : Sound t r_real f) {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :
1613	    |f x - signedSlot t 0 0| ≤ (evalRad t : ℝ) / S_REAL := by
1614	  rcases hs0 with ⟨a, hs⟩
1615	  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
1616	  have hm0 : monom 0 0 x = 1 := by
1617	    simp [monom, e0Of, e1Of, e2Of, e3Of, e4Of, nat_div_eq, nat_mod_eq]
1618	  have hdeg0 : ∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x = a 0 0 := by
1619	    rw [Finset.sum_eq_single 0]
1620	    · rw [hm0, mul_one]
1621	    · intro s _ hs0
1622	      have hnv : ¬ validSlot 0 s := by
1623	        intro hv
1624	        have hr := slot_reconstruct hv.1
1625	        have := hv.2
1626	        simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr
1627	        omega
1628	      rw [hs.a_supp 0 s hnv, zero_mul]
1629	    · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
1630	  have hv0 : validSlot 0 0 := ⟨by decide, by decide⟩
1631	  have hc0 : |a 0 0 - signedSlot t 0 0| ≤ (t.rad.d0 : ℝ) / S_REAL := hs.coeff_bound 0 0 hv0
1632	  have hRnn : (0 : ℝ) ≤ (t.R : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1633	  have hrem : |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1634	      ≤ (mulCeilS t.R (rPowS t.r 8) : ℝ) / S_REAL := by
1635	    calc |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1636	        ≤ (t.R : ℝ) / S_REAL * (normInf x) ^ 8 := hs.rem_bound x hx
1637	      _ ≤ (t.R : ℝ) / S_REAL * r_real ^ 8 :=
1638	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx 8) hRnn
1639	      _ ≤ (t.R : ℝ) / S_REAL * ((rPowS t.r 8 : ℝ) / S_REAL) :=
1640	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound 8) hRnn
1641	      _ ≤ (mulCeilS t.R (rPowS t.r 8) : ℝ) / S_REAL := mulCeilS_spec _ _
1642	  have hterm : ∀ d : Fin 8,
1643	      |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1644	        ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := by
1645	    intro d
1646	    have hnn : (0 : ℝ) ≤ (degL1Upper t d : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1647	    calc |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1648	        ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := hs.abs_deg_le d x
1649	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * r_real ^ d.val :=
1650	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx _) hnn
1651	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * ((rPowS t.r d.val : ℝ) / S_REAL) :=
1652	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound d.val) hnn
1653	      _ ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := mulCeilS_spec _ _
1654	  have heq : f x - signedSlot t 0 0 =
1655	      (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1656	      (a 0 0 - signedSlot t 0 0) +
1657	      (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1658	      (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1659	      (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1660	      (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1661	      (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1662	      (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x) +
1663	      (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x) := by
1664	    have hsum8 : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) =
1665	        a 0 0 +
1666	        (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1667	        (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1668	        (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1669	        (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1670	        (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1671	        (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x) +
1672	        (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x) := by
1673	      rw [sum_fin8_val (fun d k => ∑ s ∈ Finset.range N_SLOTS, a d s * monom k s x), hdeg0]
1674	    rw [hsum8]; ring
1675	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| ≤ (mulCeilS (degL1Upper t 1) (rPowS t.r 1) : ℝ) / S_REAL := hterm 1
1676	  have h2 : |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| ≤ (mulCeilS (degL1Upper t 2) (rPowS t.r 2) : ℝ) / S_REAL := hterm 2
1677	  have h3 : |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| ≤ (mulCeilS (degL1Upper t 3) (rPowS t.r 3) : ℝ) / S_REAL := hterm 3
1678	  have h4 : |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| ≤ (mulCeilS (degL1Upper t 4) (rPowS t.r 4) : ℝ) / S_REAL := hterm 4
1679	  have h5 : |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| ≤ (mulCeilS (degL1Upper t 5) (rPowS t.r 5) : ℝ) / S_REAL := hterm 5
1680	  have h6 : |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| ≤ (mulCeilS (degL1Upper t 6) (rPowS t.r 6) : ℝ) / S_REAL := hterm 6
1681	  have h7 : |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ (mulCeilS (degL1Upper t 7) (rPowS t.r 7) : ℝ) / S_REAL := hterm 7
1682	  have htri : |f x - signedSlot t 0 0| ≤
1683	      |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x| +
1684	      |a 0 0 - signedSlot t 0 0| +
1685	      |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
1686	      |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| +
1687	      |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| +
1688	      |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| +
1689	      |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
1690	      |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
1691	      |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| := by
1692	    rw [heq]
1693	    linarith [abs_add_le
1694	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1695	       (a 0 0 - signedSlot t 0 0) +
1696	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1697	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1698	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1699	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1700	       (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1701	       (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x))
1702	      (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x),
1703	      abs_add_le
1704	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1705	       (a 0 0 - signedSlot t 0 0) +
1706	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1707	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1708	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1709	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1710	       (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x))
1711	      (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x),
1712	      abs_add_le
1713	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1714	       (a 0 0 - signedSlot t 0 0) +
1715	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1716	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1717	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1718	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x))
1719	      (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x),
1720	      abs_add_le
1721	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1722	       (a 0 0 - signedSlot t 0 0) +
1723	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1724	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1725	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x))
1726	      (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x),
1727	      abs_add_le
1728	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1729	       (a 0 0 - signedSlot t 0 0) +
1730	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1731	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x))
1732	      (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x),
1733	      abs_add_le
1734	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1735	       (a 0 0 - signedSlot t 0 0) +
1736	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x))
1737	      (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x),
1738	      abs_add_le
1739	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1740	       (a 0 0 - signedSlot t 0 0))
1741	      (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x),
1742	      abs_add_le
1743	      (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x)
1744	      (a 0 0 - signedSlot t 0 0)]
1745	  simp only [evalRad, nat_add_eq]; push_cast; simp only [add_div]
1746	  linarith
1747	
1748	/-! ### Section 3A: Constant, Variable, Negation, Addition, Subtraction, Integer Scaling -/
1749	
1750	private lemma scale_le_mLimit : SCALE ≤ M_LIMIT := by
1751	  rw [SCALE_eq, M_LIMIT_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
1752	
1753	private lemma mLimit_lt_half : M_LIMIT < 2 ^ W1 := by
1754	  rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1755	
1756	private lemma two_mul_mLimit_lt_half : 2 * M_LIMIT < 2 ^ W1 := by
1757	  rw [M_LIMIT_eq, W1, ← pow_succ']
1758	  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1759	
1760	private lemma eight_mul_mLimit_sq_lt_half : 8 * (M_LIMIT * M_LIMIT) < 2 ^ W1 := by
1761	  rw [M_LIMIT_eq, W1, ← pow_add]
1762	  have h8 : 8 * 2 ^ (120 + 120) = 2 ^ 243 := by
1763	    have : 8 = 2 ^ 3 := rfl
1764	    rw [this, ← pow_add]
1765	  rw [h8]
1766	  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1767	
1768	private lemma single_slot_spec (v s : Nat) (hv : v < 2 ^ W) (hs : s < N_SLOTS) :
1769	    v * 2 ^ (s * W) < 2 ^ (N_SLOTS * W) ∧
1770	    (∀ t, slot (v * 2 ^ (s * W)) t = if t = s then v else 0) ∧
1771	    (∑ t ∈ Finset.range N_SLOTS, slot (v * 2 ^ (s * W)) t) = v := by
1772	  have hlt : v * 2 ^ (s * W) < 2 ^ (N_SLOTS * W) := by
1773	    have h1 : v * 2 ^ (s * W) < 2 ^ W * 2 ^ (s * W) :=
1774	      Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
1775	    have h2 : 2 ^ W * 2 ^ (s * W) = 2 ^ ((s + 1) * W) := by
1776	      rw [← pow_add, add_mul, one_mul, add_comm]
1777	    rw [h2] at h1
1778	    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs))
1779	  have hslot : ∀ t, slot (v * 2 ^ (s * W)) t = if t = s then v else 0 := by
1780	    intro t
1781	    rw [slot_eq_div_mod]
1782	    by_cases hts : t = s
1783	    · subst hts
1784	      simp only [↓reduceIte, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt hv]
1785	    · simp only [hts, ↓reduceIte]
1786	      rcases Nat.lt_or_gt_of_ne hts with hlt_ts | hgt_ts
1787	      · have hexp : s * W = t * W + (s - t) * W := by
1788	          rw [← add_mul, Nat.add_sub_of_le (Nat.le_of_lt hlt_ts)]
1789	        rw [hexp, pow_add, ← mul_assoc, mul_comm v (2 ^ (t * W)), mul_assoc,
1790	            Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
1791	        have hge : W ≤ (s - t) * W := Nat.le_mul_of_pos_left W (by omega)
1792	        have hdvd : 2 ^ W ∣ 2 ^ ((s - t) * W) := Nat.pow_dvd_pow 2 hge
1793	        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
1794	      · have hle : (s + 1) * W ≤ t * W := Nat.mul_le_mul_right W hgt_ts
1795	        have hlt2 : v * 2 ^ (s * W) < 2 ^ (t * W) := by
1796	          have h1 : v * 2 ^ (s * W) < 2 ^ W * 2 ^ (s * W) :=
1797	            Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
1798	          have h2 : 2 ^ W * 2 ^ (s * W) = 2 ^ ((s + 1) * W) := by
1799	            rw [← pow_add, add_mul, one_mul, add_comm]
1800	          rw [h2] at h1
1801	          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hle)
1802	        rw [Nat.div_eq_of_lt hlt2, Nat.zero_mod]
1803	  have hsum : ∑ t ∈ Finset.range N_SLOTS, slot (v * 2 ^ (s * W)) t = v := by
1804	    simp_rw [hslot]
1805	    rw [Finset.sum_ite_eq' (Finset.range N_SLOTS) s (fun _ => v), ite_eq_left_iff]
1806	    intro h; exact absurd (Finset.mem_range.mpr hs) h
1807	  exact ⟨hlt, hslot, hsum⟩
1808	
1809	private lemma slot0_lt_of_lt_base {v : Nat} (hv : v < 2 ^ W) : v < 2 ^ (N_SLOTS * W) := by
1810	  have := (single_slot_spec v 0 hv (by decide)).1
1811	  simpa using this
1812	
1813	private lemma slot0_spec {v : Nat} (hv : v < 2 ^ W) :
1814	    (∀ t, slot v t = if t = 0 then v else 0) ∧
1815	    (∑ t ∈ Finset.range N_SLOTS, slot v t) = v := by
1816	  have h := single_slot_spec v 0 hv (by decide)
1817	  simpa using h.2
1818	
1819	/-- Constant `HTaylor5` enclosing `c` with `|c - (cPos - cNeg)/2^64| ≤ rad0 / 2^64`. -/

</details>

<details><summary>Thinking</summary>

I have a good picture. Let me check the key remaining question: is there a theorem that actually proves `BaoFourConjecture` unconditionally? Check Sphericity.lean and the end of HTaylor5.lean (line 7043 mentioned "function on [-1/16, 1/16]^5 \ {0} purely via decide +kernel"). Also check TM5SWAR/TM5Kernel and whether hLocalT1 is proven. Let me grep for the local bound theorems and check what remains as hypotheses.

</details>

#### Tool Call: Read (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)
<!-- call_id: tool_3e9A1OnZYaHn2GBlyhYT7rMR -->
```json
{
  "path": "/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean"
}
```

#### Tool Call: Grep (`hLocalT1|hLocalT0|hBulkS|hBulkN|local_taylor_bound|taylorBou…`)
<!-- call_id: tool_SZqtSmZPtYcSkIgAHJhfbJbe -->
```json
{
  "-n": true,
  "output_mode": "content",
  "pattern": "hLocalT1|hLocalT0|hBulkS|hBulkN|local_taylor_bound|taylorBound",
  "type": "lean"
}
```

<details><summary>Tool Result: Read (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)</summary>

<!-- call_id: tool_3e9A1OnZYaHn2GBlyhYT7rMR -->
1	import Mathlib
2	
3	/-!
4	# Verified 5-Variable Homogeneous-Remainder Taylor Model (`HTaylor<5, 7>`) + 20×20 SOS Engine
5	
6	This module provides a pure-kernel (`decide +kernel`, zero extra axioms) rigorous multivariate
7	Taylor model of total degree `K = 7` in 5 variables (`792` monomials) together with a
8	20×20 weighted-box Sum-of-Squares + Gershgorin/Frobenius local positivity verifier.
9	-/
10	
11	namespace BaoFour.HTaylor5
12	
13	/-! ## Section 1: Fixed-Point & SWAR Packed-Slot Primitives -/
14	
15	/-- Bits per packed monomial slot. -/
16	def W : Nat := 256
17	
18	/-- Guard bit position inside each slot (`W - 1`). -/
19	def W1 : Nat := 255
20	
21	/-- Fixed-point fractional bits (`scale = 2^64`). -/
22	def B_SHIFT : Nat := 64
23	
24	/-- Retained bits after right-shifting by `B_SHIFT` (`W - B_SHIFT`). -/
25	def KEEP_BITS : Nat := 192
26	
27	/-- Log2 of total slot capacity (`2^12 = 4096 > 7 * 512 = 3584`). -/
28	def LOG_SLOTS : Nat := 12
29	
30	/-- Total slot capacity (`4096`). -/
31	def N_SLOTS : Nat := 4096
32	
33	/-- Fixed-point scale `2^64` as a `Nat`. -/
34	def SCALE : Nat := Nat.shiftLeft 1 B_SHIFT
35	
36	/-- Slot base `2^256` as a `Nat`. -/
37	def BASE : Nat := Nat.shiftLeft 1 W
38	
39	/-- Half-slot guard bound `2^255` as a `Nat`. -/
40	def HALF : Nat := Nat.shiftLeft 1 W1
41	
42	/-- Safe per-degree L1 bound `2^120` ensuring `8 * M_LIMIT^2 < 2^243 < 2^255`. -/
43	def M_LIMIT : Nat := Nat.shiftLeft 1 120
44	
45	/-- Fixed-point scale `2^64` as a real number. -/
46	noncomputable def S_REAL : ℝ := (SCALE : ℝ)
47	
48	-- Bridge lemmas from direct-`Nat` kernel primitives to standard arithmetic/bitwise operators.
49	private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
50	private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
51	private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
52	private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
53	private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
54	private lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
55	private lemma nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
56	private lemma nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
57	
58	lemma SCALE_eq : SCALE = 2 ^ 64 := by decide
59	lemma BASE_eq : BASE = 2 ^ W := by decide
60	lemma HALF_eq : HALF = 2 ^ W1 := by decide
61	lemma M_LIMIT_eq : M_LIMIT = 2 ^ 120 := by decide
62	
63	lemma S_REAL_pos : (0 : ℝ) < S_REAL := by
64	  unfold S_REAL; exact Nat.cast_pos.mpr (by rw [SCALE_eq]; exact Nat.two_pow_pos 64)
65	
66	lemma cast_SCALE : (SCALE : ℝ) = S_REAL := rfl
67	
68	lemma S_REAL_eq_two_pow : S_REAL = (2 : ℝ) ^ (64 : Nat) := by
69	  rw [← cast_SCALE, SCALE_eq]; exact Nat.cast_pow 2 64
70	
71	/-- Extract slot `s` (a `W`-bit unsigned integer) from packed `Nat` `x`. -/
72	@[inline] def slot (x s : Nat) : Nat :=
73	  Nat.mod (Nat.shiftRight x (Nat.mul s W)) BASE
74	
75	lemma slot_eq_div_mod (x s : Nat) : slot x s = (x / 2 ^ (s * W)) % 2 ^ W := by
76	  simp only [slot, BASE_eq, nat_mod_eq, nat_shr_eq, nat_mul_eq]
77	
78	lemma slot_lt (x s : Nat) : slot x s < 2 ^ W := by
79	  rw [slot_eq_div_mod]
80	  exact Nat.mod_lt _ (by positivity)
81	
82	lemma slot_zero (s : Nat) : slot 0 s = 0 := by
83	  simp [slot_eq_div_mod]
84	
85	lemma slot_eq_zero_of_lt {x s : Nat} (hx : x < 2 ^ (s * W)) : slot x s = 0 := by
86	  rw [slot_eq_div_mod, Nat.div_eq_of_lt hx, Nat.zero_mod]
87	
88	lemma slot_div_base (x s : Nat) : slot (x / 2 ^ W) s = slot x (s + 1) := by
89	  rw [slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
90	  congr 2; ring
91	
92	lemma testBit_slot (x s j : Nat) :
93	    (slot x s).testBit j = (decide (j < W) && x.testBit (s * W + j)) := by
94	  rw [slot_eq_div_mod, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]
95	
96	/-- If `x < 2^(n * W)` then `x` equals the base-`2^W` expansion of its first `n` slots. -/
97	lemma sum_slot_eq (n : Nat) : ∀ x : Nat, x < 2 ^ (n * W) →
98	    ∑ s ∈ Finset.range n, slot x s * (2 ^ W) ^ s = x := by
99	  induction n with
100	  | zero =>
101	    intro x hx
102	    simp only [zero_mul, pow_zero, Nat.lt_one_iff] at hx
103	    simp [hx]
104	  | succ n ih =>
105	    intro x hx
106	    rw [Finset.sum_range_succ']
107	    simp only [pow_zero, mul_one]
108	    have hdiv_lt : x / 2 ^ W < 2 ^ (n * W) := by
109	      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
110	      simpa [Nat.succ_mul, add_comm] using hx
111	    have h1 : ∑ s ∈ Finset.range n, slot x (s + 1) * (2 ^ W) ^ (s + 1) =
112	        (∑ s ∈ Finset.range n, slot (x / 2 ^ W) s * (2 ^ W) ^ s) * 2 ^ W := by
113	      rw [Finset.sum_mul]
114	      refine Finset.sum_congr rfl fun s _ => ?_
115	      rw [slot_div_base, pow_succ]; ring
116	    rw [h1, ih (x / 2 ^ W) hdiv_lt]
117	    have h0 : slot x 0 = x % 2 ^ W := by simp [slot_eq_div_mod]
118	    rw [h0, mul_comm (x / 2 ^ W)]
119	    exact Nat.div_add_mod x (2 ^ W)
120	
121	/-- Uniqueness of base-`2^W` digits: if every `c s < 2^W`, `slot` recovers `c`. -/
122	lemma slot_sum_base_lt (n : Nat) (c : Nat → Nat) (hc : ∀ s < n, c s < 2 ^ W) :
123	    (∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s) < 2 ^ (n * W) ∧
124	    ∀ k, slot (∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s) k = if k < n then c k else 0 := by
125	  induction n generalizing c with
126	  | zero =>
127	    simp [slot_zero]
128	  | succ n ih =>
129	    have hc' : ∀ s < n, c (s + 1) < 2 ^ W := fun s hs => hc (s + 1) (Nat.succ_lt_succ hs)
130	    obtain ⟨hlt, hslot⟩ := ih (fun s => c (s + 1)) hc'
131	    set S := ∑ s ∈ Finset.range n, c (s + 1) * (2 ^ W) ^ s
132	    have hrew : ∑ s ∈ Finset.range (n + 1), c s * (2 ^ W) ^ s = c 0 + 2 ^ W * S := by
133	      rw [Finset.sum_range_succ', add_comm]
134	      simp only [pow_zero, mul_one]
135	      congr 1
136	      rw [Finset.mul_sum]
137	      refine Finset.sum_congr rfl fun s _ => ?_
138	      rw [pow_succ]; ring
139	    have hc0 : c 0 < 2 ^ W := hc 0 (Nat.zero_lt_succ n)
140	    rw [hrew]
141	    constructor
142	    · calc c 0 + 2 ^ W * S
143	          < 2 ^ W + 2 ^ W * S := Nat.add_lt_add_right hc0 _
144	        _ = 2 ^ W * (S + 1) := by ring
145	        _ ≤ 2 ^ W * 2 ^ (n * W) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
146	        _ = 2 ^ ((n + 1) * W) := by rw [← pow_add, Nat.succ_mul, add_comm]
147	    · intro k
148	      cases k with
149	      | zero =>
150	        simp only [Nat.zero_lt_succ, ↓reduceIte, slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one]
151	        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
152	      | succ k =>
153	        rw [← slot_div_base]
154	        have hdiv : (c 0 + 2 ^ W * S) / 2 ^ W = S := by
155	          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc0, zero_add]
156	        rw [hdiv, hslot k]
157	        by_cases hk : k < n
158	        · simp [hk, Nat.succ_lt_succ hk]
159	        · have hk' : ¬ k + 1 < n + 1 := by omega
160	          simp [hk, hk']
161	
162	/-- Exact slot-wise addition when no slot overflows `2^W`. -/
163	lemma slot_add_of_lt {a b : Nat} (h : ∀ s, slot a s + slot b s < 2 ^ W) :
164	    ∀ s, slot (a + b) s = slot a s + slot b s := by
165	  intro s
166	  induction s generalizing a b with
167	  | zero =>
168	    have h0 := h 0
169	    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0 ⊢
170	    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
171	  | succ s ih =>
172	    have h0 := h 0
173	    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0
174	    have hdiv : (a + b) / 2 ^ W = a / 2 ^ W + b / 2 ^ W := by
175	      have ha := (Nat.div_add_mod a (2 ^ W)).symm
176	      have hb := (Nat.div_add_mod b (2 ^ W)).symm
177	      have heq : a + b = (a % 2 ^ W + b % 2 ^ W) + 2 ^ W * (a / 2 ^ W + b / 2 ^ W) := by
178	        linarith
179	      rw [heq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
180	    rw [← slot_div_base, hdiv, ← slot_div_base a, ← slot_div_base b]
181	    exact ih fun t => by rw [slot_div_base, slot_div_base]; exact h (t + 1)
182	
183	/-- Exact bound on `a + b` when both are `< 2^(n * W)` and no slot overflows `2^W`. -/
184	lemma add_lt_of_slot_add_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
185	    (h : ∀ s < n, slot a s + slot b s < 2 ^ W) :
186	    a + b < 2 ^ (n * W) ∧ ∀ s, slot (a + b) s = slot a s + slot b s := by
187	  have hall : ∀ s, slot a s + slot b s < 2 ^ W := by
188	    intro s
189	    by_cases hs : s < n
190	    · exact h s hs
191	    · have hle : n * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
192	      have ha0 : slot a s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
193	      have hb0 : slot b s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
194	      rw [ha0, hb0]; positivity
195	  have hsum : a + b = ∑ s ∈ Finset.range n, (slot a s + slot b s) * (2 ^ W) ^ s := by
196	    conv_lhs => rw [← sum_slot_eq n a ha, ← sum_slot_eq n b hb]
197	    rw [← Finset.sum_add_distrib]
198	    refine Finset.sum_congr rfl fun s _ => (add_mul _ _ _).symm
199	  constructor
200	  · rw [hsum]
201	    exact (slot_sum_base_lt n (fun s => slot a s + slot b s) h).1
202	  · exact slot_add_of_lt hall
203	
204	/-- Exact slot-wise subtraction when both `a, b < 2^(n * W)` and `slot b s ≤ slot a s`. -/
205	lemma sub_lt_of_slot_le {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
206	    (h : ∀ s < n, slot b s ≤ slot a s) :
207	    a - b < 2 ^ (n * W) ∧ ∀ s, slot (a - b) s = slot a s - slot b s := by
208	  set c : Nat → Nat := fun s => slot a s - slot b s
209	  have hc : ∀ s < n, c s < 2 ^ W := fun s _ => lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt a s)
210	  obtain ⟨hXlt, hXslot⟩ := slot_sum_base_lt n c hc
211	  set X := ∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s
212	  have hXadd : X + b = a := by
213	    rw [← sum_slot_eq n b hb, ← sum_slot_eq n a ha]
214	    dsimp only [X, c]
215	    rw [← Finset.sum_add_distrib]
216	    refine Finset.sum_congr rfl fun s hs => ?_
217	    have hle := h s (Finset.mem_range.mp hs)
218	    rw [← add_mul, Nat.sub_add_cancel hle]
219	  have hsub : a - b = X := by omega
220	  rw [hsub]
221	  refine ⟨hXlt, fun s => ?_⟩
222	  rw [hXslot s]
223	  by_cases hs : s < n
224	  · simp [hs, c]
225	  · have hle : n * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
226	    have ha0 : slot a s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
227	    have hb0 : slot b s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
228	    simp [hs, ha0, hb0]
229	
230	/-- Slot-wise bitwise AND. -/
231	lemma slot_land (a b s : Nat) : slot (a &&& b) s = (slot a s) &&& (slot b s) := by
232	  apply Nat.eq_of_testBit_eq
233	  intro j
234	  simp only [Nat.testBit_and, testBit_slot]
235	  by_cases hj : j < W <;> simp [hj]
236	
237	lemma land_lt_of_left_lt {a b B : Nat} (ha : a < B) : a &&& b < B :=
238	  lt_of_le_of_lt Nat.and_le_left ha
239	
240	/-- Exact slot-wise Kronecker convolution via `Nat.mul` when L1 product `< 2^W`. -/
241	lemma slot_mul_of_sum_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
242	    (hsum : (∑ i ∈ Finset.range n, slot a i) * (∑ j ∈ Finset.range n, slot b j) < 2 ^ W) :
243	    a * b < 2 ^ ((2 * n) * W) ∧
244	    ∀ s, slot (a * b) s = ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i) := by
245	  set c : Nat → Nat := fun s => ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i)
246	  have ha0 : ∀ i, n ≤ i → slot a i = 0 := fun i hi =>
247	    slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hi)))
248	  have hb0 : ∀ j, n ≤ j → slot b j = 0 := fun j hj =>
249	    slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hj)))
250	  have hc_lt : ∀ s, c s < 2 ^ W := by
251	    intro s
252	    refine lt_of_le_of_lt ?_ hsum
253	    have hle1 : c s ≤ ∑ i ∈ Finset.range n, slot a i * (∑ j ∈ Finset.range n, slot b j) := by
254	      have hrew : c s = ∑ i ∈ Finset.range (s + 1),
255	          if i < n ∧ s - i < n then slot a i * slot b (s - i) else 0 := by
256	        refine Finset.sum_congr rfl fun i _ => ?_
257	        by_cases h1 : i < n
258	        · by_cases h2 : s - i < n
259	          · simp [h1, h2]
260	          · simp [h1, h2, hb0 (s - i) (Nat.le_of_not_lt h2)]
261	        · simp [h1, ha0 i (Nat.le_of_not_lt h1)]
262	      rw [hrew]
263	      have hsub : ∑ i ∈ Finset.range (s + 1),
264	            (if i < n ∧ s - i < n then slot a i * slot b (s - i) else 0)
265	          ≤ ∑ i ∈ Finset.range n,
266	            (if i ≤ s ∧ s - i < n then slot a i * slot b (s - i) else 0) := by
267	        rw [← Finset.sum_filter, ← Finset.sum_filter]
268	        refine Finset.sum_le_sum_of_subset fun i hi => ?_
269	        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
270	        omega
271	      refine le_trans hsub (Finset.sum_le_sum fun i _ => ?_)
272	      split_ifs with hcond
273	      · exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcond.2))
274	      · exact Nat.zero_le _
275	    rw [← Finset.sum_mul] at hle1
276	    exact hle1
277	  have hab : a * b = ∑ s ∈ Finset.range (2 * n), c s * (2 ^ W) ^ s := by
278	    rw [← sum_slot_eq n a ha, ← sum_slot_eq n b hb, Finset.sum_mul]
279	    simp_rw [Finset.mul_sum]
280	    have h1 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, slot a i * (2 ^ W) ^ i * (slot b j * (2 ^ W) ^ j)
281	        = ∑ p ∈ Finset.range n ×ˢ Finset.range n, (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2) := by
282	      rw [Finset.sum_product]
283	      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
284	      rw [pow_add]; ring
285	    rw [h1]
286	    have hfib : ∑ p ∈ Finset.range n ×ˢ Finset.range n, (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2)
287	        = ∑ s ∈ Finset.range (2 * n),
288	            ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
289	              (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2) := by
290	      symm
291	      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
292	      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
293	      omega
294	    rw [hfib]
295	    refine Finset.sum_congr rfl fun s _ => ?_
296	    have h2 : ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
297	          (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2)
298	        = (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
299	            slot a p.1 * slot b p.2) * (2 ^ W) ^ s := by
300	      rw [Finset.sum_mul]
301	      refine Finset.sum_congr rfl fun p hp => ?_
302	      rw [(Finset.mem_filter.mp hp).2]
303	    rw [h2]
304	    congr 1
305	    dsimp only [c]
306	    symm
307	    have hbij : ∑ i ∈ (Finset.range (s + 1)).filter (fun i => i < n ∧ s - i < n),
308	          slot a i * slot b (s - i)
309	        = ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
310	          slot a p.1 * slot b p.2 := by
311	      refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
312	      · intro i hi
313	        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hi ⊢
314	        omega
315	      · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
316	      · intro p hp
317	        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
318	        refine ⟨p.1, ?_, ?_⟩
319	        · simp only [Finset.mem_filter, Finset.mem_range]; omega
320	        · exact Prod.ext rfl (by omega)
321	      · intro i _; rfl
322	    rw [← hbij]
323	    rw [← Finset.sum_subset (Finset.filter_subset (fun i => i < n ∧ s - i < n) (Finset.range (s + 1)))]
324	    intro i hi hni
325	    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hi hni
326	    by_cases h1 : i < n
327	    · have h2 : n ≤ s - i := Nat.le_of_not_lt (hni hi h1)
328	      simp [hb0 (s - i) h2]
329	    · simp [ha0 i (Nat.le_of_not_lt h1)]
330	  obtain ⟨hlt, hslot⟩ := slot_sum_base_lt (2 * n) c (fun s _ => hc_lt s)
331	  rw [hab]
332	  refine ⟨hlt, fun s => ?_⟩
333	  rw [hslot s]
334	  by_cases hs : s < 2 * n
335	  · simp [hs, c]
336	  · simp only [hs, ↓reduceIte]
337	    symm
338	    refine Finset.sum_eq_zero fun i _ => ?_
339	    by_cases h1 : i < n
340	    · have h2 : n ≤ s - i := by omega
341	      simp [hb0 (s - i) h2]
342	    · simp [ha0 i (Nat.le_of_not_lt h1)]
343	
344	/-- Replicate a `W`-bit atom across `2^k` consecutive `W`-bit slots. -/
345	def repSlots : Nat → Nat → Nat
346	  | 0, atom => atom
347	  | k + 1, atom =>
348	    let sub := repSlots k atom
349	    Nat.add sub (Nat.shiftLeft sub (Nat.shiftLeft W k))
350	
351	lemma repSlots_spec (k atom : Nat) (ha : atom < 2 ^ W) :
352	    repSlots k atom < 2 ^ (2 ^ k * W) ∧
353	    ∀ s, slot (repSlots k atom) s = if s < 2 ^ k then atom else 0 := by
354	  induction k with
355	  | zero =>
356	    simp only [repSlots, pow_zero, one_mul]
357	    refine ⟨ha, fun s => ?_⟩
358	    cases s with
359	    | zero => simp [slot_eq_div_mod, Nat.mod_eq_of_lt ha]
360	    | succ s =>
361	      have hnot : ¬ s + 1 < 1 := by omega
362	      simp only [hnot, ↓reduceIte]
363	      exact slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left W (Nat.succ_pos s))))
364	  | succ k ih =>
365	    obtain ⟨hlt, hslot⟩ := ih
366	    set sub := repSlots k atom
367	    have hval : repSlots (k + 1) atom = sub + sub * 2 ^ (2 ^ k * W) := by
368	      simp only [repSlots, nat_add_eq, nat_shl_eq, sub]
369	      rw [mul_comm W (2 ^ k)]
370	    have hlt' : repSlots (k + 1) atom < 2 ^ (2 ^ (k + 1) * W) := by
371	      rw [hval]
372	      have hpow : 2 ^ (2 ^ (k + 1) * W) = 2 ^ (2 ^ k * W) * 2 ^ (2 ^ k * W) := by
373	        rw [← pow_add, ← two_mul, ← mul_assoc, ← pow_succ']
374	      rw [hpow]
375	      have hstep : sub + sub * 2 ^ (2 ^ k * W) < (sub + 1) * 2 ^ (2 ^ k * W) := by
376	        rw [add_mul, one_mul, add_comm (sub * _)]
377	        exact Nat.add_lt_add_right hlt _
378	      exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt))
379	    refine ⟨hlt', fun s => ?_⟩
380	    rw [hval]
381	    by_cases h1 : s < 2 ^ k
382	    · have h1' : s < 2 ^ (k + 1) := lt_trans h1 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
383	      simp only [h1', ↓reduceIte]
384	      rw [slot_eq_div_mod]
385	      have hdiv : (sub + sub * 2 ^ (2 ^ k * W)) / 2 ^ (s * W)
386	          = sub / 2 ^ (s * W) + sub * 2 ^ ((2 ^ k - s) * W) := by
387	        have hfac : sub * 2 ^ (2 ^ k * W) = (sub * 2 ^ ((2 ^ k - s) * W)) * 2 ^ (s * W) := by
388	          rw [mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.le_of_lt h1)]
389	        rw [hfac, Nat.add_mul_div_right _ _ (by positivity)]
390	      rw [hdiv]
391	      have hmod : (sub * 2 ^ ((2 ^ k - s) * W)) % 2 ^ W = 0 := by
392	        have hge : 1 ≤ 2 ^ k - s := by omega
393	        have hdvd : 2 ^ W ∣ 2 ^ ((2 ^ k - s) * W) :=
394	          Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_left W hge)
395	        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
396	      rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod, ← slot_eq_div_mod, hslot s]
397	      simp [h1]
398	    · by_cases h2 : s < 2 ^ (k + 1)
399	      · simp only [h2, ↓reduceIte]
400	        rw [slot_eq_div_mod]
401	        have hle : 2 ^ k ≤ s := Nat.le_of_not_lt h1
402	        have hdiv : (sub + sub * 2 ^ (2 ^ k * W)) / 2 ^ (s * W) = sub / 2 ^ ((s - 2 ^ k) * W) := by
403	          have hsp : 2 ^ (s * W) = 2 ^ (2 ^ k * W) * 2 ^ ((s - 2 ^ k) * W) := by
404	            rw [← pow_add, ← add_mul, Nat.add_sub_of_le hle]
405	          rw [hsp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
406	              Nat.div_eq_of_lt hlt, zero_add]
407	        rw [hdiv, ← slot_eq_div_mod, hslot (s - 2 ^ k)]
408	        have hsub_lt : s - 2 ^ k < 2 ^ k := by rw [pow_succ] at h2; omega
409	        simp [hsub_lt]
410	      · simp only [h2, ↓reduceIte]
411	        have hle : 2 ^ (k + 1) * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt h2)
412	        exact slot_eq_zero_of_lt (lt_of_lt_of_le (by rw [← hval]; exact hlt')
413	          (Nat.pow_le_pow_right (by norm_num) hle))
414	
415	/-- SWAR guard-bit mask: bit `255` set in all `4096` slots. -/
416	def TOP_BITS : Nat := repSlots LOG_SLOTS HALF
417	
418	/-- SWAR lower-`255`-bit mask across all `4096` slots. -/
419	def ALL_LO : Nat := repSlots LOG_SLOTS (Nat.sub HALF 1)
420	
421	/-- SWAR mask keeping the lower `192` bits of all `4096` slots after right-shifting by `64`. -/
422	def MASK_KEEP : Nat := repSlots LOG_SLOTS (Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1)
423	
424	private lemma two_pow_12_eq_N_SLOTS : 2 ^ 12 = N_SLOTS := rfl
425	
426	lemma TOP_BITS_spec :
427	    TOP_BITS < 2 ^ (N_SLOTS * W) ∧
428	    ∀ s, slot TOP_BITS s = if s < N_SLOTS then 2 ^ W1 else 0 := by
429	  have h := repSlots_spec 12 (2 ^ W1) (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
430	  rw [two_pow_12_eq_N_SLOTS] at h
431	  rw [TOP_BITS, LOG_SLOTS, HALF_eq]
432	  exact h
433	
434	lemma ALL_LO_spec :
435	    ALL_LO < 2 ^ (N_SLOTS * W) ∧
436	    ∀ s, slot ALL_LO s = if s < N_SLOTS then 2 ^ W1 - 1 else 0 := by
437	  have hlt : 2 ^ W1 - 1 < 2 ^ W :=
438	    lt_of_le_of_lt (Nat.sub_le _ _) (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
439	  have h := repSlots_spec 12 (2 ^ W1 - 1) hlt
440	  rw [two_pow_12_eq_N_SLOTS] at h
441	  rw [ALL_LO, LOG_SLOTS, nat_sub_eq, HALF_eq]
442	  exact h
443	
444	lemma MASK_KEEP_spec :
445	    MASK_KEEP < 2 ^ (N_SLOTS * W) ∧
446	    ∀ s, slot MASK_KEEP s = if s < N_SLOTS then 2 ^ KEEP_BITS - 1 else 0 := by
447	  have hlt : 2 ^ KEEP_BITS - 1 < 2 ^ W :=
448	    lt_of_le_of_lt (Nat.sub_le _ _) (by rw [KEEP_BITS, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
449	  have h := repSlots_spec 12 (2 ^ KEEP_BITS - 1) hlt
450	  rw [two_pow_12_eq_N_SLOTS] at h
451	  have h1 : Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1 = 2 ^ KEEP_BITS - 1 := by
452	    rw [nat_sub_eq, nat_shl_eq, one_mul]
453	  rw [MASK_KEEP, LOG_SLOTS, h1]
454	  exact h
455	
456	/-- Branchless SWAR slot-wise right-shift by `B_SHIFT = 64` across all `4096` slots. -/
457	@[inline] def shiftSlots (x : Nat) : Nat :=
458	  Nat.land (Nat.shiftRight x B_SHIFT) MASK_KEEP
459	
460	lemma shiftSlots_spec {x : Nat} (hx : x < 2 ^ (N_SLOTS * W)) :
461	    shiftSlots x < 2 ^ (N_SLOTS * W) ∧
462	    ∀ s, slot (shiftSlots x) s = slot x s / 2 ^ B_SHIFT := by
463	  have hmk := MASK_KEEP_spec
464	  have hlt : shiftSlots x < 2 ^ (N_SLOTS * W) := by
465	    rw [shiftSlots, nat_land_eq, Nat.and_comm]
466	    exact land_lt_of_left_lt hmk.1
467	  refine ⟨hlt, fun s => ?_⟩
468	  apply Nat.eq_of_testBit_eq
469	  intro j
470	  rw [shiftSlots, nat_land_eq, nat_shr_eq, slot_land, Nat.testBit_and, hmk.2 s,
471	      testBit_slot, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, testBit_slot]
472	  by_cases hs : s < N_SLOTS
473	  · simp only [hs, ↓reduceIte]
474	    rw [Nat.testBit_two_pow_sub_one]
475	    by_cases hj : j < KEEP_BITS
476	    · have hjW : j < W := by unfold KEEP_BITS W at *; omega
477	      have hjb : B_SHIFT + j < W := by unfold KEEP_BITS B_SHIFT W at *; omega
478	      have hadd : s * W + j + B_SHIFT = s * W + (B_SHIFT + j) := by omega
479	      have hadd2 : j + B_SHIFT = B_SHIFT + j := by omega
480	      simp [hj, hjW, hjb, hadd, hadd2]
481	    · have hjb : ¬ j + B_SHIFT < W := by unfold KEEP_BITS B_SHIFT W at *; omega
482	      simp [hj, hjb]
483	  · simp only [hs, ↓reduceIte, Nat.zero_testBit, Bool.and_false]
484	    have hle : N_SLOTS * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
485	    have htb : x.testBit (s * W + (j + B_SHIFT)) = false :=
486	      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
487	    simp [htb]
488	
489	/-- Branchless SWAR slot-wise cancellation of `(p, n)` across all `4096` slots. -/
490	@[inline] def cancelOnly (p n : Nat) : Nat × Nat :=
491	  let diff_pn := Nat.sub (Nat.add TOP_BITS p) n
492	  let geBit := Nat.land diff_pn TOP_BITS
493	  let geMask := Nat.sub geBit (Nat.shiftRight geBit W1)
494	  let p_clean := Nat.land diff_pn geMask
495	  let diff_np := Nat.sub (Nat.add TOP_BITS n) p
496	  let ltMask := Nat.sub ALL_LO geMask
497	  let n_clean := Nat.land diff_np ltMask
498	  (p_clean, n_clean)
499	
500	/-- Branchless SWAR cancellation followed by right-shift by `B_SHIFT = 64`. -/
501	@[inline] def cancelAndShift (p n : Nat) : Nat × Nat :=
502	  let c := cancelOnly p n
503	  (shiftSlots c.1, shiftSlots c.2)
504	
505	private lemma land_pow_two_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
506	  apply Nat.eq_of_testBit_eq
507	  intro j
508	  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
509	
510	private lemma land_pow_two (x k : Nat) :
511	    x &&& (2 ^ k) = if x.testBit k then 2 ^ k else 0 := by
512	  apply Nat.eq_of_testBit_eq
513	  intro j
514	  rw [Nat.testBit_and, Nat.testBit_two_pow]
515	  by_cases h : k = j
516	  · subst h; cases x.testBit k <;> simp
517	  · cases x.testBit k <;> simp [h]
518	
519	lemma cancelOnly_spec {p n : Nat}
520	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
521	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
522	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) :
523	    (cancelOnly p n).1 < 2 ^ (N_SLOTS * W) ∧
524	    (cancelOnly p n).2 < 2 ^ (N_SLOTS * W) ∧
525	    (∀ s, slot (cancelOnly p n).1 s = slot p s - slot n s) ∧
526	    (∀ s, slot (cancelOnly p n).2 s = slot n s - slot p s) := by
527	  have htop := TOP_BITS_spec
528	  have hall := ALL_LO_spec
529	  have hp0 : ∀ s, N_SLOTS ≤ s → slot p s = 0 := fun s hs =>
530	    slot_eq_zero_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs)))
531	  have hn0 : ∀ s, N_SLOTS ≤ s → slot n s = 0 := fun s hs =>
532	    slot_eq_zero_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs)))
533	  have hW : 2 ^ W = 2 ^ W1 + 2 ^ W1 := by unfold W W1; ring
534	  have htp := add_lt_of_slot_add_lt htop.1 hp (fun s hs => by
535	    rw [htop.2 s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
536	  have htn := add_lt_of_slot_add_lt htop.1 hn (fun s hs => by
537	    rw [htop.2 s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
538	  set diff_pn := TOP_BITS + p - n
539	  set diff_np := TOP_BITS + n - p
540	  have hdpn := sub_lt_of_slot_le htp.1 hn (fun s hs => by
541	    rw [htp.2 s, htop.2 s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
542	  have hdnp := sub_lt_of_slot_le htn.1 hp (fun s hs => by
543	    rw [htn.2 s, htop.2 s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
544	  set geBit := diff_pn &&& TOP_BITS
545	  have hgeBit_lt : geBit < 2 ^ (N_SLOTS * W) :=
546	    land_lt_of_left_lt hdpn.1
547	  have hgeBit_slot : ∀ s, slot geBit s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 2 ^ W1 else 0 := by
548	    intro s
549	    rw [slot_land, hdpn.2 s, htp.2 s, htop.2 s]
550	    by_cases hs : s < N_SLOTS
551	    · simp only [hs, ↓reduceIte, true_and]
552	      rw [land_pow_two]
553	      have hp' := hp_lt s hs; have hn' := hn_lt s hs
554	      have htb : (2 ^ W1 + slot p s - slot n s).testBit W1 = decide (slot n s ≤ slot p s) := by
555	        rw [Nat.testBit_eq_decide_div_mod_eq]
556	        by_cases hle : slot n s ≤ slot p s
557	        · have hdiv : (2 ^ W1 + slot p s - slot n s) / 2 ^ W1 = 1 :=
558	            Nat.div_eq_of_lt_le (by omega) (by omega)
559	          simp [hle, hdiv]
560	        · have hdiv : (2 ^ W1 + slot p s - slot n s) / 2 ^ W1 = 0 :=
561	            Nat.div_eq_of_lt (by omega)
562	          simp [hle, hdiv]
563	      rw [htb]
564	      by_cases hle : slot n s ≤ slot p s <;> simp [hle]
565	    · simp [hs]
566	  set geShift := geBit / 2 ^ W1
567	  have hgeShift_lt : geShift < 2 ^ (N_SLOTS * W) :=
568	    lt_of_le_of_lt (Nat.div_le_self _ _) hgeBit_lt
569	  have hgeShift_slot : ∀ s, slot geShift s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 1 else 0 := by
570	    intro s
571	    apply Nat.eq_of_testBit_eq
572	    intro j
573	    rw [testBit_slot, Nat.testBit_div_two_pow]
574	    by_cases hj0 : j = 0
575	    · subst hj0
576	      have h0W : 0 < W := by decide
577	      have hW1W : W1 < W := by decide
578	      have htb := testBit_slot geBit s W1
579	      simp only [hW1W, decide_true, Bool.true_and] at htb
580	      simp only [h0W, decide_true, Bool.true_and, add_zero]
581	      rw [← htb, hgeBit_slot s]
582	      split_ifs <;> simp
583	    · have h1 : (if s < N_SLOTS ∧ slot n s ≤ slot p s then (1 : Nat) else 0).testBit j = false := by
584	        split_ifs
585	        · rw [Bool.eq_false_iff]; intro ht
586	          exact hj0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht)
587	        · simp
588	      rw [h1]
589	      by_cases hjW : j < W
590	      · simp only [hjW, decide_true, Bool.true_and]
591	        have hpos : s * W + j + W1 = (s + 1) * W + (j - 1) := by unfold W W1 at *; omega
592	        rw [hpos]
593	        have hltW : j - 1 < W := by omega
594	        have htb := testBit_slot geBit (s + 1) (j - 1)
595	        simp only [hltW, decide_true, Bool.true_and] at htb
596	        rw [← htb, hgeBit_slot (s + 1)]
597	        have hne : W1 ≠ j - 1 := by unfold W W1 at *; omega
598	        split_ifs <;> simp [hne]
599	      · simp [hjW]
600	  set geMask := geBit - geShift
601	  have hgeMask := sub_lt_of_slot_le hgeBit_lt hgeShift_lt (fun s _ => by
602	    rw [hgeBit_slot s, hgeShift_slot s]
603	    split_ifs <;> [exact Nat.one_le_two_pow; exact le_refl 0])
604	  have hgeMask_slot : ∀ s, slot geMask s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 2 ^ W1 - 1 else 0 := by
605	    intro s
606	    rw [hgeMask.2 s, hgeBit_slot s, hgeShift_slot s]
607	    split_ifs <;> rfl
608	  set ltMask := ALL_LO - geMask
609	  have hltMask := sub_lt_of_slot_le hall.1 hgeMask.1 (fun s hs => by
610	    rw [hall.2 s, hgeMask_slot s]
611	    simp only [hs, ↓reduceIte, true_and]
612	    split_ifs <;> omega)
613	  have hltMask_slot : ∀ s, slot ltMask s = if s < N_SLOTS ∧ ¬ slot n s ≤ slot p s then 2 ^ W1 - 1 else 0 := by
614	    intro s
615	    rw [hltMask.2 s, hall.2 s, hgeMask_slot s]
616	    by_cases hs : s < N_SLOTS
617	    · by_cases hle : slot n s ≤ slot p s <;> simp [hs, hle]
618	    · simp [hs]
619	  have h_eq1 : (cancelOnly p n).1 = diff_pn &&& geMask := by
620	    simp only [cancelOnly, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq, diff_pn, geBit, geShift, geMask]
621	  have h_eq2 : (cancelOnly p n).2 = diff_np &&& ltMask := by
622	    simp only [cancelOnly, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq, diff_pn, diff_np, geBit, geShift, geMask, ltMask]
623	  rw [h_eq1, h_eq2]
624	  refine ⟨land_lt_of_left_lt hdpn.1,
625	          land_lt_of_left_lt hdnp.1, ?_, ?_⟩
626	  · intro s
627	    rw [slot_land, hdpn.2 s, htp.2 s, htop.2 s, hgeMask_slot s]
628	    by_cases hs : s < N_SLOTS
629	    · by_cases hle : slot n s ≤ slot p s
630	      · simp only [hs, hle, and_self, ↓reduceIte]
631	        rw [land_pow_two_sub_one]
632	        have hp' := hp_lt s hs
633	        have hrew : 2 ^ W1 + slot p s - slot n s = (slot p s - slot n s) + 2 ^ W1 := by omega
634	        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
635	      · simp only [hs, hle, and_false, ↓reduceIte, Nat.and_zero]
636	        omega
637	    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
638	      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]
639	  · intro s
640	    rw [slot_land, hdnp.2 s, htn.2 s, htop.2 s, hltMask_slot s]
641	    by_cases hs : s < N_SLOTS
642	    · by_cases hle : slot n s ≤ slot p s
643	      · simp only [hs, hle, not_true_eq_false, and_false, ↓reduceIte, Nat.and_zero]
644	        omega
645	      · simp only [hs, hle, not_false_eq_true, and_self, ↓reduceIte]
646	        rw [land_pow_two_sub_one]
647	        have hn' := hn_lt s hs
648	        have hrew : 2 ^ W1 + slot n s - slot p s = (slot n s - slot p s) + 2 ^ W1 := by omega
649	        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
650	    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
651	      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]
652	
653	lemma cancelAndShift_spec {p n : Nat}
654	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
655	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
656	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) :
657	    (cancelAndShift p n).1 < 2 ^ (N_SLOTS * W) ∧
658	    (cancelAndShift p n).2 < 2 ^ (N_SLOTS * W) ∧
659	    (∀ s, slot (cancelAndShift p n).1 s = (slot p s - slot n s) / 2 ^ B_SHIFT) ∧
660	    (∀ s, slot (cancelAndShift p n).2 s = (slot n s - slot p s) / 2 ^ B_SHIFT) := by
661	  obtain ⟨hpc_lt, hnc_lt, hpc_s, hnc_s⟩ := cancelOnly_spec hp hn hp_lt hn_lt
662	  obtain ⟨h1, h1s⟩ := shiftSlots_spec hpc_lt
663	  obtain ⟨h2, h2s⟩ := shiftSlots_spec hnc_lt
664	  refine ⟨h1, h2, fun s => ?_, fun s => ?_⟩
665	  · simpa [cancelAndShift, hpc_s s] using h1s s
666	  · simpa [cancelAndShift, hnc_s s] using h2s s
667	
668	/-- Horizontal SWAR sum of `2^k` consecutive `W`-bit slots in `k` steps (zero slot loops). -/
669	def sumSlots : Nat → Nat → Nat
670	  | 0, x => x
671	  | k + 1, x =>
672	    let sh := Nat.shiftLeft W k
673	    let hi := Nat.shiftRight x sh
674	    let lo := Nat.sub x (Nat.shiftLeft hi sh)
675	    sumSlots k (Nat.add lo hi)
676	
677	lemma sumSlots_spec : ∀ (k x : Nat),
678	    x < 2 ^ (2 ^ k * W) →
679	    (∑ s ∈ Finset.range (2 ^ k), slot x s) < 2 ^ W →
680	    sumSlots k x = ∑ s ∈ Finset.range (2 ^ k), slot x s := by
681	  intro k
682	  induction k with
683	  | zero =>
684	    intro x hx _
685	    simp only [sumSlots, pow_zero, one_mul, Finset.range_one, Finset.sum_singleton] at hx ⊢
686	    rw [slot_eq_div_mod]; simp [Nat.mod_eq_of_lt hx]
687	  | succ k ih =>
688	    intro x hx hsum
689	    have hsh : Nat.shiftLeft W k = 2 ^ k * W := by rw [nat_shl_eq]; ring
690	    set sh := 2 ^ k * W
691	    set hi := x / 2 ^ sh
692	    set lo := x % 2 ^ sh
693	    have hval : sumSlots (k + 1) x = sumSlots k (lo + hi) := by
694	      simp only [sumSlots, hsh, nat_shr_eq, nat_shl_eq, nat_sub_eq, nat_add_eq]
695	      congr 2
696	      have hmod := Nat.div_add_mod x (2 ^ sh)
697	      have hmul : hi * 2 ^ sh = 2 ^ sh * hi := mul_comm _ _
698	      change x - (x / 2 ^ sh) * 2 ^ sh = lo
699	      dsimp only [lo, hi] at hmul ⊢
700	      omega
701	    have hpow2 : 2 ^ (2 ^ (k + 1) * W) = 2 ^ sh * 2 ^ sh := by
702	      rw [← pow_add, ← two_mul, ← mul_assoc]; simp only [← pow_succ']
703	    have hhi_lt : hi < 2 ^ sh := by
704	      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow2]; exact hx
705	    have hlo_lt : lo < 2 ^ sh := Nat.mod_lt _ (by positivity)
706	    have hlo_slot : ∀ s < 2 ^ k, slot lo s = slot x s := by
707	      intro s hs
708	      rw [slot_eq_div_mod, slot_eq_div_mod]
709	      have hle : s * W + W ≤ sh := by
710	        simp only [sh]
711	        have h1 : s + 1 ≤ 2 ^ k := hs
712	        calc s * W + W = (s + 1) * W := by ring
713	          _ ≤ 2 ^ k * W := Nat.mul_le_mul_right W h1
714	      have hdvd : 2 ^ (s * W) * 2 ^ W ∣ 2 ^ sh := by
715	        rw [← pow_add]; exact Nat.pow_dvd_pow 2 hle
716	      rcases hdvd with ⟨q, hq⟩
717	      have hrew : x = lo + 2 ^ sh * hi := by
718	        have hdm := Nat.div_add_mod x (2 ^ sh)
719	        dsimp only [lo, hi]; omega
720	      rw [hrew, hq]
721	      have hdiv : (lo + 2 ^ (s * W) * 2 ^ W * q * hi) / 2 ^ (s * W)
722	          = lo / 2 ^ (s * W) + 2 ^ W * (q * hi) := by
723	        have hfac : 2 ^ (s * W) * 2 ^ W * q * hi = 2 ^ (s * W) * (2 ^ W * (q * hi)) := by
724	          simp only [mul_assoc]
725	        rw [hfac, Nat.add_mul_div_left _ _ (by positivity)]
726	      rw [hdiv, Nat.add_mul_mod_self_left]
727	    have hhi_slot : ∀ s < 2 ^ k, slot hi s = slot x (s + 2 ^ k) := by
728	      intro s _
729	      rw [slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
730	      have hexp : sh + s * W = (s + 2 ^ k) * W := by
731	        dsimp only [sh]; rw [add_comm, ← add_mul]
732	      rw [hexp]
733	    have hsplit_sum : ∑ s ∈ Finset.range (2 ^ (k + 1)), slot x s
734	        = ∑ s ∈ Finset.range (2 ^ k), (slot x s + slot x (s + 2 ^ k)) := by
735	      rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
736	      refine Finset.sum_congr rfl fun s _ => by rw [add_comm (2 ^ k) s]
737	    have hadd_lt : ∀ s < 2 ^ k, slot lo s + slot hi s < 2 ^ W := by
738	      intro s hs
739	      rw [hlo_slot s hs, hhi_slot s hs]
740	      have hle := Finset.single_le_sum (f := fun t => slot x t + slot x (t + 2 ^ k))
741	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
742	      omega
743	    obtain ⟨hsum_lt, hsum_slot⟩ := add_lt_of_slot_add_lt hlo_lt hhi_lt hadd_lt
744	    have htot : ∑ s ∈ Finset.range (2 ^ k), slot (lo + hi) s
745	        = ∑ s ∈ Finset.range (2 ^ (k + 1)), slot x s := by
746	      rw [hsplit_sum]
747	      refine Finset.sum_congr rfl fun s hs => ?_
748	      rw [hsum_slot s, hlo_slot s (Finset.mem_range.mp hs), hhi_slot s (Finset.mem_range.mp hs)]
749	    rw [hval, ih (lo + hi) hsum_lt (by rw [htot]; exact hsum), htot]
750	
751	end BaoFour.HTaylor5
752	
753	/-! ## Section 2: Homogeneous Kronecker Monomials & `HPoly5` -/
754	
755	namespace BaoFour.HTaylor5
756	
757	/-- Kronecker base-8 slot index for `(e₀, e₁, e₂, e₃)` (with `e₄ = d - e₀ - e₁ - e₂ - e₃`). -/
758	@[inline] def slotIdx (e0 e1 e2 e3 : Nat) : Nat :=
759	  Nat.add (Nat.mul e0 512) (Nat.add (Nat.mul e1 64) (Nat.add (Nat.mul e2 8) e3))
760	
761	@[inline] def e0Of (s : Nat) : Nat := Nat.mod (Nat.div s 512) 8
762	@[inline] def e1Of (s : Nat) : Nat := Nat.mod (Nat.div s 64) 8
763	@[inline] def e2Of (s : Nat) : Nat := Nat.mod (Nat.div s 8) 8
764	@[inline] def e3Of (s : Nat) : Nat := Nat.mod s 8
765	
766	/-- Predicate characterizing valid degree-`d` slots in `[0, 4096)`. -/
767	def validSlot (d s : Nat) : Prop :=
768	  s < N_SLOTS ∧ e0Of s + e1Of s + e2Of s + e3Of s ≤ d
769	
770	instance (d s : Nat) : Decidable (validSlot d s) := by
771	  unfold validSlot; infer_instance
772	
773	@[inline] def e4Of (d s : Nat) : Nat :=
774	  d - (e0Of s + e1Of s + e2Of s + e3Of s)
775	
776	/-- Exact count `C(d + 4, 4)` of degree-`d` monomials in 5 variables (`d ≤ 7`). -/
777	def N5 : Nat → Nat
778	  | 0 => 1
779	  | 1 => 5
780	  | 2 => 15
781	  | 3 => 35
782	  | 4 => 70
783	  | 5 => 126
784	  | 6 => 210
785	  | 7 => 330
786	  | _ => 0
787	
788	/-- Explicit list of all valid degree-`d` slot indices (exact length `N5 d`). -/
789	def slotList (d : Nat) : List Nat :=
790	  (List.range (d + 1)).flatMap fun e0 =>
791	    (List.range (d + 1 - e0)).flatMap fun e1 =>
792	      (List.range (d + 1 - e0 - e1)).flatMap fun e2 =>
793	        (List.range (d + 1 - e0 - e1 - e2)).map fun e3 =>
794	          slotIdx e0 e1 e2 e3
795	
796	lemma slotIdx_decode {e0 e1 e2 e3 : Nat} (h0 : e0 < 8) (h1 : e1 < 8) (h2 : e2 < 8) (h3 : e3 < 8) :
797	    slotIdx e0 e1 e2 e3 < N_SLOTS ∧
798	    e0Of (slotIdx e0 e1 e2 e3) = e0 ∧
799	    e1Of (slotIdx e0 e1 e2 e3) = e1 ∧
800	    e2Of (slotIdx e0 e1 e2 e3) = e2 ∧
801	    e3Of (slotIdx e0 e1 e2 e3) = e3 := by
802	  set s := e0 * 512 + (e1 * 64 + (e2 * 8 + e3))
803	  have hs_eq : slotIdx e0 e1 e2 e3 = s := rfl
804	  have hd8 : s / 8 = e0 * 64 + (e1 * 8 + e2) := by
805	    have hr : s = e3 + 8 * (e0 * 64 + (e1 * 8 + e2)) := by dsimp [s]; ring
806	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h3, zero_add]
807	  have hm8 : s % 8 = e3 := by
808	    have hr : s = e3 + 8 * (e0 * 64 + (e1 * 8 + e2)) := by dsimp [s]; ring
809	    rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
810	  have hd64 : s / 64 = e0 * 8 + e1 := by
811	    have hr : s = (e2 * 8 + e3) + 64 * (e0 * 8 + e1) := by dsimp [s]; ring
812	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add]
813	  have hd512 : s / 512 = e0 := by
814	    have hr : s = (e1 * 64 + (e2 * 8 + e3)) + 512 * e0 := by dsimp [s]; ring
815	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add]
816	  rw [hs_eq]
817	  simp only [e0Of, e1Of, e2Of, e3Of, N_SLOTS, nat_div_eq, nat_mod_eq, hd512, hd64, hd8, hm8]
818	  refine ⟨by dsimp [s]; omega, Nat.mod_eq_of_lt h0, ?_, ?_, trivial⟩
819	  · have : e0 * 8 + e1 = e1 + 8 * e0 := by ring
820	    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
821	  · have : e0 * 64 + (e1 * 8 + e2) = e2 + 8 * (e0 * 8 + e1) := by ring
822	    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
823	
824	lemma slot_reconstruct {s : Nat} (hs : s < N_SLOTS) :
825	    slotIdx (e0Of s) (e1Of s) (e2Of s) (e3Of s) = s := by
826	  have h1 : s = 8 * (s / 8) + s % 8 := (Nat.div_add_mod s 8).symm
827	  have h2 : s / 8 = 8 * (s / 64) + (s / 8) % 8 := by
828	    have : s / 64 = (s / 8) / 8 := by rw [Nat.div_div_eq_div_mul]
829	    rw [this]; exact (Nat.div_add_mod (s / 8) 8).symm
830	  have h3 : s / 64 = 8 * (s / 512) + (s / 64) % 8 := by
831	    have : s / 512 = (s / 64) / 8 := by rw [Nat.div_div_eq_div_mul]
832	    rw [this]; exact (Nat.div_add_mod (s / 64) 8).symm
833	  have h4 : s / 512 < 8 := by unfold N_SLOTS at hs; omega
834	  have h5 : (s / 512) % 8 = s / 512 := Nat.mod_eq_of_lt h4
835	  simp only [slotIdx, e0Of, e1Of, e2Of, e3Of, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, h5]
836	  linarith
837	
838	lemma mem_slotList_iff {d s : Nat} (hd : d ≤ 7) : s ∈ slotList d ↔ validSlot d s := by
839	  simp only [slotList, List.mem_flatMap, List.mem_map, List.mem_range]
840	  constructor
841	  · rintro ⟨e0, h0, e1, h1, e2, h2, e3, h3, rfl⟩
842	    obtain ⟨hlt, d0, d1e, d2e, d3e⟩ :=
843	      slotIdx_decode (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
844	        (by omega) (by omega) (by omega) (by omega)
845	    exact ⟨hlt, by rw [d0, d1e, d2e, d3e]; omega⟩
846	  · rintro ⟨hlt, hsum⟩
847	    refine ⟨e0Of s, by omega, e1Of s, by omega, e2Of s, by omega, e3Of s, by omega, ?_⟩
848	    exact slot_reconstruct hlt
849	
850	/-- Monomial `x₀^e₀ x₁^e₁ x₂^e₂ x₃^e₃ x₄^e₄` corresponding to degree `d` and slot `s`. -/
851	def monom (d s : Nat) (x : Fin 5 → ℝ) : ℝ :=
852	  (x 0) ^ e0Of s * (x 1) ^ e1Of s * (x 2) ^ e2Of s * (x 3) ^ e3Of s * (x 4) ^ e4Of d s
853	
854	lemma validSlot_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
855	    (hi : validSlot d1 i) (hj : validSlot d2 j) :
856	    validSlot (d1 + d2) (i + j) ∧
857	    e0Of (i + j) = e0Of i + e0Of j ∧
858	    e1Of (i + j) = e1Of i + e1Of j ∧
859	    e2Of (i + j) = e2Of i + e2Of j ∧
860	    e3Of (i + j) = e3Of i + e3Of j ∧
861	    e4Of (d1 + d2) (i + j) = e4Of d1 i + e4Of d2 j := by
862	  rcases hi with ⟨hi_lt, hi_sum⟩
863	  rcases hj with ⟨hj_lt, hj_sum⟩
864	  have he0 : e0Of i + e0Of j < 8 := by omega
865	  have he1 : e1Of i + e1Of j < 8 := by omega
866	  have he2 : e2Of i + e2Of j < 8 := by omega
867	  have he3 : e3Of i + e3Of j < 8 := by omega
868	  have hrec : i + j = slotIdx (e0Of i + e0Of j) (e1Of i + e1Of j)
869	      (e2Of i + e2Of j) (e3Of i + e3Of j) := by
870	    have ri := slot_reconstruct hi_lt
871	    have rj := slot_reconstruct hj_lt
872	    simp only [slotIdx, nat_add_eq, nat_mul_eq] at ri rj ⊢
873	    linarith
874	  obtain ⟨hlt, d0, d1e, d2e, d3e⟩ := slotIdx_decode he0 he1 he2 he3
875	  rw [← hrec] at hlt d0 d1e d2e d3e
876	  refine ⟨⟨hlt, by omega⟩, d0, d1e, d2e, d3e, ?_⟩
877	  simp only [e4Of, d0, d1e, d2e, d3e]; omega
878	
879	lemma monom_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
880	    (hi : validSlot d1 i) (hj : validSlot d2 j) (x : Fin 5 → ℝ) :
881	    monom (d1 + d2) (i + j) x = monom d1 i x * monom d2 j x := by
882	  obtain ⟨_, h0, h1, h2, h3, h4⟩ := validSlot_add hd hi hj
883	  simp only [monom, h0, h1, h2, h3, h4, pow_add]
884	  ring
885	
886	/-- `L∞` norm on `ℝ^5`. -/
887	def normInf (x : Fin 5 → ℝ) : ℝ :=
888	  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i => |x i|)
889	
890	lemma abs_le_normInf (x : Fin 5 → ℝ) (i : Fin 5) : |x i| ≤ normInf x :=
891	  Finset.le_sup' (f := fun i => |x i|) (Finset.mem_univ i)
892	
893	lemma normInf_nonneg (x : Fin 5 → ℝ) : 0 ≤ normInf x :=
894	  le_trans (abs_nonneg (x 0)) (abs_le_normInf x 0)
895	
896	lemma normInf_le_iff {x : Fin 5 → ℝ} {r : ℝ} :
897	    normInf x ≤ r ↔ ∀ i, |x i| ≤ r := by
898	  constructor
899	  · intro h i; exact le_trans (abs_le_normInf x i) h
900	  · intro h; exact Finset.sup'_le _ _ (fun i _ => h i)
901	
902	lemma normInf_pos_of_ne_zero {x : Fin 5 → ℝ} (hx : ∃ i, x i ≠ 0) : 0 < normInf x := by
903	  rcases hx with ⟨i, hi⟩
904	  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_normInf x i)
905	
906	lemma abs_monom_le {d s : Nat} (hs : validSlot d s) (x : Fin 5 → ℝ) :
907	    |monom d s x| ≤ (normInf x) ^ d := by
908	  have hsum : e0Of s + e1Of s + e2Of s + e3Of s + e4Of d s = d := by
909	    have := hs.2; simp only [e4Of]; omega
910	  simp only [monom, abs_mul, abs_pow]
911	  have h0 : |x 0| ^ e0Of s ≤ (normInf x) ^ e0Of s :=
912	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 0) _
913	  have h1 : |x 1| ^ e1Of s ≤ (normInf x) ^ e1Of s :=
914	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 1) _
915	  have h2 : |x 2| ^ e2Of s ≤ (normInf x) ^ e2Of s :=
916	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 2) _
917	  have h3 : |x 3| ^ e3Of s ≤ (normInf x) ^ e3Of s :=
918	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 3) _
919	  have h4 : |x 4| ^ e4Of d s ≤ (normInf x) ^ e4Of d s :=
920	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 4) _
921	  have hnn : 0 ≤ normInf x := normInf_nonneg x
922	  calc |x 0| ^ e0Of s * |x 1| ^ e1Of s * |x 2| ^ e2Of s * |x 3| ^ e3Of s * |x 4| ^ e4Of d s
923	      ≤ (normInf x) ^ e0Of s * (normInf x) ^ e1Of s * (normInf x) ^ e2Of s *
924	        (normInf x) ^ e3Of s * (normInf x) ^ e4Of d s := by
925	          gcongr
926	    _ = (normInf x) ^ (e0Of s + e1Of s + e2Of s + e3Of s + e4Of d s) := by
927	          simp only [pow_add]
928	    _ = (normInf x) ^ d := by rw [hsum]
929	
930	private lemma slotList_length_le : ∀ d : Fin 8, (slotList d.val).length ≤ N5 d.val := by
931	  have hlen : ∀ d, (slotList d).length =
932	      ((List.range (d + 1)).map fun e0 =>
933	        ((List.range (d + 1 - e0)).map fun e1 =>
934	          ((List.range (d + 1 - e0 - e1)).map fun e2 =>
935	            d + 1 - e0 - e1 - e2).sum).sum).sum := by
936	    intro d
937	    simp only [slotList, List.length_flatMap, List.length_map, List.length_range]
938	  intro d
939	  rw [hlen d.val]
940	  fin_cases d <;> decide +kernel
941	
942	lemma card_validSlot_le (d : Fin 8) :
943	    ((Finset.range N_SLOTS).filter (fun s => validSlot d.val s)).card ≤ N5 d.val := by
944	  have hsub : (Finset.range N_SLOTS).filter (fun s => validSlot d.val s) ⊆ (slotList d.val).toFinset := by
945	    intro s hs
946	    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hs ⊢
947	    exact (mem_slotList_iff (by omega)).mpr hs.2
948	  exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (slotList_length_le d))
949	
950	/-- Exact degree-0..7 array stored as 8 unboxed `Nat` fields for zero-closure kernel speed. -/
951	structure Deg8 where
952	  d0 : Nat
953	  d1 : Nat
954	  d2 : Nat
955	  d3 : Nat
956	  d4 : Nat
957	  d5 : Nat
958	  d6 : Nat
959	  d7 : Nat
960	
961	@[inline] def Deg8.get (v : Deg8) : Fin 8 → Nat
962	  | ⟨0, _⟩ => v.d0
963	  | ⟨1, _⟩ => v.d1
964	  | ⟨2, _⟩ => v.d2
965	  | ⟨3, _⟩ => v.d3
966	  | ⟨4, _⟩ => v.d4
967	  | ⟨5, _⟩ => v.d5
968	  | ⟨6, _⟩ => v.d6
969	  | ⟨7, _⟩ => v.d7
970	
971	def Deg8.zero : Deg8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
972	
973	@[inline] def Deg8.add (a b : Deg8) : Deg8 :=
974	  ⟨Nat.add a.d0 b.d0, Nat.add a.d1 b.d1, Nat.add a.d2 b.d2, Nat.add a.d3 b.d3,
975	   Nat.add a.d4 b.d4, Nat.add a.d5 b.d5, Nat.add a.d6 b.d6, Nat.add a.d7 b.d7⟩
976	
977	@[inline] def Deg8.scaleNat (k : Nat) (a : Deg8) : Deg8 :=
978	  ⟨Nat.mul k a.d0, Nat.mul k a.d1, Nat.mul k a.d2, Nat.mul k a.d3,
979	   Nat.mul k a.d4, Nat.mul k a.d5, Nat.mul k a.d6, Nat.mul k a.d7⟩
980	
981	@[inline] def Deg8.allLe (a : Deg8) (lim : Nat) : Bool :=
982	  Nat.ble a.d0 lim && Nat.ble a.d1 lim && Nat.ble a.d2 lim && Nat.ble a.d3 lim &&
983	  Nat.ble a.d4 lim && Nat.ble a.d5 lim && Nat.ble a.d6 lim && Nat.ble a.d7 lim
984	
985	lemma Deg8.get_add (a b : Deg8) (d : Fin 8) : (a.add b).get d = a.get d + b.get d := by
986	  fin_cases d <;> rfl
987	
988	lemma Deg8.get_scaleNat (k : Nat) (a : Deg8) (d : Fin 8) :
989	    (a.scaleNat k).get d = k * a.get d := by
990	  fin_cases d <;> rfl
991	
992	lemma Deg8.allLe_iff {a : Deg8} {lim : Nat} :
993	    a.allLe lim = true ↔ ∀ d : Fin 8, a.get d ≤ lim := by
994	  constructor
995	  · intro h d
996	    simp only [Deg8.allLe, Bool.and_eq_true, Nat.ble_eq] at h
997	    fin_cases d <;> simp only [Deg8.get] <;> tauto
998	  · intro h
999	    simp only [Deg8.allLe, Bool.and_eq_true, Nat.ble_eq]
1000	    refine ⟨⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩, h 7⟩
1001	
1002	/-- Degree-≤7 polynomial in 5 variables, stored as 8 packed homogeneous SWAR `(pos, neg)` pairs. -/
1003	structure HPoly5 where
1004	  p0 : Nat
1005	  n0 : Nat
1006	  p1 : Nat
1007	  n1 : Nat
1008	  p2 : Nat
1009	  n2 : Nat
1010	  p3 : Nat
1011	  n3 : Nat
1012	  p4 : Nat
1013	  n4 : Nat
1014	  p5 : Nat
1015	  n5 : Nat
1016	  p6 : Nat
1017	  n6 : Nat
1018	  p7 : Nat
1019	  n7 : Nat
1020	
1021	@[inline] def HPoly5.pos (h : HPoly5) : Fin 8 → Nat
1022	  | ⟨0, _⟩ => h.p0
1023	  | ⟨1, _⟩ => h.p1
1024	  | ⟨2, _⟩ => h.p2
1025	  | ⟨3, _⟩ => h.p3
1026	  | ⟨4, _⟩ => h.p4
1027	  | ⟨5, _⟩ => h.p5
1028	  | ⟨6, _⟩ => h.p6
1029	  | ⟨7, _⟩ => h.p7
1030	
1031	@[inline] def HPoly5.neg (h : HPoly5) : Fin 8 → Nat
1032	  | ⟨0, _⟩ => h.n0
1033	  | ⟨1, _⟩ => h.n1
1034	  | ⟨2, _⟩ => h.n2
1035	  | ⟨3, _⟩ => h.n3
1036	  | ⟨4, _⟩ => h.n4
1037	  | ⟨5, _⟩ => h.n5
1038	  | ⟨6, _⟩ => h.n6
1039	  | ⟨7, _⟩ => h.n7
1040	
1041	/-- Support and L1-norm validity invariant for a packed `HPoly5`. -/
1042	structure HPoly5.Valid (h : HPoly5) (m : Deg8) : Prop where
1043	  pos_lt : ∀ d : Fin 8, h.pos d < 2 ^ (N_SLOTS * W)
1044	  neg_lt : ∀ d : Fin 8, h.neg d < 2 ^ (N_SLOTS * W)
1045	  pos_supp : ∀ (d : Fin 8) (s : Nat), slot (h.pos d) s ≠ 0 → validSlot d.val s
1046	  neg_supp : ∀ (d : Fin 8) (s : Nat), slot (h.neg d) s ≠ 0 → validSlot d.val s
1047	  l1_le : ∀ d : Fin 8,
1048	    (∑ s ∈ Finset.range N_SLOTS, (slot (h.pos d) s + slot (h.neg d) s)) ≤ m.get d
1049	  m_le : ∀ d : Fin 8, m.get d ≤ M_LIMIT
1050	
1051	lemma HPoly5.Valid.slot_pos_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
1052	    (d : Fin 8) (s : Nat) (hs : s < N_SLOTS) : slot (h.pos d) s < 2 ^ W1 := by
1053	  have h1 : slot (h.pos d) s ≤ ∑ t ∈ Finset.range N_SLOTS, (slot (h.pos d) t + slot (h.neg d) t) :=
1054	    le_trans (Nat.le_add_right _ _)
1055	      (Finset.single_le_sum (f := fun t => slot (h.pos d) t + slot (h.neg d) t)
1056	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1057	  have h2 := le_trans h1 (le_trans (hv.l1_le d) (hv.m_le d))
1058	  have h3 : M_LIMIT < 2 ^ W1 := by
1059	    rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1060	  exact lt_of_le_of_lt h2 h3
1061	
1062	lemma HPoly5.Valid.slot_neg_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
1063	    (d : Fin 8) (s : Nat) (hs : s < N_SLOTS) : slot (h.neg d) s < 2 ^ W1 := by
1064	  have h1 : slot (h.neg d) s ≤ ∑ t ∈ Finset.range N_SLOTS, (slot (h.pos d) t + slot (h.neg d) t) :=
1065	    le_trans (Nat.le_add_left _ _)
1066	      (Finset.single_le_sum (f := fun t => slot (h.pos d) t + slot (h.neg d) t)
1067	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1068	  have h2 := le_trans h1 (le_trans (hv.l1_le d) (hv.m_le d))
1069	  have h3 : M_LIMIT < 2 ^ W1 := by
1070	    rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1071	  exact lt_of_le_of_lt h2 h3
1072	
1073	end BaoFour.HTaylor5
1074	
1075	/-! ## Section 3: `HTaylor5` Operations & Algebraic Soundness -/
1076	
1077	namespace BaoFour.HTaylor5
1078	
1079	/-- Ceiling multiplication in scale `2^64`: `⌈a * b / 2^64⌉`. -/
1080	@[inline] def mulCeilS (a b : Nat) : Nat :=
1081	  Nat.shiftRight (Nat.add (Nat.mul a b) (Nat.sub SCALE 1)) B_SHIFT
1082	
1083	/-- Ceiling integer division `⌈a / b⌉` (valid for `b > 0`). -/
1084	@[inline] def divCeil (a b : Nat) : Nat :=
1085	  Nat.div (Nat.add a (Nat.sub b 1)) b
1086	
1087	/-- Rigorous upper bound on `r^k` in scale `2^64`. -/
1088	def rPowS (r : Nat) : Nat → Nat
1089	  | 0 => SCALE
1090	  | k + 1 => mulCeilS (rPowS r k) r
1091	
1092	lemma mulCeilS_spec (a b : Nat) :
1093	    ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) ≤ (mulCeilS a b : ℝ) / S_REAL := by
1094	  have hS : (0 : ℝ) < S_REAL := S_REAL_pos
1095	  have hnat : a * b ≤ mulCeilS a b * SCALE := by
1096	    simp only [mulCeilS, nat_shr_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, SCALE_eq, B_SHIFT]
1097	    set q := 2 ^ 64
1098	    have hpos : 0 < q := Nat.two_pow_pos 64
1099	    have hdm := Nat.div_add_mod (a * b + (q - 1)) q
1100	    have hml := Nat.mod_lt (a * b + (q - 1)) hpos
1101	    have hmul : q * ((a * b + (q - 1)) / q) = ((a * b + (q - 1)) / q) * q := mul_comm _ _
1102	    omega
1103	  have hreal : (a : ℝ) * (b : ℝ) ≤ (mulCeilS a b : ℝ) * S_REAL := by
1104	    rw [← cast_SCALE]; exact_mod_cast hnat
1105	  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
1106	  nlinarith
1107	
1108	lemma divCeil_spec {a b : Nat} (hb : 0 < b) :
1109	    (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
1110	  have hnat : a ≤ divCeil a b * b := by
1111	    simp only [divCeil, nat_div_eq, nat_add_eq, nat_sub_eq]
1112	    have hdm := Nat.div_add_mod (a + (b - 1)) b
1113	    have hml := Nat.mod_lt (a + (b - 1)) hb
1114	    have hmul : b * ((a + (b - 1)) / b) = ((a + (b - 1)) / b) * b := mul_comm _ _
1115	    omega
1116	  have hreal : (a : ℝ) ≤ (divCeil a b : ℝ) * (b : ℝ) := by exact_mod_cast hnat
1117	  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
1118	  rwa [div_le_iff₀ hb']
1119	
1120	lemma rPowS_spec {r : Nat} {r_real : ℝ} (h0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL) :
1121	    ∀ k : Nat, r_real ^ k ≤ (rPowS r k : ℝ) / S_REAL := by
1122	  intro k
1123	  induction k with
1124	  | zero =>
1125	    rw [pow_zero, rPowS, cast_SCALE, div_self (ne_of_gt S_REAL_pos)]
1126	  | succ k ih =>
1127	    rw [pow_succ, rPowS]
1128	    calc r_real ^ k * r_real
1129	        ≤ ((rPowS r k : ℝ) / S_REAL) * ((r : ℝ) / S_REAL) :=
1130	          mul_le_mul ih hr h0 (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
1131	      _ ≤ (mulCeilS (rPowS r k) r : ℝ) / S_REAL := mulCeilS_spec _ _
1132	
1133	/-- If `x < 2^(2 * N_SLOTS * W)` and all slots `s ≥ N_SLOTS` vanish, then `x < 2^(N_SLOTS * W)`. -/
1134	lemma lt_of_slot_eq_zero_ge {x : Nat} (hx : x < 2 ^ ((2 * N_SLOTS) * W))
1135	    (h0 : ∀ s, N_SLOTS ≤ s → slot x s = 0) : x < 2 ^ (N_SLOTS * W) := by
1136	  have heq : x = ∑ s ∈ Finset.range N_SLOTS, slot x s * (2 ^ W) ^ s := by
1137	    conv_lhs => rw [← sum_slot_eq (2 * N_SLOTS) x hx]
1138	    rw [two_mul, Finset.sum_range_add]
1139	    have htail : ∑ s ∈ Finset.range N_SLOTS, slot x (N_SLOTS + s) * (2 ^ W) ^ (N_SLOTS + s) = 0 :=
1140	      Finset.sum_eq_zero fun s _ => by rw [h0 (N_SLOTS + s) (Nat.le_add_right _ _), zero_mul]
1141	    rw [htail, add_zero]
1142	  rw [heq]
1143	  exact (slot_sum_base_lt N_SLOTS (slot x) (fun s _ => slot_lt x s)).1
1144	
1145	/-- Packed `(pos, neg)` multiplication of two homogeneous components. -/
1146	@[inline] def mulPair (ap an bp bn : Nat) : Nat × Nat :=
1147	  (Nat.add (Nat.mul ap bp) (Nat.mul an bn),
1148	   Nat.add (Nat.mul ap bn) (Nat.mul an bp))
1149	
1150	@[inline] def addPair (a b : Nat × Nat) : Nat × Nat :=
1151	  (Nat.add a.1 b.1, Nat.add a.2 b.2)
1152	
1153	/-- Helper: fiberwise diagonal sum over `range n ×ˢ range n` when all nonzero products have `i + j < n`. -/
1154	private lemma sum_product_diag (n : Nat) (f g : Nat → Nat)
1155	    (hdiag : ∀ i j, f i ≠ 0 → g j ≠ 0 → i + j < n) :
1156	    (∑ s ∈ Finset.range n, ∑ i ∈ Finset.range (s + 1), f i * g (s - i)) =
1157	    (∑ i ∈ Finset.range n, f i) * (∑ j ∈ Finset.range n, g j) := by
1158	  rw [Finset.sum_mul]
1159	  simp_rw [Finset.mul_sum]
1160	  rw [← Finset.sum_product']
1161	  symm
1162	  have hsub : ∑ p ∈ Finset.range n ×ˢ Finset.range n, f p.1 * g p.2 =
1163	      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
1164	        f p.1 * g p.2 := by
1165	    symm
1166	    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
1167	    by_cases h1 : f p.1 = 0
1168	    · simp [h1]
1169	    · by_cases h2 : g p.2 = 0
1170	      · simp [h2]
1171	      · exact absurd (Finset.mem_filter.mpr ⟨hp, hdiag p.1 p.2 h1 h2⟩) hnp
1172	  rw [hsub]
1173	  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Nat × Nat => p.1 + p.2)
1174	    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
1175	  refine Finset.sum_congr rfl fun s hs => ?_
1176	  have hs_lt : s < n := Finset.mem_range.mp hs
1177	  symm
1178	  refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
1179	  · intro i hi
1180	    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
1181	    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
1182	    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
1183	  · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
1184	  · intro p hp
1185	    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
1186	    refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
1187	    exact Prod.ext rfl (by omega)
1188	  · intro i _; rfl
1189	
1190	/-- Helper: if `x` is valid on degree `d1` and `y` on `d2` (`d1 + d2 ≤ 7`) with L1 product `< 2^W`,
1191	    their `Nat` product `x * y` stays `< 2^(N_SLOTS * W)`, is supported on `validSlot (d1 + d2)`,
1192	    has exact convolution slots, and has L1 sum equal to the product of L1 sums. -/
1193	lemma mulNat_homog_spec {d1 d2 x y : Nat} (hd : d1 + d2 ≤ 7)
1194	    (hx_lt : x < 2 ^ (N_SLOTS * W)) (hy_lt : y < 2 ^ (N_SLOTS * W))
1195	    (hx_supp : ∀ s, slot x s ≠ 0 → validSlot d1 s)
1196	    (hy_supp : ∀ s, slot y s ≠ 0 → validSlot d2 s)
1197	    (hsum : (∑ i ∈ Finset.range N_SLOTS, slot x i) *
1198	            (∑ j ∈ Finset.range N_SLOTS, slot y j) < 2 ^ W) :
1199	    x * y < 2 ^ (N_SLOTS * W) ∧
1200	    (∀ s, slot (x * y) s ≠ 0 → validSlot (d1 + d2) s) ∧
1201	    (∀ s, slot (x * y) s = ∑ i ∈ Finset.range (s + 1), slot x i * slot y (s - i)) ∧
1202	    (∑ s ∈ Finset.range N_SLOTS, slot (x * y) s) =
1203	      (∑ i ∈ Finset.range N_SLOTS, slot x i) * (∑ j ∈ Finset.range N_SLOTS, slot y j) := by
1204	  obtain ⟨h2lt, hconv⟩ := slot_mul_of_sum_lt hx_lt hy_lt hsum
1205	  have hsupp : ∀ s, slot (x * y) s ≠ 0 → validSlot (d1 + d2) s := by
1206	    intro s hs
1207	    rw [hconv s] at hs
1208	    obtain ⟨i, hi_mem, hi_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
1209	    have hx_i : slot x i ≠ 0 := left_ne_zero_of_mul hi_nz
1210	    have hy_j : slot y (s - i) ≠ 0 := right_ne_zero_of_mul hi_nz
1211	    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
1212	    have hv := (validSlot_add hd (hx_supp i hx_i) (hy_supp (s - i) hy_j)).1
1213	    rwa [Nat.add_sub_of_le hi_le] at hv
1214	  have h1lt : x * y < 2 ^ (N_SLOTS * W) := by
1215	    refine lt_of_slot_eq_zero_ge h2lt fun s hs => ?_
1216	    by_contra hne
1217	    have hv := hsupp s hne
1218	    have := hv.1
1219	    omega
1220	  have hl1 : (∑ s ∈ Finset.range N_SLOTS, slot (x * y) s) =
1221	      (∑ i ∈ Finset.range N_SLOTS, slot x i) * (∑ j ∈ Finset.range N_SLOTS, slot y j) := by
1222	    simp_rw [hconv]
1223	    exact sum_product_diag N_SLOTS (slot x) (slot y) fun i j hi hj =>
1224	      (validSlot_add hd (hx_supp i hi) (hy_supp j hj)).1.1
1225	  exact ⟨h1lt, hsupp, hconv, hl1⟩
1226	
1227	/-- Specification of `mulPair` on two homogeneous degree components with `d1 + d2 ≤ 7`. -/
1228	lemma mulPair_spec {d1 d2 ap an bp bn m1 m2 : Nat} (hd : d1 + d2 ≤ 7)
1229	    (hap_lt : ap < 2 ^ (N_SLOTS * W)) (han_lt : an < 2 ^ (N_SLOTS * W))
1230	    (hbp_lt : bp < 2 ^ (N_SLOTS * W)) (hbn_lt : bn < 2 ^ (N_SLOTS * W))
1231	    (hap_s : ∀ s, slot ap s ≠ 0 → validSlot d1 s)
1232	    (han_s : ∀ s, slot an s ≠ 0 → validSlot d1 s)
1233	    (hbp_s : ∀ s, slot bp s ≠ 0 → validSlot d2 s)
1234	    (hbn_s : ∀ s, slot bn s ≠ 0 → validSlot d2 s)
1235	    (hm1 : (∑ s ∈ Finset.range N_SLOTS, (slot ap s + slot an s)) ≤ m1)
1236	    (hm2 : (∑ s ∈ Finset.range N_SLOTS, (slot bp s + slot bn s)) ≤ m2)
1237	    (hprod : m1 * m2 < 2 ^ W) :
1238	    (mulPair ap an bp bn).1 < 2 ^ (N_SLOTS * W) ∧
1239	    (mulPair ap an bp bn).2 < 2 ^ (N_SLOTS * W) ∧
1240	    (∀ s, slot (mulPair ap an bp bn).1 s ≠ 0 → validSlot (d1 + d2) s) ∧
1241	    (∀ s, slot (mulPair ap an bp bn).2 s ≠ 0 → validSlot (d1 + d2) s) ∧
1242	    (∑ s ∈ Finset.range N_SLOTS,
1243	      (slot (mulPair ap an bp bn).1 s + slot (mulPair ap an bp bn).2 s)) ≤ m1 * m2 ∧
1244	    (∀ s, ((slot (mulPair ap an bp bn).1 s : ℝ) - (slot (mulPair ap an bp bn).2 s : ℝ)) =
1245	      ∑ i ∈ Finset.range (s + 1),
1246	        ((slot ap i : ℝ) - (slot an i : ℝ)) *
1247	        ((slot bp (s - i) : ℝ) - (slot bn (s - i) : ℝ))) := by
1248	  set Sap := ∑ i ∈ Finset.range N_SLOTS, slot ap i
1249	  set San := ∑ i ∈ Finset.range N_SLOTS, slot an i
1250	  set Sbp := ∑ j ∈ Finset.range N_SLOTS, slot bp j
1251	  set Sbn := ∑ j ∈ Finset.range N_SLOTS, slot bn j
1252	  have h1 : Sap + San ≤ m1 := by
1253	    dsimp only [Sap, San]; rw [← Finset.sum_add_distrib]; exact hm1
1254	  have h2 : Sbp + Sbn ≤ m2 := by
1255	    dsimp only [Sbp, Sbn]; rw [← Finset.sum_add_distrib]; exact hm2
1256	  have hpp := mulNat_homog_spec hd hap_lt hbp_lt hap_s hbp_s
1257	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) h1) (le_trans (Nat.le_add_right _ _) h2)) hprod)
1258	  have hnn := mulNat_homog_spec hd han_lt hbn_lt han_s hbn_s
1259	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_left _ _) h1) (le_trans (Nat.le_add_left _ _) h2)) hprod)
1260	  have hpn := mulNat_homog_spec hd hap_lt hbn_lt hap_s hbn_s
1261	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) h1) (le_trans (Nat.le_add_left _ _) h2)) hprod)
1262	  have hnp := mulNat_homog_spec hd han_lt hbp_lt han_s hbp_s
1263	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_left _ _) h1) (le_trans (Nat.le_add_right _ _) h2)) hprod)
1264	  have hbound_pos : ∀ s < N_SLOTS, slot (ap * bp) s + slot (an * bn) s < 2 ^ W := by
1265	    intro s hs
1266	    have ha : slot (ap * bp) s ≤ Sap * Sbp := by
1267	      rw [← hpp.2.2.2]
1268	      exact Finset.single_le_sum (f := slot (ap * bp)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1269	    have hb : slot (an * bn) s ≤ San * Sbn := by
1270	      rw [← hnn.2.2.2]
1271	      exact Finset.single_le_sum (f := slot (an * bn)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1272	    calc slot (ap * bp) s + slot (an * bn) s
1273	        ≤ Sap * Sbp + San * Sbn := Nat.add_le_add ha hb
1274	      _ ≤ (Sap + San) * (Sbp + Sbn) := by nlinarith
1275	      _ ≤ m1 * m2 := Nat.mul_le_mul h1 h2
1276	      _ < 2 ^ W := hprod
1277	  have hbound_neg : ∀ s < N_SLOTS, slot (ap * bn) s + slot (an * bp) s < 2 ^ W := by
1278	    intro s hs
1279	    have ha : slot (ap * bn) s ≤ Sap * Sbn := by
1280	      rw [← hpn.2.2.2]
1281	      exact Finset.single_le_sum (f := slot (ap * bn)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1282	    have hb : slot (an * bp) s ≤ San * Sbp := by
1283	      rw [← hnp.2.2.2]
1284	      exact Finset.single_le_sum (f := slot (an * bp)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1285	    calc slot (ap * bn) s + slot (an * bp) s
1286	        ≤ Sap * Sbn + San * Sbp := Nat.add_le_add ha hb
1287	      _ ≤ (Sap + San) * (Sbp + Sbn) := by nlinarith
1288	      _ ≤ m1 * m2 := Nat.mul_le_mul h1 h2
1289	      _ < 2 ^ W := hprod
1290	  have hadd_p := add_lt_of_slot_add_lt hpp.1 hnn.1 hbound_pos
1291	  have hadd_n := add_lt_of_slot_add_lt hpn.1 hnp.1 hbound_neg
1292	  simp only [mulPair, nat_add_eq, nat_mul_eq]
1293	  refine ⟨hadd_p.1, hadd_n.1, ?_, ?_, ?_, ?_⟩
1294	  · intro s hs
1295	    rw [hadd_p.2 s] at hs
1296	    by_cases h0 : slot (ap * bp) s = 0
1297	    · rw [h0, zero_add] at hs; exact hnn.2.1 s hs
1298	    · exact hpp.2.1 s h0
1299	  · intro s hs
1300	    rw [hadd_n.2 s] at hs
1301	    by_cases h0 : slot (ap * bn) s = 0
1302	    · rw [h0, zero_add] at hs; exact hnp.2.1 s hs
1303	    · exact hpn.2.1 s h0
1304	  · simp_rw [hadd_p.2, hadd_n.2]
1305	    have hsplit : ∑ s ∈ Finset.range N_SLOTS,
1306	        (slot (ap * bp) s + slot (an * bn) s + (slot (ap * bn) s + slot (an * bp) s))
1307	        = (∑ s ∈ Finset.range N_SLOTS, slot (ap * bp) s) +
1308	          (∑ s ∈ Finset.range N_SLOTS, slot (an * bn) s) +
1309	          ((∑ s ∈ Finset.range N_SLOTS, slot (ap * bn) s) +
1310	           (∑ s ∈ Finset.range N_SLOTS, slot (an * bp) s)) := by
1311	      simp only [Finset.sum_add_distrib]
1312	    rw [hsplit, hpp.2.2.2, hnn.2.2.2, hpn.2.2.2, hnp.2.2.2]
1313	    have heq : Sap * Sbp + San * Sbn + (Sap * Sbn + San * Sbp) = (Sap + San) * (Sbp + Sbn) := by ring
1314	    change Sap * Sbp + San * Sbn + (Sap * Sbn + San * Sbp) ≤ m1 * m2
1315	    rw [heq]; exact Nat.mul_le_mul h1 h2
1316	  · intro s
1317	    rw [hadd_p.2 s, hadd_n.2 s, hpp.2.2.1 s, hnn.2.2.1 s, hpn.2.2.1 s, hnp.2.2.1 s]
1318	    push_cast
1319	    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
1320	    refine Finset.sum_congr rfl fun i _ => by ring
1321	
1322	/-- Specification of `addPair` on two accumulated homogeneous pairs. -/
1323	lemma addPair_spec {d p1 n1 p2 n2 L1 L2 : Nat}
1324	    (hp1 : p1 < 2 ^ (N_SLOTS * W)) (hn1 : n1 < 2 ^ (N_SLOTS * W))
1325	    (hp2 : p2 < 2 ^ (N_SLOTS * W)) (hn2 : n2 < 2 ^ (N_SLOTS * W))
1326	    (hp1_s : ∀ s, slot p1 s ≠ 0 → validSlot d s)
1327	    (hn1_s : ∀ s, slot n1 s ≠ 0 → validSlot d s)
1328	    (hp2_s : ∀ s, slot p2 s ≠ 0 → validSlot d s)
1329	    (hn2_s : ∀ s, slot n2 s ≠ 0 → validSlot d s)
1330	    (hl1 : (∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot n1 s)) ≤ L1)
1331	    (hl2 : (∑ s ∈ Finset.range N_SLOTS, (slot p2 s + slot n2 s)) ≤ L2)
1332	    (hsum : L1 + L2 < 2 ^ W) :
1333	    (addPair (p1, n1) (p2, n2)).1 < 2 ^ (N_SLOTS * W) ∧
1334	    (addPair (p1, n1) (p2, n2)).2 < 2 ^ (N_SLOTS * W) ∧
1335	    (∀ s, slot (addPair (p1, n1) (p2, n2)).1 s ≠ 0 → validSlot d s) ∧
1336	    (∀ s, slot (addPair (p1, n1) (p2, n2)).2 s ≠ 0 → validSlot d s) ∧
1337	    (∑ s ∈ Finset.range N_SLOTS,
1338	      (slot (addPair (p1, n1) (p2, n2)).1 s + slot (addPair (p1, n1) (p2, n2)).2 s)) ≤ L1 + L2 ∧
1339	    (∀ s, ((slot (addPair (p1, n1) (p2, n2)).1 s : ℝ) - (slot (addPair (p1, n1) (p2, n2)).2 s : ℝ)) =
1340	      ((slot p1 s : ℝ) - (slot n1 s : ℝ)) + ((slot p2 s : ℝ) - (slot n2 s : ℝ))) := by
1341	  have hbp : ∀ s < N_SLOTS, slot p1 s + slot p2 s < 2 ^ W := by
1342	    intro s hs
1343	    have h1 := le_trans (Nat.le_add_right _ _)
1344	      (Finset.single_le_sum (f := fun t => slot p1 t + slot n1 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1345	    have h2 := le_trans (Nat.le_add_right _ _)
1346	      (Finset.single_le_sum (f := fun t => slot p2 t + slot n2 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1347	    omega
1348	  have hbn : ∀ s < N_SLOTS, slot n1 s + slot n2 s < 2 ^ W := by
1349	    intro s hs
1350	    have h1 := le_trans (Nat.le_add_left _ _)
1351	      (Finset.single_le_sum (f := fun t => slot p1 t + slot n1 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1352	    have h2 := le_trans (Nat.le_add_left _ _)
1353	      (Finset.single_le_sum (f := fun t => slot p2 t + slot n2 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1354	    omega
1355	  have hap := add_lt_of_slot_add_lt hp1 hp2 hbp
1356	  have han := add_lt_of_slot_add_lt hn1 hn2 hbn
1357	  simp only [addPair, nat_add_eq]
1358	  refine ⟨hap.1, han.1, ?_, ?_, ?_, ?_⟩
1359	  · intro s hs; rw [hap.2 s] at hs
1360	    by_cases h0 : slot p1 s = 0
1361	    · rw [h0, zero_add] at hs; exact hp2_s s hs
1362	    · exact hp1_s s h0
1363	  · intro s hs; rw [han.2 s] at hs
1364	    by_cases h0 : slot n1 s = 0
1365	    · rw [h0, zero_add] at hs; exact hn2_s s hs
1366	    · exact hn1_s s h0
1367	  · simp_rw [hap.2, han.2]
1368	    have hre : ∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot p2 s + (slot n1 s + slot n2 s))
1369	        = (∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot n1 s)) +
1370	          (∑ s ∈ Finset.range N_SLOTS, (slot p2 s + slot n2 s)) := by
1371	      rw [← Finset.sum_add_distrib]
1372	      refine Finset.sum_congr rfl fun s _ => by ring
1373	    rw [hre]; omega
1374	  · intro s; rw [hap.2 s, han.2 s]; push_cast; ring
1375	
1376	/-- Real truncation error of `cancelAndShift` is at most `1 / S_REAL` per slot. -/
1377	lemma cancelAndShift_real_err {p n : Nat}
1378	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
1379	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
1380	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) (s : Nat) :
1381	    |((slot p s : ℝ) - (slot n s : ℝ)) / (S_REAL * S_REAL) -
1382	     ((slot (cancelAndShift p n).1 s : ℝ) - (slot (cancelAndShift p n).2 s : ℝ)) / S_REAL|
1383	      ≤ 1 / S_REAL := by
1384	  obtain ⟨_, _, hcs1, hcs2⟩ := cancelAndShift_spec hp hn hp_lt hn_lt
1385	  rw [hcs1 s, hcs2 s]
1386	  set u := slot p s; set v := slot n s
1387	  have hS : (0 : ℝ) < S_REAL := S_REAL_pos
1388	  have hB : ((2 ^ B_SHIFT : Nat) : ℝ) = S_REAL := by
1389	    rw [S_REAL_eq_two_pow, B_SHIFT]; exact Nat.cast_pow 2 64
1390	  by_cases hle : v ≤ u
1391	  · have hv0 : v - u = 0 := Nat.sub_eq_zero_of_le hle
1392	    rw [hv0, Nat.zero_div, Nat.cast_zero, sub_zero]
1393	    have hdm : ((u - v : Nat) : ℝ) = ((u - v) / 2 ^ B_SHIFT : Nat) * S_REAL + ((u - v) % 2 ^ B_SHIFT : Nat) := by
1394	      have := (Nat.div_add_mod (u - v) (2 ^ B_SHIFT)).symm
1395	      have hcast : ((u - v : Nat) : ℝ) = ((2 ^ B_SHIFT : Nat) : ℝ) * (((u - v) / 2 ^ B_SHIFT : Nat) : ℝ) +
1396	          (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast this
1397	      rw [hcast, hB]; ring
1398	    have hsub : (u : ℝ) - (v : ℝ) = ((u - v : Nat) : ℝ) := by rw [Nat.cast_sub hle]
1399	    have hmod_lt : (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ S_REAL := by
1400	      have hm := le_of_lt (Nat.mod_lt (u - v) (Nat.two_pow_pos B_SHIFT))
1401	      have : (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ ((2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast hm
1402	      rwa [hB] at this
1403	    rw [hsub, hdm]
1404	    have hsimp : (((u - v) / 2 ^ B_SHIFT : Nat) * S_REAL + ((u - v) % 2 ^ B_SHIFT : Nat)) / (S_REAL * S_REAL) -
1405	        (((u - v) / 2 ^ B_SHIFT : Nat) : ℝ) / S_REAL =
1406	        (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) / (S_REAL * S_REAL) := by
1407	      field_simp [ne_of_gt hS]; ring
1408	    rw [hsimp, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hS hS).le)]
1409	    rw [div_le_div_iff₀ (mul_pos hS hS) hS, one_mul]
1410	    exact mul_le_mul_of_nonneg_right hmod_lt hS.le
1411	  · have hle' : u ≤ v := Nat.le_of_not_le hle
1412	    have hu0 : u - v = 0 := Nat.sub_eq_zero_of_le hle'
1413	    rw [hu0, Nat.zero_div, Nat.cast_zero, zero_sub]
1414	    have hdm : ((v - u : Nat) : ℝ) = ((v - u) / 2 ^ B_SHIFT : Nat) * S_REAL + ((v - u) % 2 ^ B_SHIFT : Nat) := by
1415	      have := (Nat.div_add_mod (v - u) (2 ^ B_SHIFT)).symm
1416	      have hcast : ((v - u : Nat) : ℝ) = ((2 ^ B_SHIFT : Nat) : ℝ) * (((v - u) / 2 ^ B_SHIFT : Nat) : ℝ) +
1417	          (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast this
1418	      rw [hcast, hB]; ring
1419	    have hsub : (u : ℝ) - (v : ℝ) = -((v - u : Nat) : ℝ) := by rw [Nat.cast_sub hle']; ring
1420	    have hmod_lt : (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ S_REAL := by
1421	      have hm := le_of_lt (Nat.mod_lt (v - u) (Nat.two_pow_pos B_SHIFT))
1422	      have : (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ ((2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast hm
1423	      rwa [hB] at this
1424	    rw [hsub, hdm]
1425	    have hsimp : -(((v - u) / 2 ^ B_SHIFT : Nat) * S_REAL + ((v - u) % 2 ^ B_SHIFT : Nat)) / (S_REAL * S_REAL) -
1426	        -(((v - u) / 2 ^ B_SHIFT : Nat) : ℝ) / S_REAL =
1427	        -((((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) / (S_REAL * S_REAL)) := by
1428	      field_simp [ne_of_gt hS]; ring
1429	    rw [hsimp, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hS hS).le)]
1430	    rw [div_le_div_iff₀ (mul_pos hS hS) hS, one_mul]
1431	    exact mul_le_mul_of_nonneg_right hmod_lt hS.le
1432	
1433	end BaoFour.HTaylor5
1434	
1435	namespace BaoFour
1436	
1437	/-- The core 5-variable degree-7 homogeneous-remainder Taylor model (`HTaylor<5, 7>`). -/
1438	structure HTaylor5 where
1439	  poly : HTaylor5.HPoly5
1440	  m    : HTaylor5.Deg8
1441	  rad  : HTaylor5.Deg8
1442	  R    : Nat
1443	  r    : Nat
1444	  ok   : Bool
1445	
1446	end BaoFour
1447	
1448	namespace BaoFour.HTaylor5
1449	
1450	/-- Real midpoint value of degree `d`, slot `s` of an `HTaylor5`. -/
1451	noncomputable def signedSlot (t : HTaylor5) (d : Fin 8) (s : Nat) : ℝ :=
1452	  ((slot (t.poly.pos d) s : ℝ) - (slot (t.poly.neg d) s : ℝ)) / S_REAL
1453	
1454	/-- Soundness invariant with an explicit real polynomial `a : Fin 8 → Nat → ℝ`. -/
1455	structure SoundWith (t : HTaylor5) (r_real : ℝ) (f : (Fin 5 → ℝ) → ℝ)
1456	    (a : Fin 8 → Nat → ℝ) : Prop where
1457	  ok_true : t.ok = true
1458	  r_nonneg : 0 ≤ r_real
1459	  r_bound : r_real ≤ (t.r : ℝ) / S_REAL
1460	  valid : t.poly.Valid t.m
1461	  a_supp : ∀ (d : Fin 8) (s : Nat), ¬ validSlot d.val s → a d s = 0
1462	  coeff_bound : ∀ (d : Fin 8) (s : Nat), validSlot d.val s →
1463	    |a d s - signedSlot t d s| ≤ (t.rad.get d : ℝ) / S_REAL
1464	  rem_bound : ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ r_real) →
1465	    |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1466	      ≤ (t.R : ℝ) / S_REAL * (normInf x) ^ 8
1467	
1468	/-- Existential soundness: `t` rigorously encloses `f` on `[-r_real, r_real]^5`. -/
1469	def Sound (t : HTaylor5) (r_real : ℝ) (f : (Fin 5 → ℝ) → ℝ) : Prop :=
1470	  ∃ a, SoundWith t r_real f a
1471	
1472	/-- Exact L1 upper bound on the true degree-`d` polynomial coefficients `∑ |a d s|` (scaled by `2^64`). -/
1473	@[inline] def degL1Upper (t : HTaylor5) (d : Fin 8) : Nat :=
1474	  Nat.add (t.m.get d) (Nat.mul (N5 d.val) (t.rad.get d))
1475	
1476	lemma SoundWith.sum_abs_a_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1477	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (d : Fin 8) :
1478	    (∑ s ∈ Finset.range N_SLOTS, |a d s|) ≤ (degL1Upper t d : ℝ) / S_REAL := by
1479	  have hsplit : ∑ s ∈ Finset.range N_SLOTS, |a d s| =
1480	      ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s| := by
1481	    symm
1482	    refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs_mem hns => ?_
1483	    simp only [Finset.mem_filter, not_and] at hns
1484	    rw [hs.a_supp d s (hns hs_mem), abs_zero]
1485	  rw [hsplit]
1486	  have h1 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s|
1487	      ≤ ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s),
1488	          (|signedSlot t d s| + (t.rad.get d : ℝ) / S_REAL) := by
1489	    refine Finset.sum_le_sum fun s hsm => ?_
1490	    have hv := (Finset.mem_filter.mp hsm).2
1491	    have hcb := hs.coeff_bound d s hv
1492	    have := abs_sub_abs_le_abs_sub (a d s) (signedSlot t d s)
1493	    linarith
1494	  have h2 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |signedSlot t d s|
1495	      ≤ (t.m.get d : ℝ) / S_REAL := by
1496	    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
1497	      (fun _ _ _ => abs_nonneg _)) ?_
1498	    have hpt : ∀ s, |signedSlot t d s| ≤ ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ)) / S_REAL := by
1499	      intro s
1500	      rw [signedSlot, abs_div, abs_of_pos S_REAL_pos]
1501	      refine div_le_div_of_nonneg_right ?_ S_REAL_pos.le
1502	      calc |(slot (t.poly.pos d) s : ℝ) - (slot (t.poly.neg d) s : ℝ)|
1503	          ≤ |(slot (t.poly.pos d) s : ℝ)| + |(slot (t.poly.neg d) s : ℝ)| := abs_sub _ _
1504	        _ = (slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ) := by
1505	            rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
1506	    calc ∑ s ∈ Finset.range N_SLOTS, |signedSlot t d s|
1507	        ≤ ∑ s ∈ Finset.range N_SLOTS,
1508	            ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ)) / S_REAL :=
1509	          Finset.sum_le_sum fun s _ => hpt s
1510	      _ = (∑ s ∈ Finset.range N_SLOTS, ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ))) / S_REAL := by
1511	          rw [Finset.sum_div]
1512	      _ ≤ (t.m.get d : ℝ) / S_REAL :=
1513	          div_le_div_of_nonneg_right (by exact_mod_cast hs.valid.l1_le d) S_REAL_pos.le
1514	  have h3 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), ((t.rad.get d : ℝ) / S_REAL)
1515	      ≤ ((N5 d.val : ℝ) * (t.rad.get d : ℝ)) / S_REAL := by
1516	    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
1517	    exact div_le_div_of_nonneg_right
1518	      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_validSlot_le d) (Nat.cast_nonneg _))
1519	      S_REAL_pos.le
1520	  rw [Finset.sum_add_distrib] at h1
1521	  calc ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s|
1522	      ≤ (t.m.get d : ℝ) / S_REAL + ((N5 d.val : ℝ) * (t.rad.get d : ℝ)) / S_REAL := by linarith
1523	    _ = (degL1Upper t d : ℝ) / S_REAL := by
1524	        simp only [degL1Upper, nat_add_eq, nat_mul_eq]; push_cast; ring
1525	
1526	/-- Homogeneous degree-`d` polynomial evaluation bounded by `degL1Upper t d / S * ‖x‖_∞^d`. -/
1527	lemma SoundWith.abs_deg_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1528	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (d : Fin 8) (x : Fin 5 → ℝ) :
1529	    |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1530	      ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := by
1531	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1532	      ≤ ∑ s ∈ Finset.range N_SLOTS, |a d s| * (normInf x) ^ d.val := by
1533	    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
1534	    rw [abs_mul]
1535	    by_cases hv : validSlot d.val s
1536	    · exact mul_le_mul_of_nonneg_left (abs_monom_le hv x) (abs_nonneg _)
1537	    · rw [hs.a_supp d s hv, abs_zero, zero_mul, zero_mul]
1538	  rw [← Finset.sum_mul] at h1
1539	  exact le_trans h1 (mul_le_mul_of_nonneg_right (hs.sum_abs_a_le d) (pow_nonneg (normInf_nonneg x) _))
1540	
1541	/-- Upper bound on `|P(x)|` over `[-r, r]^5` in scale `2^64`. -/
1542	def polyAbsBound (t : HTaylor5) : Nat :=
1543	  Nat.add (degL1Upper t 0)
1544	    (Nat.add (mulCeilS (degL1Upper t 1) (rPowS t.r 1))
1545	      (Nat.add (mulCeilS (degL1Upper t 2) (rPowS t.r 2))
1546	        (Nat.add (mulCeilS (degL1Upper t 3) (rPowS t.r 3))
1547	          (Nat.add (mulCeilS (degL1Upper t 4) (rPowS t.r 4))
1548	            (Nat.add (mulCeilS (degL1Upper t 5) (rPowS t.r 5))
1549	              (Nat.add (mulCeilS (degL1Upper t 6) (rPowS t.r 6))
1550	                (mulCeilS (degL1Upper t 7) (rPowS t.r 7))))))))
1551	
1552	lemma SoundWith.abs_poly_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1553	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a)
1554	    {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :
1555	    |∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1556	      ≤ (polyAbsBound t : ℝ) / S_REAL := by
1557	  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
1558	  have hterm : ∀ d : Fin 8,
1559	      |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1560	        ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := by
1561	    intro d
1562	    have hnn : (0 : ℝ) ≤ (degL1Upper t d : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1563	    calc |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1564	        ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := hs.abs_deg_le d x
1565	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * r_real ^ d.val :=
1566	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx _) hnn
1567	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * ((rPowS t.r d.val : ℝ) / S_REAL) :=
1568	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound d.val) hnn
1569	      _ ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := mulCeilS_spec _ _
1570	  have h0 : |∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x| ≤ (degL1Upper t 0 : ℝ) / S_REAL := by
1571	    simpa using hs.abs_deg_le 0 x
1572	  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
1573	  rw [Fin.sum_univ_eight]
1574	  simp only [polyAbsBound, nat_add_eq]
1575	  push_cast
1576	  simp only [add_div]
1577	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| ≤ (mulCeilS (degL1Upper t 1) (rPowS t.r 1) : ℝ) / S_REAL := hterm 1
1578	  have h2 : |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| ≤ (mulCeilS (degL1Upper t 2) (rPowS t.r 2) : ℝ) / S_REAL := hterm 2
1579	  have h3 : |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| ≤ (mulCeilS (degL1Upper t 3) (rPowS t.r 3) : ℝ) / S_REAL := hterm 3
1580	  have h4 : |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| ≤ (mulCeilS (degL1Upper t 4) (rPowS t.r 4) : ℝ) / S_REAL := hterm 4
1581	  have h5 : |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| ≤ (mulCeilS (degL1Upper t 5) (rPowS t.r 5) : ℝ) / S_REAL := hterm 5
1582	  have h6 : |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| ≤ (mulCeilS (degL1Upper t 6) (rPowS t.r 6) : ℝ) / S_REAL := hterm 6
1583	  have h7 : |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ (mulCeilS (degL1Upper t 7) (rPowS t.r 7) : ℝ) / S_REAL := hterm 7
1584	  change |∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x| +
1585	    |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
1586	    |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| +
1587	    |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| +
1588	    |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| +
1589	    |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
1590	    |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
1591	    |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ _
1592	  linarith
1593	
1594	/-- Radius around the constant midpoint `signedSlot t 0 0` enclosing `f(x)` on `[-r, r]^5`. -/
1595	def evalRad (t : HTaylor5) : Nat :=
1596	  Nat.add t.rad.d0
1597	    (Nat.add (mulCeilS (degL1Upper t 1) (rPowS t.r 1))
1598	      (Nat.add (mulCeilS (degL1Upper t 2) (rPowS t.r 2))
1599	        (Nat.add (mulCeilS (degL1Upper t 3) (rPowS t.r 3))
1600	          (Nat.add (mulCeilS (degL1Upper t 4) (rPowS t.r 4))
1601	            (Nat.add (mulCeilS (degL1Upper t 5) (rPowS t.r 5))
1602	              (Nat.add (mulCeilS (degL1Upper t 6) (rPowS t.r 6))
1603	                (Nat.add (mulCeilS (degL1Upper t 7) (rPowS t.r 7))
1604	                  (mulCeilS t.R (rPowS t.r 8)))))))))
1605	
1606	private lemma sum_fin8_val (g : Fin 8 → Nat → ℝ) :
1607	    (∑ d : Fin 8, g d d.val) =
1608	      g 0 0 + g 1 1 + g 2 2 + g 3 3 + g 4 4 + g 5 5 + g 6 6 + g 7 7 := by
1609	  rw [Fin.sum_univ_eight]; rfl
1610	
1611	lemma Sound.evalBound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1612	    (hs0 : Sound t r_real f) {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :
1613	    |f x - signedSlot t 0 0| ≤ (evalRad t : ℝ) / S_REAL := by
1614	  rcases hs0 with ⟨a, hs⟩
1615	  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
1616	  have hm0 : monom 0 0 x = 1 := by
1617	    simp [monom, e0Of, e1Of, e2Of, e3Of, e4Of, nat_div_eq, nat_mod_eq]
1618	  have hdeg0 : ∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x = a 0 0 := by
1619	    rw [Finset.sum_eq_single 0]
1620	    · rw [hm0, mul_one]
1621	    · intro s _ hs0
1622	      have hnv : ¬ validSlot 0 s := by
1623	        intro hv
1624	        have hr := slot_reconstruct hv.1
1625	        have := hv.2
1626	        simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr
1627	        omega
1628	      rw [hs.a_supp 0 s hnv, zero_mul]
1629	    · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
1630	  have hv0 : validSlot 0 0 := ⟨by decide, by decide⟩
1631	  have hc0 : |a 0 0 - signedSlot t 0 0| ≤ (t.rad.d0 : ℝ) / S_REAL := hs.coeff_bound 0 0 hv0
1632	  have hRnn : (0 : ℝ) ≤ (t.R : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1633	  have hrem : |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1634	      ≤ (mulCeilS t.R (rPowS t.r 8) : ℝ) / S_REAL := by
1635	    calc |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1636	        ≤ (t.R : ℝ) / S_REAL * (normInf x) ^ 8 := hs.rem_bound x hx
1637	      _ ≤ (t.R : ℝ) / S_REAL * r_real ^ 8 :=
1638	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx 8) hRnn
1639	      _ ≤ (t.R : ℝ) / S_REAL * ((rPowS t.r 8 : ℝ) / S_REAL) :=
1640	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound 8) hRnn
1641	      _ ≤ (mulCeilS t.R (rPowS t.r 8) : ℝ) / S_REAL := mulCeilS_spec _ _
1642	  have hterm : ∀ d : Fin 8,
1643	      |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1644	        ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := by
1645	    intro d
1646	    have hnn : (0 : ℝ) ≤ (degL1Upper t d : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1647	    calc |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1648	        ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := hs.abs_deg_le d x
1649	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * r_real ^ d.val :=
1650	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx _) hnn
1651	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * ((rPowS t.r d.val : ℝ) / S_REAL) :=
1652	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound d.val) hnn
1653	      _ ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := mulCeilS_spec _ _
1654	  have heq : f x - signedSlot t 0 0 =
1655	      (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1656	      (a 0 0 - signedSlot t 0 0) +
1657	      (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1658	      (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1659	      (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1660	      (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1661	      (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1662	      (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x) +
1663	      (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x) := by
1664	    have hsum8 : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) =
1665	        a 0 0 +
1666	        (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1667	        (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1668	        (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1669	        (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1670	        (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1671	        (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x) +
1672	        (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x) := by
1673	      rw [sum_fin8_val (fun d k => ∑ s ∈ Finset.range N_SLOTS, a d s * monom k s x), hdeg0]
1674	    rw [hsum8]; ring
1675	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| ≤ (mulCeilS (degL1Upper t 1) (rPowS t.r 1) : ℝ) / S_REAL := hterm 1
1676	  have h2 : |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| ≤ (mulCeilS (degL1Upper t 2) (rPowS t.r 2) : ℝ) / S_REAL := hterm 2
1677	  have h3 : |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| ≤ (mulCeilS (degL1Upper t 3) (rPowS t.r 3) : ℝ) / S_REAL := hterm 3
1678	  have h4 : |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| ≤ (mulCeilS (degL1Upper t 4) (rPowS t.r 4) : ℝ) / S_REAL := hterm 4
1679	  have h5 : |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| ≤ (mulCeilS (degL1Upper t 5) (rPowS t.r 5) : ℝ) / S_REAL := hterm 5
1680	  have h6 : |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| ≤ (mulCeilS (degL1Upper t 6) (rPowS t.r 6) : ℝ) / S_REAL := hterm 6
1681	  have h7 : |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ (mulCeilS (degL1Upper t 7) (rPowS t.r 7) : ℝ) / S_REAL := hterm 7
1682	  have htri : |f x - signedSlot t 0 0| ≤
1683	      |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x| +
1684	      |a 0 0 - signedSlot t 0 0| +
1685	      |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
1686	      |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| +
1687	      |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| +
1688	      |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| +
1689	      |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
1690	      |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
1691	      |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| := by
1692	    rw [heq]
1693	    linarith [abs_add_le
1694	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1695	       (a 0 0 - signedSlot t 0 0) +
1696	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1697	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1698	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1699	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1700	       (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1701	       (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x))
1702	      (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x),
1703	      abs_add_le
1704	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1705	       (a 0 0 - signedSlot t 0 0) +
1706	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1707	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1708	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1709	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1710	       (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x))
1711	      (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x),
1712	      abs_add_le
1713	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1714	       (a 0 0 - signedSlot t 0 0) +
1715	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1716	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1717	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1718	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x))
1719	      (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x),
1720	      abs_add_le
1721	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1722	       (a 0 0 - signedSlot t 0 0) +
1723	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1724	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1725	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x))
1726	      (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x),
1727	      abs_add_le
1728	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1729	       (a 0 0 - signedSlot t 0 0) +
1730	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1731	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x))
1732	      (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x),
1733	      abs_add_le
1734	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1735	       (a 0 0 - signedSlot t 0 0) +
1736	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x))
1737	      (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x),
1738	      abs_add_le
1739	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1740	       (a 0 0 - signedSlot t 0 0))
1741	      (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x),
1742	      abs_add_le
1743	      (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x)
1744	      (a 0 0 - signedSlot t 0 0)]
1745	  simp only [evalRad, nat_add_eq]; push_cast; simp only [add_div]
1746	  linarith
1747	
1748	/-! ### Section 3A: Constant, Variable, Negation, Addition, Subtraction, Integer Scaling -/
1749	
1750	private lemma scale_le_mLimit : SCALE ≤ M_LIMIT := by
1751	  rw [SCALE_eq, M_LIMIT_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
1752	
1753	private lemma mLimit_lt_half : M_LIMIT < 2 ^ W1 := by
1754	  rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1755	
1756	private lemma two_mul_mLimit_lt_half : 2 * M_LIMIT < 2 ^ W1 := by
1757	  rw [M_LIMIT_eq, W1, ← pow_succ']
1758	  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1759	
1760	private lemma eight_mul_mLimit_sq_lt_half : 8 * (M_LIMIT * M_LIMIT) < 2 ^ W1 := by
1761	  rw [M_LIMIT_eq, W1, ← pow_add]
1762	  have h8 : 8 * 2 ^ (120 + 120) = 2 ^ 243 := by
1763	    have : 8 = 2 ^ 3 := rfl
1764	    rw [this, ← pow_add]
1765	  rw [h8]
1766	  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1767	
1768	private lemma single_slot_spec (v s : Nat) (hv : v < 2 ^ W) (hs : s < N_SLOTS) :
1769	    v * 2 ^ (s * W) < 2 ^ (N_SLOTS * W) ∧
1770	    (∀ t, slot (v * 2 ^ (s * W)) t = if t = s then v else 0) ∧
1771	    (∑ t ∈ Finset.range N_SLOTS, slot (v * 2 ^ (s * W)) t) = v := by
1772	  have hlt : v * 2 ^ (s * W) < 2 ^ (N_SLOTS * W) := by
1773	    have h1 : v * 2 ^ (s * W) < 2 ^ W * 2 ^ (s * W) :=
1774	      Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
1775	    have h2 : 2 ^ W * 2 ^ (s * W) = 2 ^ ((s + 1) * W) := by
1776	      rw [← pow_add, add_mul, one_mul, add_comm]
1777	    rw [h2] at h1
1778	    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs))
1779	  have hslot : ∀ t, slot (v * 2 ^ (s * W)) t = if t = s then v else 0 := by
1780	    intro t
1781	    rw [slot_eq_div_mod]
1782	    by_cases hts : t = s
1783	    · subst hts
1784	      simp only [↓reduceIte, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt hv]
1785	    · simp only [hts, ↓reduceIte]
1786	      rcases Nat.lt_or_gt_of_ne hts with hlt_ts | hgt_ts
1787	      · have hexp : s * W = t * W + (s - t) * W := by
1788	          rw [← add_mul, Nat.add_sub_of_le (Nat.le_of_lt hlt_ts)]
1789	        rw [hexp, pow_add, ← mul_assoc, mul_comm v (2 ^ (t * W)), mul_assoc,
1790	            Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
1791	        have hge : W ≤ (s - t) * W := Nat.le_mul_of_pos_left W (by omega)
1792	        have hdvd : 2 ^ W ∣ 2 ^ ((s - t) * W) := Nat.pow_dvd_pow 2 hge
1793	        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
1794	      · have hle : (s + 1) * W ≤ t * W := Nat.mul_le_mul_right W hgt_ts
1795	        have hlt2 : v * 2 ^ (s * W) < 2 ^ (t * W) := by
1796	          have h1 : v * 2 ^ (s * W) < 2 ^ W * 2 ^ (s * W) :=
1797	            Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
1798	          have h2 : 2 ^ W * 2 ^ (s * W) = 2 ^ ((s + 1) * W) := by
1799	            rw [← pow_add, add_mul, one_mul, add_comm]
1800	          rw [h2] at h1
1801	          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hle)
1802	        rw [Nat.div_eq_of_lt hlt2, Nat.zero_mod]
1803	  have hsum : ∑ t ∈ Finset.range N_SLOTS, slot (v * 2 ^ (s * W)) t = v := by
1804	    simp_rw [hslot]
1805	    rw [Finset.sum_ite_eq' (Finset.range N_SLOTS) s (fun _ => v), ite_eq_left_iff]
1806	    intro h; exact absurd (Finset.mem_range.mpr hs) h
1807	  exact ⟨hlt, hslot, hsum⟩
1808	
1809	private lemma slot0_lt_of_lt_base {v : Nat} (hv : v < 2 ^ W) : v < 2 ^ (N_SLOTS * W) := by
1810	  have := (single_slot_spec v 0 hv (by decide)).1
1811	  simpa using this
1812	
1813	private lemma slot0_spec {v : Nat} (hv : v < 2 ^ W) :
1814	    (∀ t, slot v t = if t = 0 then v else 0) ∧
1815	    (∑ t ∈ Finset.range N_SLOTS, slot v t) = v := by
1816	  have h := single_slot_spec v 0 hv (by decide)
1817	  simpa using h.2
1818	
1819	/-- Constant `HTaylor5` enclosing `c` with `|c - (cPos - cNeg)/2^64| ≤ rad0 / 2^64`. -/

</details>

<details><summary>Tool Result: Grep (`hLocalT1|hLocalT0|hBulkS|hBulkN|local_taylor_bound|taylorBou…`)</summary>

<!-- call_id: tool_SZqtSmZPtYcSkIgAHJhfbJbe -->
BaoFour/ConjectureAssembly.lean:13:1. `hLocalT1`: local punctured neighborhood around `T_1` (`(0, 0, 0, 0, 0)` in `chart5S`),
BaoFour/ConjectureAssembly.lean:14:2. `hLocalT0`: local punctured neighborhood around `T_0` (`(0, 0, 0, -1, 0)` in `chart5S`),
BaoFour/ConjectureAssembly.lean:15:3. `hBulkS`: exterior of both local neighborhoods in `InDomain5S`,
BaoFour/ConjectureAssembly.lean:16:4. `hBulkN`: all of `InDomain5N`.
BaoFour/ConjectureAssembly.lean:83:    (hLocalT1 : ∀ u1 v1 t2 u3 v3 : ℝ,
BaoFour/ConjectureAssembly.lean:88:    (hLocalT0 : ∀ u1 v1 t2 u3 v3 : ℝ,
BaoFour/ConjectureAssembly.lean:93:    (hBulkS : ∀ u1 v1 t2 u3 v3 : ℝ,
BaoFour/ConjectureAssembly.lean:99:    (hBulkN : ∀ u1 v1 t2 u3 v3 : ℝ,
BaoFour/ConjectureAssembly.lean:155:          · exact hLocalT1 u1 v1 t2 u3 v3 hB1.1 hB1.2.1 hB1.2.2.1 hB1.2.2.2.1 hB1.2.2.2.2 hne1
BaoFour/ConjectureAssembly.lean:158:            · exact hLocalT0 u1 v1 t2 u3 v3 hB0.1 hB0.2.1 hB0.2.2.1 hB0.2.2.2.1
BaoFour/ConjectureAssembly.lean:160:            · exact hBulkS u1 v1 t2 u3 v3 hdomS hB1 hB0
BaoFour/ConjectureAssembly.lean:164:    have hlt := hBulkN u1 v1 t2 u3 v3 hdomN
BaoFour/ConjectureAssembly.lean:182:    (hLocalT1 : ∀ u1 v1 t2 u3 v3 : ℝ,
BaoFour/ConjectureAssembly.lean:187:    (hLocalT0 : ∀ u1 v1 t2 u3 v3 : ℝ,
BaoFour/ConjectureAssembly.lean:192:    (hBulkS : ∀ u1 v1 t2 u3 v3 : ℝ,
BaoFour/ConjectureAssembly.lean:198:    (hBulkN : ∀ u1 v1 t2 u3 v3 : ℝ,
BaoFour/ConjectureAssembly.lean:221:    have hres := tetScore_le_phi4_of_chart5_bounds r1 r0 hLocalT1 hLocalT0 hBulkS hBulkN y hy

</details>

<details><summary>Thinking</summary>

The four chart bounds are only hypotheses in ConjectureAssembly.lean — no file provides them yet. The untracked files (FiveDimChart, HTaylor5, TM5Kernel, TM5SWAR, SOSCert6to4, PhiHorner, LocalMinorant, ConjectureAssembly) are work in progress toward discharging them.

Let me check a couple of module docstrings to summarize status: FiveDimChart.lean header, TM5Kernel.lean header, TM5SWAR.lean header, SOSCert6to4.lean header, LocalMinorant.lean header, and check Reduction.lean / ProofCore.lean to see the overall pipeline. Also check what the committed files prove (the chain: Reduction reduces conjecture to some local bound?). Let me look at headers quickly.

</details>

#### Tool Call: Bash (`for f in Reduction.lean ProofCore.lean FiveDimChart.lean TM5…`)
<!-- call_id: tool_Dg2N97Fu9W0uJZbi0WamemEg -->
```json
{
  "command": "for f in Reduction.lean ProofCore.lean FiveDimChart.lean TM5Kernel.lean TM5SWAR.lean SOSCert6to4.lean PhiHorner.lean LocalMinorant.lean LocalNeighborhood.lean Octahedron.lean; do echo \"=== $f ===\"; sed -n '/^\\/-!/,/^-\\//p' BaoFour/$f | head -25; done"
}
```

<details><summary>Tool Result: Bash (`for f in Reduction.lean ProofCore.lean FiveDimChart.lean TM5…`)</summary>

<!-- call_id: tool_Dg2N97Fu9W0uJZbi0WamemEg -->
=== Reduction.lean ===
/-! The strict inequality on the configurations outside the two established strata. -/

namespace BaoFour

/-- The labelled configuration consists of three antipodal pairs. -/
def IsCentrallySymmetric (x : Fin 6 → Vec3) : Prop :=
  ∃ (a b c : Vec3) (σ : Equiv.Perm (Fin 6)), x ∘ σ = antipodalConfiguration a b c

theorem IsOctahedron.isCentrallySymmetric {x : Fin 6 → Vec3} (h : IsOctahedron x) :
    IsCentrallySymmetric x := by
  obtain ⟨a, b, c, σ, _, _, _, _, _, _, hz⟩ := h
  exact ⟨a, b, c, σ, funext hz⟩

/-- The sum of squared volume determinants indexed by increasing four-tuples. -/
theorem tetraSqSum_eq_sum_fourLabels (x : Fin 6 → Vec3) :
    tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) =
      ∑ t ∈ fourLabels, tetDet (x t.1) (x t.2.1) (x t.2.2.1) (x t.2.2.2) ^ 2 := by
  classical
  norm_num [tetraSqSum, fourLabels_eq, Finset.sum_insert, Finset.sum_singleton]
  ring

theorem meanSphericity_eq_zero_of_tetraSqSum_eq_zero {x : Fin 6 → Vec3}
    (h : tetraSqSum (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = 0) :
    meanSphericity x = 0 := by
  rw [tetraSqSum_eq_sum_fourLabels] at h
=== ProofCore.lean ===
/-!  Algebraic pieces used in the six-point problem.

The first lemma is the three-variable AM--GM inequality in a form that is
particularly convenient for determinant estimates.  We keep the proof
polynomial, so it can later be reused by `ring_nf` and `nlinarith` in the
matrix part of the development.
-/
/-!  A denominator identity used in the centrally symmetric slice.

For `x=A+U` and `y=A+V`, put `H=(U+V)/2`,
`B=A+H`, and `E=(U-V)^2/2`.  Then `xy=B^2-E/2` and the
sum of reciprocal cubes has the displayed symmetric form.  The
non-vanishing hypotheses are intentionally explicit so the lemma can
be used with `field_simp` in later analytic reductions.
-/
=== FiveDimChart.lean ===
/-! Two rational stereographic 5D charts covering all four-point configurations on `S^2`
modulo `O(3) × S_4`, exact dot characterizations of the octahedral representatives `T_1` and `T_0`,
and the six-point equality rigidity theorem for configurations with pairwise dot products
in `{0, -1}`. -/

namespace BaoFour

/-- Southern-hemisphere rational stereographic 5D chart (`z₁ ≤ 0` when `u₁² + v₁² ≤ 1`). -/
noncomputable def chart5S (u1 v1 t2 u3 v3 : ℝ) : Fin 4 → Vec3 :=
  let d1 := 1 + u1 ^ 2 + v1 ^ 2
  let d2 := 1 + t2 ^ 2
  let d3 := 1 + u3 ^ 2 + v3 ^ 2
  ![⟨0, 0, 1⟩,
    ⟨2 * u1 / d1, 2 * v1 / d1, (u1 ^ 2 + v1 ^ 2 - 1) / d1⟩,
    ⟨(1 - t2 ^ 2) / d2, 0, 2 * t2 / d2⟩,
    ⟨2 * u3 / d3, (1 - u3 ^ 2 - v3 ^ 2) / d3, 2 * v3 / d3⟩]

/-- Northern-hemisphere rational stereographic 5D chart (`z₁ ≥ 0` when `u₁² + v₁² ≤ 1`). -/
noncomputable def chart5N (u1 v1 t2 u3 v3 : ℝ) : Fin 4 → Vec3 :=
  let d1 := 1 + u1 ^ 2 + v1 ^ 2
  let d2 := 1 + t2 ^ 2
  let d3 := 1 + u3 ^ 2 + v3 ^ 2
  ![⟨0, 0, 1⟩,
    ⟨2 * u1 / d1, 2 * v1 / d1, (1 - u1 ^ 2 - v1 ^ 2) / d1⟩,
    ⟨(1 - t2 ^ 2) / d2, 0, 2 * t2 / d2⟩,
=== TM5Kernel.lean ===
/-! Pure-kernel offset-binary `Nat` interval and 5-variable Taylor model (`TM2_5`, `TM3_5`)
verification engine for 5D branch-and-bound certification of `BaoFourConjecture`.

All computational arithmetic uses kernel-primitive `Nat` operations (`Nat.add`, `Nat.sub`,
`Nat.mul`, `Nat.div`, `Nat.shiftRight`, `Nat.shiftLeft`, `Nat.ble`, `Nat.beq`) at fixed-point
scale `2^50` (`1 ULP ≈ 8.9e-16`) with offset bias `2^84` and magnitude cap `2^64`.
Every interval and Taylor model carries an `ok : Bool` sentinel so all soundness theorems
are completely unconditional (`Mem` holds trivially when `ok = false`). -/

namespace BaoFour.TM5

/-! ### 1. Offset-Binary `Nat` Fixed-Point Arithmetic (`SCALE = 2^50`, `BIAS = 2^84`) -/

/-- Fractional bit-shift (`50` bits, `1 ULP ≈ 8.88e-16`). -/
abbrev SHIFT : Nat := 50

/-- Fixed-point scale `2^50`. -/
abbrev SCALE : Nat := 1125899906842624

/-- `SCALE - 1 = 2^50 - 1`. -/
abbrev SCALE_SUB1 : Nat := 1125899906842623

/-- Signed-encoding offset bias `2^84`. -/
abbrev BIAS : Nat := 19342813113834066795298816

=== TM5SWAR.lean ===
/-! SWAR-accelerated pure-kernel 5-variable Taylor model engine (`K = 2, 3, 4`) using
degree-guarded mixed-radix Kronecker packing into a single `Nat` (`SW = 176`, `B_SHIFT = 50`,
`L1_CAP = 2^84`), 3-multiplication Karatsuba sign-split `(pos, neg)` arithmetic, O(1) horizontal
degree-L1 norms via `onesDeg`, O(1) constant-shift bitwise `restrictHalf`, concave secant `sqrt`
minorants, division-free `Φ · N_sec³ - D² > 0` pruning, and `MIv`-only fast cut support.

All computational arithmetic uses pure kernel-checked `Nat` operations (zero `Float`, zero
`native_decide`, zero `sorry`, only standard Lean axioms `[propext, Classical.choice, Quot.sound]`).
-/
/-! ### 1. Analytic Lemmas (Concave Secant, Division-Free Cut, `N / (108 L)`, `K = 4` Taylor) -/

/-- Concave secant lower bound for `Real.sqrt` on `[a, b]` (valid down to `a = 0`, `0 < b`):
`0 ≤ √a + (t - a) / (√a + √b) ≤ √t`. -/
theorem sqrt_secant_le {a b t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ b) (hb : 0 < b) :
    0 ≤ Real.sqrt a + (t - a) / (Real.sqrt a + Real.sqrt b) ∧
    Real.sqrt a + (t - a) / (Real.sqrt a + Real.sqrt b) ≤ Real.sqrt t := by
  have ht : 0 ≤ t := ha.trans hat
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have hst : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hden : 0 < Real.sqrt a + Real.sqrt b := by linarith only [hsa, hsb]
  have hta : 0 ≤ t - a := sub_nonneg.mpr hat
  have hs_at : Real.sqrt a ≤ Real.sqrt t := Real.sqrt_le_sqrt hat
  have hs_tb : Real.sqrt t ≤ Real.sqrt b := Real.sqrt_le_sqrt htb
  refine ⟨add_nonneg hsa (div_nonneg hta hden.le), ?_⟩
=== SOSCert6to4.lean ===
/-!
# Exact Degree-8 Pure-Scalar 5-Square SOS Certificate (`6 → 4` Reduction)

This module formalizes the exact `ℚ(√3)` 5-square edge-sum-of-squares certificate
(`DEG8_PURE_SCALAR_5SQ_SUPER_CHAMPION`, max polynomial degree 8 in pairwise dot products):

* 3 cheap degree-`≤ 7` antisymmetric pseudoscalar squares (`Ep_odd_d2`, weights `w1, w2, w3 > 0`),
* 2 degree-`≤ 8` symmetric scalar squares (`Es_sym_d4`, weights `w4, w5 > 0`).

Using the factored 2-square formula over the 6 unordered pairs of a 4-tuple `(a, b, c, d)`,
we prove:
1. `w1_pos` .. `w5_pos` (strict positivity of all 5 exact `ℚ(√3)` weights),
2. `sum_phi4_le_oct` (exact 6-to-4 reduction `∑ t ∈ fourLabels, phi4 ... ≤ 6 / (2 + √3) ^ 3`),
3. `phi4_eq_of_dot_eq` (exact `O(3)` invariance, including improper reflections),
4. `phi4_perm` (exact `S_4` permutation invariance),
5. `phi4_T1_eq` and `phi4_T0_eq` (exact kernel-verified octahedral values at `T_1` and `T_0`).
-/
/-! ### 1. Exact Octahedral Constant and `ℚ(√3)` Weights -/

/-- Exact octahedral six-point score `6 / (2 + √3)^3 = 156 - 90√3`. -/
lemma octConst_eq : 6 / (2 + Real.sqrt 3) ^ 3 = 156 - 90 * Real.sqrt 3 := by
  have hpos : (0 : ℝ) < 2 + Real.sqrt 3 := by positivity
  have hne : (2 + Real.sqrt 3) ^ 3 ≠ 0 := by positivity
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_eq_iff hne]
=== PhiHorner.lean ===
/-!
# Dyadic Constant Enclosures & Horner-Factored Evaluation Bridge for `phi4`

Shared verification bridge imported by both `LocalT1T0Cert.lean` (`HTaylor5`, scale `2^64`)
and `Bulk5DCert*.lean` (`TM5Kernel`/`TM5SWAR`, scale `2^50`):

1. **Exact 1-ULP Dyadic Enclosures** (`hi = lo + 1`) at BOTH scales `2^50` and `2^64` for:
   - `Real.sqrt 3`, `1 / Real.sqrt 3`, `regTetBound = 1 / (48 * Real.sqrt 3)`,
   - `octConst15 = (6 / (2 + Real.sqrt 3)^3) / 15`,
   - `w1, w2, w3, w4, w5` and `w1 / 3, w2 / 3, w3 / 3, w4 / 3, w5 / 3`,
   - `AreaPolynomial` coefficients `areaC0, areaC1, areaC2, areaC3`.
2. **Exact Horner-Factored Equivalence Lemmas**:
   - Shared-monomial Horner-in-`tij` form `phi4Horner` matching `eval_phi_deg8` term-for-term,
   - `phi4_eq_horner : phi4 a b c d = phi4Horner a b c d` (pure algebra, zero coordinate blowup).
3. **Sparse `chart5S` / `chart5N` Determinant, Dot-Product, and Face-Area Identities**:
   - Sparse formulas for `det3`, `tetDet`, dot products, and unit-sphere face squared double areas
     whenever `P 0 = ⟨0, 0, 1⟩` and `(P 2).y = 0`, specialized to `chart5S` and `chart5N`.
-/
/-! ### 1. Exact Constants & High-Precision `√3` Anchor -/

/-- Octahedral per-tetrahedron constant `(6 / (2 + √3)^3) / 15`. -/
noncomputable def octConst15 : ℝ := (6 / (2 + Real.sqrt 3) ^ 3) / 15

/-- Regular-tetrahedron score `1 / (48 √3)`. -/
noncomputable def regTetBound : ℝ := 1 / (48 * Real.sqrt 3)
=== LocalMinorant.lean ===
/-! Pure-polynomial degree-4 Bernstein minorants for `Real.sqrt` at `t₀ = 3, 4`,
the 6-edge collapsed-face cut, area-over-edge bound, sharp diameter cuts (`K = 29` and
`K = 100` for `0 < L ≤ 2`), concavity secant bound for `Real.sqrt`, and exact monotone
endpoint Taylor remainder bounds of orders `K = 2, 3` for `Real.sqrt`, `t⁻¹`, and `(t⁻¹)^3`. -/

namespace BaoFour

/-! ### 1. Pure-polynomial degree-4 Bernstein minorants (`c₄ = 1/16`) -/

/-- Degree-4 Taylor minorant polynomial for `√3 · √t` centered at `t₀ = 3` (`c₄ = 1/16`). -/
noncomputable def P3 (t : ℝ) : ℝ :=
  -t ^ 4 / 432 + 5 * t ^ 3 / 144 - 11 * t ^ 2 / 48 + 19 * t / 16 + 3 / 4

/-- Degree-4 Taylor minorant polynomial for `2 · √t` centered at `t₀ = 4` (`c₄ = 1/16`). -/
noncomputable def P4 (t : ℝ) : ℝ :=
  -t ^ 4 / 1024 + 5 * t ^ 3 / 256 - 11 * t ^ 2 / 64 + 19 * t / 16 + 1

/-- On `[3/2, 6]`, `P3 t / √3` is nonnegative and bounded above by `√t`. -/
theorem P3_div_sqrt3_le_sqrt {t : ℝ} (hlo : 3 / 2 ≤ t) (hhi : t ≤ 6) :
    0 ≤ P3 t / Real.sqrt 3 ∧ P3 t / Real.sqrt 3 ≤ Real.sqrt t := by
  let u := t - 3 / 2
  let v := 6 - t
  have hu : 0 ≤ u := sub_nonneg.mpr hlo
  have hv : 0 ≤ v := sub_nonneg.mpr hhi
  have hP3_nonneg : 0 ≤ P3 t := by
=== LocalNeighborhood.lean ===
/-! The transverse chart yields a neighborhood of the entire octahedral locus. -/

namespace BaoFour.Local

open Filter Topology

private def pairData (x : Fin 6 → Vec3) (f : ℝ → ℝ → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, f (x 0).y (x 1).y, f (x 0).z (x 1).z],
    ![f (x 2).x (x 3).x, 0, f (x 2).z (x 3).z],
    ![f (x 4).x (x 5).x, f (x 4).y (x 5).y, 0]]

private noncomputable def parameters (x : Fin 6 → Vec3) : TangentParameters :=
  ⟨pairData x (fun a b => (a + b) / 2), pairData x (fun a b => (a - b) / 2)⟩

private theorem parameters_base : parameters octahedron = 0 := by
  apply Prod.ext <;> funext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [parameters, pairData, octahedron, e₁, ne₁, e₂, ne₂, e₃, ne₃]

private theorem parameters_continuousAt {P : Type*} [TopologicalSpace P]
    {x : P → Fin 6 → Vec3} {p : P}
    (hc : ∀ i, CoordinatesContinuousAt (fun q => x q i) p) :
    ContinuousAt (fun q => parameters (x q)) p := by
  have hdata (f : ℝ → ℝ → ℝ)
      (hf : ∀ (u v : P → ℝ), ContinuousAt u p → ContinuousAt v p →
        ContinuousAt (fun q => f (u q) (v q)) p) :
=== Octahedron.lean ===
/-! Explicit determinant checks for the six vertices of the regular octahedron.
The determinant convention is six times the oriented tetrahedron volume.
-/


</details>

<details><summary>Thinking</summary>

Now I have a clear picture. Let me also check the end of HTaylor5.lean (line 7043 mentions the local bound proof) and whether a local certificate theorem is stated/proven there. And check if anything actually discharges hLocalT1 etc. Since grep showed hLocalT1 etc. only appear in ConjectureAssembly.lean, the four bounds are open obligations. But HTaylor5.lean line 7043 says "function on [-1/16,1/16]^5 \ {0} purely via decide +kernel" — let me check what that theorem is.

</details>

#### Tool Call: Read (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)
<!-- call_id: tool_UaXE4JttBy3Woh5drB6azYc9 -->
```json
{
  "path": "/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean"
}
```

<details><summary>Tool Result: Read (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)</summary>

<!-- call_id: tool_UaXE4JttBy3Woh5drB6azYc9 -->
1	import Mathlib
2	
3	/-!
4	# Verified 5-Variable Homogeneous-Remainder Taylor Model (`HTaylor<5, 7>`) + 20×20 SOS Engine
5	
6	This module provides a pure-kernel (`decide +kernel`, zero extra axioms) rigorous multivariate
7	Taylor model of total degree `K = 7` in 5 variables (`792` monomials) together with a
8	20×20 weighted-box Sum-of-Squares + Gershgorin/Frobenius local positivity verifier.
9	-/
10	
11	namespace BaoFour.HTaylor5
12	
13	/-! ## Section 1: Fixed-Point & SWAR Packed-Slot Primitives -/
14	
15	/-- Bits per packed monomial slot. -/
16	def W : Nat := 256
17	
18	/-- Guard bit position inside each slot (`W - 1`). -/
19	def W1 : Nat := 255
20	
21	/-- Fixed-point fractional bits (`scale = 2^64`). -/
22	def B_SHIFT : Nat := 64
23	
24	/-- Retained bits after right-shifting by `B_SHIFT` (`W - B_SHIFT`). -/
25	def KEEP_BITS : Nat := 192
26	
27	/-- Log2 of total slot capacity (`2^12 = 4096 > 7 * 512 = 3584`). -/
28	def LOG_SLOTS : Nat := 12
29	
30	/-- Total slot capacity (`4096`). -/
31	def N_SLOTS : Nat := 4096
32	
33	/-- Fixed-point scale `2^64` as a `Nat`. -/
34	def SCALE : Nat := Nat.shiftLeft 1 B_SHIFT
35	
36	/-- Slot base `2^256` as a `Nat`. -/
37	def BASE : Nat := Nat.shiftLeft 1 W
38	
39	/-- Half-slot guard bound `2^255` as a `Nat`. -/
40	def HALF : Nat := Nat.shiftLeft 1 W1
41	
42	/-- Safe per-degree L1 bound `2^120` ensuring `8 * M_LIMIT^2 < 2^243 < 2^255`. -/
43	def M_LIMIT : Nat := Nat.shiftLeft 1 120
44	
45	/-- Fixed-point scale `2^64` as a real number. -/
46	noncomputable def S_REAL : ℝ := (SCALE : ℝ)
47	
48	-- Bridge lemmas from direct-`Nat` kernel primitives to standard arithmetic/bitwise operators.
49	private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
50	private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
51	private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
52	private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
53	private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
54	private lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
55	private lemma nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
56	private lemma nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
57	
58	lemma SCALE_eq : SCALE = 2 ^ 64 := by decide
59	lemma BASE_eq : BASE = 2 ^ W := by decide
60	lemma HALF_eq : HALF = 2 ^ W1 := by decide
61	lemma M_LIMIT_eq : M_LIMIT = 2 ^ 120 := by decide
62	
63	lemma S_REAL_pos : (0 : ℝ) < S_REAL := by
64	  unfold S_REAL; exact Nat.cast_pos.mpr (by rw [SCALE_eq]; exact Nat.two_pow_pos 64)
65	
66	lemma cast_SCALE : (SCALE : ℝ) = S_REAL := rfl
67	
68	lemma S_REAL_eq_two_pow : S_REAL = (2 : ℝ) ^ (64 : Nat) := by
69	  rw [← cast_SCALE, SCALE_eq]; exact Nat.cast_pow 2 64
70	
71	/-- Extract slot `s` (a `W`-bit unsigned integer) from packed `Nat` `x`. -/
72	@[inline] def slot (x s : Nat) : Nat :=
73	  Nat.mod (Nat.shiftRight x (Nat.mul s W)) BASE
74	
75	lemma slot_eq_div_mod (x s : Nat) : slot x s = (x / 2 ^ (s * W)) % 2 ^ W := by
76	  simp only [slot, BASE_eq, nat_mod_eq, nat_shr_eq, nat_mul_eq]
77	
78	lemma slot_lt (x s : Nat) : slot x s < 2 ^ W := by
79	  rw [slot_eq_div_mod]
80	  exact Nat.mod_lt _ (by positivity)
81	
82	lemma slot_zero (s : Nat) : slot 0 s = 0 := by
83	  simp [slot_eq_div_mod]
84	
85	lemma slot_eq_zero_of_lt {x s : Nat} (hx : x < 2 ^ (s * W)) : slot x s = 0 := by
86	  rw [slot_eq_div_mod, Nat.div_eq_of_lt hx, Nat.zero_mod]
87	
88	lemma slot_div_base (x s : Nat) : slot (x / 2 ^ W) s = slot x (s + 1) := by
89	  rw [slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
90	  congr 2; ring
91	
92	lemma testBit_slot (x s j : Nat) :
93	    (slot x s).testBit j = (decide (j < W) && x.testBit (s * W + j)) := by
94	  rw [slot_eq_div_mod, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]
95	
96	/-- If `x < 2^(n * W)` then `x` equals the base-`2^W` expansion of its first `n` slots. -/
97	lemma sum_slot_eq (n : Nat) : ∀ x : Nat, x < 2 ^ (n * W) →
98	    ∑ s ∈ Finset.range n, slot x s * (2 ^ W) ^ s = x := by
99	  induction n with
100	  | zero =>
101	    intro x hx
102	    simp only [zero_mul, pow_zero, Nat.lt_one_iff] at hx
103	    simp [hx]
104	  | succ n ih =>
105	    intro x hx
106	    rw [Finset.sum_range_succ']
107	    simp only [pow_zero, mul_one]
108	    have hdiv_lt : x / 2 ^ W < 2 ^ (n * W) := by
109	      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
110	      simpa [Nat.succ_mul, add_comm] using hx
111	    have h1 : ∑ s ∈ Finset.range n, slot x (s + 1) * (2 ^ W) ^ (s + 1) =
112	        (∑ s ∈ Finset.range n, slot (x / 2 ^ W) s * (2 ^ W) ^ s) * 2 ^ W := by
113	      rw [Finset.sum_mul]
114	      refine Finset.sum_congr rfl fun s _ => ?_
115	      rw [slot_div_base, pow_succ]; ring
116	    rw [h1, ih (x / 2 ^ W) hdiv_lt]
117	    have h0 : slot x 0 = x % 2 ^ W := by simp [slot_eq_div_mod]
118	    rw [h0, mul_comm (x / 2 ^ W)]
119	    exact Nat.div_add_mod x (2 ^ W)
120	
121	/-- Uniqueness of base-`2^W` digits: if every `c s < 2^W`, `slot` recovers `c`. -/
122	lemma slot_sum_base_lt (n : Nat) (c : Nat → Nat) (hc : ∀ s < n, c s < 2 ^ W) :
123	    (∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s) < 2 ^ (n * W) ∧
124	    ∀ k, slot (∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s) k = if k < n then c k else 0 := by
125	  induction n generalizing c with
126	  | zero =>
127	    simp [slot_zero]
128	  | succ n ih =>
129	    have hc' : ∀ s < n, c (s + 1) < 2 ^ W := fun s hs => hc (s + 1) (Nat.succ_lt_succ hs)
130	    obtain ⟨hlt, hslot⟩ := ih (fun s => c (s + 1)) hc'
131	    set S := ∑ s ∈ Finset.range n, c (s + 1) * (2 ^ W) ^ s
132	    have hrew : ∑ s ∈ Finset.range (n + 1), c s * (2 ^ W) ^ s = c 0 + 2 ^ W * S := by
133	      rw [Finset.sum_range_succ', add_comm]
134	      simp only [pow_zero, mul_one]
135	      congr 1
136	      rw [Finset.mul_sum]
137	      refine Finset.sum_congr rfl fun s _ => ?_
138	      rw [pow_succ]; ring
139	    have hc0 : c 0 < 2 ^ W := hc 0 (Nat.zero_lt_succ n)
140	    rw [hrew]
141	    constructor
142	    · calc c 0 + 2 ^ W * S
143	          < 2 ^ W + 2 ^ W * S := Nat.add_lt_add_right hc0 _
144	        _ = 2 ^ W * (S + 1) := by ring
145	        _ ≤ 2 ^ W * 2 ^ (n * W) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
146	        _ = 2 ^ ((n + 1) * W) := by rw [← pow_add, Nat.succ_mul, add_comm]
147	    · intro k
148	      cases k with
149	      | zero =>
150	        simp only [Nat.zero_lt_succ, ↓reduceIte, slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one]
151	        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
152	      | succ k =>
153	        rw [← slot_div_base]
154	        have hdiv : (c 0 + 2 ^ W * S) / 2 ^ W = S := by
155	          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc0, zero_add]
156	        rw [hdiv, hslot k]
157	        by_cases hk : k < n
158	        · simp [hk, Nat.succ_lt_succ hk]
159	        · have hk' : ¬ k + 1 < n + 1 := by omega
160	          simp [hk, hk']
161	
162	/-- Exact slot-wise addition when no slot overflows `2^W`. -/
163	lemma slot_add_of_lt {a b : Nat} (h : ∀ s, slot a s + slot b s < 2 ^ W) :
164	    ∀ s, slot (a + b) s = slot a s + slot b s := by
165	  intro s
166	  induction s generalizing a b with
167	  | zero =>
168	    have h0 := h 0
169	    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0 ⊢
170	    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
171	  | succ s ih =>
172	    have h0 := h 0
173	    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0
174	    have hdiv : (a + b) / 2 ^ W = a / 2 ^ W + b / 2 ^ W := by
175	      have ha := (Nat.div_add_mod a (2 ^ W)).symm
176	      have hb := (Nat.div_add_mod b (2 ^ W)).symm
177	      have heq : a + b = (a % 2 ^ W + b % 2 ^ W) + 2 ^ W * (a / 2 ^ W + b / 2 ^ W) := by
178	        linarith
179	      rw [heq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
180	    rw [← slot_div_base, hdiv, ← slot_div_base a, ← slot_div_base b]
181	    exact ih fun t => by rw [slot_div_base, slot_div_base]; exact h (t + 1)
182	
183	/-- Exact bound on `a + b` when both are `< 2^(n * W)` and no slot overflows `2^W`. -/
184	lemma add_lt_of_slot_add_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
185	    (h : ∀ s < n, slot a s + slot b s < 2 ^ W) :
186	    a + b < 2 ^ (n * W) ∧ ∀ s, slot (a + b) s = slot a s + slot b s := by
187	  have hall : ∀ s, slot a s + slot b s < 2 ^ W := by
188	    intro s
189	    by_cases hs : s < n
190	    · exact h s hs
191	    · have hle : n * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
192	      have ha0 : slot a s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
193	      have hb0 : slot b s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
194	      rw [ha0, hb0]; positivity
195	  have hsum : a + b = ∑ s ∈ Finset.range n, (slot a s + slot b s) * (2 ^ W) ^ s := by
196	    conv_lhs => rw [← sum_slot_eq n a ha, ← sum_slot_eq n b hb]
197	    rw [← Finset.sum_add_distrib]
198	    refine Finset.sum_congr rfl fun s _ => (add_mul _ _ _).symm
199	  constructor
200	  · rw [hsum]
201	    exact (slot_sum_base_lt n (fun s => slot a s + slot b s) h).1
202	  · exact slot_add_of_lt hall
203	
204	/-- Exact slot-wise subtraction when both `a, b < 2^(n * W)` and `slot b s ≤ slot a s`. -/
205	lemma sub_lt_of_slot_le {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
206	    (h : ∀ s < n, slot b s ≤ slot a s) :
207	    a - b < 2 ^ (n * W) ∧ ∀ s, slot (a - b) s = slot a s - slot b s := by
208	  set c : Nat → Nat := fun s => slot a s - slot b s
209	  have hc : ∀ s < n, c s < 2 ^ W := fun s _ => lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt a s)
210	  obtain ⟨hXlt, hXslot⟩ := slot_sum_base_lt n c hc
211	  set X := ∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s
212	  have hXadd : X + b = a := by
213	    rw [← sum_slot_eq n b hb, ← sum_slot_eq n a ha]
214	    dsimp only [X, c]
215	    rw [← Finset.sum_add_distrib]
216	    refine Finset.sum_congr rfl fun s hs => ?_
217	    have hle := h s (Finset.mem_range.mp hs)
218	    rw [← add_mul, Nat.sub_add_cancel hle]
219	  have hsub : a - b = X := by omega
220	  rw [hsub]
221	  refine ⟨hXlt, fun s => ?_⟩
222	  rw [hXslot s]
223	  by_cases hs : s < n
224	  · simp [hs, c]
225	  · have hle : n * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
226	    have ha0 : slot a s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
227	    have hb0 : slot b s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
228	    simp [hs, ha0, hb0]
229	
230	/-- Slot-wise bitwise AND. -/
231	lemma slot_land (a b s : Nat) : slot (a &&& b) s = (slot a s) &&& (slot b s) := by
232	  apply Nat.eq_of_testBit_eq
233	  intro j
234	  simp only [Nat.testBit_and, testBit_slot]
235	  by_cases hj : j < W <;> simp [hj]
236	
237	lemma land_lt_of_left_lt {a b B : Nat} (ha : a < B) : a &&& b < B :=
238	  lt_of_le_of_lt Nat.and_le_left ha
239	
240	/-- Exact slot-wise Kronecker convolution via `Nat.mul` when L1 product `< 2^W`. -/
241	lemma slot_mul_of_sum_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
242	    (hsum : (∑ i ∈ Finset.range n, slot a i) * (∑ j ∈ Finset.range n, slot b j) < 2 ^ W) :
243	    a * b < 2 ^ ((2 * n) * W) ∧
244	    ∀ s, slot (a * b) s = ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i) := by
245	  set c : Nat → Nat := fun s => ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i)
246	  have ha0 : ∀ i, n ≤ i → slot a i = 0 := fun i hi =>
247	    slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hi)))
248	  have hb0 : ∀ j, n ≤ j → slot b j = 0 := fun j hj =>
249	    slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hj)))
250	  have hc_lt : ∀ s, c s < 2 ^ W := by
251	    intro s
252	    refine lt_of_le_of_lt ?_ hsum
253	    have hle1 : c s ≤ ∑ i ∈ Finset.range n, slot a i * (∑ j ∈ Finset.range n, slot b j) := by
254	      have hrew : c s = ∑ i ∈ Finset.range (s + 1),
255	          if i < n ∧ s - i < n then slot a i * slot b (s - i) else 0 := by
256	        refine Finset.sum_congr rfl fun i _ => ?_
257	        by_cases h1 : i < n
258	        · by_cases h2 : s - i < n
259	          · simp [h1, h2]
260	          · simp [h1, h2, hb0 (s - i) (Nat.le_of_not_lt h2)]
261	        · simp [h1, ha0 i (Nat.le_of_not_lt h1)]
262	      rw [hrew]
263	      have hsub : ∑ i ∈ Finset.range (s + 1),
264	            (if i < n ∧ s - i < n then slot a i * slot b (s - i) else 0)
265	          ≤ ∑ i ∈ Finset.range n,
266	            (if i ≤ s ∧ s - i < n then slot a i * slot b (s - i) else 0) := by
267	        rw [← Finset.sum_filter, ← Finset.sum_filter]
268	        refine Finset.sum_le_sum_of_subset fun i hi => ?_
269	        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
270	        omega
271	      refine le_trans hsub (Finset.sum_le_sum fun i _ => ?_)
272	      split_ifs with hcond
273	      · exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcond.2))
274	      · exact Nat.zero_le _
275	    rw [← Finset.sum_mul] at hle1
276	    exact hle1
277	  have hab : a * b = ∑ s ∈ Finset.range (2 * n), c s * (2 ^ W) ^ s := by
278	    rw [← sum_slot_eq n a ha, ← sum_slot_eq n b hb, Finset.sum_mul]
279	    simp_rw [Finset.mul_sum]
280	    have h1 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, slot a i * (2 ^ W) ^ i * (slot b j * (2 ^ W) ^ j)
281	        = ∑ p ∈ Finset.range n ×ˢ Finset.range n, (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2) := by
282	      rw [Finset.sum_product]
283	      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
284	      rw [pow_add]; ring
285	    rw [h1]
286	    have hfib : ∑ p ∈ Finset.range n ×ˢ Finset.range n, (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2)
287	        = ∑ s ∈ Finset.range (2 * n),
288	            ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
289	              (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2) := by
290	      symm
291	      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
292	      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
293	      omega
294	    rw [hfib]
295	    refine Finset.sum_congr rfl fun s _ => ?_
296	    have h2 : ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
297	          (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2)
298	        = (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
299	            slot a p.1 * slot b p.2) * (2 ^ W) ^ s := by
300	      rw [Finset.sum_mul]
301	      refine Finset.sum_congr rfl fun p hp => ?_
302	      rw [(Finset.mem_filter.mp hp).2]
303	    rw [h2]
304	    congr 1
305	    dsimp only [c]
306	    symm
307	    have hbij : ∑ i ∈ (Finset.range (s + 1)).filter (fun i => i < n ∧ s - i < n),
308	          slot a i * slot b (s - i)
309	        = ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
310	          slot a p.1 * slot b p.2 := by
311	      refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
312	      · intro i hi
313	        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hi ⊢
314	        omega
315	      · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
316	      · intro p hp
317	        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
318	        refine ⟨p.1, ?_, ?_⟩
319	        · simp only [Finset.mem_filter, Finset.mem_range]; omega
320	        · exact Prod.ext rfl (by omega)
321	      · intro i _; rfl
322	    rw [← hbij]
323	    rw [← Finset.sum_subset (Finset.filter_subset (fun i => i < n ∧ s - i < n) (Finset.range (s + 1)))]
324	    intro i hi hni
325	    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hi hni
326	    by_cases h1 : i < n
327	    · have h2 : n ≤ s - i := Nat.le_of_not_lt (hni hi h1)
328	      simp [hb0 (s - i) h2]
329	    · simp [ha0 i (Nat.le_of_not_lt h1)]
330	  obtain ⟨hlt, hslot⟩ := slot_sum_base_lt (2 * n) c (fun s _ => hc_lt s)
331	  rw [hab]
332	  refine ⟨hlt, fun s => ?_⟩
333	  rw [hslot s]
334	  by_cases hs : s < 2 * n
335	  · simp [hs, c]
336	  · simp only [hs, ↓reduceIte]
337	    symm
338	    refine Finset.sum_eq_zero fun i _ => ?_
339	    by_cases h1 : i < n
340	    · have h2 : n ≤ s - i := by omega
341	      simp [hb0 (s - i) h2]
342	    · simp [ha0 i (Nat.le_of_not_lt h1)]
343	
344	/-- Replicate a `W`-bit atom across `2^k` consecutive `W`-bit slots. -/
345	def repSlots : Nat → Nat → Nat
346	  | 0, atom => atom
347	  | k + 1, atom =>
348	    let sub := repSlots k atom
349	    Nat.add sub (Nat.shiftLeft sub (Nat.shiftLeft W k))
350	
351	lemma repSlots_spec (k atom : Nat) (ha : atom < 2 ^ W) :
352	    repSlots k atom < 2 ^ (2 ^ k * W) ∧
353	    ∀ s, slot (repSlots k atom) s = if s < 2 ^ k then atom else 0 := by
354	  induction k with
355	  | zero =>
356	    simp only [repSlots, pow_zero, one_mul]
357	    refine ⟨ha, fun s => ?_⟩
358	    cases s with
359	    | zero => simp [slot_eq_div_mod, Nat.mod_eq_of_lt ha]
360	    | succ s =>
361	      have hnot : ¬ s + 1 < 1 := by omega
362	      simp only [hnot, ↓reduceIte]
363	      exact slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left W (Nat.succ_pos s))))
364	  | succ k ih =>
365	    obtain ⟨hlt, hslot⟩ := ih
366	    set sub := repSlots k atom
367	    have hval : repSlots (k + 1) atom = sub + sub * 2 ^ (2 ^ k * W) := by
368	      simp only [repSlots, nat_add_eq, nat_shl_eq, sub]
369	      rw [mul_comm W (2 ^ k)]
370	    have hlt' : repSlots (k + 1) atom < 2 ^ (2 ^ (k + 1) * W) := by
371	      rw [hval]
372	      have hpow : 2 ^ (2 ^ (k + 1) * W) = 2 ^ (2 ^ k * W) * 2 ^ (2 ^ k * W) := by
373	        rw [← pow_add, ← two_mul, ← mul_assoc, ← pow_succ']
374	      rw [hpow]
375	      have hstep : sub + sub * 2 ^ (2 ^ k * W) < (sub + 1) * 2 ^ (2 ^ k * W) := by
376	        rw [add_mul, one_mul, add_comm (sub * _)]
377	        exact Nat.add_lt_add_right hlt _
378	      exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt))
379	    refine ⟨hlt', fun s => ?_⟩
380	    rw [hval]
381	    by_cases h1 : s < 2 ^ k
382	    · have h1' : s < 2 ^ (k + 1) := lt_trans h1 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
383	      simp only [h1', ↓reduceIte]
384	      rw [slot_eq_div_mod]
385	      have hdiv : (sub + sub * 2 ^ (2 ^ k * W)) / 2 ^ (s * W)
386	          = sub / 2 ^ (s * W) + sub * 2 ^ ((2 ^ k - s) * W) := by
387	        have hfac : sub * 2 ^ (2 ^ k * W) = (sub * 2 ^ ((2 ^ k - s) * W)) * 2 ^ (s * W) := by
388	          rw [mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.le_of_lt h1)]
389	        rw [hfac, Nat.add_mul_div_right _ _ (by positivity)]
390	      rw [hdiv]
391	      have hmod : (sub * 2 ^ ((2 ^ k - s) * W)) % 2 ^ W = 0 := by
392	        have hge : 1 ≤ 2 ^ k - s := by omega
393	        have hdvd : 2 ^ W ∣ 2 ^ ((2 ^ k - s) * W) :=
394	          Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_left W hge)
395	        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
396	      rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod, ← slot_eq_div_mod, hslot s]
397	      simp [h1]
398	    · by_cases h2 : s < 2 ^ (k + 1)
399	      · simp only [h2, ↓reduceIte]
400	        rw [slot_eq_div_mod]
401	        have hle : 2 ^ k ≤ s := Nat.le_of_not_lt h1
402	        have hdiv : (sub + sub * 2 ^ (2 ^ k * W)) / 2 ^ (s * W) = sub / 2 ^ ((s - 2 ^ k) * W) := by
403	          have hsp : 2 ^ (s * W) = 2 ^ (2 ^ k * W) * 2 ^ ((s - 2 ^ k) * W) := by
404	            rw [← pow_add, ← add_mul, Nat.add_sub_of_le hle]
405	          rw [hsp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
406	              Nat.div_eq_of_lt hlt, zero_add]
407	        rw [hdiv, ← slot_eq_div_mod, hslot (s - 2 ^ k)]
408	        have hsub_lt : s - 2 ^ k < 2 ^ k := by rw [pow_succ] at h2; omega
409	        simp [hsub_lt]
410	      · simp only [h2, ↓reduceIte]
411	        have hle : 2 ^ (k + 1) * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt h2)
412	        exact slot_eq_zero_of_lt (lt_of_lt_of_le (by rw [← hval]; exact hlt')
413	          (Nat.pow_le_pow_right (by norm_num) hle))
414	
415	/-- SWAR guard-bit mask: bit `255` set in all `4096` slots. -/
416	def TOP_BITS : Nat := repSlots LOG_SLOTS HALF
417	
418	/-- SWAR lower-`255`-bit mask across all `4096` slots. -/
419	def ALL_LO : Nat := repSlots LOG_SLOTS (Nat.sub HALF 1)
420	
421	/-- SWAR mask keeping the lower `192` bits of all `4096` slots after right-shifting by `64`. -/
422	def MASK_KEEP : Nat := repSlots LOG_SLOTS (Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1)
423	
424	private lemma two_pow_12_eq_N_SLOTS : 2 ^ 12 = N_SLOTS := rfl
425	
426	lemma TOP_BITS_spec :
427	    TOP_BITS < 2 ^ (N_SLOTS * W) ∧
428	    ∀ s, slot TOP_BITS s = if s < N_SLOTS then 2 ^ W1 else 0 := by
429	  have h := repSlots_spec 12 (2 ^ W1) (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
430	  rw [two_pow_12_eq_N_SLOTS] at h
431	  rw [TOP_BITS, LOG_SLOTS, HALF_eq]
432	  exact h
433	
434	lemma ALL_LO_spec :
435	    ALL_LO < 2 ^ (N_SLOTS * W) ∧
436	    ∀ s, slot ALL_LO s = if s < N_SLOTS then 2 ^ W1 - 1 else 0 := by
437	  have hlt : 2 ^ W1 - 1 < 2 ^ W :=
438	    lt_of_le_of_lt (Nat.sub_le _ _) (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
439	  have h := repSlots_spec 12 (2 ^ W1 - 1) hlt
440	  rw [two_pow_12_eq_N_SLOTS] at h
441	  rw [ALL_LO, LOG_SLOTS, nat_sub_eq, HALF_eq]
442	  exact h
443	
444	lemma MASK_KEEP_spec :
445	    MASK_KEEP < 2 ^ (N_SLOTS * W) ∧
446	    ∀ s, slot MASK_KEEP s = if s < N_SLOTS then 2 ^ KEEP_BITS - 1 else 0 := by
447	  have hlt : 2 ^ KEEP_BITS - 1 < 2 ^ W :=
448	    lt_of_le_of_lt (Nat.sub_le _ _) (by rw [KEEP_BITS, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
449	  have h := repSlots_spec 12 (2 ^ KEEP_BITS - 1) hlt
450	  rw [two_pow_12_eq_N_SLOTS] at h
451	  have h1 : Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1 = 2 ^ KEEP_BITS - 1 := by
452	    rw [nat_sub_eq, nat_shl_eq, one_mul]
453	  rw [MASK_KEEP, LOG_SLOTS, h1]
454	  exact h
455	
456	/-- Branchless SWAR slot-wise right-shift by `B_SHIFT = 64` across all `4096` slots. -/
457	@[inline] def shiftSlots (x : Nat) : Nat :=
458	  Nat.land (Nat.shiftRight x B_SHIFT) MASK_KEEP
459	
460	lemma shiftSlots_spec {x : Nat} (hx : x < 2 ^ (N_SLOTS * W)) :
461	    shiftSlots x < 2 ^ (N_SLOTS * W) ∧
462	    ∀ s, slot (shiftSlots x) s = slot x s / 2 ^ B_SHIFT := by
463	  have hmk := MASK_KEEP_spec
464	  have hlt : shiftSlots x < 2 ^ (N_SLOTS * W) := by
465	    rw [shiftSlots, nat_land_eq, Nat.and_comm]
466	    exact land_lt_of_left_lt hmk.1
467	  refine ⟨hlt, fun s => ?_⟩
468	  apply Nat.eq_of_testBit_eq
469	  intro j
470	  rw [shiftSlots, nat_land_eq, nat_shr_eq, slot_land, Nat.testBit_and, hmk.2 s,
471	      testBit_slot, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, testBit_slot]
472	  by_cases hs : s < N_SLOTS
473	  · simp only [hs, ↓reduceIte]
474	    rw [Nat.testBit_two_pow_sub_one]
475	    by_cases hj : j < KEEP_BITS
476	    · have hjW : j < W := by unfold KEEP_BITS W at *; omega
477	      have hjb : B_SHIFT + j < W := by unfold KEEP_BITS B_SHIFT W at *; omega
478	      have hadd : s * W + j + B_SHIFT = s * W + (B_SHIFT + j) := by omega
479	      have hadd2 : j + B_SHIFT = B_SHIFT + j := by omega
480	      simp [hj, hjW, hjb, hadd, hadd2]
481	    · have hjb : ¬ j + B_SHIFT < W := by unfold KEEP_BITS B_SHIFT W at *; omega
482	      simp [hj, hjb]
483	  · simp only [hs, ↓reduceIte, Nat.zero_testBit, Bool.and_false]
484	    have hle : N_SLOTS * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
485	    have htb : x.testBit (s * W + (j + B_SHIFT)) = false :=
486	      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
487	    simp [htb]
488	
489	/-- Branchless SWAR slot-wise cancellation of `(p, n)` across all `4096` slots. -/
490	@[inline] def cancelOnly (p n : Nat) : Nat × Nat :=
491	  let diff_pn := Nat.sub (Nat.add TOP_BITS p) n
492	  let geBit := Nat.land diff_pn TOP_BITS
493	  let geMask := Nat.sub geBit (Nat.shiftRight geBit W1)
494	  let p_clean := Nat.land diff_pn geMask
495	  let diff_np := Nat.sub (Nat.add TOP_BITS n) p
496	  let ltMask := Nat.sub ALL_LO geMask
497	  let n_clean := Nat.land diff_np ltMask
498	  (p_clean, n_clean)
499	
500	/-- Branchless SWAR cancellation followed by right-shift by `B_SHIFT = 64`. -/
501	@[inline] def cancelAndShift (p n : Nat) : Nat × Nat :=
502	  let c := cancelOnly p n
503	  (shiftSlots c.1, shiftSlots c.2)
504	
505	private lemma land_pow_two_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
506	  apply Nat.eq_of_testBit_eq
507	  intro j
508	  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
509	
510	private lemma land_pow_two (x k : Nat) :
511	    x &&& (2 ^ k) = if x.testBit k then 2 ^ k else 0 := by
512	  apply Nat.eq_of_testBit_eq
513	  intro j
514	  rw [Nat.testBit_and, Nat.testBit_two_pow]
515	  by_cases h : k = j
516	  · subst h; cases x.testBit k <;> simp
517	  · cases x.testBit k <;> simp [h]
518	
519	lemma cancelOnly_spec {p n : Nat}
520	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
521	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
522	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) :
523	    (cancelOnly p n).1 < 2 ^ (N_SLOTS * W) ∧
524	    (cancelOnly p n).2 < 2 ^ (N_SLOTS * W) ∧
525	    (∀ s, slot (cancelOnly p n).1 s = slot p s - slot n s) ∧
526	    (∀ s, slot (cancelOnly p n).2 s = slot n s - slot p s) := by
527	  have htop := TOP_BITS_spec
528	  have hall := ALL_LO_spec
529	  have hp0 : ∀ s, N_SLOTS ≤ s → slot p s = 0 := fun s hs =>
530	    slot_eq_zero_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs)))
531	  have hn0 : ∀ s, N_SLOTS ≤ s → slot n s = 0 := fun s hs =>
532	    slot_eq_zero_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs)))
533	  have hW : 2 ^ W = 2 ^ W1 + 2 ^ W1 := by unfold W W1; ring
534	  have htp := add_lt_of_slot_add_lt htop.1 hp (fun s hs => by
535	    rw [htop.2 s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
536	  have htn := add_lt_of_slot_add_lt htop.1 hn (fun s hs => by
537	    rw [htop.2 s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
538	  set diff_pn := TOP_BITS + p - n
539	  set diff_np := TOP_BITS + n - p
540	  have hdpn := sub_lt_of_slot_le htp.1 hn (fun s hs => by
541	    rw [htp.2 s, htop.2 s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
542	  have hdnp := sub_lt_of_slot_le htn.1 hp (fun s hs => by
543	    rw [htn.2 s, htop.2 s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
544	  set geBit := diff_pn &&& TOP_BITS
545	  have hgeBit_lt : geBit < 2 ^ (N_SLOTS * W) :=
546	    land_lt_of_left_lt hdpn.1
547	  have hgeBit_slot : ∀ s, slot geBit s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 2 ^ W1 else 0 := by
548	    intro s
549	    rw [slot_land, hdpn.2 s, htp.2 s, htop.2 s]
550	    by_cases hs : s < N_SLOTS
551	    · simp only [hs, ↓reduceIte, true_and]
552	      rw [land_pow_two]
553	      have hp' := hp_lt s hs; have hn' := hn_lt s hs
554	      have htb : (2 ^ W1 + slot p s - slot n s).testBit W1 = decide (slot n s ≤ slot p s) := by
555	        rw [Nat.testBit_eq_decide_div_mod_eq]
556	        by_cases hle : slot n s ≤ slot p s
557	        · have hdiv : (2 ^ W1 + slot p s - slot n s) / 2 ^ W1 = 1 :=
558	            Nat.div_eq_of_lt_le (by omega) (by omega)
559	          simp [hle, hdiv]
560	        · have hdiv : (2 ^ W1 + slot p s - slot n s) / 2 ^ W1 = 0 :=
561	            Nat.div_eq_of_lt (by omega)
562	          simp [hle, hdiv]
563	      rw [htb]
564	      by_cases hle : slot n s ≤ slot p s <;> simp [hle]
565	    · simp [hs]
566	  set geShift := geBit / 2 ^ W1
567	  have hgeShift_lt : geShift < 2 ^ (N_SLOTS * W) :=
568	    lt_of_le_of_lt (Nat.div_le_self _ _) hgeBit_lt
569	  have hgeShift_slot : ∀ s, slot geShift s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 1 else 0 := by
570	    intro s
571	    apply Nat.eq_of_testBit_eq
572	    intro j
573	    rw [testBit_slot, Nat.testBit_div_two_pow]
574	    by_cases hj0 : j = 0
575	    · subst hj0
576	      have h0W : 0 < W := by decide
577	      have hW1W : W1 < W := by decide
578	      have htb := testBit_slot geBit s W1
579	      simp only [hW1W, decide_true, Bool.true_and] at htb
580	      simp only [h0W, decide_true, Bool.true_and, add_zero]
581	      rw [← htb, hgeBit_slot s]
582	      split_ifs <;> simp
583	    · have h1 : (if s < N_SLOTS ∧ slot n s ≤ slot p s then (1 : Nat) else 0).testBit j = false := by
584	        split_ifs
585	        · rw [Bool.eq_false_iff]; intro ht
586	          exact hj0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht)
587	        · simp
588	      rw [h1]
589	      by_cases hjW : j < W
590	      · simp only [hjW, decide_true, Bool.true_and]
591	        have hpos : s * W + j + W1 = (s + 1) * W + (j - 1) := by unfold W W1 at *; omega
592	        rw [hpos]
593	        have hltW : j - 1 < W := by omega
594	        have htb := testBit_slot geBit (s + 1) (j - 1)
595	        simp only [hltW, decide_true, Bool.true_and] at htb
596	        rw [← htb, hgeBit_slot (s + 1)]
597	        have hne : W1 ≠ j - 1 := by unfold W W1 at *; omega
598	        split_ifs <;> simp [hne]
599	      · simp [hjW]
600	  set geMask := geBit - geShift
601	  have hgeMask := sub_lt_of_slot_le hgeBit_lt hgeShift_lt (fun s _ => by
602	    rw [hgeBit_slot s, hgeShift_slot s]
603	    split_ifs <;> [exact Nat.one_le_two_pow; exact le_refl 0])
604	  have hgeMask_slot : ∀ s, slot geMask s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 2 ^ W1 - 1 else 0 := by
605	    intro s
606	    rw [hgeMask.2 s, hgeBit_slot s, hgeShift_slot s]
607	    split_ifs <;> rfl
608	  set ltMask := ALL_LO - geMask
609	  have hltMask := sub_lt_of_slot_le hall.1 hgeMask.1 (fun s hs => by
610	    rw [hall.2 s, hgeMask_slot s]
611	    simp only [hs, ↓reduceIte, true_and]
612	    split_ifs <;> omega)
613	  have hltMask_slot : ∀ s, slot ltMask s = if s < N_SLOTS ∧ ¬ slot n s ≤ slot p s then 2 ^ W1 - 1 else 0 := by
614	    intro s
615	    rw [hltMask.2 s, hall.2 s, hgeMask_slot s]
616	    by_cases hs : s < N_SLOTS
617	    · by_cases hle : slot n s ≤ slot p s <;> simp [hs, hle]
618	    · simp [hs]
619	  have h_eq1 : (cancelOnly p n).1 = diff_pn &&& geMask := by
620	    simp only [cancelOnly, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq, diff_pn, geBit, geShift, geMask]
621	  have h_eq2 : (cancelOnly p n).2 = diff_np &&& ltMask := by
622	    simp only [cancelOnly, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq, diff_pn, diff_np, geBit, geShift, geMask, ltMask]
623	  rw [h_eq1, h_eq2]
624	  refine ⟨land_lt_of_left_lt hdpn.1,
625	          land_lt_of_left_lt hdnp.1, ?_, ?_⟩
626	  · intro s
627	    rw [slot_land, hdpn.2 s, htp.2 s, htop.2 s, hgeMask_slot s]
628	    by_cases hs : s < N_SLOTS
629	    · by_cases hle : slot n s ≤ slot p s
630	      · simp only [hs, hle, and_self, ↓reduceIte]
631	        rw [land_pow_two_sub_one]
632	        have hp' := hp_lt s hs
633	        have hrew : 2 ^ W1 + slot p s - slot n s = (slot p s - slot n s) + 2 ^ W1 := by omega
634	        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
635	      · simp only [hs, hle, and_false, ↓reduceIte, Nat.and_zero]
636	        omega
637	    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
638	      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]
639	  · intro s
640	    rw [slot_land, hdnp.2 s, htn.2 s, htop.2 s, hltMask_slot s]
641	    by_cases hs : s < N_SLOTS
642	    · by_cases hle : slot n s ≤ slot p s
643	      · simp only [hs, hle, not_true_eq_false, and_false, ↓reduceIte, Nat.and_zero]
644	        omega
645	      · simp only [hs, hle, not_false_eq_true, and_self, ↓reduceIte]
646	        rw [land_pow_two_sub_one]
647	        have hn' := hn_lt s hs
648	        have hrew : 2 ^ W1 + slot n s - slot p s = (slot n s - slot p s) + 2 ^ W1 := by omega
649	        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
650	    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
651	      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]
652	
653	lemma cancelAndShift_spec {p n : Nat}
654	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
655	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
656	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) :
657	    (cancelAndShift p n).1 < 2 ^ (N_SLOTS * W) ∧
658	    (cancelAndShift p n).2 < 2 ^ (N_SLOTS * W) ∧
659	    (∀ s, slot (cancelAndShift p n).1 s = (slot p s - slot n s) / 2 ^ B_SHIFT) ∧
660	    (∀ s, slot (cancelAndShift p n).2 s = (slot n s - slot p s) / 2 ^ B_SHIFT) := by
661	  obtain ⟨hpc_lt, hnc_lt, hpc_s, hnc_s⟩ := cancelOnly_spec hp hn hp_lt hn_lt
662	  obtain ⟨h1, h1s⟩ := shiftSlots_spec hpc_lt
663	  obtain ⟨h2, h2s⟩ := shiftSlots_spec hnc_lt
664	  refine ⟨h1, h2, fun s => ?_, fun s => ?_⟩
665	  · simpa [cancelAndShift, hpc_s s] using h1s s
666	  · simpa [cancelAndShift, hnc_s s] using h2s s
667	
668	/-- Horizontal SWAR sum of `2^k` consecutive `W`-bit slots in `k` steps (zero slot loops). -/
669	def sumSlots : Nat → Nat → Nat
670	  | 0, x => x
671	  | k + 1, x =>
672	    let sh := Nat.shiftLeft W k
673	    let hi := Nat.shiftRight x sh
674	    let lo := Nat.sub x (Nat.shiftLeft hi sh)
675	    sumSlots k (Nat.add lo hi)
676	
677	lemma sumSlots_spec : ∀ (k x : Nat),
678	    x < 2 ^ (2 ^ k * W) →
679	    (∑ s ∈ Finset.range (2 ^ k), slot x s) < 2 ^ W →
680	    sumSlots k x = ∑ s ∈ Finset.range (2 ^ k), slot x s := by
681	  intro k
682	  induction k with
683	  | zero =>
684	    intro x hx _
685	    simp only [sumSlots, pow_zero, one_mul, Finset.range_one, Finset.sum_singleton] at hx ⊢
686	    rw [slot_eq_div_mod]; simp [Nat.mod_eq_of_lt hx]
687	  | succ k ih =>
688	    intro x hx hsum
689	    have hsh : Nat.shiftLeft W k = 2 ^ k * W := by rw [nat_shl_eq]; ring
690	    set sh := 2 ^ k * W
691	    set hi := x / 2 ^ sh
692	    set lo := x % 2 ^ sh
693	    have hval : sumSlots (k + 1) x = sumSlots k (lo + hi) := by
694	      simp only [sumSlots, hsh, nat_shr_eq, nat_shl_eq, nat_sub_eq, nat_add_eq]
695	      congr 2
696	      have hmod := Nat.div_add_mod x (2 ^ sh)
697	      have hmul : hi * 2 ^ sh = 2 ^ sh * hi := mul_comm _ _
698	      change x - (x / 2 ^ sh) * 2 ^ sh = lo
699	      dsimp only [lo, hi] at hmul ⊢
700	      omega
701	    have hpow2 : 2 ^ (2 ^ (k + 1) * W) = 2 ^ sh * 2 ^ sh := by
702	      rw [← pow_add, ← two_mul, ← mul_assoc]; simp only [← pow_succ']
703	    have hhi_lt : hi < 2 ^ sh := by
704	      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow2]; exact hx
705	    have hlo_lt : lo < 2 ^ sh := Nat.mod_lt _ (by positivity)
706	    have hlo_slot : ∀ s < 2 ^ k, slot lo s = slot x s := by
707	      intro s hs
708	      rw [slot_eq_div_mod, slot_eq_div_mod]
709	      have hle : s * W + W ≤ sh := by
710	        simp only [sh]
711	        have h1 : s + 1 ≤ 2 ^ k := hs
712	        calc s * W + W = (s + 1) * W := by ring
713	          _ ≤ 2 ^ k * W := Nat.mul_le_mul_right W h1
714	      have hdvd : 2 ^ (s * W) * 2 ^ W ∣ 2 ^ sh := by
715	        rw [← pow_add]; exact Nat.pow_dvd_pow 2 hle
716	      rcases hdvd with ⟨q, hq⟩
717	      have hrew : x = lo + 2 ^ sh * hi := by
718	        have hdm := Nat.div_add_mod x (2 ^ sh)
719	        dsimp only [lo, hi]; omega
720	      rw [hrew, hq]
721	      have hdiv : (lo + 2 ^ (s * W) * 2 ^ W * q * hi) / 2 ^ (s * W)
722	          = lo / 2 ^ (s * W) + 2 ^ W * (q * hi) := by
723	        have hfac : 2 ^ (s * W) * 2 ^ W * q * hi = 2 ^ (s * W) * (2 ^ W * (q * hi)) := by
724	          simp only [mul_assoc]
725	        rw [hfac, Nat.add_mul_div_left _ _ (by positivity)]
726	      rw [hdiv, Nat.add_mul_mod_self_left]
727	    have hhi_slot : ∀ s < 2 ^ k, slot hi s = slot x (s + 2 ^ k) := by
728	      intro s _
729	      rw [slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
730	      have hexp : sh + s * W = (s + 2 ^ k) * W := by
731	        dsimp only [sh]; rw [add_comm, ← add_mul]
732	      rw [hexp]
733	    have hsplit_sum : ∑ s ∈ Finset.range (2 ^ (k + 1)), slot x s
734	        = ∑ s ∈ Finset.range (2 ^ k), (slot x s + slot x (s + 2 ^ k)) := by
735	      rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
736	      refine Finset.sum_congr rfl fun s _ => by rw [add_comm (2 ^ k) s]
737	    have hadd_lt : ∀ s < 2 ^ k, slot lo s + slot hi s < 2 ^ W := by
738	      intro s hs
739	      rw [hlo_slot s hs, hhi_slot s hs]
740	      have hle := Finset.single_le_sum (f := fun t => slot x t + slot x (t + 2 ^ k))
741	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
742	      omega
743	    obtain ⟨hsum_lt, hsum_slot⟩ := add_lt_of_slot_add_lt hlo_lt hhi_lt hadd_lt
744	    have htot : ∑ s ∈ Finset.range (2 ^ k), slot (lo + hi) s
745	        = ∑ s ∈ Finset.range (2 ^ (k + 1)), slot x s := by
746	      rw [hsplit_sum]
747	      refine Finset.sum_congr rfl fun s hs => ?_
748	      rw [hsum_slot s, hlo_slot s (Finset.mem_range.mp hs), hhi_slot s (Finset.mem_range.mp hs)]
749	    rw [hval, ih (lo + hi) hsum_lt (by rw [htot]; exact hsum), htot]
750	
751	end BaoFour.HTaylor5
752	
753	/-! ## Section 2: Homogeneous Kronecker Monomials & `HPoly5` -/
754	
755	namespace BaoFour.HTaylor5
756	
757	/-- Kronecker base-8 slot index for `(e₀, e₁, e₂, e₃)` (with `e₄ = d - e₀ - e₁ - e₂ - e₃`). -/
758	@[inline] def slotIdx (e0 e1 e2 e3 : Nat) : Nat :=
759	  Nat.add (Nat.mul e0 512) (Nat.add (Nat.mul e1 64) (Nat.add (Nat.mul e2 8) e3))
760	
761	@[inline] def e0Of (s : Nat) : Nat := Nat.mod (Nat.div s 512) 8
762	@[inline] def e1Of (s : Nat) : Nat := Nat.mod (Nat.div s 64) 8
763	@[inline] def e2Of (s : Nat) : Nat := Nat.mod (Nat.div s 8) 8
764	@[inline] def e3Of (s : Nat) : Nat := Nat.mod s 8
765	
766	/-- Predicate characterizing valid degree-`d` slots in `[0, 4096)`. -/
767	def validSlot (d s : Nat) : Prop :=
768	  s < N_SLOTS ∧ e0Of s + e1Of s + e2Of s + e3Of s ≤ d
769	
770	instance (d s : Nat) : Decidable (validSlot d s) := by
771	  unfold validSlot; infer_instance
772	
773	@[inline] def e4Of (d s : Nat) : Nat :=
774	  d - (e0Of s + e1Of s + e2Of s + e3Of s)
775	
776	/-- Exact count `C(d + 4, 4)` of degree-`d` monomials in 5 variables (`d ≤ 7`). -/
777	def N5 : Nat → Nat
778	  | 0 => 1
779	  | 1 => 5
780	  | 2 => 15
781	  | 3 => 35
782	  | 4 => 70
783	  | 5 => 126
784	  | 6 => 210
785	  | 7 => 330
786	  | _ => 0
787	
788	/-- Explicit list of all valid degree-`d` slot indices (exact length `N5 d`). -/
789	def slotList (d : Nat) : List Nat :=
790	  (List.range (d + 1)).flatMap fun e0 =>
791	    (List.range (d + 1 - e0)).flatMap fun e1 =>
792	      (List.range (d + 1 - e0 - e1)).flatMap fun e2 =>
793	        (List.range (d + 1 - e0 - e1 - e2)).map fun e3 =>
794	          slotIdx e0 e1 e2 e3
795	
796	lemma slotIdx_decode {e0 e1 e2 e3 : Nat} (h0 : e0 < 8) (h1 : e1 < 8) (h2 : e2 < 8) (h3 : e3 < 8) :
797	    slotIdx e0 e1 e2 e3 < N_SLOTS ∧
798	    e0Of (slotIdx e0 e1 e2 e3) = e0 ∧
799	    e1Of (slotIdx e0 e1 e2 e3) = e1 ∧
800	    e2Of (slotIdx e0 e1 e2 e3) = e2 ∧
801	    e3Of (slotIdx e0 e1 e2 e3) = e3 := by
802	  set s := e0 * 512 + (e1 * 64 + (e2 * 8 + e3))
803	  have hs_eq : slotIdx e0 e1 e2 e3 = s := rfl
804	  have hd8 : s / 8 = e0 * 64 + (e1 * 8 + e2) := by
805	    have hr : s = e3 + 8 * (e0 * 64 + (e1 * 8 + e2)) := by dsimp [s]; ring
806	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h3, zero_add]
807	  have hm8 : s % 8 = e3 := by
808	    have hr : s = e3 + 8 * (e0 * 64 + (e1 * 8 + e2)) := by dsimp [s]; ring
809	    rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
810	  have hd64 : s / 64 = e0 * 8 + e1 := by
811	    have hr : s = (e2 * 8 + e3) + 64 * (e0 * 8 + e1) := by dsimp [s]; ring
812	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add]
813	  have hd512 : s / 512 = e0 := by
814	    have hr : s = (e1 * 64 + (e2 * 8 + e3)) + 512 * e0 := by dsimp [s]; ring
815	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add]
816	  rw [hs_eq]
817	  simp only [e0Of, e1Of, e2Of, e3Of, N_SLOTS, nat_div_eq, nat_mod_eq, hd512, hd64, hd8, hm8]
818	  refine ⟨by dsimp [s]; omega, Nat.mod_eq_of_lt h0, ?_, ?_, trivial⟩
819	  · have : e0 * 8 + e1 = e1 + 8 * e0 := by ring
820	    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
821	  · have : e0 * 64 + (e1 * 8 + e2) = e2 + 8 * (e0 * 8 + e1) := by ring
822	    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
823	
824	lemma slot_reconstruct {s : Nat} (hs : s < N_SLOTS) :
825	    slotIdx (e0Of s) (e1Of s) (e2Of s) (e3Of s) = s := by
826	  have h1 : s = 8 * (s / 8) + s % 8 := (Nat.div_add_mod s 8).symm
827	  have h2 : s / 8 = 8 * (s / 64) + (s / 8) % 8 := by
828	    have : s / 64 = (s / 8) / 8 := by rw [Nat.div_div_eq_div_mul]
829	    rw [this]; exact (Nat.div_add_mod (s / 8) 8).symm
830	  have h3 : s / 64 = 8 * (s / 512) + (s / 64) % 8 := by
831	    have : s / 512 = (s / 64) / 8 := by rw [Nat.div_div_eq_div_mul]
832	    rw [this]; exact (Nat.div_add_mod (s / 64) 8).symm
833	  have h4 : s / 512 < 8 := by unfold N_SLOTS at hs; omega
834	  have h5 : (s / 512) % 8 = s / 512 := Nat.mod_eq_of_lt h4
835	  simp only [slotIdx, e0Of, e1Of, e2Of, e3Of, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, h5]
836	  linarith
837	
838	lemma mem_slotList_iff {d s : Nat} (hd : d ≤ 7) : s ∈ slotList d ↔ validSlot d s := by
839	  simp only [slotList, List.mem_flatMap, List.mem_map, List.mem_range]
840	  constructor
841	  · rintro ⟨e0, h0, e1, h1, e2, h2, e3, h3, rfl⟩
842	    obtain ⟨hlt, d0, d1e, d2e, d3e⟩ :=
843	      slotIdx_decode (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
844	        (by omega) (by omega) (by omega) (by omega)
845	    exact ⟨hlt, by rw [d0, d1e, d2e, d3e]; omega⟩
846	  · rintro ⟨hlt, hsum⟩
847	    refine ⟨e0Of s, by omega, e1Of s, by omega, e2Of s, by omega, e3Of s, by omega, ?_⟩
848	    exact slot_reconstruct hlt
849	
850	/-- Monomial `x₀^e₀ x₁^e₁ x₂^e₂ x₃^e₃ x₄^e₄` corresponding to degree `d` and slot `s`. -/
851	def monom (d s : Nat) (x : Fin 5 → ℝ) : ℝ :=
852	  (x 0) ^ e0Of s * (x 1) ^ e1Of s * (x 2) ^ e2Of s * (x 3) ^ e3Of s * (x 4) ^ e4Of d s
853	
854	lemma validSlot_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
855	    (hi : validSlot d1 i) (hj : validSlot d2 j) :
856	    validSlot (d1 + d2) (i + j) ∧
857	    e0Of (i + j) = e0Of i + e0Of j ∧
858	    e1Of (i + j) = e1Of i + e1Of j ∧
859	    e2Of (i + j) = e2Of i + e2Of j ∧
860	    e3Of (i + j) = e3Of i + e3Of j ∧
861	    e4Of (d1 + d2) (i + j) = e4Of d1 i + e4Of d2 j := by
862	  rcases hi with ⟨hi_lt, hi_sum⟩
863	  rcases hj with ⟨hj_lt, hj_sum⟩
864	  have he0 : e0Of i + e0Of j < 8 := by omega
865	  have he1 : e1Of i + e1Of j < 8 := by omega
866	  have he2 : e2Of i + e2Of j < 8 := by omega
867	  have he3 : e3Of i + e3Of j < 8 := by omega
868	  have hrec : i + j = slotIdx (e0Of i + e0Of j) (e1Of i + e1Of j)
869	      (e2Of i + e2Of j) (e3Of i + e3Of j) := by
870	    have ri := slot_reconstruct hi_lt
871	    have rj := slot_reconstruct hj_lt
872	    simp only [slotIdx, nat_add_eq, nat_mul_eq] at ri rj ⊢
873	    linarith
874	  obtain ⟨hlt, d0, d1e, d2e, d3e⟩ := slotIdx_decode he0 he1 he2 he3
875	  rw [← hrec] at hlt d0 d1e d2e d3e
876	  refine ⟨⟨hlt, by omega⟩, d0, d1e, d2e, d3e, ?_⟩
877	  simp only [e4Of, d0, d1e, d2e, d3e]; omega
878	
879	lemma monom_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
880	    (hi : validSlot d1 i) (hj : validSlot d2 j) (x : Fin 5 → ℝ) :
881	    monom (d1 + d2) (i + j) x = monom d1 i x * monom d2 j x := by
882	  obtain ⟨_, h0, h1, h2, h3, h4⟩ := validSlot_add hd hi hj
883	  simp only [monom, h0, h1, h2, h3, h4, pow_add]
884	  ring
885	
886	/-- `L∞` norm on `ℝ^5`. -/
887	def normInf (x : Fin 5 → ℝ) : ℝ :=
888	  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i => |x i|)
889	
890	lemma abs_le_normInf (x : Fin 5 → ℝ) (i : Fin 5) : |x i| ≤ normInf x :=
891	  Finset.le_sup' (f := fun i => |x i|) (Finset.mem_univ i)
892	
893	lemma normInf_nonneg (x : Fin 5 → ℝ) : 0 ≤ normInf x :=
894	  le_trans (abs_nonneg (x 0)) (abs_le_normInf x 0)
895	
896	lemma normInf_le_iff {x : Fin 5 → ℝ} {r : ℝ} :
897	    normInf x ≤ r ↔ ∀ i, |x i| ≤ r := by
898	  constructor
899	  · intro h i; exact le_trans (abs_le_normInf x i) h
900	  · intro h; exact Finset.sup'_le _ _ (fun i _ => h i)
901	
902	lemma normInf_pos_of_ne_zero {x : Fin 5 → ℝ} (hx : ∃ i, x i ≠ 0) : 0 < normInf x := by
903	  rcases hx with ⟨i, hi⟩
904	  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_normInf x i)
905	
906	lemma abs_monom_le {d s : Nat} (hs : validSlot d s) (x : Fin 5 → ℝ) :
907	    |monom d s x| ≤ (normInf x) ^ d := by
908	  have hsum : e0Of s + e1Of s + e2Of s + e3Of s + e4Of d s = d := by
909	    have := hs.2; simp only [e4Of]; omega
910	  simp only [monom, abs_mul, abs_pow]
911	  have h0 : |x 0| ^ e0Of s ≤ (normInf x) ^ e0Of s :=
912	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 0) _
913	  have h1 : |x 1| ^ e1Of s ≤ (normInf x) ^ e1Of s :=
914	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 1) _
915	  have h2 : |x 2| ^ e2Of s ≤ (normInf x) ^ e2Of s :=
916	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 2) _
917	  have h3 : |x 3| ^ e3Of s ≤ (normInf x) ^ e3Of s :=
918	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 3) _
919	  have h4 : |x 4| ^ e4Of d s ≤ (normInf x) ^ e4Of d s :=
920	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 4) _
921	  have hnn : 0 ≤ normInf x := normInf_nonneg x
922	  calc |x 0| ^ e0Of s * |x 1| ^ e1Of s * |x 2| ^ e2Of s * |x 3| ^ e3Of s * |x 4| ^ e4Of d s
923	      ≤ (normInf x) ^ e0Of s * (normInf x) ^ e1Of s * (normInf x) ^ e2Of s *
924	        (normInf x) ^ e3Of s * (normInf x) ^ e4Of d s := by
925	          gcongr
926	    _ = (normInf x) ^ (e0Of s + e1Of s + e2Of s + e3Of s + e4Of d s) := by
927	          simp only [pow_add]
928	    _ = (normInf x) ^ d := by rw [hsum]
929	
930	private lemma slotList_length_le : ∀ d : Fin 8, (slotList d.val).length ≤ N5 d.val := by
931	  have hlen : ∀ d, (slotList d).length =
932	      ((List.range (d + 1)).map fun e0 =>
933	        ((List.range (d + 1 - e0)).map fun e1 =>
934	          ((List.range (d + 1 - e0 - e1)).map fun e2 =>
935	            d + 1 - e0 - e1 - e2).sum).sum).sum := by
936	    intro d
937	    simp only [slotList, List.length_flatMap, List.length_map, List.length_range]
938	  intro d
939	  rw [hlen d.val]
940	  fin_cases d <;> decide +kernel
941	
942	lemma card_validSlot_le (d : Fin 8) :
943	    ((Finset.range N_SLOTS).filter (fun s => validSlot d.val s)).card ≤ N5 d.val := by
944	  have hsub : (Finset.range N_SLOTS).filter (fun s => validSlot d.val s) ⊆ (slotList d.val).toFinset := by
945	    intro s hs
946	    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hs ⊢
947	    exact (mem_slotList_iff (by omega)).mpr hs.2
948	  exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (slotList_length_le d))
949	
950	/-- Exact degree-0..7 array stored as 8 unboxed `Nat` fields for zero-closure kernel speed. -/
951	structure Deg8 where
952	  d0 : Nat
953	  d1 : Nat
954	  d2 : Nat
955	  d3 : Nat
956	  d4 : Nat
957	  d5 : Nat
958	  d6 : Nat
959	  d7 : Nat
960	
961	@[inline] def Deg8.get (v : Deg8) : Fin 8 → Nat
962	  | ⟨0, _⟩ => v.d0
963	  | ⟨1, _⟩ => v.d1
964	  | ⟨2, _⟩ => v.d2
965	  | ⟨3, _⟩ => v.d3
966	  | ⟨4, _⟩ => v.d4
967	  | ⟨5, _⟩ => v.d5
968	  | ⟨6, _⟩ => v.d6
969	  | ⟨7, _⟩ => v.d7
970	
971	def Deg8.zero : Deg8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
972	
973	@[inline] def Deg8.add (a b : Deg8) : Deg8 :=
974	  ⟨Nat.add a.d0 b.d0, Nat.add a.d1 b.d1, Nat.add a.d2 b.d2, Nat.add a.d3 b.d3,
975	   Nat.add a.d4 b.d4, Nat.add a.d5 b.d5, Nat.add a.d6 b.d6, Nat.add a.d7 b.d7⟩
976	
977	@[inline] def Deg8.scaleNat (k : Nat) (a : Deg8) : Deg8 :=
978	  ⟨Nat.mul k a.d0, Nat.mul k a.d1, Nat.mul k a.d2, Nat.mul k a.d3,
979	   Nat.mul k a.d4, Nat.mul k a.d5, Nat.mul k a.d6, Nat.mul k a.d7⟩
980	
981	@[inline] def Deg8.allLe (a : Deg8) (lim : Nat) : Bool :=
982	  Nat.ble a.d0 lim && Nat.ble a.d1 lim && Nat.ble a.d2 lim && Nat.ble a.d3 lim &&
983	  Nat.ble a.d4 lim && Nat.ble a.d5 lim && Nat.ble a.d6 lim && Nat.ble a.d7 lim
984	
985	lemma Deg8.get_add (a b : Deg8) (d : Fin 8) : (a.add b).get d = a.get d + b.get d := by
986	  fin_cases d <;> rfl
987	
988	lemma Deg8.get_scaleNat (k : Nat) (a : Deg8) (d : Fin 8) :
989	    (a.scaleNat k).get d = k * a.get d := by
990	  fin_cases d <;> rfl
991	
992	lemma Deg8.allLe_iff {a : Deg8} {lim : Nat} :
993	    a.allLe lim = true ↔ ∀ d : Fin 8, a.get d ≤ lim := by
994	  constructor
995	  · intro h d
996	    simp only [Deg8.allLe, Bool.and_eq_true, Nat.ble_eq] at h
997	    fin_cases d <;> simp only [Deg8.get] <;> tauto
998	  · intro h
999	    simp only [Deg8.allLe, Bool.and_eq_true, Nat.ble_eq]
1000	    refine ⟨⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩, h 7⟩
1001	
1002	/-- Degree-≤7 polynomial in 5 variables, stored as 8 packed homogeneous SWAR `(pos, neg)` pairs. -/
1003	structure HPoly5 where
1004	  p0 : Nat
1005	  n0 : Nat
1006	  p1 : Nat
1007	  n1 : Nat
1008	  p2 : Nat
1009	  n2 : Nat
1010	  p3 : Nat
1011	  n3 : Nat
1012	  p4 : Nat
1013	  n4 : Nat
1014	  p5 : Nat
1015	  n5 : Nat
1016	  p6 : Nat
1017	  n6 : Nat
1018	  p7 : Nat
1019	  n7 : Nat
1020	
1021	@[inline] def HPoly5.pos (h : HPoly5) : Fin 8 → Nat
1022	  | ⟨0, _⟩ => h.p0
1023	  | ⟨1, _⟩ => h.p1
1024	  | ⟨2, _⟩ => h.p2
1025	  | ⟨3, _⟩ => h.p3
1026	  | ⟨4, _⟩ => h.p4
1027	  | ⟨5, _⟩ => h.p5
1028	  | ⟨6, _⟩ => h.p6
1029	  | ⟨7, _⟩ => h.p7
1030	
1031	@[inline] def HPoly5.neg (h : HPoly5) : Fin 8 → Nat
1032	  | ⟨0, _⟩ => h.n0
1033	  | ⟨1, _⟩ => h.n1
1034	  | ⟨2, _⟩ => h.n2
1035	  | ⟨3, _⟩ => h.n3
1036	  | ⟨4, _⟩ => h.n4
1037	  | ⟨5, _⟩ => h.n5
1038	  | ⟨6, _⟩ => h.n6
1039	  | ⟨7, _⟩ => h.n7
1040	
1041	/-- Support and L1-norm validity invariant for a packed `HPoly5`. -/
1042	structure HPoly5.Valid (h : HPoly5) (m : Deg8) : Prop where
1043	  pos_lt : ∀ d : Fin 8, h.pos d < 2 ^ (N_SLOTS * W)
1044	  neg_lt : ∀ d : Fin 8, h.neg d < 2 ^ (N_SLOTS * W)
1045	  pos_supp : ∀ (d : Fin 8) (s : Nat), slot (h.pos d) s ≠ 0 → validSlot d.val s
1046	  neg_supp : ∀ (d : Fin 8) (s : Nat), slot (h.neg d) s ≠ 0 → validSlot d.val s
1047	  l1_le : ∀ d : Fin 8,
1048	    (∑ s ∈ Finset.range N_SLOTS, (slot (h.pos d) s + slot (h.neg d) s)) ≤ m.get d
1049	  m_le : ∀ d : Fin 8, m.get d ≤ M_LIMIT
1050	
1051	lemma HPoly5.Valid.slot_pos_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
1052	    (d : Fin 8) (s : Nat) (hs : s < N_SLOTS) : slot (h.pos d) s < 2 ^ W1 := by
1053	  have h1 : slot (h.pos d) s ≤ ∑ t ∈ Finset.range N_SLOTS, (slot (h.pos d) t + slot (h.neg d) t) :=
1054	    le_trans (Nat.le_add_right _ _)
1055	      (Finset.single_le_sum (f := fun t => slot (h.pos d) t + slot (h.neg d) t)
1056	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1057	  have h2 := le_trans h1 (le_trans (hv.l1_le d) (hv.m_le d))
1058	  have h3 : M_LIMIT < 2 ^ W1 := by
1059	    rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1060	  exact lt_of_le_of_lt h2 h3
1061	
1062	lemma HPoly5.Valid.slot_neg_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
1063	    (d : Fin 8) (s : Nat) (hs : s < N_SLOTS) : slot (h.neg d) s < 2 ^ W1 := by
1064	  have h1 : slot (h.neg d) s ≤ ∑ t ∈ Finset.range N_SLOTS, (slot (h.pos d) t + slot (h.neg d) t) :=
1065	    le_trans (Nat.le_add_left _ _)
1066	      (Finset.single_le_sum (f := fun t => slot (h.pos d) t + slot (h.neg d) t)
1067	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1068	  have h2 := le_trans h1 (le_trans (hv.l1_le d) (hv.m_le d))
1069	  have h3 : M_LIMIT < 2 ^ W1 := by
1070	    rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1071	  exact lt_of_le_of_lt h2 h3
1072	
1073	end BaoFour.HTaylor5
1074	
1075	/-! ## Section 3: `HTaylor5` Operations & Algebraic Soundness -/
1076	
1077	namespace BaoFour.HTaylor5
1078	
1079	/-- Ceiling multiplication in scale `2^64`: `⌈a * b / 2^64⌉`. -/
1080	@[inline] def mulCeilS (a b : Nat) : Nat :=
1081	  Nat.shiftRight (Nat.add (Nat.mul a b) (Nat.sub SCALE 1)) B_SHIFT
1082	
1083	/-- Ceiling integer division `⌈a / b⌉` (valid for `b > 0`). -/
1084	@[inline] def divCeil (a b : Nat) : Nat :=
1085	  Nat.div (Nat.add a (Nat.sub b 1)) b
1086	
1087	/-- Rigorous upper bound on `r^k` in scale `2^64`. -/
1088	def rPowS (r : Nat) : Nat → Nat
1089	  | 0 => SCALE
1090	  | k + 1 => mulCeilS (rPowS r k) r
1091	
1092	lemma mulCeilS_spec (a b : Nat) :
1093	    ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) ≤ (mulCeilS a b : ℝ) / S_REAL := by
1094	  have hS : (0 : ℝ) < S_REAL := S_REAL_pos
1095	  have hnat : a * b ≤ mulCeilS a b * SCALE := by
1096	    simp only [mulCeilS, nat_shr_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, SCALE_eq, B_SHIFT]
1097	    set q := 2 ^ 64
1098	    have hpos : 0 < q := Nat.two_pow_pos 64
1099	    have hdm := Nat.div_add_mod (a * b + (q - 1)) q
1100	    have hml := Nat.mod_lt (a * b + (q - 1)) hpos
1101	    have hmul : q * ((a * b + (q - 1)) / q) = ((a * b + (q - 1)) / q) * q := mul_comm _ _
1102	    omega
1103	  have hreal : (a : ℝ) * (b : ℝ) ≤ (mulCeilS a b : ℝ) * S_REAL := by
1104	    rw [← cast_SCALE]; exact_mod_cast hnat
1105	  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
1106	  nlinarith
1107	
1108	lemma divCeil_spec {a b : Nat} (hb : 0 < b) :
1109	    (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
1110	  have hnat : a ≤ divCeil a b * b := by
1111	    simp only [divCeil, nat_div_eq, nat_add_eq, nat_sub_eq]
1112	    have hdm := Nat.div_add_mod (a + (b - 1)) b
1113	    have hml := Nat.mod_lt (a + (b - 1)) hb
1114	    have hmul : b * ((a + (b - 1)) / b) = ((a + (b - 1)) / b) * b := mul_comm _ _
1115	    omega
1116	  have hreal : (a : ℝ) ≤ (divCeil a b : ℝ) * (b : ℝ) := by exact_mod_cast hnat
1117	  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
1118	  rwa [div_le_iff₀ hb']
1119	
1120	lemma rPowS_spec {r : Nat} {r_real : ℝ} (h0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL) :
1121	    ∀ k : Nat, r_real ^ k ≤ (rPowS r k : ℝ) / S_REAL := by
1122	  intro k
1123	  induction k with
1124	  | zero =>
1125	    rw [pow_zero, rPowS, cast_SCALE, div_self (ne_of_gt S_REAL_pos)]
1126	  | succ k ih =>
1127	    rw [pow_succ, rPowS]
1128	    calc r_real ^ k * r_real
1129	        ≤ ((rPowS r k : ℝ) / S_REAL) * ((r : ℝ) / S_REAL) :=
1130	          mul_le_mul ih hr h0 (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
1131	      _ ≤ (mulCeilS (rPowS r k) r : ℝ) / S_REAL := mulCeilS_spec _ _
1132	
1133	/-- If `x < 2^(2 * N_SLOTS * W)` and all slots `s ≥ N_SLOTS` vanish, then `x < 2^(N_SLOTS * W)`. -/
1134	lemma lt_of_slot_eq_zero_ge {x : Nat} (hx : x < 2 ^ ((2 * N_SLOTS) * W))
1135	    (h0 : ∀ s, N_SLOTS ≤ s → slot x s = 0) : x < 2 ^ (N_SLOTS * W) := by
1136	  have heq : x = ∑ s ∈ Finset.range N_SLOTS, slot x s * (2 ^ W) ^ s := by
1137	    conv_lhs => rw [← sum_slot_eq (2 * N_SLOTS) x hx]
1138	    rw [two_mul, Finset.sum_range_add]
1139	    have htail : ∑ s ∈ Finset.range N_SLOTS, slot x (N_SLOTS + s) * (2 ^ W) ^ (N_SLOTS + s) = 0 :=
1140	      Finset.sum_eq_zero fun s _ => by rw [h0 (N_SLOTS + s) (Nat.le_add_right _ _), zero_mul]
1141	    rw [htail, add_zero]
1142	  rw [heq]
1143	  exact (slot_sum_base_lt N_SLOTS (slot x) (fun s _ => slot_lt x s)).1
1144	
1145	/-- Packed `(pos, neg)` multiplication of two homogeneous components. -/
1146	@[inline] def mulPair (ap an bp bn : Nat) : Nat × Nat :=
1147	  (Nat.add (Nat.mul ap bp) (Nat.mul an bn),
1148	   Nat.add (Nat.mul ap bn) (Nat.mul an bp))
1149	
1150	@[inline] def addPair (a b : Nat × Nat) : Nat × Nat :=
1151	  (Nat.add a.1 b.1, Nat.add a.2 b.2)
1152	
1153	/-- Helper: fiberwise diagonal sum over `range n ×ˢ range n` when all nonzero products have `i + j < n`. -/
1154	private lemma sum_product_diag (n : Nat) (f g : Nat → Nat)
1155	    (hdiag : ∀ i j, f i ≠ 0 → g j ≠ 0 → i + j < n) :
1156	    (∑ s ∈ Finset.range n, ∑ i ∈ Finset.range (s + 1), f i * g (s - i)) =
1157	    (∑ i ∈ Finset.range n, f i) * (∑ j ∈ Finset.range n, g j) := by
1158	  rw [Finset.sum_mul]
1159	  simp_rw [Finset.mul_sum]
1160	  rw [← Finset.sum_product']
1161	  symm
1162	  have hsub : ∑ p ∈ Finset.range n ×ˢ Finset.range n, f p.1 * g p.2 =
1163	      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
1164	        f p.1 * g p.2 := by
1165	    symm
1166	    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
1167	    by_cases h1 : f p.1 = 0
1168	    · simp [h1]
1169	    · by_cases h2 : g p.2 = 0
1170	      · simp [h2]
1171	      · exact absurd (Finset.mem_filter.mpr ⟨hp, hdiag p.1 p.2 h1 h2⟩) hnp
1172	  rw [hsub]
1173	  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Nat × Nat => p.1 + p.2)
1174	    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
1175	  refine Finset.sum_congr rfl fun s hs => ?_
1176	  have hs_lt : s < n := Finset.mem_range.mp hs
1177	  symm
1178	  refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
1179	  · intro i hi
1180	    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
1181	    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
1182	    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
1183	  · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
1184	  · intro p hp
1185	    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
1186	    refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
1187	    exact Prod.ext rfl (by omega)
1188	  · intro i _; rfl
1189	
1190	/-- Helper: if `x` is valid on degree `d1` and `y` on `d2` (`d1 + d2 ≤ 7`) with L1 product `< 2^W`,
1191	    their `Nat` product `x * y` stays `< 2^(N_SLOTS * W)`, is supported on `validSlot (d1 + d2)`,
1192	    has exact convolution slots, and has L1 sum equal to the product of L1 sums. -/
1193	lemma mulNat_homog_spec {d1 d2 x y : Nat} (hd : d1 + d2 ≤ 7)
1194	    (hx_lt : x < 2 ^ (N_SLOTS * W)) (hy_lt : y < 2 ^ (N_SLOTS * W))
1195	    (hx_supp : ∀ s, slot x s ≠ 0 → validSlot d1 s)
1196	    (hy_supp : ∀ s, slot y s ≠ 0 → validSlot d2 s)
1197	    (hsum : (∑ i ∈ Finset.range N_SLOTS, slot x i) *
1198	            (∑ j ∈ Finset.range N_SLOTS, slot y j) < 2 ^ W) :
1199	    x * y < 2 ^ (N_SLOTS * W) ∧
1200	    (∀ s, slot (x * y) s ≠ 0 → validSlot (d1 + d2) s) ∧
1201	    (∀ s, slot (x * y) s = ∑ i ∈ Finset.range (s + 1), slot x i * slot y (s - i)) ∧
1202	    (∑ s ∈ Finset.range N_SLOTS, slot (x * y) s) =
1203	      (∑ i ∈ Finset.range N_SLOTS, slot x i) * (∑ j ∈ Finset.range N_SLOTS, slot y j) := by
1204	  obtain ⟨h2lt, hconv⟩ := slot_mul_of_sum_lt hx_lt hy_lt hsum
1205	  have hsupp : ∀ s, slot (x * y) s ≠ 0 → validSlot (d1 + d2) s := by
1206	    intro s hs
1207	    rw [hconv s] at hs
1208	    obtain ⟨i, hi_mem, hi_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
1209	    have hx_i : slot x i ≠ 0 := left_ne_zero_of_mul hi_nz
1210	    have hy_j : slot y (s - i) ≠ 0 := right_ne_zero_of_mul hi_nz
1211	    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
1212	    have hv := (validSlot_add hd (hx_supp i hx_i) (hy_supp (s - i) hy_j)).1
1213	    rwa [Nat.add_sub_of_le hi_le] at hv
1214	  have h1lt : x * y < 2 ^ (N_SLOTS * W) := by
1215	    refine lt_of_slot_eq_zero_ge h2lt fun s hs => ?_
1216	    by_contra hne
1217	    have hv := hsupp s hne
1218	    have := hv.1
1219	    omega
1220	  have hl1 : (∑ s ∈ Finset.range N_SLOTS, slot (x * y) s) =
1221	      (∑ i ∈ Finset.range N_SLOTS, slot x i) * (∑ j ∈ Finset.range N_SLOTS, slot y j) := by
1222	    simp_rw [hconv]
1223	    exact sum_product_diag N_SLOTS (slot x) (slot y) fun i j hi hj =>
1224	      (validSlot_add hd (hx_supp i hi) (hy_supp j hj)).1.1
1225	  exact ⟨h1lt, hsupp, hconv, hl1⟩
1226	
1227	/-- Specification of `mulPair` on two homogeneous degree components with `d1 + d2 ≤ 7`. -/
1228	lemma mulPair_spec {d1 d2 ap an bp bn m1 m2 : Nat} (hd : d1 + d2 ≤ 7)
1229	    (hap_lt : ap < 2 ^ (N_SLOTS * W)) (han_lt : an < 2 ^ (N_SLOTS * W))
1230	    (hbp_lt : bp < 2 ^ (N_SLOTS * W)) (hbn_lt : bn < 2 ^ (N_SLOTS * W))
1231	    (hap_s : ∀ s, slot ap s ≠ 0 → validSlot d1 s)
1232	    (han_s : ∀ s, slot an s ≠ 0 → validSlot d1 s)
1233	    (hbp_s : ∀ s, slot bp s ≠ 0 → validSlot d2 s)
1234	    (hbn_s : ∀ s, slot bn s ≠ 0 → validSlot d2 s)
1235	    (hm1 : (∑ s ∈ Finset.range N_SLOTS, (slot ap s + slot an s)) ≤ m1)
1236	    (hm2 : (∑ s ∈ Finset.range N_SLOTS, (slot bp s + slot bn s)) ≤ m2)
1237	    (hprod : m1 * m2 < 2 ^ W) :
1238	    (mulPair ap an bp bn).1 < 2 ^ (N_SLOTS * W) ∧
1239	    (mulPair ap an bp bn).2 < 2 ^ (N_SLOTS * W) ∧
1240	    (∀ s, slot (mulPair ap an bp bn).1 s ≠ 0 → validSlot (d1 + d2) s) ∧
1241	    (∀ s, slot (mulPair ap an bp bn).2 s ≠ 0 → validSlot (d1 + d2) s) ∧
1242	    (∑ s ∈ Finset.range N_SLOTS,
1243	      (slot (mulPair ap an bp bn).1 s + slot (mulPair ap an bp bn).2 s)) ≤ m1 * m2 ∧
1244	    (∀ s, ((slot (mulPair ap an bp bn).1 s : ℝ) - (slot (mulPair ap an bp bn).2 s : ℝ)) =
1245	      ∑ i ∈ Finset.range (s + 1),
1246	        ((slot ap i : ℝ) - (slot an i : ℝ)) *
1247	        ((slot bp (s - i) : ℝ) - (slot bn (s - i) : ℝ))) := by
1248	  set Sap := ∑ i ∈ Finset.range N_SLOTS, slot ap i
1249	  set San := ∑ i ∈ Finset.range N_SLOTS, slot an i
1250	  set Sbp := ∑ j ∈ Finset.range N_SLOTS, slot bp j
1251	  set Sbn := ∑ j ∈ Finset.range N_SLOTS, slot bn j
1252	  have h1 : Sap + San ≤ m1 := by
1253	    dsimp only [Sap, San]; rw [← Finset.sum_add_distrib]; exact hm1
1254	  have h2 : Sbp + Sbn ≤ m2 := by
1255	    dsimp only [Sbp, Sbn]; rw [← Finset.sum_add_distrib]; exact hm2
1256	  have hpp := mulNat_homog_spec hd hap_lt hbp_lt hap_s hbp_s
1257	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) h1) (le_trans (Nat.le_add_right _ _) h2)) hprod)
1258	  have hnn := mulNat_homog_spec hd han_lt hbn_lt han_s hbn_s
1259	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_left _ _) h1) (le_trans (Nat.le_add_left _ _) h2)) hprod)
1260	  have hpn := mulNat_homog_spec hd hap_lt hbn_lt hap_s hbn_s
1261	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) h1) (le_trans (Nat.le_add_left _ _) h2)) hprod)
1262	  have hnp := mulNat_homog_spec hd han_lt hbp_lt han_s hbp_s
1263	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_left _ _) h1) (le_trans (Nat.le_add_right _ _) h2)) hprod)
1264	  have hbound_pos : ∀ s < N_SLOTS, slot (ap * bp) s + slot (an * bn) s < 2 ^ W := by
1265	    intro s hs
1266	    have ha : slot (ap * bp) s ≤ Sap * Sbp := by
1267	      rw [← hpp.2.2.2]
1268	      exact Finset.single_le_sum (f := slot (ap * bp)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1269	    have hb : slot (an * bn) s ≤ San * Sbn := by
1270	      rw [← hnn.2.2.2]
1271	      exact Finset.single_le_sum (f := slot (an * bn)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1272	    calc slot (ap * bp) s + slot (an * bn) s
1273	        ≤ Sap * Sbp + San * Sbn := Nat.add_le_add ha hb
1274	      _ ≤ (Sap + San) * (Sbp + Sbn) := by nlinarith
1275	      _ ≤ m1 * m2 := Nat.mul_le_mul h1 h2
1276	      _ < 2 ^ W := hprod
1277	  have hbound_neg : ∀ s < N_SLOTS, slot (ap * bn) s + slot (an * bp) s < 2 ^ W := by
1278	    intro s hs
1279	    have ha : slot (ap * bn) s ≤ Sap * Sbn := by
1280	      rw [← hpn.2.2.2]
1281	      exact Finset.single_le_sum (f := slot (ap * bn)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1282	    have hb : slot (an * bp) s ≤ San * Sbp := by
1283	      rw [← hnp.2.2.2]
1284	      exact Finset.single_le_sum (f := slot (an * bp)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1285	    calc slot (ap * bn) s + slot (an * bp) s
1286	        ≤ Sap * Sbn + San * Sbp := Nat.add_le_add ha hb
1287	      _ ≤ (Sap + San) * (Sbp + Sbn) := by nlinarith
1288	      _ ≤ m1 * m2 := Nat.mul_le_mul h1 h2
1289	      _ < 2 ^ W := hprod
1290	  have hadd_p := add_lt_of_slot_add_lt hpp.1 hnn.1 hbound_pos
1291	  have hadd_n := add_lt_of_slot_add_lt hpn.1 hnp.1 hbound_neg
1292	  simp only [mulPair, nat_add_eq, nat_mul_eq]
1293	  refine ⟨hadd_p.1, hadd_n.1, ?_, ?_, ?_, ?_⟩
1294	  · intro s hs
1295	    rw [hadd_p.2 s] at hs
1296	    by_cases h0 : slot (ap * bp) s = 0
1297	    · rw [h0, zero_add] at hs; exact hnn.2.1 s hs
1298	    · exact hpp.2.1 s h0
1299	  · intro s hs
1300	    rw [hadd_n.2 s] at hs
1301	    by_cases h0 : slot (ap * bn) s = 0
1302	    · rw [h0, zero_add] at hs; exact hnp.2.1 s hs
1303	    · exact hpn.2.1 s h0
1304	  · simp_rw [hadd_p.2, hadd_n.2]
1305	    have hsplit : ∑ s ∈ Finset.range N_SLOTS,
1306	        (slot (ap * bp) s + slot (an * bn) s + (slot (ap * bn) s + slot (an * bp) s))
1307	        = (∑ s ∈ Finset.range N_SLOTS, slot (ap * bp) s) +
1308	          (∑ s ∈ Finset.range N_SLOTS, slot (an * bn) s) +
1309	          ((∑ s ∈ Finset.range N_SLOTS, slot (ap * bn) s) +
1310	           (∑ s ∈ Finset.range N_SLOTS, slot (an * bp) s)) := by
1311	      simp only [Finset.sum_add_distrib]
1312	    rw [hsplit, hpp.2.2.2, hnn.2.2.2, hpn.2.2.2, hnp.2.2.2]
1313	    have heq : Sap * Sbp + San * Sbn + (Sap * Sbn + San * Sbp) = (Sap + San) * (Sbp + Sbn) := by ring
1314	    change Sap * Sbp + San * Sbn + (Sap * Sbn + San * Sbp) ≤ m1 * m2
1315	    rw [heq]; exact Nat.mul_le_mul h1 h2
1316	  · intro s
1317	    rw [hadd_p.2 s, hadd_n.2 s, hpp.2.2.1 s, hnn.2.2.1 s, hpn.2.2.1 s, hnp.2.2.1 s]
1318	    push_cast
1319	    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
1320	    refine Finset.sum_congr rfl fun i _ => by ring
1321	
1322	/-- Specification of `addPair` on two accumulated homogeneous pairs. -/
1323	lemma addPair_spec {d p1 n1 p2 n2 L1 L2 : Nat}
1324	    (hp1 : p1 < 2 ^ (N_SLOTS * W)) (hn1 : n1 < 2 ^ (N_SLOTS * W))
1325	    (hp2 : p2 < 2 ^ (N_SLOTS * W)) (hn2 : n2 < 2 ^ (N_SLOTS * W))
1326	    (hp1_s : ∀ s, slot p1 s ≠ 0 → validSlot d s)
1327	    (hn1_s : ∀ s, slot n1 s ≠ 0 → validSlot d s)
1328	    (hp2_s : ∀ s, slot p2 s ≠ 0 → validSlot d s)
1329	    (hn2_s : ∀ s, slot n2 s ≠ 0 → validSlot d s)
1330	    (hl1 : (∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot n1 s)) ≤ L1)
1331	    (hl2 : (∑ s ∈ Finset.range N_SLOTS, (slot p2 s + slot n2 s)) ≤ L2)
1332	    (hsum : L1 + L2 < 2 ^ W) :
1333	    (addPair (p1, n1) (p2, n2)).1 < 2 ^ (N_SLOTS * W) ∧
1334	    (addPair (p1, n1) (p2, n2)).2 < 2 ^ (N_SLOTS * W) ∧
1335	    (∀ s, slot (addPair (p1, n1) (p2, n2)).1 s ≠ 0 → validSlot d s) ∧
1336	    (∀ s, slot (addPair (p1, n1) (p2, n2)).2 s ≠ 0 → validSlot d s) ∧
1337	    (∑ s ∈ Finset.range N_SLOTS,
1338	      (slot (addPair (p1, n1) (p2, n2)).1 s + slot (addPair (p1, n1) (p2, n2)).2 s)) ≤ L1 + L2 ∧
1339	    (∀ s, ((slot (addPair (p1, n1) (p2, n2)).1 s : ℝ) - (slot (addPair (p1, n1) (p2, n2)).2 s : ℝ)) =
1340	      ((slot p1 s : ℝ) - (slot n1 s : ℝ)) + ((slot p2 s : ℝ) - (slot n2 s : ℝ))) := by
1341	  have hbp : ∀ s < N_SLOTS, slot p1 s + slot p2 s < 2 ^ W := by
1342	    intro s hs
1343	    have h1 := le_trans (Nat.le_add_right _ _)
1344	      (Finset.single_le_sum (f := fun t => slot p1 t + slot n1 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1345	    have h2 := le_trans (Nat.le_add_right _ _)
1346	      (Finset.single_le_sum (f := fun t => slot p2 t + slot n2 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1347	    omega
1348	  have hbn : ∀ s < N_SLOTS, slot n1 s + slot n2 s < 2 ^ W := by
1349	    intro s hs
1350	    have h1 := le_trans (Nat.le_add_left _ _)
1351	      (Finset.single_le_sum (f := fun t => slot p1 t + slot n1 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1352	    have h2 := le_trans (Nat.le_add_left _ _)
1353	      (Finset.single_le_sum (f := fun t => slot p2 t + slot n2 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1354	    omega
1355	  have hap := add_lt_of_slot_add_lt hp1 hp2 hbp
1356	  have han := add_lt_of_slot_add_lt hn1 hn2 hbn
1357	  simp only [addPair, nat_add_eq]
1358	  refine ⟨hap.1, han.1, ?_, ?_, ?_, ?_⟩
1359	  · intro s hs; rw [hap.2 s] at hs
1360	    by_cases h0 : slot p1 s = 0
1361	    · rw [h0, zero_add] at hs; exact hp2_s s hs
1362	    · exact hp1_s s h0
1363	  · intro s hs; rw [han.2 s] at hs
1364	    by_cases h0 : slot n1 s = 0
1365	    · rw [h0, zero_add] at hs; exact hn2_s s hs
1366	    · exact hn1_s s h0
1367	  · simp_rw [hap.2, han.2]
1368	    have hre : ∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot p2 s + (slot n1 s + slot n2 s))
1369	        = (∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot n1 s)) +
1370	          (∑ s ∈ Finset.range N_SLOTS, (slot p2 s + slot n2 s)) := by
1371	      rw [← Finset.sum_add_distrib]
1372	      refine Finset.sum_congr rfl fun s _ => by ring
1373	    rw [hre]; omega
1374	  · intro s; rw [hap.2 s, han.2 s]; push_cast; ring
1375	
1376	/-- Real truncation error of `cancelAndShift` is at most `1 / S_REAL` per slot. -/
1377	lemma cancelAndShift_real_err {p n : Nat}
1378	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
1379	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
1380	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) (s : Nat) :
1381	    |((slot p s : ℝ) - (slot n s : ℝ)) / (S_REAL * S_REAL) -
1382	     ((slot (cancelAndShift p n).1 s : ℝ) - (slot (cancelAndShift p n).2 s : ℝ)) / S_REAL|
1383	      ≤ 1 / S_REAL := by
1384	  obtain ⟨_, _, hcs1, hcs2⟩ := cancelAndShift_spec hp hn hp_lt hn_lt
1385	  rw [hcs1 s, hcs2 s]
1386	  set u := slot p s; set v := slot n s
1387	  have hS : (0 : ℝ) < S_REAL := S_REAL_pos
1388	  have hB : ((2 ^ B_SHIFT : Nat) : ℝ) = S_REAL := by
1389	    rw [S_REAL_eq_two_pow, B_SHIFT]; exact Nat.cast_pow 2 64
1390	  by_cases hle : v ≤ u
1391	  · have hv0 : v - u = 0 := Nat.sub_eq_zero_of_le hle
1392	    rw [hv0, Nat.zero_div, Nat.cast_zero, sub_zero]
1393	    have hdm : ((u - v : Nat) : ℝ) = ((u - v) / 2 ^ B_SHIFT : Nat) * S_REAL + ((u - v) % 2 ^ B_SHIFT : Nat) := by
1394	      have := (Nat.div_add_mod (u - v) (2 ^ B_SHIFT)).symm
1395	      have hcast : ((u - v : Nat) : ℝ) = ((2 ^ B_SHIFT : Nat) : ℝ) * (((u - v) / 2 ^ B_SHIFT : Nat) : ℝ) +
1396	          (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast this
1397	      rw [hcast, hB]; ring
1398	    have hsub : (u : ℝ) - (v : ℝ) = ((u - v : Nat) : ℝ) := by rw [Nat.cast_sub hle]
1399	    have hmod_lt : (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ S_REAL := by
1400	      have hm := le_of_lt (Nat.mod_lt (u - v) (Nat.two_pow_pos B_SHIFT))
1401	      have : (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ ((2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast hm
1402	      rwa [hB] at this
1403	    rw [hsub, hdm]
1404	    have hsimp : (((u - v) / 2 ^ B_SHIFT : Nat) * S_REAL + ((u - v) % 2 ^ B_SHIFT : Nat)) / (S_REAL * S_REAL) -
1405	        (((u - v) / 2 ^ B_SHIFT : Nat) : ℝ) / S_REAL =
1406	        (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) / (S_REAL * S_REAL) := by
1407	      field_simp [ne_of_gt hS]; ring
1408	    rw [hsimp, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hS hS).le)]
1409	    rw [div_le_div_iff₀ (mul_pos hS hS) hS, one_mul]
1410	    exact mul_le_mul_of_nonneg_right hmod_lt hS.le
1411	  · have hle' : u ≤ v := Nat.le_of_not_le hle
1412	    have hu0 : u - v = 0 := Nat.sub_eq_zero_of_le hle'
1413	    rw [hu0, Nat.zero_div, Nat.cast_zero, zero_sub]
1414	    have hdm : ((v - u : Nat) : ℝ) = ((v - u) / 2 ^ B_SHIFT : Nat) * S_REAL + ((v - u) % 2 ^ B_SHIFT : Nat) := by
1415	      have := (Nat.div_add_mod (v - u) (2 ^ B_SHIFT)).symm
1416	      have hcast : ((v - u : Nat) : ℝ) = ((2 ^ B_SHIFT : Nat) : ℝ) * (((v - u) / 2 ^ B_SHIFT : Nat) : ℝ) +
1417	          (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast this
1418	      rw [hcast, hB]; ring
1419	    have hsub : (u : ℝ) - (v : ℝ) = -((v - u : Nat) : ℝ) := by rw [Nat.cast_sub hle']; ring
1420	    have hmod_lt : (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ S_REAL := by
1421	      have hm := le_of_lt (Nat.mod_lt (v - u) (Nat.two_pow_pos B_SHIFT))
1422	      have : (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ ((2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast hm
1423	      rwa [hB] at this
1424	    rw [hsub, hdm]
1425	    have hsimp : -(((v - u) / 2 ^ B_SHIFT : Nat) * S_REAL + ((v - u) % 2 ^ B_SHIFT : Nat)) / (S_REAL * S_REAL) -
1426	        -(((v - u) / 2 ^ B_SHIFT : Nat) : ℝ) / S_REAL =
1427	        -((((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) / (S_REAL * S_REAL)) := by
1428	      field_simp [ne_of_gt hS]; ring
1429	    rw [hsimp, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hS hS).le)]
1430	    rw [div_le_div_iff₀ (mul_pos hS hS) hS, one_mul]
1431	    exact mul_le_mul_of_nonneg_right hmod_lt hS.le
1432	
1433	end BaoFour.HTaylor5
1434	
1435	namespace BaoFour
1436	
1437	/-- The core 5-variable degree-7 homogeneous-remainder Taylor model (`HTaylor<5, 7>`). -/
1438	structure HTaylor5 where
1439	  poly : HTaylor5.HPoly5
1440	  m    : HTaylor5.Deg8
1441	  rad  : HTaylor5.Deg8
1442	  R    : Nat
1443	  r    : Nat
1444	  ok   : Bool
1445	
1446	end BaoFour
1447	
1448	namespace BaoFour.HTaylor5
1449	
1450	/-- Real midpoint value of degree `d`, slot `s` of an `HTaylor5`. -/
1451	noncomputable def signedSlot (t : HTaylor5) (d : Fin 8) (s : Nat) : ℝ :=
1452	  ((slot (t.poly.pos d) s : ℝ) - (slot (t.poly.neg d) s : ℝ)) / S_REAL
1453	
1454	/-- Soundness invariant with an explicit real polynomial `a : Fin 8 → Nat → ℝ`. -/
1455	structure SoundWith (t : HTaylor5) (r_real : ℝ) (f : (Fin 5 → ℝ) → ℝ)
1456	    (a : Fin 8 → Nat → ℝ) : Prop where
1457	  ok_true : t.ok = true
1458	  r_nonneg : 0 ≤ r_real
1459	  r_bound : r_real ≤ (t.r : ℝ) / S_REAL
1460	  valid : t.poly.Valid t.m
1461	  a_supp : ∀ (d : Fin 8) (s : Nat), ¬ validSlot d.val s → a d s = 0
1462	  coeff_bound : ∀ (d : Fin 8) (s : Nat), validSlot d.val s →
1463	    |a d s - signedSlot t d s| ≤ (t.rad.get d : ℝ) / S_REAL
1464	  rem_bound : ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ r_real) →
1465	    |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1466	      ≤ (t.R : ℝ) / S_REAL * (normInf x) ^ 8
1467	
1468	/-- Existential soundness: `t` rigorously encloses `f` on `[-r_real, r_real]^5`. -/
1469	def Sound (t : HTaylor5) (r_real : ℝ) (f : (Fin 5 → ℝ) → ℝ) : Prop :=
1470	  ∃ a, SoundWith t r_real f a
1471	
1472	/-- Exact L1 upper bound on the true degree-`d` polynomial coefficients `∑ |a d s|` (scaled by `2^64`). -/
1473	@[inline] def degL1Upper (t : HTaylor5) (d : Fin 8) : Nat :=
1474	  Nat.add (t.m.get d) (Nat.mul (N5 d.val) (t.rad.get d))
1475	
1476	lemma SoundWith.sum_abs_a_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1477	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (d : Fin 8) :
1478	    (∑ s ∈ Finset.range N_SLOTS, |a d s|) ≤ (degL1Upper t d : ℝ) / S_REAL := by
1479	  have hsplit : ∑ s ∈ Finset.range N_SLOTS, |a d s| =
1480	      ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s| := by
1481	    symm
1482	    refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs_mem hns => ?_
1483	    simp only [Finset.mem_filter, not_and] at hns
1484	    rw [hs.a_supp d s (hns hs_mem), abs_zero]
1485	  rw [hsplit]
1486	  have h1 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s|
1487	      ≤ ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s),
1488	          (|signedSlot t d s| + (t.rad.get d : ℝ) / S_REAL) := by
1489	    refine Finset.sum_le_sum fun s hsm => ?_
1490	    have hv := (Finset.mem_filter.mp hsm).2
1491	    have hcb := hs.coeff_bound d s hv
1492	    have := abs_sub_abs_le_abs_sub (a d s) (signedSlot t d s)
1493	    linarith
1494	  have h2 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |signedSlot t d s|
1495	      ≤ (t.m.get d : ℝ) / S_REAL := by
1496	    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
1497	      (fun _ _ _ => abs_nonneg _)) ?_
1498	    have hpt : ∀ s, |signedSlot t d s| ≤ ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ)) / S_REAL := by
1499	      intro s
1500	      rw [signedSlot, abs_div, abs_of_pos S_REAL_pos]
1501	      refine div_le_div_of_nonneg_right ?_ S_REAL_pos.le
1502	      calc |(slot (t.poly.pos d) s : ℝ) - (slot (t.poly.neg d) s : ℝ)|
1503	          ≤ |(slot (t.poly.pos d) s : ℝ)| + |(slot (t.poly.neg d) s : ℝ)| := abs_sub _ _
1504	        _ = (slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ) := by
1505	            rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
1506	    calc ∑ s ∈ Finset.range N_SLOTS, |signedSlot t d s|
1507	        ≤ ∑ s ∈ Finset.range N_SLOTS,
1508	            ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ)) / S_REAL :=
1509	          Finset.sum_le_sum fun s _ => hpt s
1510	      _ = (∑ s ∈ Finset.range N_SLOTS, ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ))) / S_REAL := by
1511	          rw [Finset.sum_div]
1512	      _ ≤ (t.m.get d : ℝ) / S_REAL :=
1513	          div_le_div_of_nonneg_right (by exact_mod_cast hs.valid.l1_le d) S_REAL_pos.le
1514	  have h3 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), ((t.rad.get d : ℝ) / S_REAL)
1515	      ≤ ((N5 d.val : ℝ) * (t.rad.get d : ℝ)) / S_REAL := by
1516	    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
1517	    exact div_le_div_of_nonneg_right
1518	      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_validSlot_le d) (Nat.cast_nonneg _))
1519	      S_REAL_pos.le
1520	  rw [Finset.sum_add_distrib] at h1
1521	  calc ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s|
1522	      ≤ (t.m.get d : ℝ) / S_REAL + ((N5 d.val : ℝ) * (t.rad.get d : ℝ)) / S_REAL := by linarith
1523	    _ = (degL1Upper t d : ℝ) / S_REAL := by
1524	        simp only [degL1Upper, nat_add_eq, nat_mul_eq]; push_cast; ring
1525	
1526	/-- Homogeneous degree-`d` polynomial evaluation bounded by `degL1Upper t d / S * ‖x‖_∞^d`. -/
1527	lemma SoundWith.abs_deg_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1528	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (d : Fin 8) (x : Fin 5 → ℝ) :
1529	    |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1530	      ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := by
1531	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1532	      ≤ ∑ s ∈ Finset.range N_SLOTS, |a d s| * (normInf x) ^ d.val := by
1533	    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
1534	    rw [abs_mul]
1535	    by_cases hv : validSlot d.val s
1536	    · exact mul_le_mul_of_nonneg_left (abs_monom_le hv x) (abs_nonneg _)
1537	    · rw [hs.a_supp d s hv, abs_zero, zero_mul, zero_mul]
1538	  rw [← Finset.sum_mul] at h1
1539	  exact le_trans h1 (mul_le_mul_of_nonneg_right (hs.sum_abs_a_le d) (pow_nonneg (normInf_nonneg x) _))
1540	
1541	/-- Upper bound on `|P(x)|` over `[-r, r]^5` in scale `2^64`. -/
1542	def polyAbsBound (t : HTaylor5) : Nat :=
1543	  Nat.add (degL1Upper t 0)
1544	    (Nat.add (mulCeilS (degL1Upper t 1) (rPowS t.r 1))
1545	      (Nat.add (mulCeilS (degL1Upper t 2) (rPowS t.r 2))
1546	        (Nat.add (mulCeilS (degL1Upper t 3) (rPowS t.r 3))
1547	          (Nat.add (mulCeilS (degL1Upper t 4) (rPowS t.r 4))
1548	            (Nat.add (mulCeilS (degL1Upper t 5) (rPowS t.r 5))
1549	              (Nat.add (mulCeilS (degL1Upper t 6) (rPowS t.r 6))
1550	                (mulCeilS (degL1Upper t 7) (rPowS t.r 7))))))))
1551	
1552	lemma SoundWith.abs_poly_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1553	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a)
1554	    {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :
1555	    |∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1556	      ≤ (polyAbsBound t : ℝ) / S_REAL := by
1557	  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
1558	  have hterm : ∀ d : Fin 8,
1559	      |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1560	        ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := by
1561	    intro d
1562	    have hnn : (0 : ℝ) ≤ (degL1Upper t d : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1563	    calc |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1564	        ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := hs.abs_deg_le d x
1565	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * r_real ^ d.val :=
1566	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx _) hnn
1567	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * ((rPowS t.r d.val : ℝ) / S_REAL) :=
1568	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound d.val) hnn
1569	      _ ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := mulCeilS_spec _ _
1570	  have h0 : |∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x| ≤ (degL1Upper t 0 : ℝ) / S_REAL := by
1571	    simpa using hs.abs_deg_le 0 x
1572	  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
1573	  rw [Fin.sum_univ_eight]
1574	  simp only [polyAbsBound, nat_add_eq]
1575	  push_cast
1576	  simp only [add_div]
1577	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| ≤ (mulCeilS (degL1Upper t 1) (rPowS t.r 1) : ℝ) / S_REAL := hterm 1
1578	  have h2 : |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| ≤ (mulCeilS (degL1Upper t 2) (rPowS t.r 2) : ℝ) / S_REAL := hterm 2
1579	  have h3 : |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| ≤ (mulCeilS (degL1Upper t 3) (rPowS t.r 3) : ℝ) / S_REAL := hterm 3
1580	  have h4 : |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| ≤ (mulCeilS (degL1Upper t 4) (rPowS t.r 4) : ℝ) / S_REAL := hterm 4
1581	  have h5 : |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| ≤ (mulCeilS (degL1Upper t 5) (rPowS t.r 5) : ℝ) / S_REAL := hterm 5
1582	  have h6 : |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| ≤ (mulCeilS (degL1Upper t 6) (rPowS t.r 6) : ℝ) / S_REAL := hterm 6
1583	  have h7 : |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ (mulCeilS (degL1Upper t 7) (rPowS t.r 7) : ℝ) / S_REAL := hterm 7
1584	  change |∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x| +
1585	    |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
1586	    |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| +
1587	    |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| +
1588	    |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| +
1589	    |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
1590	    |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
1591	    |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ _
1592	  linarith
1593	
1594	/-- Radius around the constant midpoint `signedSlot t 0 0` enclosing `f(x)` on `[-r, r]^5`. -/
1595	def evalRad (t : HTaylor5) : Nat :=
1596	  Nat.add t.rad.d0
1597	    (Nat.add (mulCeilS (degL1Upper t 1) (rPowS t.r 1))
1598	      (Nat.add (mulCeilS (degL1Upper t 2) (rPowS t.r 2))
1599	        (Nat.add (mulCeilS (degL1Upper t 3) (rPowS t.r 3))
1600	          (Nat.add (mulCeilS (degL1Upper t 4) (rPowS t.r 4))
1601	            (Nat.add (mulCeilS (degL1Upper t 5) (rPowS t.r 5))
1602	              (Nat.add (mulCeilS (degL1Upper t 6) (rPowS t.r 6))
1603	                (Nat.add (mulCeilS (degL1Upper t 7) (rPowS t.r 7))
1604	                  (mulCeilS t.R (rPowS t.r 8)))))))))
1605	
1606	private lemma sum_fin8_val (g : Fin 8 → Nat → ℝ) :
1607	    (∑ d : Fin 8, g d d.val) =
1608	      g 0 0 + g 1 1 + g 2 2 + g 3 3 + g 4 4 + g 5 5 + g 6 6 + g 7 7 := by
1609	  rw [Fin.sum_univ_eight]; rfl
1610	
1611	lemma Sound.evalBound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1612	    (hs0 : Sound t r_real f) {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :
1613	    |f x - signedSlot t 0 0| ≤ (evalRad t : ℝ) / S_REAL := by
1614	  rcases hs0 with ⟨a, hs⟩
1615	  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
1616	  have hm0 : monom 0 0 x = 1 := by
1617	    simp [monom, e0Of, e1Of, e2Of, e3Of, e4Of, nat_div_eq, nat_mod_eq]
1618	  have hdeg0 : ∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x = a 0 0 := by
1619	    rw [Finset.sum_eq_single 0]
1620	    · rw [hm0, mul_one]
1621	    · intro s _ hs0
1622	      have hnv : ¬ validSlot 0 s := by
1623	        intro hv
1624	        have hr := slot_reconstruct hv.1
1625	        have := hv.2
1626	        simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr
1627	        omega
1628	      rw [hs.a_supp 0 s hnv, zero_mul]
1629	    · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
1630	  have hv0 : validSlot 0 0 := ⟨by decide, by decide⟩
1631	  have hc0 : |a 0 0 - signedSlot t 0 0| ≤ (t.rad.d0 : ℝ) / S_REAL := hs.coeff_bound 0 0 hv0
1632	  have hRnn : (0 : ℝ) ≤ (t.R : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1633	  have hrem : |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1634	      ≤ (mulCeilS t.R (rPowS t.r 8) : ℝ) / S_REAL := by
1635	    calc |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1636	        ≤ (t.R : ℝ) / S_REAL * (normInf x) ^ 8 := hs.rem_bound x hx
1637	      _ ≤ (t.R : ℝ) / S_REAL * r_real ^ 8 :=
1638	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx 8) hRnn
1639	      _ ≤ (t.R : ℝ) / S_REAL * ((rPowS t.r 8 : ℝ) / S_REAL) :=
1640	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound 8) hRnn
1641	      _ ≤ (mulCeilS t.R (rPowS t.r 8) : ℝ) / S_REAL := mulCeilS_spec _ _
1642	  have hterm : ∀ d : Fin 8,
1643	      |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1644	        ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := by
1645	    intro d
1646	    have hnn : (0 : ℝ) ≤ (degL1Upper t d : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1647	    calc |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1648	        ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := hs.abs_deg_le d x
1649	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * r_real ^ d.val :=
1650	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx _) hnn
1651	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * ((rPowS t.r d.val : ℝ) / S_REAL) :=
1652	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound d.val) hnn
1653	      _ ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := mulCeilS_spec _ _
1654	  have heq : f x - signedSlot t 0 0 =
1655	      (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1656	      (a 0 0 - signedSlot t 0 0) +
1657	      (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1658	      (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1659	      (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1660	      (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1661	      (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1662	      (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x) +
1663	      (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x) := by
1664	    have hsum8 : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) =
1665	        a 0 0 +
1666	        (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1667	        (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1668	        (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1669	        (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1670	        (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1671	        (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x) +
1672	        (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x) := by
1673	      rw [sum_fin8_val (fun d k => ∑ s ∈ Finset.range N_SLOTS, a d s * monom k s x), hdeg0]
1674	    rw [hsum8]; ring
1675	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| ≤ (mulCeilS (degL1Upper t 1) (rPowS t.r 1) : ℝ) / S_REAL := hterm 1
1676	  have h2 : |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| ≤ (mulCeilS (degL1Upper t 2) (rPowS t.r 2) : ℝ) / S_REAL := hterm 2
1677	  have h3 : |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| ≤ (mulCeilS (degL1Upper t 3) (rPowS t.r 3) : ℝ) / S_REAL := hterm 3
1678	  have h4 : |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| ≤ (mulCeilS (degL1Upper t 4) (rPowS t.r 4) : ℝ) / S_REAL := hterm 4
1679	  have h5 : |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| ≤ (mulCeilS (degL1Upper t 5) (rPowS t.r 5) : ℝ) / S_REAL := hterm 5
1680	  have h6 : |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| ≤ (mulCeilS (degL1Upper t 6) (rPowS t.r 6) : ℝ) / S_REAL := hterm 6
1681	  have h7 : |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ (mulCeilS (degL1Upper t 7) (rPowS t.r 7) : ℝ) / S_REAL := hterm 7
1682	  have htri : |f x - signedSlot t 0 0| ≤
1683	      |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x| +
1684	      |a 0 0 - signedSlot t 0 0| +
1685	      |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
1686	      |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| +
1687	      |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| +
1688	      |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| +
1689	      |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
1690	      |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
1691	      |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| := by
1692	    rw [heq]
1693	    linarith [abs_add_le
1694	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1695	       (a 0 0 - signedSlot t 0 0) +
1696	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1697	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1698	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1699	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1700	       (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1701	       (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x))
1702	      (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x),
1703	      abs_add_le
1704	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1705	       (a 0 0 - signedSlot t 0 0) +
1706	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1707	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1708	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1709	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1710	       (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x))
1711	      (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x),
1712	      abs_add_le
1713	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1714	       (a 0 0 - signedSlot t 0 0) +
1715	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1716	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1717	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1718	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x))
1719	      (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x),
1720	      abs_add_le
1721	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1722	       (a 0 0 - signedSlot t 0 0) +
1723	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1724	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1725	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x))
1726	      (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x),
1727	      abs_add_le
1728	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1729	       (a 0 0 - signedSlot t 0 0) +
1730	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1731	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x))
1732	      (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x),
1733	      abs_add_le
1734	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1735	       (a 0 0 - signedSlot t 0 0) +
1736	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x))
1737	      (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x),
1738	      abs_add_le
1739	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1740	       (a 0 0 - signedSlot t 0 0))
1741	      (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x),
1742	      abs_add_le
1743	      (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x)
1744	      (a 0 0 - signedSlot t 0 0)]
1745	  simp only [evalRad, nat_add_eq]; push_cast; simp only [add_div]
1746	  linarith
1747	
1748	/-! ### Section 3A: Constant, Variable, Negation, Addition, Subtraction, Integer Scaling -/
1749	
1750	private lemma scale_le_mLimit : SCALE ≤ M_LIMIT := by
1751	  rw [SCALE_eq, M_LIMIT_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
1752	
1753	private lemma mLimit_lt_half : M_LIMIT < 2 ^ W1 := by
1754	  rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1755	
1756	private lemma two_mul_mLimit_lt_half : 2 * M_LIMIT < 2 ^ W1 := by
1757	  rw [M_LIMIT_eq, W1, ← pow_succ']
1758	  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1759	
1760	private lemma eight_mul_mLimit_sq_lt_half : 8 * (M_LIMIT * M_LIMIT) < 2 ^ W1 := by
1761	  rw [M_LIMIT_eq, W1, ← pow_add]
1762	  have h8 : 8 * 2 ^ (120 + 120) = 2 ^ 243 := by
1763	    have : 8 = 2 ^ 3 := rfl
1764	    rw [this, ← pow_add]
1765	  rw [h8]
1766	  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1767	
1768	private lemma single_slot_spec (v s : Nat) (hv : v < 2 ^ W) (hs : s < N_SLOTS) :
1769	    v * 2 ^ (s * W) < 2 ^ (N_SLOTS * W) ∧
1770	    (∀ t, slot (v * 2 ^ (s * W)) t = if t = s then v else 0) ∧
1771	    (∑ t ∈ Finset.range N_SLOTS, slot (v * 2 ^ (s * W)) t) = v := by
1772	  have hlt : v * 2 ^ (s * W) < 2 ^ (N_SLOTS * W) := by
1773	    have h1 : v * 2 ^ (s * W) < 2 ^ W * 2 ^ (s * W) :=
1774	      Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
1775	    have h2 : 2 ^ W * 2 ^ (s * W) = 2 ^ ((s + 1) * W) := by
1776	      rw [← pow_add, add_mul, one_mul, add_comm]
1777	    rw [h2] at h1
1778	    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs))
1779	  have hslot : ∀ t, slot (v * 2 ^ (s * W)) t = if t = s then v else 0 := by
1780	    intro t
1781	    rw [slot_eq_div_mod]
1782	    by_cases hts : t = s
1783	    · subst hts
1784	      simp only [↓reduceIte, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt hv]
1785	    · simp only [hts, ↓reduceIte]
1786	      rcases Nat.lt_or_gt_of_ne hts with hlt_ts | hgt_ts
1787	      · have hexp : s * W = t * W + (s - t) * W := by
1788	          rw [← add_mul, Nat.add_sub_of_le (Nat.le_of_lt hlt_ts)]
1789	        rw [hexp, pow_add, ← mul_assoc, mul_comm v (2 ^ (t * W)), mul_assoc,
1790	            Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
1791	        have hge : W ≤ (s - t) * W := Nat.le_mul_of_pos_left W (by omega)
1792	        have hdvd : 2 ^ W ∣ 2 ^ ((s - t) * W) := Nat.pow_dvd_pow 2 hge
1793	        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
1794	      · have hle : (s + 1) * W ≤ t * W := Nat.mul_le_mul_right W hgt_ts
1795	        have hlt2 : v * 2 ^ (s * W) < 2 ^ (t * W) := by
1796	          have h1 : v * 2 ^ (s * W) < 2 ^ W * 2 ^ (s * W) :=
1797	            Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
1798	          have h2 : 2 ^ W * 2 ^ (s * W) = 2 ^ ((s + 1) * W) := by
1799	            rw [← pow_add, add_mul, one_mul, add_comm]
1800	          rw [h2] at h1
1801	          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hle)
1802	        rw [Nat.div_eq_of_lt hlt2, Nat.zero_mod]
1803	  have hsum : ∑ t ∈ Finset.range N_SLOTS, slot (v * 2 ^ (s * W)) t = v := by
1804	    simp_rw [hslot]
1805	    rw [Finset.sum_ite_eq' (Finset.range N_SLOTS) s (fun _ => v), ite_eq_left_iff]
1806	    intro h; exact absurd (Finset.mem_range.mpr hs) h
1807	  exact ⟨hlt, hslot, hsum⟩
1808	
1809	private lemma slot0_lt_of_lt_base {v : Nat} (hv : v < 2 ^ W) : v < 2 ^ (N_SLOTS * W) := by
1810	  have := (single_slot_spec v 0 hv (by decide)).1
1811	  simpa using this
1812	
1813	private lemma slot0_spec {v : Nat} (hv : v < 2 ^ W) :
1814	    (∀ t, slot v t = if t = 0 then v else 0) ∧
1815	    (∑ t ∈ Finset.range N_SLOTS, slot v t) = v := by
1816	  have h := single_slot_spec v 0 hv (by decide)
1817	  simpa using h.2
1818	
1819	/-- Constant `HTaylor5` enclosing `c` with `|c - (cPos - cNeg)/2^64| ≤ rad0 / 2^64`. -/

</details>

<details><summary>Thinking</summary>

I have enough to summarize. Let me also quickly check the last section of HTaylor5.lean around line 7000-7136 to see the final theorem (the local certificate statement), and check whether the project builds (probably too expensive to build; skip — but I could note I didn't build). Actually a quick check of what's at the end of HTaylor5.lean would be useful. Let me grep for the theorem near line 7043.

</details>

#### Tool Call: Read (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)
<!-- call_id: tool_lOIcaSiuYoyKHH7nnjApLEsY -->
```json
{
  "path": "/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean"
}
```

<details><summary>Tool Result: Read (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)</summary>

<!-- call_id: tool_lOIcaSiuYoyKHH7nnjApLEsY -->
1	import Mathlib
2	
3	/-!
4	# Verified 5-Variable Homogeneous-Remainder Taylor Model (`HTaylor<5, 7>`) + 20×20 SOS Engine
5	
6	This module provides a pure-kernel (`decide +kernel`, zero extra axioms) rigorous multivariate
7	Taylor model of total degree `K = 7` in 5 variables (`792` monomials) together with a
8	20×20 weighted-box Sum-of-Squares + Gershgorin/Frobenius local positivity verifier.
9	-/
10	
11	namespace BaoFour.HTaylor5
12	
13	/-! ## Section 1: Fixed-Point & SWAR Packed-Slot Primitives -/
14	
15	/-- Bits per packed monomial slot. -/
16	def W : Nat := 256
17	
18	/-- Guard bit position inside each slot (`W - 1`). -/
19	def W1 : Nat := 255
20	
21	/-- Fixed-point fractional bits (`scale = 2^64`). -/
22	def B_SHIFT : Nat := 64
23	
24	/-- Retained bits after right-shifting by `B_SHIFT` (`W - B_SHIFT`). -/
25	def KEEP_BITS : Nat := 192
26	
27	/-- Log2 of total slot capacity (`2^12 = 4096 > 7 * 512 = 3584`). -/
28	def LOG_SLOTS : Nat := 12
29	
30	/-- Total slot capacity (`4096`). -/
31	def N_SLOTS : Nat := 4096
32	
33	/-- Fixed-point scale `2^64` as a `Nat`. -/
34	def SCALE : Nat := Nat.shiftLeft 1 B_SHIFT
35	
36	/-- Slot base `2^256` as a `Nat`. -/
37	def BASE : Nat := Nat.shiftLeft 1 W
38	
39	/-- Half-slot guard bound `2^255` as a `Nat`. -/
40	def HALF : Nat := Nat.shiftLeft 1 W1
41	
42	/-- Safe per-degree L1 bound `2^120` ensuring `8 * M_LIMIT^2 < 2^243 < 2^255`. -/
43	def M_LIMIT : Nat := Nat.shiftLeft 1 120
44	
45	/-- Fixed-point scale `2^64` as a real number. -/
46	noncomputable def S_REAL : ℝ := (SCALE : ℝ)
47	
48	-- Bridge lemmas from direct-`Nat` kernel primitives to standard arithmetic/bitwise operators.
49	private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
50	private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
51	private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
52	private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
53	private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
54	private lemma nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
55	private lemma nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
56	private lemma nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
57	
58	lemma SCALE_eq : SCALE = 2 ^ 64 := by decide
59	lemma BASE_eq : BASE = 2 ^ W := by decide
60	lemma HALF_eq : HALF = 2 ^ W1 := by decide
61	lemma M_LIMIT_eq : M_LIMIT = 2 ^ 120 := by decide
62	
63	lemma S_REAL_pos : (0 : ℝ) < S_REAL := by
64	  unfold S_REAL; exact Nat.cast_pos.mpr (by rw [SCALE_eq]; exact Nat.two_pow_pos 64)
65	
66	lemma cast_SCALE : (SCALE : ℝ) = S_REAL := rfl
67	
68	lemma S_REAL_eq_two_pow : S_REAL = (2 : ℝ) ^ (64 : Nat) := by
69	  rw [← cast_SCALE, SCALE_eq]; exact Nat.cast_pow 2 64
70	
71	/-- Extract slot `s` (a `W`-bit unsigned integer) from packed `Nat` `x`. -/
72	@[inline] def slot (x s : Nat) : Nat :=
73	  Nat.mod (Nat.shiftRight x (Nat.mul s W)) BASE
74	
75	lemma slot_eq_div_mod (x s : Nat) : slot x s = (x / 2 ^ (s * W)) % 2 ^ W := by
76	  simp only [slot, BASE_eq, nat_mod_eq, nat_shr_eq, nat_mul_eq]
77	
78	lemma slot_lt (x s : Nat) : slot x s < 2 ^ W := by
79	  rw [slot_eq_div_mod]
80	  exact Nat.mod_lt _ (by positivity)
81	
82	lemma slot_zero (s : Nat) : slot 0 s = 0 := by
83	  simp [slot_eq_div_mod]
84	
85	lemma slot_eq_zero_of_lt {x s : Nat} (hx : x < 2 ^ (s * W)) : slot x s = 0 := by
86	  rw [slot_eq_div_mod, Nat.div_eq_of_lt hx, Nat.zero_mod]
87	
88	lemma slot_div_base (x s : Nat) : slot (x / 2 ^ W) s = slot x (s + 1) := by
89	  rw [slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
90	  congr 2; ring
91	
92	lemma testBit_slot (x s j : Nat) :
93	    (slot x s).testBit j = (decide (j < W) && x.testBit (s * W + j)) := by
94	  rw [slot_eq_div_mod, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm]
95	
96	/-- If `x < 2^(n * W)` then `x` equals the base-`2^W` expansion of its first `n` slots. -/
97	lemma sum_slot_eq (n : Nat) : ∀ x : Nat, x < 2 ^ (n * W) →
98	    ∑ s ∈ Finset.range n, slot x s * (2 ^ W) ^ s = x := by
99	  induction n with
100	  | zero =>
101	    intro x hx
102	    simp only [zero_mul, pow_zero, Nat.lt_one_iff] at hx
103	    simp [hx]
104	  | succ n ih =>
105	    intro x hx
106	    rw [Finset.sum_range_succ']
107	    simp only [pow_zero, mul_one]
108	    have hdiv_lt : x / 2 ^ W < 2 ^ (n * W) := by
109	      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
110	      simpa [Nat.succ_mul, add_comm] using hx
111	    have h1 : ∑ s ∈ Finset.range n, slot x (s + 1) * (2 ^ W) ^ (s + 1) =
112	        (∑ s ∈ Finset.range n, slot (x / 2 ^ W) s * (2 ^ W) ^ s) * 2 ^ W := by
113	      rw [Finset.sum_mul]
114	      refine Finset.sum_congr rfl fun s _ => ?_
115	      rw [slot_div_base, pow_succ]; ring
116	    rw [h1, ih (x / 2 ^ W) hdiv_lt]
117	    have h0 : slot x 0 = x % 2 ^ W := by simp [slot_eq_div_mod]
118	    rw [h0, mul_comm (x / 2 ^ W)]
119	    exact Nat.div_add_mod x (2 ^ W)
120	
121	/-- Uniqueness of base-`2^W` digits: if every `c s < 2^W`, `slot` recovers `c`. -/
122	lemma slot_sum_base_lt (n : Nat) (c : Nat → Nat) (hc : ∀ s < n, c s < 2 ^ W) :
123	    (∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s) < 2 ^ (n * W) ∧
124	    ∀ k, slot (∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s) k = if k < n then c k else 0 := by
125	  induction n generalizing c with
126	  | zero =>
127	    simp [slot_zero]
128	  | succ n ih =>
129	    have hc' : ∀ s < n, c (s + 1) < 2 ^ W := fun s hs => hc (s + 1) (Nat.succ_lt_succ hs)
130	    obtain ⟨hlt, hslot⟩ := ih (fun s => c (s + 1)) hc'
131	    set S := ∑ s ∈ Finset.range n, c (s + 1) * (2 ^ W) ^ s
132	    have hrew : ∑ s ∈ Finset.range (n + 1), c s * (2 ^ W) ^ s = c 0 + 2 ^ W * S := by
133	      rw [Finset.sum_range_succ', add_comm]
134	      simp only [pow_zero, mul_one]
135	      congr 1
136	      rw [Finset.mul_sum]
137	      refine Finset.sum_congr rfl fun s _ => ?_
138	      rw [pow_succ]; ring
139	    have hc0 : c 0 < 2 ^ W := hc 0 (Nat.zero_lt_succ n)
140	    rw [hrew]
141	    constructor
142	    · calc c 0 + 2 ^ W * S
143	          < 2 ^ W + 2 ^ W * S := Nat.add_lt_add_right hc0 _
144	        _ = 2 ^ W * (S + 1) := by ring
145	        _ ≤ 2 ^ W * 2 ^ (n * W) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
146	        _ = 2 ^ ((n + 1) * W) := by rw [← pow_add, Nat.succ_mul, add_comm]
147	    · intro k
148	      cases k with
149	      | zero =>
150	        simp only [Nat.zero_lt_succ, ↓reduceIte, slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one]
151	        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc0]
152	      | succ k =>
153	        rw [← slot_div_base]
154	        have hdiv : (c 0 + 2 ^ W * S) / 2 ^ W = S := by
155	          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc0, zero_add]
156	        rw [hdiv, hslot k]
157	        by_cases hk : k < n
158	        · simp [hk, Nat.succ_lt_succ hk]
159	        · have hk' : ¬ k + 1 < n + 1 := by omega
160	          simp [hk, hk']
161	
162	/-- Exact slot-wise addition when no slot overflows `2^W`. -/
163	lemma slot_add_of_lt {a b : Nat} (h : ∀ s, slot a s + slot b s < 2 ^ W) :
164	    ∀ s, slot (a + b) s = slot a s + slot b s := by
165	  intro s
166	  induction s generalizing a b with
167	  | zero =>
168	    have h0 := h 0
169	    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0 ⊢
170	    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
171	  | succ s ih =>
172	    have h0 := h 0
173	    simp only [slot_eq_div_mod, zero_mul, pow_zero, Nat.div_one] at h0
174	    have hdiv : (a + b) / 2 ^ W = a / 2 ^ W + b / 2 ^ W := by
175	      have ha := (Nat.div_add_mod a (2 ^ W)).symm
176	      have hb := (Nat.div_add_mod b (2 ^ W)).symm
177	      have heq : a + b = (a % 2 ^ W + b % 2 ^ W) + 2 ^ W * (a / 2 ^ W + b / 2 ^ W) := by
178	        linarith
179	      rw [heq, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add]
180	    rw [← slot_div_base, hdiv, ← slot_div_base a, ← slot_div_base b]
181	    exact ih fun t => by rw [slot_div_base, slot_div_base]; exact h (t + 1)
182	
183	/-- Exact bound on `a + b` when both are `< 2^(n * W)` and no slot overflows `2^W`. -/
184	lemma add_lt_of_slot_add_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
185	    (h : ∀ s < n, slot a s + slot b s < 2 ^ W) :
186	    a + b < 2 ^ (n * W) ∧ ∀ s, slot (a + b) s = slot a s + slot b s := by
187	  have hall : ∀ s, slot a s + slot b s < 2 ^ W := by
188	    intro s
189	    by_cases hs : s < n
190	    · exact h s hs
191	    · have hle : n * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
192	      have ha0 : slot a s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
193	      have hb0 : slot b s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
194	      rw [ha0, hb0]; positivity
195	  have hsum : a + b = ∑ s ∈ Finset.range n, (slot a s + slot b s) * (2 ^ W) ^ s := by
196	    conv_lhs => rw [← sum_slot_eq n a ha, ← sum_slot_eq n b hb]
197	    rw [← Finset.sum_add_distrib]
198	    refine Finset.sum_congr rfl fun s _ => (add_mul _ _ _).symm
199	  constructor
200	  · rw [hsum]
201	    exact (slot_sum_base_lt n (fun s => slot a s + slot b s) h).1
202	  · exact slot_add_of_lt hall
203	
204	/-- Exact slot-wise subtraction when both `a, b < 2^(n * W)` and `slot b s ≤ slot a s`. -/
205	lemma sub_lt_of_slot_le {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
206	    (h : ∀ s < n, slot b s ≤ slot a s) :
207	    a - b < 2 ^ (n * W) ∧ ∀ s, slot (a - b) s = slot a s - slot b s := by
208	  set c : Nat → Nat := fun s => slot a s - slot b s
209	  have hc : ∀ s < n, c s < 2 ^ W := fun s _ => lt_of_le_of_lt (Nat.sub_le _ _) (slot_lt a s)
210	  obtain ⟨hXlt, hXslot⟩ := slot_sum_base_lt n c hc
211	  set X := ∑ s ∈ Finset.range n, c s * (2 ^ W) ^ s
212	  have hXadd : X + b = a := by
213	    rw [← sum_slot_eq n b hb, ← sum_slot_eq n a ha]
214	    dsimp only [X, c]
215	    rw [← Finset.sum_add_distrib]
216	    refine Finset.sum_congr rfl fun s hs => ?_
217	    have hle := h s (Finset.mem_range.mp hs)
218	    rw [← add_mul, Nat.sub_add_cancel hle]
219	  have hsub : a - b = X := by omega
220	  rw [hsub]
221	  refine ⟨hXlt, fun s => ?_⟩
222	  rw [hXslot s]
223	  by_cases hs : s < n
224	  · simp [hs, c]
225	  · have hle : n * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
226	    have ha0 : slot a s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hle))
227	    have hb0 : slot b s = 0 := slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) hle))
228	    simp [hs, ha0, hb0]
229	
230	/-- Slot-wise bitwise AND. -/
231	lemma slot_land (a b s : Nat) : slot (a &&& b) s = (slot a s) &&& (slot b s) := by
232	  apply Nat.eq_of_testBit_eq
233	  intro j
234	  simp only [Nat.testBit_and, testBit_slot]
235	  by_cases hj : j < W <;> simp [hj]
236	
237	lemma land_lt_of_left_lt {a b B : Nat} (ha : a < B) : a &&& b < B :=
238	  lt_of_le_of_lt Nat.and_le_left ha
239	
240	/-- Exact slot-wise Kronecker convolution via `Nat.mul` when L1 product `< 2^W`. -/
241	lemma slot_mul_of_sum_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
242	    (hsum : (∑ i ∈ Finset.range n, slot a i) * (∑ j ∈ Finset.range n, slot b j) < 2 ^ W) :
243	    a * b < 2 ^ ((2 * n) * W) ∧
244	    ∀ s, slot (a * b) s = ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i) := by
245	  set c : Nat → Nat := fun s => ∑ i ∈ Finset.range (s + 1), slot a i * slot b (s - i)
246	  have ha0 : ∀ i, n ≤ i → slot a i = 0 := fun i hi =>
247	    slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hi)))
248	  have hb0 : ∀ j, n ≤ j → slot b j = 0 := fun j hj =>
249	    slot_eq_zero_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hj)))
250	  have hc_lt : ∀ s, c s < 2 ^ W := by
251	    intro s
252	    refine lt_of_le_of_lt ?_ hsum
253	    have hle1 : c s ≤ ∑ i ∈ Finset.range n, slot a i * (∑ j ∈ Finset.range n, slot b j) := by
254	      have hrew : c s = ∑ i ∈ Finset.range (s + 1),
255	          if i < n ∧ s - i < n then slot a i * slot b (s - i) else 0 := by
256	        refine Finset.sum_congr rfl fun i _ => ?_
257	        by_cases h1 : i < n
258	        · by_cases h2 : s - i < n
259	          · simp [h1, h2]
260	          · simp [h1, h2, hb0 (s - i) (Nat.le_of_not_lt h2)]
261	        · simp [h1, ha0 i (Nat.le_of_not_lt h1)]
262	      rw [hrew]
263	      have hsub : ∑ i ∈ Finset.range (s + 1),
264	            (if i < n ∧ s - i < n then slot a i * slot b (s - i) else 0)
265	          ≤ ∑ i ∈ Finset.range n,
266	            (if i ≤ s ∧ s - i < n then slot a i * slot b (s - i) else 0) := by
267	        rw [← Finset.sum_filter, ← Finset.sum_filter]
268	        refine Finset.sum_le_sum_of_subset fun i hi => ?_
269	        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
270	        omega
271	      refine le_trans hsub (Finset.sum_le_sum fun i _ => ?_)
272	      split_ifs with hcond
273	      · exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hcond.2))
274	      · exact Nat.zero_le _
275	    rw [← Finset.sum_mul] at hle1
276	    exact hle1
277	  have hab : a * b = ∑ s ∈ Finset.range (2 * n), c s * (2 ^ W) ^ s := by
278	    rw [← sum_slot_eq n a ha, ← sum_slot_eq n b hb, Finset.sum_mul]
279	    simp_rw [Finset.mul_sum]
280	    have h1 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, slot a i * (2 ^ W) ^ i * (slot b j * (2 ^ W) ^ j)
281	        = ∑ p ∈ Finset.range n ×ˢ Finset.range n, (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2) := by
282	      rw [Finset.sum_product]
283	      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
284	      rw [pow_add]; ring
285	    rw [h1]
286	    have hfib : ∑ p ∈ Finset.range n ×ˢ Finset.range n, (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2)
287	        = ∑ s ∈ Finset.range (2 * n),
288	            ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
289	              (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2) := by
290	      symm
291	      refine Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _
292	      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
293	      omega
294	    rw [hfib]
295	    refine Finset.sum_congr rfl fun s _ => ?_
296	    have h2 : ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
297	          (slot a p.1 * slot b p.2) * (2 ^ W) ^ (p.1 + p.2)
298	        = (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
299	            slot a p.1 * slot b p.2) * (2 ^ W) ^ s := by
300	      rw [Finset.sum_mul]
301	      refine Finset.sum_congr rfl fun p hp => ?_
302	      rw [(Finset.mem_filter.mp hp).2]
303	    rw [h2]
304	    congr 1
305	    dsimp only [c]
306	    symm
307	    have hbij : ∑ i ∈ (Finset.range (s + 1)).filter (fun i => i < n ∧ s - i < n),
308	          slot a i * slot b (s - i)
309	        = ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 = s),
310	          slot a p.1 * slot b p.2 := by
311	      refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
312	      · intro i hi
313	        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hi ⊢
314	        omega
315	      · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
316	      · intro p hp
317	        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
318	        refine ⟨p.1, ?_, ?_⟩
319	        · simp only [Finset.mem_filter, Finset.mem_range]; omega
320	        · exact Prod.ext rfl (by omega)
321	      · intro i _; rfl
322	    rw [← hbij]
323	    rw [← Finset.sum_subset (Finset.filter_subset (fun i => i < n ∧ s - i < n) (Finset.range (s + 1)))]
324	    intro i hi hni
325	    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hi hni
326	    by_cases h1 : i < n
327	    · have h2 : n ≤ s - i := Nat.le_of_not_lt (hni hi h1)
328	      simp [hb0 (s - i) h2]
329	    · simp [ha0 i (Nat.le_of_not_lt h1)]
330	  obtain ⟨hlt, hslot⟩ := slot_sum_base_lt (2 * n) c (fun s _ => hc_lt s)
331	  rw [hab]
332	  refine ⟨hlt, fun s => ?_⟩
333	  rw [hslot s]
334	  by_cases hs : s < 2 * n
335	  · simp [hs, c]
336	  · simp only [hs, ↓reduceIte]
337	    symm
338	    refine Finset.sum_eq_zero fun i _ => ?_
339	    by_cases h1 : i < n
340	    · have h2 : n ≤ s - i := by omega
341	      simp [hb0 (s - i) h2]
342	    · simp [ha0 i (Nat.le_of_not_lt h1)]
343	
344	/-- Replicate a `W`-bit atom across `2^k` consecutive `W`-bit slots. -/
345	def repSlots : Nat → Nat → Nat
346	  | 0, atom => atom
347	  | k + 1, atom =>
348	    let sub := repSlots k atom
349	    Nat.add sub (Nat.shiftLeft sub (Nat.shiftLeft W k))
350	
351	lemma repSlots_spec (k atom : Nat) (ha : atom < 2 ^ W) :
352	    repSlots k atom < 2 ^ (2 ^ k * W) ∧
353	    ∀ s, slot (repSlots k atom) s = if s < 2 ^ k then atom else 0 := by
354	  induction k with
355	  | zero =>
356	    simp only [repSlots, pow_zero, one_mul]
357	    refine ⟨ha, fun s => ?_⟩
358	    cases s with
359	    | zero => simp [slot_eq_div_mod, Nat.mod_eq_of_lt ha]
360	    | succ s =>
361	      have hnot : ¬ s + 1 < 1 := by omega
362	      simp only [hnot, ↓reduceIte]
363	      exact slot_eq_zero_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left W (Nat.succ_pos s))))
364	  | succ k ih =>
365	    obtain ⟨hlt, hslot⟩ := ih
366	    set sub := repSlots k atom
367	    have hval : repSlots (k + 1) atom = sub + sub * 2 ^ (2 ^ k * W) := by
368	      simp only [repSlots, nat_add_eq, nat_shl_eq, sub]
369	      rw [mul_comm W (2 ^ k)]
370	    have hlt' : repSlots (k + 1) atom < 2 ^ (2 ^ (k + 1) * W) := by
371	      rw [hval]
372	      have hpow : 2 ^ (2 ^ (k + 1) * W) = 2 ^ (2 ^ k * W) * 2 ^ (2 ^ k * W) := by
373	        rw [← pow_add, ← two_mul, ← mul_assoc, ← pow_succ']
374	      rw [hpow]
375	      have hstep : sub + sub * 2 ^ (2 ^ k * W) < (sub + 1) * 2 ^ (2 ^ k * W) := by
376	        rw [add_mul, one_mul, add_comm (sub * _)]
377	        exact Nat.add_lt_add_right hlt _
378	      exact lt_of_lt_of_le hstep (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt))
379	    refine ⟨hlt', fun s => ?_⟩
380	    rw [hval]
381	    by_cases h1 : s < 2 ^ k
382	    · have h1' : s < 2 ^ (k + 1) := lt_trans h1 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k))
383	      simp only [h1', ↓reduceIte]
384	      rw [slot_eq_div_mod]
385	      have hdiv : (sub + sub * 2 ^ (2 ^ k * W)) / 2 ^ (s * W)
386	          = sub / 2 ^ (s * W) + sub * 2 ^ ((2 ^ k - s) * W) := by
387	        have hfac : sub * 2 ^ (2 ^ k * W) = (sub * 2 ^ ((2 ^ k - s) * W)) * 2 ^ (s * W) := by
388	          rw [mul_assoc, ← pow_add, ← add_mul, Nat.sub_add_cancel (Nat.le_of_lt h1)]
389	        rw [hfac, Nat.add_mul_div_right _ _ (by positivity)]
390	      rw [hdiv]
391	      have hmod : (sub * 2 ^ ((2 ^ k - s) * W)) % 2 ^ W = 0 := by
392	        have hge : 1 ≤ 2 ^ k - s := by omega
393	        have hdvd : 2 ^ W ∣ 2 ^ ((2 ^ k - s) * W) :=
394	          Nat.pow_dvd_pow 2 (Nat.le_mul_of_pos_left W hge)
395	        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
396	      rw [Nat.add_mod, hmod, add_zero, Nat.mod_mod, ← slot_eq_div_mod, hslot s]
397	      simp [h1]
398	    · by_cases h2 : s < 2 ^ (k + 1)
399	      · simp only [h2, ↓reduceIte]
400	        rw [slot_eq_div_mod]
401	        have hle : 2 ^ k ≤ s := Nat.le_of_not_lt h1
402	        have hdiv : (sub + sub * 2 ^ (2 ^ k * W)) / 2 ^ (s * W) = sub / 2 ^ ((s - 2 ^ k) * W) := by
403	          have hsp : 2 ^ (s * W) = 2 ^ (2 ^ k * W) * 2 ^ ((s - 2 ^ k) * W) := by
404	            rw [← pow_add, ← add_mul, Nat.add_sub_of_le hle]
405	          rw [hsp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
406	              Nat.div_eq_of_lt hlt, zero_add]
407	        rw [hdiv, ← slot_eq_div_mod, hslot (s - 2 ^ k)]
408	        have hsub_lt : s - 2 ^ k < 2 ^ k := by rw [pow_succ] at h2; omega
409	        simp [hsub_lt]
410	      · simp only [h2, ↓reduceIte]
411	        have hle : 2 ^ (k + 1) * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt h2)
412	        exact slot_eq_zero_of_lt (lt_of_lt_of_le (by rw [← hval]; exact hlt')
413	          (Nat.pow_le_pow_right (by norm_num) hle))
414	
415	/-- SWAR guard-bit mask: bit `255` set in all `4096` slots. -/
416	def TOP_BITS : Nat := repSlots LOG_SLOTS HALF
417	
418	/-- SWAR lower-`255`-bit mask across all `4096` slots. -/
419	def ALL_LO : Nat := repSlots LOG_SLOTS (Nat.sub HALF 1)
420	
421	/-- SWAR mask keeping the lower `192` bits of all `4096` slots after right-shifting by `64`. -/
422	def MASK_KEEP : Nat := repSlots LOG_SLOTS (Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1)
423	
424	private lemma two_pow_12_eq_N_SLOTS : 2 ^ 12 = N_SLOTS := rfl
425	
426	lemma TOP_BITS_spec :
427	    TOP_BITS < 2 ^ (N_SLOTS * W) ∧
428	    ∀ s, slot TOP_BITS s = if s < N_SLOTS then 2 ^ W1 else 0 := by
429	  have h := repSlots_spec 12 (2 ^ W1) (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
430	  rw [two_pow_12_eq_N_SLOTS] at h
431	  rw [TOP_BITS, LOG_SLOTS, HALF_eq]
432	  exact h
433	
434	lemma ALL_LO_spec :
435	    ALL_LO < 2 ^ (N_SLOTS * W) ∧
436	    ∀ s, slot ALL_LO s = if s < N_SLOTS then 2 ^ W1 - 1 else 0 := by
437	  have hlt : 2 ^ W1 - 1 < 2 ^ W :=
438	    lt_of_le_of_lt (Nat.sub_le _ _) (by rw [W1, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
439	  have h := repSlots_spec 12 (2 ^ W1 - 1) hlt
440	  rw [two_pow_12_eq_N_SLOTS] at h
441	  rw [ALL_LO, LOG_SLOTS, nat_sub_eq, HALF_eq]
442	  exact h
443	
444	lemma MASK_KEEP_spec :
445	    MASK_KEEP < 2 ^ (N_SLOTS * W) ∧
446	    ∀ s, slot MASK_KEEP s = if s < N_SLOTS then 2 ^ KEEP_BITS - 1 else 0 := by
447	  have hlt : 2 ^ KEEP_BITS - 1 < 2 ^ W :=
448	    lt_of_le_of_lt (Nat.sub_le _ _) (by rw [KEEP_BITS, W]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
449	  have h := repSlots_spec 12 (2 ^ KEEP_BITS - 1) hlt
450	  rw [two_pow_12_eq_N_SLOTS] at h
451	  have h1 : Nat.sub (Nat.shiftLeft 1 KEEP_BITS) 1 = 2 ^ KEEP_BITS - 1 := by
452	    rw [nat_sub_eq, nat_shl_eq, one_mul]
453	  rw [MASK_KEEP, LOG_SLOTS, h1]
454	  exact h
455	
456	/-- Branchless SWAR slot-wise right-shift by `B_SHIFT = 64` across all `4096` slots. -/
457	@[inline] def shiftSlots (x : Nat) : Nat :=
458	  Nat.land (Nat.shiftRight x B_SHIFT) MASK_KEEP
459	
460	lemma shiftSlots_spec {x : Nat} (hx : x < 2 ^ (N_SLOTS * W)) :
461	    shiftSlots x < 2 ^ (N_SLOTS * W) ∧
462	    ∀ s, slot (shiftSlots x) s = slot x s / 2 ^ B_SHIFT := by
463	  have hmk := MASK_KEEP_spec
464	  have hlt : shiftSlots x < 2 ^ (N_SLOTS * W) := by
465	    rw [shiftSlots, nat_land_eq, Nat.and_comm]
466	    exact land_lt_of_left_lt hmk.1
467	  refine ⟨hlt, fun s => ?_⟩
468	  apply Nat.eq_of_testBit_eq
469	  intro j
470	  rw [shiftSlots, nat_land_eq, nat_shr_eq, slot_land, Nat.testBit_and, hmk.2 s,
471	      testBit_slot, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, testBit_slot]
472	  by_cases hs : s < N_SLOTS
473	  · simp only [hs, ↓reduceIte]
474	    rw [Nat.testBit_two_pow_sub_one]
475	    by_cases hj : j < KEEP_BITS
476	    · have hjW : j < W := by unfold KEEP_BITS W at *; omega
477	      have hjb : B_SHIFT + j < W := by unfold KEEP_BITS B_SHIFT W at *; omega
478	      have hadd : s * W + j + B_SHIFT = s * W + (B_SHIFT + j) := by omega
479	      have hadd2 : j + B_SHIFT = B_SHIFT + j := by omega
480	      simp [hj, hjW, hjb, hadd, hadd2]
481	    · have hjb : ¬ j + B_SHIFT < W := by unfold KEEP_BITS B_SHIFT W at *; omega
482	      simp [hj, hjb]
483	  · simp only [hs, ↓reduceIte, Nat.zero_testBit, Bool.and_false]
484	    have hle : N_SLOTS * W ≤ s * W := Nat.mul_le_mul_right W (Nat.le_of_not_lt hs)
485	    have htb : x.testBit (s * W + (j + B_SHIFT)) = false :=
486	      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
487	    simp [htb]
488	
489	/-- Branchless SWAR slot-wise cancellation of `(p, n)` across all `4096` slots. -/
490	@[inline] def cancelOnly (p n : Nat) : Nat × Nat :=
491	  let diff_pn := Nat.sub (Nat.add TOP_BITS p) n
492	  let geBit := Nat.land diff_pn TOP_BITS
493	  let geMask := Nat.sub geBit (Nat.shiftRight geBit W1)
494	  let p_clean := Nat.land diff_pn geMask
495	  let diff_np := Nat.sub (Nat.add TOP_BITS n) p
496	  let ltMask := Nat.sub ALL_LO geMask
497	  let n_clean := Nat.land diff_np ltMask
498	  (p_clean, n_clean)
499	
500	/-- Branchless SWAR cancellation followed by right-shift by `B_SHIFT = 64`. -/
501	@[inline] def cancelAndShift (p n : Nat) : Nat × Nat :=
502	  let c := cancelOnly p n
503	  (shiftSlots c.1, shiftSlots c.2)
504	
505	private lemma land_pow_two_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
506	  apply Nat.eq_of_testBit_eq
507	  intro j
508	  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
509	
510	private lemma land_pow_two (x k : Nat) :
511	    x &&& (2 ^ k) = if x.testBit k then 2 ^ k else 0 := by
512	  apply Nat.eq_of_testBit_eq
513	  intro j
514	  rw [Nat.testBit_and, Nat.testBit_two_pow]
515	  by_cases h : k = j
516	  · subst h; cases x.testBit k <;> simp
517	  · cases x.testBit k <;> simp [h]
518	
519	lemma cancelOnly_spec {p n : Nat}
520	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
521	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
522	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) :
523	    (cancelOnly p n).1 < 2 ^ (N_SLOTS * W) ∧
524	    (cancelOnly p n).2 < 2 ^ (N_SLOTS * W) ∧
525	    (∀ s, slot (cancelOnly p n).1 s = slot p s - slot n s) ∧
526	    (∀ s, slot (cancelOnly p n).2 s = slot n s - slot p s) := by
527	  have htop := TOP_BITS_spec
528	  have hall := ALL_LO_spec
529	  have hp0 : ∀ s, N_SLOTS ≤ s → slot p s = 0 := fun s hs =>
530	    slot_eq_zero_of_lt (lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs)))
531	  have hn0 : ∀ s, N_SLOTS ≤ s → slot n s = 0 := fun s hs =>
532	    slot_eq_zero_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs)))
533	  have hW : 2 ^ W = 2 ^ W1 + 2 ^ W1 := by unfold W W1; ring
534	  have htp := add_lt_of_slot_add_lt htop.1 hp (fun s hs => by
535	    rw [htop.2 s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
536	  have htn := add_lt_of_slot_add_lt htop.1 hn (fun s hs => by
537	    rw [htop.2 s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
538	  set diff_pn := TOP_BITS + p - n
539	  set diff_np := TOP_BITS + n - p
540	  have hdpn := sub_lt_of_slot_le htp.1 hn (fun s hs => by
541	    rw [htp.2 s, htop.2 s]; simp only [hs, ↓reduceIte]; have := hn_lt s hs; omega)
542	  have hdnp := sub_lt_of_slot_le htn.1 hp (fun s hs => by
543	    rw [htn.2 s, htop.2 s]; simp only [hs, ↓reduceIte]; have := hp_lt s hs; omega)
544	  set geBit := diff_pn &&& TOP_BITS
545	  have hgeBit_lt : geBit < 2 ^ (N_SLOTS * W) :=
546	    land_lt_of_left_lt hdpn.1
547	  have hgeBit_slot : ∀ s, slot geBit s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 2 ^ W1 else 0 := by
548	    intro s
549	    rw [slot_land, hdpn.2 s, htp.2 s, htop.2 s]
550	    by_cases hs : s < N_SLOTS
551	    · simp only [hs, ↓reduceIte, true_and]
552	      rw [land_pow_two]
553	      have hp' := hp_lt s hs; have hn' := hn_lt s hs
554	      have htb : (2 ^ W1 + slot p s - slot n s).testBit W1 = decide (slot n s ≤ slot p s) := by
555	        rw [Nat.testBit_eq_decide_div_mod_eq]
556	        by_cases hle : slot n s ≤ slot p s
557	        · have hdiv : (2 ^ W1 + slot p s - slot n s) / 2 ^ W1 = 1 :=
558	            Nat.div_eq_of_lt_le (by omega) (by omega)
559	          simp [hle, hdiv]
560	        · have hdiv : (2 ^ W1 + slot p s - slot n s) / 2 ^ W1 = 0 :=
561	            Nat.div_eq_of_lt (by omega)
562	          simp [hle, hdiv]
563	      rw [htb]
564	      by_cases hle : slot n s ≤ slot p s <;> simp [hle]
565	    · simp [hs]
566	  set geShift := geBit / 2 ^ W1
567	  have hgeShift_lt : geShift < 2 ^ (N_SLOTS * W) :=
568	    lt_of_le_of_lt (Nat.div_le_self _ _) hgeBit_lt
569	  have hgeShift_slot : ∀ s, slot geShift s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 1 else 0 := by
570	    intro s
571	    apply Nat.eq_of_testBit_eq
572	    intro j
573	    rw [testBit_slot, Nat.testBit_div_two_pow]
574	    by_cases hj0 : j = 0
575	    · subst hj0
576	      have h0W : 0 < W := by decide
577	      have hW1W : W1 < W := by decide
578	      have htb := testBit_slot geBit s W1
579	      simp only [hW1W, decide_true, Bool.true_and] at htb
580	      simp only [h0W, decide_true, Bool.true_and, add_zero]
581	      rw [← htb, hgeBit_slot s]
582	      split_ifs <;> simp
583	    · have h1 : (if s < N_SLOTS ∧ slot n s ≤ slot p s then (1 : Nat) else 0).testBit j = false := by
584	        split_ifs
585	        · rw [Bool.eq_false_iff]; intro ht
586	          exact hj0 (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht)
587	        · simp
588	      rw [h1]
589	      by_cases hjW : j < W
590	      · simp only [hjW, decide_true, Bool.true_and]
591	        have hpos : s * W + j + W1 = (s + 1) * W + (j - 1) := by unfold W W1 at *; omega
592	        rw [hpos]
593	        have hltW : j - 1 < W := by omega
594	        have htb := testBit_slot geBit (s + 1) (j - 1)
595	        simp only [hltW, decide_true, Bool.true_and] at htb
596	        rw [← htb, hgeBit_slot (s + 1)]
597	        have hne : W1 ≠ j - 1 := by unfold W W1 at *; omega
598	        split_ifs <;> simp [hne]
599	      · simp [hjW]
600	  set geMask := geBit - geShift
601	  have hgeMask := sub_lt_of_slot_le hgeBit_lt hgeShift_lt (fun s _ => by
602	    rw [hgeBit_slot s, hgeShift_slot s]
603	    split_ifs <;> [exact Nat.one_le_two_pow; exact le_refl 0])
604	  have hgeMask_slot : ∀ s, slot geMask s = if s < N_SLOTS ∧ slot n s ≤ slot p s then 2 ^ W1 - 1 else 0 := by
605	    intro s
606	    rw [hgeMask.2 s, hgeBit_slot s, hgeShift_slot s]
607	    split_ifs <;> rfl
608	  set ltMask := ALL_LO - geMask
609	  have hltMask := sub_lt_of_slot_le hall.1 hgeMask.1 (fun s hs => by
610	    rw [hall.2 s, hgeMask_slot s]
611	    simp only [hs, ↓reduceIte, true_and]
612	    split_ifs <;> omega)
613	  have hltMask_slot : ∀ s, slot ltMask s = if s < N_SLOTS ∧ ¬ slot n s ≤ slot p s then 2 ^ W1 - 1 else 0 := by
614	    intro s
615	    rw [hltMask.2 s, hall.2 s, hgeMask_slot s]
616	    by_cases hs : s < N_SLOTS
617	    · by_cases hle : slot n s ≤ slot p s <;> simp [hs, hle]
618	    · simp [hs]
619	  have h_eq1 : (cancelOnly p n).1 = diff_pn &&& geMask := by
620	    simp only [cancelOnly, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq, diff_pn, geBit, geShift, geMask]
621	  have h_eq2 : (cancelOnly p n).2 = diff_np &&& ltMask := by
622	    simp only [cancelOnly, nat_add_eq, nat_sub_eq, nat_land_eq, nat_shr_eq, diff_pn, diff_np, geBit, geShift, geMask, ltMask]
623	  rw [h_eq1, h_eq2]
624	  refine ⟨land_lt_of_left_lt hdpn.1,
625	          land_lt_of_left_lt hdnp.1, ?_, ?_⟩
626	  · intro s
627	    rw [slot_land, hdpn.2 s, htp.2 s, htop.2 s, hgeMask_slot s]
628	    by_cases hs : s < N_SLOTS
629	    · by_cases hle : slot n s ≤ slot p s
630	      · simp only [hs, hle, and_self, ↓reduceIte]
631	        rw [land_pow_two_sub_one]
632	        have hp' := hp_lt s hs
633	        have hrew : 2 ^ W1 + slot p s - slot n s = (slot p s - slot n s) + 2 ^ W1 := by omega
634	        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
635	      · simp only [hs, hle, and_false, ↓reduceIte, Nat.and_zero]
636	        omega
637	    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
638	      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]
639	  · intro s
640	    rw [slot_land, hdnp.2 s, htn.2 s, htop.2 s, hltMask_slot s]
641	    by_cases hs : s < N_SLOTS
642	    · by_cases hle : slot n s ≤ slot p s
643	      · simp only [hs, hle, not_true_eq_false, and_false, ↓reduceIte, Nat.and_zero]
644	        omega
645	      · simp only [hs, hle, not_false_eq_true, and_self, ↓reduceIte]
646	        rw [land_pow_two_sub_one]
647	        have hn' := hn_lt s hs
648	        have hrew : 2 ^ W1 + slot n s - slot p s = (slot n s - slot p s) + 2 ^ W1 := by omega
649	        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
650	    · simp only [hs, false_and, ↓reduceIte, Nat.and_zero]
651	      rw [hp0 s (Nat.le_of_not_lt hs), hn0 s (Nat.le_of_not_lt hs)]
652	
653	lemma cancelAndShift_spec {p n : Nat}
654	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
655	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
656	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) :
657	    (cancelAndShift p n).1 < 2 ^ (N_SLOTS * W) ∧
658	    (cancelAndShift p n).2 < 2 ^ (N_SLOTS * W) ∧
659	    (∀ s, slot (cancelAndShift p n).1 s = (slot p s - slot n s) / 2 ^ B_SHIFT) ∧
660	    (∀ s, slot (cancelAndShift p n).2 s = (slot n s - slot p s) / 2 ^ B_SHIFT) := by
661	  obtain ⟨hpc_lt, hnc_lt, hpc_s, hnc_s⟩ := cancelOnly_spec hp hn hp_lt hn_lt
662	  obtain ⟨h1, h1s⟩ := shiftSlots_spec hpc_lt
663	  obtain ⟨h2, h2s⟩ := shiftSlots_spec hnc_lt
664	  refine ⟨h1, h2, fun s => ?_, fun s => ?_⟩
665	  · simpa [cancelAndShift, hpc_s s] using h1s s
666	  · simpa [cancelAndShift, hnc_s s] using h2s s
667	
668	/-- Horizontal SWAR sum of `2^k` consecutive `W`-bit slots in `k` steps (zero slot loops). -/
669	def sumSlots : Nat → Nat → Nat
670	  | 0, x => x
671	  | k + 1, x =>
672	    let sh := Nat.shiftLeft W k
673	    let hi := Nat.shiftRight x sh
674	    let lo := Nat.sub x (Nat.shiftLeft hi sh)
675	    sumSlots k (Nat.add lo hi)
676	
677	lemma sumSlots_spec : ∀ (k x : Nat),
678	    x < 2 ^ (2 ^ k * W) →
679	    (∑ s ∈ Finset.range (2 ^ k), slot x s) < 2 ^ W →
680	    sumSlots k x = ∑ s ∈ Finset.range (2 ^ k), slot x s := by
681	  intro k
682	  induction k with
683	  | zero =>
684	    intro x hx _
685	    simp only [sumSlots, pow_zero, one_mul, Finset.range_one, Finset.sum_singleton] at hx ⊢
686	    rw [slot_eq_div_mod]; simp [Nat.mod_eq_of_lt hx]
687	  | succ k ih =>
688	    intro x hx hsum
689	    have hsh : Nat.shiftLeft W k = 2 ^ k * W := by rw [nat_shl_eq]; ring
690	    set sh := 2 ^ k * W
691	    set hi := x / 2 ^ sh
692	    set lo := x % 2 ^ sh
693	    have hval : sumSlots (k + 1) x = sumSlots k (lo + hi) := by
694	      simp only [sumSlots, hsh, nat_shr_eq, nat_shl_eq, nat_sub_eq, nat_add_eq]
695	      congr 2
696	      have hmod := Nat.div_add_mod x (2 ^ sh)
697	      have hmul : hi * 2 ^ sh = 2 ^ sh * hi := mul_comm _ _
698	      change x - (x / 2 ^ sh) * 2 ^ sh = lo
699	      dsimp only [lo, hi] at hmul ⊢
700	      omega
701	    have hpow2 : 2 ^ (2 ^ (k + 1) * W) = 2 ^ sh * 2 ^ sh := by
702	      rw [← pow_add, ← two_mul, ← mul_assoc]; simp only [← pow_succ']
703	    have hhi_lt : hi < 2 ^ sh := by
704	      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hpow2]; exact hx
705	    have hlo_lt : lo < 2 ^ sh := Nat.mod_lt _ (by positivity)
706	    have hlo_slot : ∀ s < 2 ^ k, slot lo s = slot x s := by
707	      intro s hs
708	      rw [slot_eq_div_mod, slot_eq_div_mod]
709	      have hle : s * W + W ≤ sh := by
710	        simp only [sh]
711	        have h1 : s + 1 ≤ 2 ^ k := hs
712	        calc s * W + W = (s + 1) * W := by ring
713	          _ ≤ 2 ^ k * W := Nat.mul_le_mul_right W h1
714	      have hdvd : 2 ^ (s * W) * 2 ^ W ∣ 2 ^ sh := by
715	        rw [← pow_add]; exact Nat.pow_dvd_pow 2 hle
716	      rcases hdvd with ⟨q, hq⟩
717	      have hrew : x = lo + 2 ^ sh * hi := by
718	        have hdm := Nat.div_add_mod x (2 ^ sh)
719	        dsimp only [lo, hi]; omega
720	      rw [hrew, hq]
721	      have hdiv : (lo + 2 ^ (s * W) * 2 ^ W * q * hi) / 2 ^ (s * W)
722	          = lo / 2 ^ (s * W) + 2 ^ W * (q * hi) := by
723	        have hfac : 2 ^ (s * W) * 2 ^ W * q * hi = 2 ^ (s * W) * (2 ^ W * (q * hi)) := by
724	          simp only [mul_assoc]
725	        rw [hfac, Nat.add_mul_div_left _ _ (by positivity)]
726	      rw [hdiv, Nat.add_mul_mod_self_left]
727	    have hhi_slot : ∀ s < 2 ^ k, slot hi s = slot x (s + 2 ^ k) := by
728	      intro s _
729	      rw [slot_eq_div_mod, slot_eq_div_mod, Nat.div_div_eq_div_mul, ← pow_add]
730	      have hexp : sh + s * W = (s + 2 ^ k) * W := by
731	        dsimp only [sh]; rw [add_comm, ← add_mul]
732	      rw [hexp]
733	    have hsplit_sum : ∑ s ∈ Finset.range (2 ^ (k + 1)), slot x s
734	        = ∑ s ∈ Finset.range (2 ^ k), (slot x s + slot x (s + 2 ^ k)) := by
735	      rw [pow_succ, mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
736	      refine Finset.sum_congr rfl fun s _ => by rw [add_comm (2 ^ k) s]
737	    have hadd_lt : ∀ s < 2 ^ k, slot lo s + slot hi s < 2 ^ W := by
738	      intro s hs
739	      rw [hlo_slot s hs, hhi_slot s hs]
740	      have hle := Finset.single_le_sum (f := fun t => slot x t + slot x (t + 2 ^ k))
741	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
742	      omega
743	    obtain ⟨hsum_lt, hsum_slot⟩ := add_lt_of_slot_add_lt hlo_lt hhi_lt hadd_lt
744	    have htot : ∑ s ∈ Finset.range (2 ^ k), slot (lo + hi) s
745	        = ∑ s ∈ Finset.range (2 ^ (k + 1)), slot x s := by
746	      rw [hsplit_sum]
747	      refine Finset.sum_congr rfl fun s hs => ?_
748	      rw [hsum_slot s, hlo_slot s (Finset.mem_range.mp hs), hhi_slot s (Finset.mem_range.mp hs)]
749	    rw [hval, ih (lo + hi) hsum_lt (by rw [htot]; exact hsum), htot]
750	
751	end BaoFour.HTaylor5
752	
753	/-! ## Section 2: Homogeneous Kronecker Monomials & `HPoly5` -/
754	
755	namespace BaoFour.HTaylor5
756	
757	/-- Kronecker base-8 slot index for `(e₀, e₁, e₂, e₃)` (with `e₄ = d - e₀ - e₁ - e₂ - e₃`). -/
758	@[inline] def slotIdx (e0 e1 e2 e3 : Nat) : Nat :=
759	  Nat.add (Nat.mul e0 512) (Nat.add (Nat.mul e1 64) (Nat.add (Nat.mul e2 8) e3))
760	
761	@[inline] def e0Of (s : Nat) : Nat := Nat.mod (Nat.div s 512) 8
762	@[inline] def e1Of (s : Nat) : Nat := Nat.mod (Nat.div s 64) 8
763	@[inline] def e2Of (s : Nat) : Nat := Nat.mod (Nat.div s 8) 8
764	@[inline] def e3Of (s : Nat) : Nat := Nat.mod s 8
765	
766	/-- Predicate characterizing valid degree-`d` slots in `[0, 4096)`. -/
767	def validSlot (d s : Nat) : Prop :=
768	  s < N_SLOTS ∧ e0Of s + e1Of s + e2Of s + e3Of s ≤ d
769	
770	instance (d s : Nat) : Decidable (validSlot d s) := by
771	  unfold validSlot; infer_instance
772	
773	@[inline] def e4Of (d s : Nat) : Nat :=
774	  d - (e0Of s + e1Of s + e2Of s + e3Of s)
775	
776	/-- Exact count `C(d + 4, 4)` of degree-`d` monomials in 5 variables (`d ≤ 7`). -/
777	def N5 : Nat → Nat
778	  | 0 => 1
779	  | 1 => 5
780	  | 2 => 15
781	  | 3 => 35
782	  | 4 => 70
783	  | 5 => 126
784	  | 6 => 210
785	  | 7 => 330
786	  | _ => 0
787	
788	/-- Explicit list of all valid degree-`d` slot indices (exact length `N5 d`). -/
789	def slotList (d : Nat) : List Nat :=
790	  (List.range (d + 1)).flatMap fun e0 =>
791	    (List.range (d + 1 - e0)).flatMap fun e1 =>
792	      (List.range (d + 1 - e0 - e1)).flatMap fun e2 =>
793	        (List.range (d + 1 - e0 - e1 - e2)).map fun e3 =>
794	          slotIdx e0 e1 e2 e3
795	
796	lemma slotIdx_decode {e0 e1 e2 e3 : Nat} (h0 : e0 < 8) (h1 : e1 < 8) (h2 : e2 < 8) (h3 : e3 < 8) :
797	    slotIdx e0 e1 e2 e3 < N_SLOTS ∧
798	    e0Of (slotIdx e0 e1 e2 e3) = e0 ∧
799	    e1Of (slotIdx e0 e1 e2 e3) = e1 ∧
800	    e2Of (slotIdx e0 e1 e2 e3) = e2 ∧
801	    e3Of (slotIdx e0 e1 e2 e3) = e3 := by
802	  set s := e0 * 512 + (e1 * 64 + (e2 * 8 + e3))
803	  have hs_eq : slotIdx e0 e1 e2 e3 = s := rfl
804	  have hd8 : s / 8 = e0 * 64 + (e1 * 8 + e2) := by
805	    have hr : s = e3 + 8 * (e0 * 64 + (e1 * 8 + e2)) := by dsimp [s]; ring
806	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt h3, zero_add]
807	  have hm8 : s % 8 = e3 := by
808	    have hr : s = e3 + 8 * (e0 * 64 + (e1 * 8 + e2)) := by dsimp [s]; ring
809	    rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
810	  have hd64 : s / 64 = e0 * 8 + e1 := by
811	    have hr : s = (e2 * 8 + e3) + 64 * (e0 * 8 + e1) := by dsimp [s]; ring
812	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add]
813	  have hd512 : s / 512 = e0 := by
814	    have hr : s = (e1 * 64 + (e2 * 8 + e3)) + 512 * e0 := by dsimp [s]; ring
815	    rw [hr, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add]
816	  rw [hs_eq]
817	  simp only [e0Of, e1Of, e2Of, e3Of, N_SLOTS, nat_div_eq, nat_mod_eq, hd512, hd64, hd8, hm8]
818	  refine ⟨by dsimp [s]; omega, Nat.mod_eq_of_lt h0, ?_, ?_, trivial⟩
819	  · have : e0 * 8 + e1 = e1 + 8 * e0 := by ring
820	    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
821	  · have : e0 * 64 + (e1 * 8 + e2) = e2 + 8 * (e0 * 8 + e1) := by ring
822	    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
823	
824	lemma slot_reconstruct {s : Nat} (hs : s < N_SLOTS) :
825	    slotIdx (e0Of s) (e1Of s) (e2Of s) (e3Of s) = s := by
826	  have h1 : s = 8 * (s / 8) + s % 8 := (Nat.div_add_mod s 8).symm
827	  have h2 : s / 8 = 8 * (s / 64) + (s / 8) % 8 := by
828	    have : s / 64 = (s / 8) / 8 := by rw [Nat.div_div_eq_div_mul]
829	    rw [this]; exact (Nat.div_add_mod (s / 8) 8).symm
830	  have h3 : s / 64 = 8 * (s / 512) + (s / 64) % 8 := by
831	    have : s / 512 = (s / 64) / 8 := by rw [Nat.div_div_eq_div_mul]
832	    rw [this]; exact (Nat.div_add_mod (s / 64) 8).symm
833	  have h4 : s / 512 < 8 := by unfold N_SLOTS at hs; omega
834	  have h5 : (s / 512) % 8 = s / 512 := Nat.mod_eq_of_lt h4
835	  simp only [slotIdx, e0Of, e1Of, e2Of, e3Of, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, h5]
836	  linarith
837	
838	lemma mem_slotList_iff {d s : Nat} (hd : d ≤ 7) : s ∈ slotList d ↔ validSlot d s := by
839	  simp only [slotList, List.mem_flatMap, List.mem_map, List.mem_range]
840	  constructor
841	  · rintro ⟨e0, h0, e1, h1, e2, h2, e3, h3, rfl⟩
842	    obtain ⟨hlt, d0, d1e, d2e, d3e⟩ :=
843	      slotIdx_decode (e0 := e0) (e1 := e1) (e2 := e2) (e3 := e3)
844	        (by omega) (by omega) (by omega) (by omega)
845	    exact ⟨hlt, by rw [d0, d1e, d2e, d3e]; omega⟩
846	  · rintro ⟨hlt, hsum⟩
847	    refine ⟨e0Of s, by omega, e1Of s, by omega, e2Of s, by omega, e3Of s, by omega, ?_⟩
848	    exact slot_reconstruct hlt
849	
850	/-- Monomial `x₀^e₀ x₁^e₁ x₂^e₂ x₃^e₃ x₄^e₄` corresponding to degree `d` and slot `s`. -/
851	def monom (d s : Nat) (x : Fin 5 → ℝ) : ℝ :=
852	  (x 0) ^ e0Of s * (x 1) ^ e1Of s * (x 2) ^ e2Of s * (x 3) ^ e3Of s * (x 4) ^ e4Of d s
853	
854	lemma validSlot_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
855	    (hi : validSlot d1 i) (hj : validSlot d2 j) :
856	    validSlot (d1 + d2) (i + j) ∧
857	    e0Of (i + j) = e0Of i + e0Of j ∧
858	    e1Of (i + j) = e1Of i + e1Of j ∧
859	    e2Of (i + j) = e2Of i + e2Of j ∧
860	    e3Of (i + j) = e3Of i + e3Of j ∧
861	    e4Of (d1 + d2) (i + j) = e4Of d1 i + e4Of d2 j := by
862	  rcases hi with ⟨hi_lt, hi_sum⟩
863	  rcases hj with ⟨hj_lt, hj_sum⟩
864	  have he0 : e0Of i + e0Of j < 8 := by omega
865	  have he1 : e1Of i + e1Of j < 8 := by omega
866	  have he2 : e2Of i + e2Of j < 8 := by omega
867	  have he3 : e3Of i + e3Of j < 8 := by omega
868	  have hrec : i + j = slotIdx (e0Of i + e0Of j) (e1Of i + e1Of j)
869	      (e2Of i + e2Of j) (e3Of i + e3Of j) := by
870	    have ri := slot_reconstruct hi_lt
871	    have rj := slot_reconstruct hj_lt
872	    simp only [slotIdx, nat_add_eq, nat_mul_eq] at ri rj ⊢
873	    linarith
874	  obtain ⟨hlt, d0, d1e, d2e, d3e⟩ := slotIdx_decode he0 he1 he2 he3
875	  rw [← hrec] at hlt d0 d1e d2e d3e
876	  refine ⟨⟨hlt, by omega⟩, d0, d1e, d2e, d3e, ?_⟩
877	  simp only [e4Of, d0, d1e, d2e, d3e]; omega
878	
879	lemma monom_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
880	    (hi : validSlot d1 i) (hj : validSlot d2 j) (x : Fin 5 → ℝ) :
881	    monom (d1 + d2) (i + j) x = monom d1 i x * monom d2 j x := by
882	  obtain ⟨_, h0, h1, h2, h3, h4⟩ := validSlot_add hd hi hj
883	  simp only [monom, h0, h1, h2, h3, h4, pow_add]
884	  ring
885	
886	/-- `L∞` norm on `ℝ^5`. -/
887	def normInf (x : Fin 5 → ℝ) : ℝ :=
888	  Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun i => |x i|)
889	
890	lemma abs_le_normInf (x : Fin 5 → ℝ) (i : Fin 5) : |x i| ≤ normInf x :=
891	  Finset.le_sup' (f := fun i => |x i|) (Finset.mem_univ i)
892	
893	lemma normInf_nonneg (x : Fin 5 → ℝ) : 0 ≤ normInf x :=
894	  le_trans (abs_nonneg (x 0)) (abs_le_normInf x 0)
895	
896	lemma normInf_le_iff {x : Fin 5 → ℝ} {r : ℝ} :
897	    normInf x ≤ r ↔ ∀ i, |x i| ≤ r := by
898	  constructor
899	  · intro h i; exact le_trans (abs_le_normInf x i) h
900	  · intro h; exact Finset.sup'_le _ _ (fun i _ => h i)
901	
902	lemma normInf_pos_of_ne_zero {x : Fin 5 → ℝ} (hx : ∃ i, x i ≠ 0) : 0 < normInf x := by
903	  rcases hx with ⟨i, hi⟩
904	  exact lt_of_lt_of_le (abs_pos.mpr hi) (abs_le_normInf x i)
905	
906	lemma abs_monom_le {d s : Nat} (hs : validSlot d s) (x : Fin 5 → ℝ) :
907	    |monom d s x| ≤ (normInf x) ^ d := by
908	  have hsum : e0Of s + e1Of s + e2Of s + e3Of s + e4Of d s = d := by
909	    have := hs.2; simp only [e4Of]; omega
910	  simp only [monom, abs_mul, abs_pow]
911	  have h0 : |x 0| ^ e0Of s ≤ (normInf x) ^ e0Of s :=
912	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 0) _
913	  have h1 : |x 1| ^ e1Of s ≤ (normInf x) ^ e1Of s :=
914	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 1) _
915	  have h2 : |x 2| ^ e2Of s ≤ (normInf x) ^ e2Of s :=
916	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 2) _
917	  have h3 : |x 3| ^ e3Of s ≤ (normInf x) ^ e3Of s :=
918	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 3) _
919	  have h4 : |x 4| ^ e4Of d s ≤ (normInf x) ^ e4Of d s :=
920	    pow_le_pow_left₀ (abs_nonneg _) (abs_le_normInf x 4) _
921	  have hnn : 0 ≤ normInf x := normInf_nonneg x
922	  calc |x 0| ^ e0Of s * |x 1| ^ e1Of s * |x 2| ^ e2Of s * |x 3| ^ e3Of s * |x 4| ^ e4Of d s
923	      ≤ (normInf x) ^ e0Of s * (normInf x) ^ e1Of s * (normInf x) ^ e2Of s *
924	        (normInf x) ^ e3Of s * (normInf x) ^ e4Of d s := by
925	          gcongr
926	    _ = (normInf x) ^ (e0Of s + e1Of s + e2Of s + e3Of s + e4Of d s) := by
927	          simp only [pow_add]
928	    _ = (normInf x) ^ d := by rw [hsum]
929	
930	private lemma slotList_length_le : ∀ d : Fin 8, (slotList d.val).length ≤ N5 d.val := by
931	  have hlen : ∀ d, (slotList d).length =
932	      ((List.range (d + 1)).map fun e0 =>
933	        ((List.range (d + 1 - e0)).map fun e1 =>
934	          ((List.range (d + 1 - e0 - e1)).map fun e2 =>
935	            d + 1 - e0 - e1 - e2).sum).sum).sum := by
936	    intro d
937	    simp only [slotList, List.length_flatMap, List.length_map, List.length_range]
938	  intro d
939	  rw [hlen d.val]
940	  fin_cases d <;> decide +kernel
941	
942	lemma card_validSlot_le (d : Fin 8) :
943	    ((Finset.range N_SLOTS).filter (fun s => validSlot d.val s)).card ≤ N5 d.val := by
944	  have hsub : (Finset.range N_SLOTS).filter (fun s => validSlot d.val s) ⊆ (slotList d.val).toFinset := by
945	    intro s hs
946	    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset] at hs ⊢
947	    exact (mem_slotList_iff (by omega)).mpr hs.2
948	  exact le_trans (Finset.card_le_card hsub) (le_trans (List.toFinset_card_le _) (slotList_length_le d))
949	
950	/-- Exact degree-0..7 array stored as 8 unboxed `Nat` fields for zero-closure kernel speed. -/
951	structure Deg8 where
952	  d0 : Nat
953	  d1 : Nat
954	  d2 : Nat
955	  d3 : Nat
956	  d4 : Nat
957	  d5 : Nat
958	  d6 : Nat
959	  d7 : Nat
960	
961	@[inline] def Deg8.get (v : Deg8) : Fin 8 → Nat
962	  | ⟨0, _⟩ => v.d0
963	  | ⟨1, _⟩ => v.d1
964	  | ⟨2, _⟩ => v.d2
965	  | ⟨3, _⟩ => v.d3
966	  | ⟨4, _⟩ => v.d4
967	  | ⟨5, _⟩ => v.d5
968	  | ⟨6, _⟩ => v.d6
969	  | ⟨7, _⟩ => v.d7
970	
971	def Deg8.zero : Deg8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
972	
973	@[inline] def Deg8.add (a b : Deg8) : Deg8 :=
974	  ⟨Nat.add a.d0 b.d0, Nat.add a.d1 b.d1, Nat.add a.d2 b.d2, Nat.add a.d3 b.d3,
975	   Nat.add a.d4 b.d4, Nat.add a.d5 b.d5, Nat.add a.d6 b.d6, Nat.add a.d7 b.d7⟩
976	
977	@[inline] def Deg8.scaleNat (k : Nat) (a : Deg8) : Deg8 :=
978	  ⟨Nat.mul k a.d0, Nat.mul k a.d1, Nat.mul k a.d2, Nat.mul k a.d3,
979	   Nat.mul k a.d4, Nat.mul k a.d5, Nat.mul k a.d6, Nat.mul k a.d7⟩
980	
981	@[inline] def Deg8.allLe (a : Deg8) (lim : Nat) : Bool :=
982	  Nat.ble a.d0 lim && Nat.ble a.d1 lim && Nat.ble a.d2 lim && Nat.ble a.d3 lim &&
983	  Nat.ble a.d4 lim && Nat.ble a.d5 lim && Nat.ble a.d6 lim && Nat.ble a.d7 lim
984	
985	lemma Deg8.get_add (a b : Deg8) (d : Fin 8) : (a.add b).get d = a.get d + b.get d := by
986	  fin_cases d <;> rfl
987	
988	lemma Deg8.get_scaleNat (k : Nat) (a : Deg8) (d : Fin 8) :
989	    (a.scaleNat k).get d = k * a.get d := by
990	  fin_cases d <;> rfl
991	
992	lemma Deg8.allLe_iff {a : Deg8} {lim : Nat} :
993	    a.allLe lim = true ↔ ∀ d : Fin 8, a.get d ≤ lim := by
994	  constructor
995	  · intro h d
996	    simp only [Deg8.allLe, Bool.and_eq_true, Nat.ble_eq] at h
997	    fin_cases d <;> simp only [Deg8.get] <;> tauto
998	  · intro h
999	    simp only [Deg8.allLe, Bool.and_eq_true, Nat.ble_eq]
1000	    refine ⟨⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩, h 7⟩
1001	
1002	/-- Degree-≤7 polynomial in 5 variables, stored as 8 packed homogeneous SWAR `(pos, neg)` pairs. -/
1003	structure HPoly5 where
1004	  p0 : Nat
1005	  n0 : Nat
1006	  p1 : Nat
1007	  n1 : Nat
1008	  p2 : Nat
1009	  n2 : Nat
1010	  p3 : Nat
1011	  n3 : Nat
1012	  p4 : Nat
1013	  n4 : Nat
1014	  p5 : Nat
1015	  n5 : Nat
1016	  p6 : Nat
1017	  n6 : Nat
1018	  p7 : Nat
1019	  n7 : Nat
1020	
1021	@[inline] def HPoly5.pos (h : HPoly5) : Fin 8 → Nat
1022	  | ⟨0, _⟩ => h.p0
1023	  | ⟨1, _⟩ => h.p1
1024	  | ⟨2, _⟩ => h.p2
1025	  | ⟨3, _⟩ => h.p3
1026	  | ⟨4, _⟩ => h.p4
1027	  | ⟨5, _⟩ => h.p5
1028	  | ⟨6, _⟩ => h.p6
1029	  | ⟨7, _⟩ => h.p7
1030	
1031	@[inline] def HPoly5.neg (h : HPoly5) : Fin 8 → Nat
1032	  | ⟨0, _⟩ => h.n0
1033	  | ⟨1, _⟩ => h.n1
1034	  | ⟨2, _⟩ => h.n2
1035	  | ⟨3, _⟩ => h.n3
1036	  | ⟨4, _⟩ => h.n4
1037	  | ⟨5, _⟩ => h.n5
1038	  | ⟨6, _⟩ => h.n6
1039	  | ⟨7, _⟩ => h.n7
1040	
1041	/-- Support and L1-norm validity invariant for a packed `HPoly5`. -/
1042	structure HPoly5.Valid (h : HPoly5) (m : Deg8) : Prop where
1043	  pos_lt : ∀ d : Fin 8, h.pos d < 2 ^ (N_SLOTS * W)
1044	  neg_lt : ∀ d : Fin 8, h.neg d < 2 ^ (N_SLOTS * W)
1045	  pos_supp : ∀ (d : Fin 8) (s : Nat), slot (h.pos d) s ≠ 0 → validSlot d.val s
1046	  neg_supp : ∀ (d : Fin 8) (s : Nat), slot (h.neg d) s ≠ 0 → validSlot d.val s
1047	  l1_le : ∀ d : Fin 8,
1048	    (∑ s ∈ Finset.range N_SLOTS, (slot (h.pos d) s + slot (h.neg d) s)) ≤ m.get d
1049	  m_le : ∀ d : Fin 8, m.get d ≤ M_LIMIT
1050	
1051	lemma HPoly5.Valid.slot_pos_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
1052	    (d : Fin 8) (s : Nat) (hs : s < N_SLOTS) : slot (h.pos d) s < 2 ^ W1 := by
1053	  have h1 : slot (h.pos d) s ≤ ∑ t ∈ Finset.range N_SLOTS, (slot (h.pos d) t + slot (h.neg d) t) :=
1054	    le_trans (Nat.le_add_right _ _)
1055	      (Finset.single_le_sum (f := fun t => slot (h.pos d) t + slot (h.neg d) t)
1056	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1057	  have h2 := le_trans h1 (le_trans (hv.l1_le d) (hv.m_le d))
1058	  have h3 : M_LIMIT < 2 ^ W1 := by
1059	    rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1060	  exact lt_of_le_of_lt h2 h3
1061	
1062	lemma HPoly5.Valid.slot_neg_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
1063	    (d : Fin 8) (s : Nat) (hs : s < N_SLOTS) : slot (h.neg d) s < 2 ^ W1 := by
1064	  have h1 : slot (h.neg d) s ≤ ∑ t ∈ Finset.range N_SLOTS, (slot (h.pos d) t + slot (h.neg d) t) :=
1065	    le_trans (Nat.le_add_left _ _)
1066	      (Finset.single_le_sum (f := fun t => slot (h.pos d) t + slot (h.neg d) t)
1067	        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1068	  have h2 := le_trans h1 (le_trans (hv.l1_le d) (hv.m_le d))
1069	  have h3 : M_LIMIT < 2 ^ W1 := by
1070	    rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1071	  exact lt_of_le_of_lt h2 h3
1072	
1073	end BaoFour.HTaylor5
1074	
1075	/-! ## Section 3: `HTaylor5` Operations & Algebraic Soundness -/
1076	
1077	namespace BaoFour.HTaylor5
1078	
1079	/-- Ceiling multiplication in scale `2^64`: `⌈a * b / 2^64⌉`. -/
1080	@[inline] def mulCeilS (a b : Nat) : Nat :=
1081	  Nat.shiftRight (Nat.add (Nat.mul a b) (Nat.sub SCALE 1)) B_SHIFT
1082	
1083	/-- Ceiling integer division `⌈a / b⌉` (valid for `b > 0`). -/
1084	@[inline] def divCeil (a b : Nat) : Nat :=
1085	  Nat.div (Nat.add a (Nat.sub b 1)) b
1086	
1087	/-- Rigorous upper bound on `r^k` in scale `2^64`. -/
1088	def rPowS (r : Nat) : Nat → Nat
1089	  | 0 => SCALE
1090	  | k + 1 => mulCeilS (rPowS r k) r
1091	
1092	lemma mulCeilS_spec (a b : Nat) :
1093	    ((a : ℝ) / S_REAL) * ((b : ℝ) / S_REAL) ≤ (mulCeilS a b : ℝ) / S_REAL := by
1094	  have hS : (0 : ℝ) < S_REAL := S_REAL_pos
1095	  have hnat : a * b ≤ mulCeilS a b * SCALE := by
1096	    simp only [mulCeilS, nat_shr_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, SCALE_eq, B_SHIFT]
1097	    set q := 2 ^ 64
1098	    have hpos : 0 < q := Nat.two_pow_pos 64
1099	    have hdm := Nat.div_add_mod (a * b + (q - 1)) q
1100	    have hml := Nat.mod_lt (a * b + (q - 1)) hpos
1101	    have hmul : q * ((a * b + (q - 1)) / q) = ((a * b + (q - 1)) / q) * q := mul_comm _ _
1102	    omega
1103	  have hreal : (a : ℝ) * (b : ℝ) ≤ (mulCeilS a b : ℝ) * S_REAL := by
1104	    rw [← cast_SCALE]; exact_mod_cast hnat
1105	  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
1106	  nlinarith
1107	
1108	lemma divCeil_spec {a b : Nat} (hb : 0 < b) :
1109	    (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
1110	  have hnat : a ≤ divCeil a b * b := by
1111	    simp only [divCeil, nat_div_eq, nat_add_eq, nat_sub_eq]
1112	    have hdm := Nat.div_add_mod (a + (b - 1)) b
1113	    have hml := Nat.mod_lt (a + (b - 1)) hb
1114	    have hmul : b * ((a + (b - 1)) / b) = ((a + (b - 1)) / b) * b := mul_comm _ _
1115	    omega
1116	  have hreal : (a : ℝ) ≤ (divCeil a b : ℝ) * (b : ℝ) := by exact_mod_cast hnat
1117	  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
1118	  rwa [div_le_iff₀ hb']
1119	
1120	lemma rPowS_spec {r : Nat} {r_real : ℝ} (h0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL) :
1121	    ∀ k : Nat, r_real ^ k ≤ (rPowS r k : ℝ) / S_REAL := by
1122	  intro k
1123	  induction k with
1124	  | zero =>
1125	    rw [pow_zero, rPowS, cast_SCALE, div_self (ne_of_gt S_REAL_pos)]
1126	  | succ k ih =>
1127	    rw [pow_succ, rPowS]
1128	    calc r_real ^ k * r_real
1129	        ≤ ((rPowS r k : ℝ) / S_REAL) * ((r : ℝ) / S_REAL) :=
1130	          mul_le_mul ih hr h0 (div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le)
1131	      _ ≤ (mulCeilS (rPowS r k) r : ℝ) / S_REAL := mulCeilS_spec _ _
1132	
1133	/-- If `x < 2^(2 * N_SLOTS * W)` and all slots `s ≥ N_SLOTS` vanish, then `x < 2^(N_SLOTS * W)`. -/
1134	lemma lt_of_slot_eq_zero_ge {x : Nat} (hx : x < 2 ^ ((2 * N_SLOTS) * W))
1135	    (h0 : ∀ s, N_SLOTS ≤ s → slot x s = 0) : x < 2 ^ (N_SLOTS * W) := by
1136	  have heq : x = ∑ s ∈ Finset.range N_SLOTS, slot x s * (2 ^ W) ^ s := by
1137	    conv_lhs => rw [← sum_slot_eq (2 * N_SLOTS) x hx]
1138	    rw [two_mul, Finset.sum_range_add]
1139	    have htail : ∑ s ∈ Finset.range N_SLOTS, slot x (N_SLOTS + s) * (2 ^ W) ^ (N_SLOTS + s) = 0 :=
1140	      Finset.sum_eq_zero fun s _ => by rw [h0 (N_SLOTS + s) (Nat.le_add_right _ _), zero_mul]
1141	    rw [htail, add_zero]
1142	  rw [heq]
1143	  exact (slot_sum_base_lt N_SLOTS (slot x) (fun s _ => slot_lt x s)).1
1144	
1145	/-- Packed `(pos, neg)` multiplication of two homogeneous components. -/
1146	@[inline] def mulPair (ap an bp bn : Nat) : Nat × Nat :=
1147	  (Nat.add (Nat.mul ap bp) (Nat.mul an bn),
1148	   Nat.add (Nat.mul ap bn) (Nat.mul an bp))
1149	
1150	@[inline] def addPair (a b : Nat × Nat) : Nat × Nat :=
1151	  (Nat.add a.1 b.1, Nat.add a.2 b.2)
1152	
1153	/-- Helper: fiberwise diagonal sum over `range n ×ˢ range n` when all nonzero products have `i + j < n`. -/
1154	private lemma sum_product_diag (n : Nat) (f g : Nat → Nat)
1155	    (hdiag : ∀ i j, f i ≠ 0 → g j ≠ 0 → i + j < n) :
1156	    (∑ s ∈ Finset.range n, ∑ i ∈ Finset.range (s + 1), f i * g (s - i)) =
1157	    (∑ i ∈ Finset.range n, f i) * (∑ j ∈ Finset.range n, g j) := by
1158	  rw [Finset.sum_mul]
1159	  simp_rw [Finset.mul_sum]
1160	  rw [← Finset.sum_product']
1161	  symm
1162	  have hsub : ∑ p ∈ Finset.range n ×ˢ Finset.range n, f p.1 * g p.2 =
1163	      ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n),
1164	        f p.1 * g p.2 := by
1165	    symm
1166	    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp => ?_
1167	    by_cases h1 : f p.1 = 0
1168	    · simp [h1]
1169	    · by_cases h2 : g p.2 = 0
1170	      · simp [h2]
1171	      · exact absurd (Finset.mem_filter.mpr ⟨hp, hdiag p.1 p.2 h1 h2⟩) hnp
1172	  rw [hsub]
1173	  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Nat × Nat => p.1 + p.2)
1174	    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
1175	  refine Finset.sum_congr rfl fun s hs => ?_
1176	  have hs_lt : s < n := Finset.mem_range.mp hs
1177	  symm
1178	  refine Finset.sum_bij (fun i _ => (i, s - i)) ?_ ?_ ?_ ?_
1179	  · intro i hi
1180	    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
1181	    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
1182	    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
1183	  · intro i₁ _ i₂ _ h; exact congrArg Prod.fst h
1184	  · intro p hp
1185	    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
1186	    refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
1187	    exact Prod.ext rfl (by omega)
1188	  · intro i _; rfl
1189	
1190	/-- Helper: if `x` is valid on degree `d1` and `y` on `d2` (`d1 + d2 ≤ 7`) with L1 product `< 2^W`,
1191	    their `Nat` product `x * y` stays `< 2^(N_SLOTS * W)`, is supported on `validSlot (d1 + d2)`,
1192	    has exact convolution slots, and has L1 sum equal to the product of L1 sums. -/
1193	lemma mulNat_homog_spec {d1 d2 x y : Nat} (hd : d1 + d2 ≤ 7)
1194	    (hx_lt : x < 2 ^ (N_SLOTS * W)) (hy_lt : y < 2 ^ (N_SLOTS * W))
1195	    (hx_supp : ∀ s, slot x s ≠ 0 → validSlot d1 s)
1196	    (hy_supp : ∀ s, slot y s ≠ 0 → validSlot d2 s)
1197	    (hsum : (∑ i ∈ Finset.range N_SLOTS, slot x i) *
1198	            (∑ j ∈ Finset.range N_SLOTS, slot y j) < 2 ^ W) :
1199	    x * y < 2 ^ (N_SLOTS * W) ∧
1200	    (∀ s, slot (x * y) s ≠ 0 → validSlot (d1 + d2) s) ∧
1201	    (∀ s, slot (x * y) s = ∑ i ∈ Finset.range (s + 1), slot x i * slot y (s - i)) ∧
1202	    (∑ s ∈ Finset.range N_SLOTS, slot (x * y) s) =
1203	      (∑ i ∈ Finset.range N_SLOTS, slot x i) * (∑ j ∈ Finset.range N_SLOTS, slot y j) := by
1204	  obtain ⟨h2lt, hconv⟩ := slot_mul_of_sum_lt hx_lt hy_lt hsum
1205	  have hsupp : ∀ s, slot (x * y) s ≠ 0 → validSlot (d1 + d2) s := by
1206	    intro s hs
1207	    rw [hconv s] at hs
1208	    obtain ⟨i, hi_mem, hi_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
1209	    have hx_i : slot x i ≠ 0 := left_ne_zero_of_mul hi_nz
1210	    have hy_j : slot y (s - i) ≠ 0 := right_ne_zero_of_mul hi_nz
1211	    have hi_le : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi_mem)
1212	    have hv := (validSlot_add hd (hx_supp i hx_i) (hy_supp (s - i) hy_j)).1
1213	    rwa [Nat.add_sub_of_le hi_le] at hv
1214	  have h1lt : x * y < 2 ^ (N_SLOTS * W) := by
1215	    refine lt_of_slot_eq_zero_ge h2lt fun s hs => ?_
1216	    by_contra hne
1217	    have hv := hsupp s hne
1218	    have := hv.1
1219	    omega
1220	  have hl1 : (∑ s ∈ Finset.range N_SLOTS, slot (x * y) s) =
1221	      (∑ i ∈ Finset.range N_SLOTS, slot x i) * (∑ j ∈ Finset.range N_SLOTS, slot y j) := by
1222	    simp_rw [hconv]
1223	    exact sum_product_diag N_SLOTS (slot x) (slot y) fun i j hi hj =>
1224	      (validSlot_add hd (hx_supp i hi) (hy_supp j hj)).1.1
1225	  exact ⟨h1lt, hsupp, hconv, hl1⟩
1226	
1227	/-- Specification of `mulPair` on two homogeneous degree components with `d1 + d2 ≤ 7`. -/
1228	lemma mulPair_spec {d1 d2 ap an bp bn m1 m2 : Nat} (hd : d1 + d2 ≤ 7)
1229	    (hap_lt : ap < 2 ^ (N_SLOTS * W)) (han_lt : an < 2 ^ (N_SLOTS * W))
1230	    (hbp_lt : bp < 2 ^ (N_SLOTS * W)) (hbn_lt : bn < 2 ^ (N_SLOTS * W))
1231	    (hap_s : ∀ s, slot ap s ≠ 0 → validSlot d1 s)
1232	    (han_s : ∀ s, slot an s ≠ 0 → validSlot d1 s)
1233	    (hbp_s : ∀ s, slot bp s ≠ 0 → validSlot d2 s)
1234	    (hbn_s : ∀ s, slot bn s ≠ 0 → validSlot d2 s)
1235	    (hm1 : (∑ s ∈ Finset.range N_SLOTS, (slot ap s + slot an s)) ≤ m1)
1236	    (hm2 : (∑ s ∈ Finset.range N_SLOTS, (slot bp s + slot bn s)) ≤ m2)
1237	    (hprod : m1 * m2 < 2 ^ W) :
1238	    (mulPair ap an bp bn).1 < 2 ^ (N_SLOTS * W) ∧
1239	    (mulPair ap an bp bn).2 < 2 ^ (N_SLOTS * W) ∧
1240	    (∀ s, slot (mulPair ap an bp bn).1 s ≠ 0 → validSlot (d1 + d2) s) ∧
1241	    (∀ s, slot (mulPair ap an bp bn).2 s ≠ 0 → validSlot (d1 + d2) s) ∧
1242	    (∑ s ∈ Finset.range N_SLOTS,
1243	      (slot (mulPair ap an bp bn).1 s + slot (mulPair ap an bp bn).2 s)) ≤ m1 * m2 ∧
1244	    (∀ s, ((slot (mulPair ap an bp bn).1 s : ℝ) - (slot (mulPair ap an bp bn).2 s : ℝ)) =
1245	      ∑ i ∈ Finset.range (s + 1),
1246	        ((slot ap i : ℝ) - (slot an i : ℝ)) *
1247	        ((slot bp (s - i) : ℝ) - (slot bn (s - i) : ℝ))) := by
1248	  set Sap := ∑ i ∈ Finset.range N_SLOTS, slot ap i
1249	  set San := ∑ i ∈ Finset.range N_SLOTS, slot an i
1250	  set Sbp := ∑ j ∈ Finset.range N_SLOTS, slot bp j
1251	  set Sbn := ∑ j ∈ Finset.range N_SLOTS, slot bn j
1252	  have h1 : Sap + San ≤ m1 := by
1253	    dsimp only [Sap, San]; rw [← Finset.sum_add_distrib]; exact hm1
1254	  have h2 : Sbp + Sbn ≤ m2 := by
1255	    dsimp only [Sbp, Sbn]; rw [← Finset.sum_add_distrib]; exact hm2
1256	  have hpp := mulNat_homog_spec hd hap_lt hbp_lt hap_s hbp_s
1257	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) h1) (le_trans (Nat.le_add_right _ _) h2)) hprod)
1258	  have hnn := mulNat_homog_spec hd han_lt hbn_lt han_s hbn_s
1259	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_left _ _) h1) (le_trans (Nat.le_add_left _ _) h2)) hprod)
1260	  have hpn := mulNat_homog_spec hd hap_lt hbn_lt hap_s hbn_s
1261	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_right _ _) h1) (le_trans (Nat.le_add_left _ _) h2)) hprod)
1262	  have hnp := mulNat_homog_spec hd han_lt hbp_lt han_s hbp_s
1263	    (lt_of_le_of_lt (Nat.mul_le_mul (le_trans (Nat.le_add_left _ _) h1) (le_trans (Nat.le_add_right _ _) h2)) hprod)
1264	  have hbound_pos : ∀ s < N_SLOTS, slot (ap * bp) s + slot (an * bn) s < 2 ^ W := by
1265	    intro s hs
1266	    have ha : slot (ap * bp) s ≤ Sap * Sbp := by
1267	      rw [← hpp.2.2.2]
1268	      exact Finset.single_le_sum (f := slot (ap * bp)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1269	    have hb : slot (an * bn) s ≤ San * Sbn := by
1270	      rw [← hnn.2.2.2]
1271	      exact Finset.single_le_sum (f := slot (an * bn)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1272	    calc slot (ap * bp) s + slot (an * bn) s
1273	        ≤ Sap * Sbp + San * Sbn := Nat.add_le_add ha hb
1274	      _ ≤ (Sap + San) * (Sbp + Sbn) := by nlinarith
1275	      _ ≤ m1 * m2 := Nat.mul_le_mul h1 h2
1276	      _ < 2 ^ W := hprod
1277	  have hbound_neg : ∀ s < N_SLOTS, slot (ap * bn) s + slot (an * bp) s < 2 ^ W := by
1278	    intro s hs
1279	    have ha : slot (ap * bn) s ≤ Sap * Sbn := by
1280	      rw [← hpn.2.2.2]
1281	      exact Finset.single_le_sum (f := slot (ap * bn)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1282	    have hb : slot (an * bp) s ≤ San * Sbp := by
1283	      rw [← hnp.2.2.2]
1284	      exact Finset.single_le_sum (f := slot (an * bp)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs)
1285	    calc slot (ap * bn) s + slot (an * bp) s
1286	        ≤ Sap * Sbn + San * Sbp := Nat.add_le_add ha hb
1287	      _ ≤ (Sap + San) * (Sbp + Sbn) := by nlinarith
1288	      _ ≤ m1 * m2 := Nat.mul_le_mul h1 h2
1289	      _ < 2 ^ W := hprod
1290	  have hadd_p := add_lt_of_slot_add_lt hpp.1 hnn.1 hbound_pos
1291	  have hadd_n := add_lt_of_slot_add_lt hpn.1 hnp.1 hbound_neg
1292	  simp only [mulPair, nat_add_eq, nat_mul_eq]
1293	  refine ⟨hadd_p.1, hadd_n.1, ?_, ?_, ?_, ?_⟩
1294	  · intro s hs
1295	    rw [hadd_p.2 s] at hs
1296	    by_cases h0 : slot (ap * bp) s = 0
1297	    · rw [h0, zero_add] at hs; exact hnn.2.1 s hs
1298	    · exact hpp.2.1 s h0
1299	  · intro s hs
1300	    rw [hadd_n.2 s] at hs
1301	    by_cases h0 : slot (ap * bn) s = 0
1302	    · rw [h0, zero_add] at hs; exact hnp.2.1 s hs
1303	    · exact hpn.2.1 s h0
1304	  · simp_rw [hadd_p.2, hadd_n.2]
1305	    have hsplit : ∑ s ∈ Finset.range N_SLOTS,
1306	        (slot (ap * bp) s + slot (an * bn) s + (slot (ap * bn) s + slot (an * bp) s))
1307	        = (∑ s ∈ Finset.range N_SLOTS, slot (ap * bp) s) +
1308	          (∑ s ∈ Finset.range N_SLOTS, slot (an * bn) s) +
1309	          ((∑ s ∈ Finset.range N_SLOTS, slot (ap * bn) s) +
1310	           (∑ s ∈ Finset.range N_SLOTS, slot (an * bp) s)) := by
1311	      simp only [Finset.sum_add_distrib]
1312	    rw [hsplit, hpp.2.2.2, hnn.2.2.2, hpn.2.2.2, hnp.2.2.2]
1313	    have heq : Sap * Sbp + San * Sbn + (Sap * Sbn + San * Sbp) = (Sap + San) * (Sbp + Sbn) := by ring
1314	    change Sap * Sbp + San * Sbn + (Sap * Sbn + San * Sbp) ≤ m1 * m2
1315	    rw [heq]; exact Nat.mul_le_mul h1 h2
1316	  · intro s
1317	    rw [hadd_p.2 s, hadd_n.2 s, hpp.2.2.1 s, hnn.2.2.1 s, hpn.2.2.1 s, hnp.2.2.1 s]
1318	    push_cast
1319	    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
1320	    refine Finset.sum_congr rfl fun i _ => by ring
1321	
1322	/-- Specification of `addPair` on two accumulated homogeneous pairs. -/
1323	lemma addPair_spec {d p1 n1 p2 n2 L1 L2 : Nat}
1324	    (hp1 : p1 < 2 ^ (N_SLOTS * W)) (hn1 : n1 < 2 ^ (N_SLOTS * W))
1325	    (hp2 : p2 < 2 ^ (N_SLOTS * W)) (hn2 : n2 < 2 ^ (N_SLOTS * W))
1326	    (hp1_s : ∀ s, slot p1 s ≠ 0 → validSlot d s)
1327	    (hn1_s : ∀ s, slot n1 s ≠ 0 → validSlot d s)
1328	    (hp2_s : ∀ s, slot p2 s ≠ 0 → validSlot d s)
1329	    (hn2_s : ∀ s, slot n2 s ≠ 0 → validSlot d s)
1330	    (hl1 : (∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot n1 s)) ≤ L1)
1331	    (hl2 : (∑ s ∈ Finset.range N_SLOTS, (slot p2 s + slot n2 s)) ≤ L2)
1332	    (hsum : L1 + L2 < 2 ^ W) :
1333	    (addPair (p1, n1) (p2, n2)).1 < 2 ^ (N_SLOTS * W) ∧
1334	    (addPair (p1, n1) (p2, n2)).2 < 2 ^ (N_SLOTS * W) ∧
1335	    (∀ s, slot (addPair (p1, n1) (p2, n2)).1 s ≠ 0 → validSlot d s) ∧
1336	    (∀ s, slot (addPair (p1, n1) (p2, n2)).2 s ≠ 0 → validSlot d s) ∧
1337	    (∑ s ∈ Finset.range N_SLOTS,
1338	      (slot (addPair (p1, n1) (p2, n2)).1 s + slot (addPair (p1, n1) (p2, n2)).2 s)) ≤ L1 + L2 ∧
1339	    (∀ s, ((slot (addPair (p1, n1) (p2, n2)).1 s : ℝ) - (slot (addPair (p1, n1) (p2, n2)).2 s : ℝ)) =
1340	      ((slot p1 s : ℝ) - (slot n1 s : ℝ)) + ((slot p2 s : ℝ) - (slot n2 s : ℝ))) := by
1341	  have hbp : ∀ s < N_SLOTS, slot p1 s + slot p2 s < 2 ^ W := by
1342	    intro s hs
1343	    have h1 := le_trans (Nat.le_add_right _ _)
1344	      (Finset.single_le_sum (f := fun t => slot p1 t + slot n1 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1345	    have h2 := le_trans (Nat.le_add_right _ _)
1346	      (Finset.single_le_sum (f := fun t => slot p2 t + slot n2 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1347	    omega
1348	  have hbn : ∀ s < N_SLOTS, slot n1 s + slot n2 s < 2 ^ W := by
1349	    intro s hs
1350	    have h1 := le_trans (Nat.le_add_left _ _)
1351	      (Finset.single_le_sum (f := fun t => slot p1 t + slot n1 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1352	    have h2 := le_trans (Nat.le_add_left _ _)
1353	      (Finset.single_le_sum (f := fun t => slot p2 t + slot n2 t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hs))
1354	    omega
1355	  have hap := add_lt_of_slot_add_lt hp1 hp2 hbp
1356	  have han := add_lt_of_slot_add_lt hn1 hn2 hbn
1357	  simp only [addPair, nat_add_eq]
1358	  refine ⟨hap.1, han.1, ?_, ?_, ?_, ?_⟩
1359	  · intro s hs; rw [hap.2 s] at hs
1360	    by_cases h0 : slot p1 s = 0
1361	    · rw [h0, zero_add] at hs; exact hp2_s s hs
1362	    · exact hp1_s s h0
1363	  · intro s hs; rw [han.2 s] at hs
1364	    by_cases h0 : slot n1 s = 0
1365	    · rw [h0, zero_add] at hs; exact hn2_s s hs
1366	    · exact hn1_s s h0
1367	  · simp_rw [hap.2, han.2]
1368	    have hre : ∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot p2 s + (slot n1 s + slot n2 s))
1369	        = (∑ s ∈ Finset.range N_SLOTS, (slot p1 s + slot n1 s)) +
1370	          (∑ s ∈ Finset.range N_SLOTS, (slot p2 s + slot n2 s)) := by
1371	      rw [← Finset.sum_add_distrib]
1372	      refine Finset.sum_congr rfl fun s _ => by ring
1373	    rw [hre]; omega
1374	  · intro s; rw [hap.2 s, han.2 s]; push_cast; ring
1375	
1376	/-- Real truncation error of `cancelAndShift` is at most `1 / S_REAL` per slot. -/
1377	lemma cancelAndShift_real_err {p n : Nat}
1378	    (hp : p < 2 ^ (N_SLOTS * W)) (hn : n < 2 ^ (N_SLOTS * W))
1379	    (hp_lt : ∀ s < N_SLOTS, slot p s < 2 ^ W1)
1380	    (hn_lt : ∀ s < N_SLOTS, slot n s < 2 ^ W1) (s : Nat) :
1381	    |((slot p s : ℝ) - (slot n s : ℝ)) / (S_REAL * S_REAL) -
1382	     ((slot (cancelAndShift p n).1 s : ℝ) - (slot (cancelAndShift p n).2 s : ℝ)) / S_REAL|
1383	      ≤ 1 / S_REAL := by
1384	  obtain ⟨_, _, hcs1, hcs2⟩ := cancelAndShift_spec hp hn hp_lt hn_lt
1385	  rw [hcs1 s, hcs2 s]
1386	  set u := slot p s; set v := slot n s
1387	  have hS : (0 : ℝ) < S_REAL := S_REAL_pos
1388	  have hB : ((2 ^ B_SHIFT : Nat) : ℝ) = S_REAL := by
1389	    rw [S_REAL_eq_two_pow, B_SHIFT]; exact Nat.cast_pow 2 64
1390	  by_cases hle : v ≤ u
1391	  · have hv0 : v - u = 0 := Nat.sub_eq_zero_of_le hle
1392	    rw [hv0, Nat.zero_div, Nat.cast_zero, sub_zero]
1393	    have hdm : ((u - v : Nat) : ℝ) = ((u - v) / 2 ^ B_SHIFT : Nat) * S_REAL + ((u - v) % 2 ^ B_SHIFT : Nat) := by
1394	      have := (Nat.div_add_mod (u - v) (2 ^ B_SHIFT)).symm
1395	      have hcast : ((u - v : Nat) : ℝ) = ((2 ^ B_SHIFT : Nat) : ℝ) * (((u - v) / 2 ^ B_SHIFT : Nat) : ℝ) +
1396	          (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast this
1397	      rw [hcast, hB]; ring
1398	    have hsub : (u : ℝ) - (v : ℝ) = ((u - v : Nat) : ℝ) := by rw [Nat.cast_sub hle]
1399	    have hmod_lt : (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ S_REAL := by
1400	      have hm := le_of_lt (Nat.mod_lt (u - v) (Nat.two_pow_pos B_SHIFT))
1401	      have : (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ ((2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast hm
1402	      rwa [hB] at this
1403	    rw [hsub, hdm]
1404	    have hsimp : (((u - v) / 2 ^ B_SHIFT : Nat) * S_REAL + ((u - v) % 2 ^ B_SHIFT : Nat)) / (S_REAL * S_REAL) -
1405	        (((u - v) / 2 ^ B_SHIFT : Nat) : ℝ) / S_REAL =
1406	        (((u - v) % 2 ^ B_SHIFT : Nat) : ℝ) / (S_REAL * S_REAL) := by
1407	      field_simp [ne_of_gt hS]; ring
1408	    rw [hsimp, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hS hS).le)]
1409	    rw [div_le_div_iff₀ (mul_pos hS hS) hS, one_mul]
1410	    exact mul_le_mul_of_nonneg_right hmod_lt hS.le
1411	  · have hle' : u ≤ v := Nat.le_of_not_le hle
1412	    have hu0 : u - v = 0 := Nat.sub_eq_zero_of_le hle'
1413	    rw [hu0, Nat.zero_div, Nat.cast_zero, zero_sub]
1414	    have hdm : ((v - u : Nat) : ℝ) = ((v - u) / 2 ^ B_SHIFT : Nat) * S_REAL + ((v - u) % 2 ^ B_SHIFT : Nat) := by
1415	      have := (Nat.div_add_mod (v - u) (2 ^ B_SHIFT)).symm
1416	      have hcast : ((v - u : Nat) : ℝ) = ((2 ^ B_SHIFT : Nat) : ℝ) * (((v - u) / 2 ^ B_SHIFT : Nat) : ℝ) +
1417	          (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast this
1418	      rw [hcast, hB]; ring
1419	    have hsub : (u : ℝ) - (v : ℝ) = -((v - u : Nat) : ℝ) := by rw [Nat.cast_sub hle']; ring
1420	    have hmod_lt : (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ S_REAL := by
1421	      have hm := le_of_lt (Nat.mod_lt (v - u) (Nat.two_pow_pos B_SHIFT))
1422	      have : (((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) ≤ ((2 ^ B_SHIFT : Nat) : ℝ) := by exact_mod_cast hm
1423	      rwa [hB] at this
1424	    rw [hsub, hdm]
1425	    have hsimp : -(((v - u) / 2 ^ B_SHIFT : Nat) * S_REAL + ((v - u) % 2 ^ B_SHIFT : Nat)) / (S_REAL * S_REAL) -
1426	        -(((v - u) / 2 ^ B_SHIFT : Nat) : ℝ) / S_REAL =
1427	        -((((v - u) % 2 ^ B_SHIFT : Nat) : ℝ) / (S_REAL * S_REAL)) := by
1428	      field_simp [ne_of_gt hS]; ring
1429	    rw [hsimp, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hS hS).le)]
1430	    rw [div_le_div_iff₀ (mul_pos hS hS) hS, one_mul]
1431	    exact mul_le_mul_of_nonneg_right hmod_lt hS.le
1432	
1433	end BaoFour.HTaylor5
1434	
1435	namespace BaoFour
1436	
1437	/-- The core 5-variable degree-7 homogeneous-remainder Taylor model (`HTaylor<5, 7>`). -/
1438	structure HTaylor5 where
1439	  poly : HTaylor5.HPoly5
1440	  m    : HTaylor5.Deg8
1441	  rad  : HTaylor5.Deg8
1442	  R    : Nat
1443	  r    : Nat
1444	  ok   : Bool
1445	
1446	end BaoFour
1447	
1448	namespace BaoFour.HTaylor5
1449	
1450	/-- Real midpoint value of degree `d`, slot `s` of an `HTaylor5`. -/
1451	noncomputable def signedSlot (t : HTaylor5) (d : Fin 8) (s : Nat) : ℝ :=
1452	  ((slot (t.poly.pos d) s : ℝ) - (slot (t.poly.neg d) s : ℝ)) / S_REAL
1453	
1454	/-- Soundness invariant with an explicit real polynomial `a : Fin 8 → Nat → ℝ`. -/
1455	structure SoundWith (t : HTaylor5) (r_real : ℝ) (f : (Fin 5 → ℝ) → ℝ)
1456	    (a : Fin 8 → Nat → ℝ) : Prop where
1457	  ok_true : t.ok = true
1458	  r_nonneg : 0 ≤ r_real
1459	  r_bound : r_real ≤ (t.r : ℝ) / S_REAL
1460	  valid : t.poly.Valid t.m
1461	  a_supp : ∀ (d : Fin 8) (s : Nat), ¬ validSlot d.val s → a d s = 0
1462	  coeff_bound : ∀ (d : Fin 8) (s : Nat), validSlot d.val s →
1463	    |a d s - signedSlot t d s| ≤ (t.rad.get d : ℝ) / S_REAL
1464	  rem_bound : ∀ x : Fin 5 → ℝ, (∀ i, |x i| ≤ r_real) →
1465	    |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1466	      ≤ (t.R : ℝ) / S_REAL * (normInf x) ^ 8
1467	
1468	/-- Existential soundness: `t` rigorously encloses `f` on `[-r_real, r_real]^5`. -/
1469	def Sound (t : HTaylor5) (r_real : ℝ) (f : (Fin 5 → ℝ) → ℝ) : Prop :=
1470	  ∃ a, SoundWith t r_real f a
1471	
1472	/-- Exact L1 upper bound on the true degree-`d` polynomial coefficients `∑ |a d s|` (scaled by `2^64`). -/
1473	@[inline] def degL1Upper (t : HTaylor5) (d : Fin 8) : Nat :=
1474	  Nat.add (t.m.get d) (Nat.mul (N5 d.val) (t.rad.get d))
1475	
1476	lemma SoundWith.sum_abs_a_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1477	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (d : Fin 8) :
1478	    (∑ s ∈ Finset.range N_SLOTS, |a d s|) ≤ (degL1Upper t d : ℝ) / S_REAL := by
1479	  have hsplit : ∑ s ∈ Finset.range N_SLOTS, |a d s| =
1480	      ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s| := by
1481	    symm
1482	    refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs_mem hns => ?_
1483	    simp only [Finset.mem_filter, not_and] at hns
1484	    rw [hs.a_supp d s (hns hs_mem), abs_zero]
1485	  rw [hsplit]
1486	  have h1 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s|
1487	      ≤ ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s),
1488	          (|signedSlot t d s| + (t.rad.get d : ℝ) / S_REAL) := by
1489	    refine Finset.sum_le_sum fun s hsm => ?_
1490	    have hv := (Finset.mem_filter.mp hsm).2
1491	    have hcb := hs.coeff_bound d s hv
1492	    have := abs_sub_abs_le_abs_sub (a d s) (signedSlot t d s)
1493	    linarith
1494	  have h2 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |signedSlot t d s|
1495	      ≤ (t.m.get d : ℝ) / S_REAL := by
1496	    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
1497	      (fun _ _ _ => abs_nonneg _)) ?_
1498	    have hpt : ∀ s, |signedSlot t d s| ≤ ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ)) / S_REAL := by
1499	      intro s
1500	      rw [signedSlot, abs_div, abs_of_pos S_REAL_pos]
1501	      refine div_le_div_of_nonneg_right ?_ S_REAL_pos.le
1502	      calc |(slot (t.poly.pos d) s : ℝ) - (slot (t.poly.neg d) s : ℝ)|
1503	          ≤ |(slot (t.poly.pos d) s : ℝ)| + |(slot (t.poly.neg d) s : ℝ)| := abs_sub _ _
1504	        _ = (slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ) := by
1505	            rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
1506	    calc ∑ s ∈ Finset.range N_SLOTS, |signedSlot t d s|
1507	        ≤ ∑ s ∈ Finset.range N_SLOTS,
1508	            ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ)) / S_REAL :=
1509	          Finset.sum_le_sum fun s _ => hpt s
1510	      _ = (∑ s ∈ Finset.range N_SLOTS, ((slot (t.poly.pos d) s : ℝ) + (slot (t.poly.neg d) s : ℝ))) / S_REAL := by
1511	          rw [Finset.sum_div]
1512	      _ ≤ (t.m.get d : ℝ) / S_REAL :=
1513	          div_le_div_of_nonneg_right (by exact_mod_cast hs.valid.l1_le d) S_REAL_pos.le
1514	  have h3 : ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), ((t.rad.get d : ℝ) / S_REAL)
1515	      ≤ ((N5 d.val : ℝ) * (t.rad.get d : ℝ)) / S_REAL := by
1516	    rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc']
1517	    exact div_le_div_of_nonneg_right
1518	      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_validSlot_le d) (Nat.cast_nonneg _))
1519	      S_REAL_pos.le
1520	  rw [Finset.sum_add_distrib] at h1
1521	  calc ∑ s ∈ (Finset.range N_SLOTS).filter (fun s => validSlot d.val s), |a d s|
1522	      ≤ (t.m.get d : ℝ) / S_REAL + ((N5 d.val : ℝ) * (t.rad.get d : ℝ)) / S_REAL := by linarith
1523	    _ = (degL1Upper t d : ℝ) / S_REAL := by
1524	        simp only [degL1Upper, nat_add_eq, nat_mul_eq]; push_cast; ring
1525	
1526	/-- Homogeneous degree-`d` polynomial evaluation bounded by `degL1Upper t d / S * ‖x‖_∞^d`. -/
1527	lemma SoundWith.abs_deg_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1528	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a) (d : Fin 8) (x : Fin 5 → ℝ) :
1529	    |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1530	      ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := by
1531	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1532	      ≤ ∑ s ∈ Finset.range N_SLOTS, |a d s| * (normInf x) ^ d.val := by
1533	    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
1534	    rw [abs_mul]
1535	    by_cases hv : validSlot d.val s
1536	    · exact mul_le_mul_of_nonneg_left (abs_monom_le hv x) (abs_nonneg _)
1537	    · rw [hs.a_supp d s hv, abs_zero, zero_mul, zero_mul]
1538	  rw [← Finset.sum_mul] at h1
1539	  exact le_trans h1 (mul_le_mul_of_nonneg_right (hs.sum_abs_a_le d) (pow_nonneg (normInf_nonneg x) _))
1540	
1541	/-- Upper bound on `|P(x)|` over `[-r, r]^5` in scale `2^64`. -/
1542	def polyAbsBound (t : HTaylor5) : Nat :=
1543	  Nat.add (degL1Upper t 0)
1544	    (Nat.add (mulCeilS (degL1Upper t 1) (rPowS t.r 1))
1545	      (Nat.add (mulCeilS (degL1Upper t 2) (rPowS t.r 2))
1546	        (Nat.add (mulCeilS (degL1Upper t 3) (rPowS t.r 3))
1547	          (Nat.add (mulCeilS (degL1Upper t 4) (rPowS t.r 4))
1548	            (Nat.add (mulCeilS (degL1Upper t 5) (rPowS t.r 5))
1549	              (Nat.add (mulCeilS (degL1Upper t 6) (rPowS t.r 6))
1550	                (mulCeilS (degL1Upper t 7) (rPowS t.r 7))))))))
1551	
1552	lemma SoundWith.abs_poly_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1553	    {a : Fin 8 → Nat → ℝ} (hs : SoundWith t r_real f a)
1554	    {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :
1555	    |∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1556	      ≤ (polyAbsBound t : ℝ) / S_REAL := by
1557	  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
1558	  have hterm : ∀ d : Fin 8,
1559	      |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1560	        ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := by
1561	    intro d
1562	    have hnn : (0 : ℝ) ≤ (degL1Upper t d : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1563	    calc |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1564	        ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := hs.abs_deg_le d x
1565	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * r_real ^ d.val :=
1566	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx _) hnn
1567	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * ((rPowS t.r d.val : ℝ) / S_REAL) :=
1568	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound d.val) hnn
1569	      _ ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := mulCeilS_spec _ _
1570	  have h0 : |∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x| ≤ (degL1Upper t 0 : ℝ) / S_REAL := by
1571	    simpa using hs.abs_deg_le 0 x
1572	  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
1573	  rw [Fin.sum_univ_eight]
1574	  simp only [polyAbsBound, nat_add_eq]
1575	  push_cast
1576	  simp only [add_div]
1577	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| ≤ (mulCeilS (degL1Upper t 1) (rPowS t.r 1) : ℝ) / S_REAL := hterm 1
1578	  have h2 : |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| ≤ (mulCeilS (degL1Upper t 2) (rPowS t.r 2) : ℝ) / S_REAL := hterm 2
1579	  have h3 : |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| ≤ (mulCeilS (degL1Upper t 3) (rPowS t.r 3) : ℝ) / S_REAL := hterm 3
1580	  have h4 : |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| ≤ (mulCeilS (degL1Upper t 4) (rPowS t.r 4) : ℝ) / S_REAL := hterm 4
1581	  have h5 : |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| ≤ (mulCeilS (degL1Upper t 5) (rPowS t.r 5) : ℝ) / S_REAL := hterm 5
1582	  have h6 : |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| ≤ (mulCeilS (degL1Upper t 6) (rPowS t.r 6) : ℝ) / S_REAL := hterm 6
1583	  have h7 : |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ (mulCeilS (degL1Upper t 7) (rPowS t.r 7) : ℝ) / S_REAL := hterm 7
1584	  change |∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x| +
1585	    |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
1586	    |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| +
1587	    |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| +
1588	    |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| +
1589	    |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
1590	    |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
1591	    |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ _
1592	  linarith
1593	
1594	/-- Radius around the constant midpoint `signedSlot t 0 0` enclosing `f(x)` on `[-r, r]^5`. -/
1595	def evalRad (t : HTaylor5) : Nat :=
1596	  Nat.add t.rad.d0
1597	    (Nat.add (mulCeilS (degL1Upper t 1) (rPowS t.r 1))
1598	      (Nat.add (mulCeilS (degL1Upper t 2) (rPowS t.r 2))
1599	        (Nat.add (mulCeilS (degL1Upper t 3) (rPowS t.r 3))
1600	          (Nat.add (mulCeilS (degL1Upper t 4) (rPowS t.r 4))
1601	            (Nat.add (mulCeilS (degL1Upper t 5) (rPowS t.r 5))
1602	              (Nat.add (mulCeilS (degL1Upper t 6) (rPowS t.r 6))
1603	                (Nat.add (mulCeilS (degL1Upper t 7) (rPowS t.r 7))
1604	                  (mulCeilS t.R (rPowS t.r 8)))))))))
1605	
1606	private lemma sum_fin8_val (g : Fin 8 → Nat → ℝ) :
1607	    (∑ d : Fin 8, g d d.val) =
1608	      g 0 0 + g 1 1 + g 2 2 + g 3 3 + g 4 4 + g 5 5 + g 6 6 + g 7 7 := by
1609	  rw [Fin.sum_univ_eight]; rfl
1610	
1611	lemma Sound.evalBound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
1612	    (hs0 : Sound t r_real f) {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :
1613	    |f x - signedSlot t 0 0| ≤ (evalRad t : ℝ) / S_REAL := by
1614	  rcases hs0 with ⟨a, hs⟩
1615	  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
1616	  have hm0 : monom 0 0 x = 1 := by
1617	    simp [monom, e0Of, e1Of, e2Of, e3Of, e4Of, nat_div_eq, nat_mod_eq]
1618	  have hdeg0 : ∑ s ∈ Finset.range N_SLOTS, a 0 s * monom 0 s x = a 0 0 := by
1619	    rw [Finset.sum_eq_single 0]
1620	    · rw [hm0, mul_one]
1621	    · intro s _ hs0
1622	      have hnv : ¬ validSlot 0 s := by
1623	        intro hv
1624	        have hr := slot_reconstruct hv.1
1625	        have := hv.2
1626	        simp only [slotIdx, nat_add_eq, nat_mul_eq] at hr
1627	        omega
1628	      rw [hs.a_supp 0 s hnv, zero_mul]
1629	    · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
1630	  have hv0 : validSlot 0 0 := ⟨by decide, by decide⟩
1631	  have hc0 : |a 0 0 - signedSlot t 0 0| ≤ (t.rad.d0 : ℝ) / S_REAL := hs.coeff_bound 0 0 hv0
1632	  have hRnn : (0 : ℝ) ≤ (t.R : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1633	  have hrem : |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1634	      ≤ (mulCeilS t.R (rPowS t.r 8) : ℝ) / S_REAL := by
1635	    calc |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1636	        ≤ (t.R : ℝ) / S_REAL * (normInf x) ^ 8 := hs.rem_bound x hx
1637	      _ ≤ (t.R : ℝ) / S_REAL * r_real ^ 8 :=
1638	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx 8) hRnn
1639	      _ ≤ (t.R : ℝ) / S_REAL * ((rPowS t.r 8 : ℝ) / S_REAL) :=
1640	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound 8) hRnn
1641	      _ ≤ (mulCeilS t.R (rPowS t.r 8) : ℝ) / S_REAL := mulCeilS_spec _ _
1642	  have hterm : ∀ d : Fin 8,
1643	      |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1644	        ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := by
1645	    intro d
1646	    have hnn : (0 : ℝ) ≤ (degL1Upper t d : ℝ) / S_REAL := div_nonneg (Nat.cast_nonneg _) S_REAL_pos.le
1647	    calc |∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x|
1648	        ≤ (degL1Upper t d : ℝ) / S_REAL * (normInf x) ^ d.val := hs.abs_deg_le d x
1649	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * r_real ^ d.val :=
1650	          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (normInf_nonneg x) hnx _) hnn
1651	      _ ≤ (degL1Upper t d : ℝ) / S_REAL * ((rPowS t.r d.val : ℝ) / S_REAL) :=
1652	          mul_le_mul_of_nonneg_left (rPowS_spec hs.r_nonneg hs.r_bound d.val) hnn
1653	      _ ≤ (mulCeilS (degL1Upper t d) (rPowS t.r d.val) : ℝ) / S_REAL := mulCeilS_spec _ _
1654	  have heq : f x - signedSlot t 0 0 =
1655	      (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1656	      (a 0 0 - signedSlot t 0 0) +
1657	      (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1658	      (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1659	      (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1660	      (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1661	      (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1662	      (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x) +
1663	      (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x) := by
1664	    have hsum8 : (∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) =
1665	        a 0 0 +
1666	        (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1667	        (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1668	        (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1669	        (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1670	        (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1671	        (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x) +
1672	        (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x) := by
1673	      rw [sum_fin8_val (fun d k => ∑ s ∈ Finset.range N_SLOTS, a d s * monom k s x), hdeg0]
1674	    rw [hsum8]; ring
1675	  have h1 : |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| ≤ (mulCeilS (degL1Upper t 1) (rPowS t.r 1) : ℝ) / S_REAL := hterm 1
1676	  have h2 : |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| ≤ (mulCeilS (degL1Upper t 2) (rPowS t.r 2) : ℝ) / S_REAL := hterm 2
1677	  have h3 : |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| ≤ (mulCeilS (degL1Upper t 3) (rPowS t.r 3) : ℝ) / S_REAL := hterm 3
1678	  have h4 : |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| ≤ (mulCeilS (degL1Upper t 4) (rPowS t.r 4) : ℝ) / S_REAL := hterm 4
1679	  have h5 : |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| ≤ (mulCeilS (degL1Upper t 5) (rPowS t.r 5) : ℝ) / S_REAL := hterm 5
1680	  have h6 : |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| ≤ (mulCeilS (degL1Upper t 6) (rPowS t.r 6) : ℝ) / S_REAL := hterm 6
1681	  have h7 : |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| ≤ (mulCeilS (degL1Upper t 7) (rPowS t.r 7) : ℝ) / S_REAL := hterm 7
1682	  have htri : |f x - signedSlot t 0 0| ≤
1683	      |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x| +
1684	      |a 0 0 - signedSlot t 0 0| +
1685	      |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
1686	      |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| +
1687	      |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| +
1688	      |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| +
1689	      |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
1690	      |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
1691	      |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| := by
1692	    rw [heq]
1693	    linarith [abs_add_le
1694	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1695	       (a 0 0 - signedSlot t 0 0) +
1696	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1697	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1698	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1699	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1700	       (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x) +
1701	       (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x))
1702	      (∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x),
1703	      abs_add_le
1704	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1705	       (a 0 0 - signedSlot t 0 0) +
1706	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1707	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1708	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1709	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x) +
1710	       (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x))
1711	      (∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x),
1712	      abs_add_le
1713	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1714	       (a 0 0 - signedSlot t 0 0) +
1715	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1716	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1717	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x) +
1718	       (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x))
1719	      (∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x),
1720	      abs_add_le
1721	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1722	       (a 0 0 - signedSlot t 0 0) +
1723	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1724	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x) +
1725	       (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x))
1726	      (∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x),
1727	      abs_add_le
1728	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1729	       (a 0 0 - signedSlot t 0 0) +
1730	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +
1731	       (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x))
1732	      (∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x),
1733	      abs_add_le
1734	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1735	       (a 0 0 - signedSlot t 0 0) +
1736	       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x))
1737	      (∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x),
1738	      abs_add_le
1739	      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
1740	       (a 0 0 - signedSlot t 0 0))
1741	      (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x),
1742	      abs_add_le
1743	      (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x)
1744	      (a 0 0 - signedSlot t 0 0)]
1745	  simp only [evalRad, nat_add_eq]; push_cast; simp only [add_div]
1746	  linarith
1747	
1748	/-! ### Section 3A: Constant, Variable, Negation, Addition, Subtraction, Integer Scaling -/
1749	
1750	private lemma scale_le_mLimit : SCALE ≤ M_LIMIT := by
1751	  rw [SCALE_eq, M_LIMIT_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
1752	
1753	private lemma mLimit_lt_half : M_LIMIT < 2 ^ W1 := by
1754	  rw [M_LIMIT_eq, W1]; exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1755	
1756	private lemma two_mul_mLimit_lt_half : 2 * M_LIMIT < 2 ^ W1 := by
1757	  rw [M_LIMIT_eq, W1, ← pow_succ']
1758	  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1759	
1760	private lemma eight_mul_mLimit_sq_lt_half : 8 * (M_LIMIT * M_LIMIT) < 2 ^ W1 := by
1761	  rw [M_LIMIT_eq, W1, ← pow_add]
1762	  have h8 : 8 * 2 ^ (120 + 120) = 2 ^ 243 := by
1763	    have : 8 = 2 ^ 3 := rfl
1764	    rw [this, ← pow_add]
1765	  rw [h8]
1766	  exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega)
1767	
1768	private lemma single_slot_spec (v s : Nat) (hv : v < 2 ^ W) (hs : s < N_SLOTS) :
1769	    v * 2 ^ (s * W) < 2 ^ (N_SLOTS * W) ∧
1770	    (∀ t, slot (v * 2 ^ (s * W)) t = if t = s then v else 0) ∧
1771	    (∑ t ∈ Finset.range N_SLOTS, slot (v * 2 ^ (s * W)) t) = v := by
1772	  have hlt : v * 2 ^ (s * W) < 2 ^ (N_SLOTS * W) := by
1773	    have h1 : v * 2 ^ (s * W) < 2 ^ W * 2 ^ (s * W) :=
1774	      Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
1775	    have h2 : 2 ^ W * 2 ^ (s * W) = 2 ^ ((s + 1) * W) := by
1776	      rw [← pow_add, add_mul, one_mul, add_comm]
1777	    rw [h2] at h1
1778	    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right W hs))
1779	  have hslot : ∀ t, slot (v * 2 ^ (s * W)) t = if t = s then v else 0 := by
1780	    intro t
1781	    rw [slot_eq_div_mod]
1782	    by_cases hts : t = s
1783	    · subst hts
1784	      simp only [↓reduceIte, Nat.mul_div_cancel _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt hv]
1785	    · simp only [hts, ↓reduceIte]
1786	      rcases Nat.lt_or_gt_of_ne hts with hlt_ts | hgt_ts
1787	      · have hexp : s * W = t * W + (s - t) * W := by
1788	          rw [← add_mul, Nat.add_sub_of_le (Nat.le_of_lt hlt_ts)]
1789	        rw [hexp, pow_add, ← mul_assoc, mul_comm v (2 ^ (t * W)), mul_assoc,
1790	            Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
1791	        have hge : W ≤ (s - t) * W := Nat.le_mul_of_pos_left W (by omega)
1792	        have hdvd : 2 ^ W ∣ 2 ^ ((s - t) * W) := Nat.pow_dvd_pow 2 hge
1793	        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd _)
1794	      · have hle : (s + 1) * W ≤ t * W := Nat.mul_le_mul_right W hgt_ts
1795	        have hlt2 : v * 2 ^ (s * W) < 2 ^ (t * W) := by
1796	          have h1 : v * 2 ^ (s * W) < 2 ^ W * 2 ^ (s * W) :=
1797	            Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos _)
1798	          have h2 : 2 ^ W * 2 ^ (s * W) = 2 ^ ((s + 1) * W) := by
1799	            rw [← pow_add, add_mul, one_mul, add_comm]
1800	          rw [h2] at h1
1801	          exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hle)
1802	        rw [Nat.div_eq_of_lt hlt2, Nat.zero_mod]
1803	  have hsum : ∑ t ∈ Finset.range N_SLOTS, slot (v * 2 ^ (s * W)) t = v := by
1804	    simp_rw [hslot]
1805	    rw [Finset.sum_ite_eq' (Finset.range N_SLOTS) s (fun _ => v), ite_eq_left_iff]
1806	    intro h; exact absurd (Finset.mem_range.mpr hs) h
1807	  exact ⟨hlt, hslot, hsum⟩
1808	
1809	private lemma slot0_lt_of_lt_base {v : Nat} (hv : v < 2 ^ W) : v < 2 ^ (N_SLOTS * W) := by
1810	  have := (single_slot_spec v 0 hv (by decide)).1
1811	  simpa using this
1812	
1813	private lemma slot0_spec {v : Nat} (hv : v < 2 ^ W) :
1814	    (∀ t, slot v t = if t = 0 then v else 0) ∧
1815	    (∑ t ∈ Finset.range N_SLOTS, slot v t) = v := by
1816	  have h := single_slot_spec v 0 hv (by decide)
1817	  simpa using h.2
1818	
1819	/-- Constant `HTaylor5` enclosing `c` with `|c - (cPos - cNeg)/2^64| ≤ rad0 / 2^64`. -/

</details>

<details><summary>Thinking</summary>

The Read tool seems to cap at ~1819 lines per call regardless. I keep getting the same first page. I should use Grep to find the final theorem in HTaylor5.lean instead.

</details>

#### Tool Call: Grep (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)
<!-- call_id: tool_4KORMAfSE2IfAIG9DK2OMHtV -->
```json
{
  "-n": true,
  "output_mode": "content",
  "path": "/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean",
  "pattern": "^theorem|^lemma|#eval|verify|cert",
  "type": "lean"
}
```

<details><summary>Tool Result: Grep (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)</summary>

<!-- call_id: tool_4KORMAfSE2IfAIG9DK2OMHtV -->
BaoFour/HTaylor5.lean:58:lemma SCALE_eq : SCALE = 2 ^ 64 := by decide
BaoFour/HTaylor5.lean:59:lemma BASE_eq : BASE = 2 ^ W := by decide
BaoFour/HTaylor5.lean:60:lemma HALF_eq : HALF = 2 ^ W1 := by decide
BaoFour/HTaylor5.lean:61:lemma M_LIMIT_eq : M_LIMIT = 2 ^ 120 := by decide
BaoFour/HTaylor5.lean:63:lemma S_REAL_pos : (0 : ℝ) < S_REAL := by
BaoFour/HTaylor5.lean:66:lemma cast_SCALE : (SCALE : ℝ) = S_REAL := rfl
BaoFour/HTaylor5.lean:68:lemma S_REAL_eq_two_pow : S_REAL = (2 : ℝ) ^ (64 : Nat) := by
BaoFour/HTaylor5.lean:75:lemma slot_eq_div_mod (x s : Nat) : slot x s = (x / 2 ^ (s * W)) % 2 ^ W := by
BaoFour/HTaylor5.lean:78:lemma slot_lt (x s : Nat) : slot x s < 2 ^ W := by
BaoFour/HTaylor5.lean:82:lemma slot_zero (s : Nat) : slot 0 s = 0 := by
BaoFour/HTaylor5.lean:85:lemma slot_eq_zero_of_lt {x s : Nat} (hx : x < 2 ^ (s * W)) : slot x s = 0 := by
BaoFour/HTaylor5.lean:88:lemma slot_div_base (x s : Nat) : slot (x / 2 ^ W) s = slot x (s + 1) := by
BaoFour/HTaylor5.lean:92:lemma testBit_slot (x s j : Nat) :
BaoFour/HTaylor5.lean:97:lemma sum_slot_eq (n : Nat) : ∀ x : Nat, x < 2 ^ (n * W) →
BaoFour/HTaylor5.lean:122:lemma slot_sum_base_lt (n : Nat) (c : Nat → Nat) (hc : ∀ s < n, c s < 2 ^ W) :
BaoFour/HTaylor5.lean:163:lemma slot_add_of_lt {a b : Nat} (h : ∀ s, slot a s + slot b s < 2 ^ W) :
BaoFour/HTaylor5.lean:184:lemma add_lt_of_slot_add_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
BaoFour/HTaylor5.lean:205:lemma sub_lt_of_slot_le {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
BaoFour/HTaylor5.lean:231:lemma slot_land (a b s : Nat) : slot (a &&& b) s = (slot a s) &&& (slot b s) := by
BaoFour/HTaylor5.lean:237:lemma land_lt_of_left_lt {a b B : Nat} (ha : a < B) : a &&& b < B :=
BaoFour/HTaylor5.lean:241:lemma slot_mul_of_sum_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
BaoFour/HTaylor5.lean:351:lemma repSlots_spec (k atom : Nat) (ha : atom < 2 ^ W) :
BaoFour/HTaylor5.lean:426:lemma TOP_BITS_spec :
BaoFour/HTaylor5.lean:434:lemma ALL_LO_spec :
BaoFour/HTaylor5.lean:444:lemma MASK_KEEP_spec :
BaoFour/HTaylor5.lean:460:lemma shiftSlots_spec {x : Nat} (hx : x < 2 ^ (N_SLOTS * W)) :
BaoFour/HTaylor5.lean:519:lemma cancelOnly_spec {p n : Nat}
BaoFour/HTaylor5.lean:653:lemma cancelAndShift_spec {p n : Nat}
BaoFour/HTaylor5.lean:677:lemma sumSlots_spec : ∀ (k x : Nat),
BaoFour/HTaylor5.lean:796:lemma slotIdx_decode {e0 e1 e2 e3 : Nat} (h0 : e0 < 8) (h1 : e1 < 8) (h2 : e2 < 8) (h3 : e3 < 8) :
BaoFour/HTaylor5.lean:824:lemma slot_reconstruct {s : Nat} (hs : s < N_SLOTS) :
BaoFour/HTaylor5.lean:838:lemma mem_slotList_iff {d s : Nat} (hd : d ≤ 7) : s ∈ slotList d ↔ validSlot d s := by
BaoFour/HTaylor5.lean:854:lemma validSlot_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
BaoFour/HTaylor5.lean:879:lemma monom_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
BaoFour/HTaylor5.lean:890:lemma abs_le_normInf (x : Fin 5 → ℝ) (i : Fin 5) : |x i| ≤ normInf x :=
BaoFour/HTaylor5.lean:893:lemma normInf_nonneg (x : Fin 5 → ℝ) : 0 ≤ normInf x :=
BaoFour/HTaylor5.lean:896:lemma normInf_le_iff {x : Fin 5 → ℝ} {r : ℝ} :
BaoFour/HTaylor5.lean:902:lemma normInf_pos_of_ne_zero {x : Fin 5 → ℝ} (hx : ∃ i, x i ≠ 0) : 0 < normInf x := by
BaoFour/HTaylor5.lean:906:lemma abs_monom_le {d s : Nat} (hs : validSlot d s) (x : Fin 5 → ℝ) :
BaoFour/HTaylor5.lean:942:lemma card_validSlot_le (d : Fin 8) :
BaoFour/HTaylor5.lean:985:lemma Deg8.get_add (a b : Deg8) (d : Fin 8) : (a.add b).get d = a.get d + b.get d := by
BaoFour/HTaylor5.lean:988:lemma Deg8.get_scaleNat (k : Nat) (a : Deg8) (d : Fin 8) :
BaoFour/HTaylor5.lean:992:lemma Deg8.allLe_iff {a : Deg8} {lim : Nat} :
BaoFour/HTaylor5.lean:1051:lemma HPoly5.Valid.slot_pos_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
BaoFour/HTaylor5.lean:1062:lemma HPoly5.Valid.slot_neg_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
BaoFour/HTaylor5.lean:1092:lemma mulCeilS_spec (a b : Nat) :
BaoFour/HTaylor5.lean:1108:lemma divCeil_spec {a b : Nat} (hb : 0 < b) :
BaoFour/HTaylor5.lean:1120:lemma rPowS_spec {r : Nat} {r_real : ℝ} (h0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL) :
BaoFour/HTaylor5.lean:1134:lemma lt_of_slot_eq_zero_ge {x : Nat} (hx : x < 2 ^ ((2 * N_SLOTS) * W))
BaoFour/HTaylor5.lean:1193:lemma mulNat_homog_spec {d1 d2 x y : Nat} (hd : d1 + d2 ≤ 7)
BaoFour/HTaylor5.lean:1228:lemma mulPair_spec {d1 d2 ap an bp bn m1 m2 : Nat} (hd : d1 + d2 ≤ 7)
BaoFour/HTaylor5.lean:1323:lemma addPair_spec {d p1 n1 p2 n2 L1 L2 : Nat}
BaoFour/HTaylor5.lean:1377:lemma cancelAndShift_real_err {p n : Nat}
BaoFour/HTaylor5.lean:1476:lemma SoundWith.sum_abs_a_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:1527:lemma SoundWith.abs_deg_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:1552:lemma SoundWith.abs_poly_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:1611:lemma Sound.evalBound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:1829:lemma const_sound {cPos cNeg rad0 r : Nat} {r_real c : ℝ}
BaoFour/HTaylor5.lean:1913:lemma constInt_sound (k : Int) {r : Nat} {r_real : ℝ}
BaoFour/HTaylor5.lean:1938:lemma constRat_sound (p : Int) {q r : Nat} {r_real : ℝ}
BaoFour/HTaylor5.lean:1983:lemma unitSlot_valid (i : Fin 5) : validSlot 1 (unitSlot i) := by
BaoFour/HTaylor5.lean:1986:lemma unitSlot_lt (i : Fin 5) : unitSlot i < N_SLOTS := (unitSlot_valid i).1
BaoFour/HTaylor5.lean:1988:lemma unitSlot_inj : Function.Injective unitSlot := by
BaoFour/HTaylor5.lean:1991:lemma monom_unitSlot (i : Fin 5) (x : Fin 5 → ℝ) : monom 1 (unitSlot i) x = x i := by
BaoFour/HTaylor5.lean:1995:lemma validSlot_one_iff {s : Nat} : validSlot 1 s ↔ ∃ i : Fin 5, s = unitSlot i := by
BaoFour/HTaylor5.lean:2023:lemma var_sound (i : Fin 5) {cPos cNeg rad0 r : Nat} {r_real c : ℝ}
BaoFour/HTaylor5.lean:2147:lemma coord_sound (i : Fin 5) {r : Nat} {r_real : ℝ}
BaoFour/HTaylor5.lean:2173:lemma neg_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:2317:lemma add_sound {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:2384:lemma sub_sound {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:2438:lemma scaleNat_sound (k : Nat) {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:2527:lemma scaleInt_sound (k : Int) {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:2552:lemma shiftCeilS_spec (n : Nat) :
BaoFour/HTaylor5.lean:3396:lemma mul_sound {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3561:lemma scale_sound {cPos cNeg cRad : Nat} {t : HTaylor5} {r_real c : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3572:lemma scaleRat_sound (p : Int) {q : Nat} {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3581:lemma sq_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3591:lemma cube_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3825:lemma invOneAdd_sound {ty : HTaylor5} {r_real : ℝ} {y : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3883:lemma invNatAdd_sound {c0 : Nat} {ty : HTaylor5} {r_real : ℝ} {y : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3938:lemma SoundWith.a0_eq_zero_of_eval_zero {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:4102:lemma SoundWith.vanishes_deg01_of_quad {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:4139:lemma SoundWith.vanishes_deg01_of_hasDerivAt {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:4194:/-- Fixed-point scale `2^32` for certificate entries (`S32 * S32 = SCALE = 2^64`). -/
BaoFour/HTaylor5.lean:4200:lemma S32_eq : S32 = 2 ^ 32 := by decide
BaoFour/HTaylor5.lean:4202:lemma S32_sq_eq_SCALE : S32 * S32 = SCALE := by decide
BaoFour/HTaylor5.lean:4204:lemma S32_REAL_pos : (0 : ℝ) < S32_REAL := by
BaoFour/HTaylor5.lean:4207:lemma S32_REAL_sq : S32_REAL * S32_REAL = S_REAL := by
BaoFour/HTaylor5.lean:4238:lemma basis_valid (p : Fin 20) : validSlot (basisDeg p) (basisSlot p) := by
BaoFour/HTaylor5.lean:4241:lemma basisDeg_bounds (p : Fin 20) : 1 ≤ basisDeg p ∧ basisDeg p ≤ 2 := by
BaoFour/HTaylor5.lean:4259:lemma hMult_symm (d β : Nat) (i j : Fin 5) : hMult d β i j = hMult d β j i := by
BaoFour/HTaylor5.lean:4349:lemma slotList_nodup (d : Fin 8) : (slotList d.val).Nodup := by
BaoFour/HTaylor5.lean:4412:lemma sum_range_eq_slotList_sum {d : Fin 8} {g : Nat → ℝ}
BaoFour/HTaylor5.lean:4427:lemma euler_decomp {m : Fin 8} (hm : 2 ≤ m.val) {c : Nat → ℝ}
BaoFour/HTaylor5.lean:4579:lemma quad_form_gersh_lower {M : Fin 5 → Fin 5 → ℝ} (hsym : ∀ a b, M a b = M b a)
BaoFour/HTaylor5.lean:4653:lemma quad_form_gersh_upper {U : Fin 5 → Fin 5 → ℝ} (hnn : ∀ a b, 0 ≤ U a b)
BaoFour/HTaylor5.lean:4688:lemma quad_form_frob_upper {U : Fin 5 → Fin 5 → ℝ}
BaoFour/HTaylor5.lean:4717:lemma surjective_of_quad_pos {W A : Fin 5 → Fin 5 → ℝ}
BaoFour/HTaylor5.lean:4760:lemma Vec5.get_ofFn {α : Type} (f : Fin 5 → α) (i : Fin 5) : (Vec5.ofFn f).get i = f i := by
BaoFour/HTaylor5.lean:4772:lemma Mat5.get_ofFn {α : Type} (f : Fin 5 → Fin 5 → α) (i j : Fin 5) :
BaoFour/HTaylor5.lean:4789:lemma Mat5.get_ofSym {α : Type} {f : Fin 5 → Fin 5 → α} (hsym : ∀ i j, f i j = f j i)
BaoFour/HTaylor5.lean:4794:lemma Mat5.ofSym_symm {α : Type} (f : Fin 5 → Fin 5 → α) (i j : Fin 5) :
BaoFour/HTaylor5.lean:4803:lemma Mat5.get_addNat (A B : Mat5 Nat) (i j : Fin 5) :
BaoFour/HTaylor5.lean:4811:lemma Mat5.get_addNatSym {A B : Mat5 Nat}
BaoFour/HTaylor5.lean:4818:lemma Mat5.addNatSym_symm (A B : Mat5 Nat) (i j : Fin 5) :
BaoFour/HTaylor5.lean:4835:lemma conjWTBWSym_get (W : Fin 5 → Fin 5 → Int) {B : Mat5 Int}
BaoFour/HTaylor5.lean:4868:lemma sum5_eq {α : Type} [AddCommMonoid α] (f : Fin 5 → α) : sum5 f = ∑ i : Fin 5, f i :=
BaoFour/HTaylor5.lean:4876:lemma conjWTBW_get (W : Fin 5 → Fin 5 → Int) (B : Mat5 Int) (a b : Fin 5) :
BaoFour/HTaylor5.lean:4884:lemma conjWTBW_symm (W : Fin 5 → Fin 5 → Int) {B : Mat5 Int}
BaoFour/HTaylor5.lean:4897:lemma conjAbsWTBW_get (W : Fin 5 → Fin 5 → Int) (B : Mat5 Nat) (a b : Fin 5) :
BaoFour/HTaylor5.lean:4905:lemma conjAbsWTBW_symm (W : Fin 5 → Fin 5 → Int) {B : Mat5 Nat}
BaoFour/HTaylor5.lean:4918:lemma gershLower5_le (M : Mat5 Int) (a : Fin 5) :
BaoFour/HTaylor5.lean:4953:lemma gershUpper5_ge (U : Mat5 Nat) (a : Fin 5) :
BaoFour/HTaylor5.lean:4972:lemma frobUpper5_sq_ge (U : Mat5 Nat) :
BaoFour/HTaylor5.lean:4994:lemma specBound5_spec {U : Mat5 Nat} (hsym : ∀ a b, Mat5.get U a b = Mat5.get U b a) (w : Fin 5 → ℝ) :
BaoFour/HTaylor5.lean:5015:lemma dotList_map (cRows : List (List Int)) (f g : List Int → Int) :
BaoFour/HTaylor5.lean:5035:lemma gramGet_gramMatrix (cRows : List (List Int)) (p q : Fin 20) :
BaoFour/HTaylor5.lean:5177:lemma sosCoeff_eq_sum (cRows : List (List Int)) (m : Nat) (hm : m = 2 ∨ m = 3 ∨ m = 4) (s : Nat) :
BaoFour/HTaylor5.lean:5372:lemma sos_poly_eq_sum_sq (cRows : List (List Int)) (x : Fin 5 → ℝ) :
BaoFour/HTaylor5.lean:5483:def quadSubCoeff (cert : LocalPosCert) (s : Nat) : Int :=
BaoFour/HTaylor5.lean:5484:  (cert.cNum : Int) * quadSlotVal cert.A2 s
BaoFour/HTaylor5.lean:5486:private lemma quadSubCoeff_eq_sum (cert : LocalPosCert) (s : Nat) :
BaoFour/HTaylor5.lean:5487:    quadSubCoeff cert s =
BaoFour/HTaylor5.lean:5488:      (cert.cNum : Int) * sum5 fun i => sum5 fun j =>
BaoFour/HTaylor5.lean:5489:        if Nat.beq (Nat.add (unitSlot i) (unitSlot j)) s then cert.A2 i j else 0 := by
BaoFour/HTaylor5.lean:5494:lemma quadSubCoeff_poly_eq (cert : LocalPosCert) (x : Fin 5 → ℝ) :
BaoFour/HTaylor5.lean:5495:    (∑ s ∈ Finset.range N_SLOTS, (quadSubCoeff cert s : ℝ) / S_REAL * monom 2 s x) =
BaoFour/HTaylor5.lean:5496:    (cert.cNum : ℝ) / S32_REAL *
BaoFour/HTaylor5.lean:5497:      ∑ i : Fin 5, ∑ j : Fin 5, (cert.A2 i j : ℝ) / S32_REAL * x i * x j := by
BaoFour/HTaylor5.lean:5498:  have hpt : ∀ s, (quadSubCoeff cert s : ℝ) / S_REAL * monom 2 s x =
BaoFour/HTaylor5.lean:5501:          ((cert.cNum : ℝ) / S32_REAL) * ((cert.A2 i j : ℝ) / S32_REAL) * monom 2 s x
BaoFour/HTaylor5.lean:5528:def boxSubCoeff (cert : LocalPosCert) (betaSum : Nat) (s : Nat) : Int :=
BaoFour/HTaylor5.lean:5531:    let bk := cert.beta k
BaoFour/HTaylor5.lean:5534:    else Int.mul (bk : Int) (quadSlotVal cert.A2 (Nat.sub s u2)))
BaoFour/HTaylor5.lean:5536:private lemma boxSubCoeff_eq_sum (cert : LocalPosCert) (betaSum s : Nat) :
BaoFour/HTaylor5.lean:5537:    boxSubCoeff cert betaSum s =
BaoFour/HTaylor5.lean:5540:        (cert.beta k : Int) * sum5 fun i => sum5 fun j =>
BaoFour/HTaylor5.lean:5541:          if Nat.beq (Nat.add (Nat.mul 2 (unitSlot k)) (Nat.add (unitSlot i) (unitSlot j))) s then cert.A2 i j else 0) := by
BaoFour/HTaylor5.lean:5549:    by_cases hbk : cert.beta k = 0
BaoFour/HTaylor5.lean:5555:            if 2 * unitSlot k + (unitSlot i + unitSlot j) = s then cert.A2 i j else 0) = 0 := by
BaoFour/HTaylor5.lean:5562:        change (cert.beta k : Int) * _ = _
BaoFour/HTaylor5.lean:5563:        apply congrArg ((cert.beta k : Int) * ·)
BaoFour/HTaylor5.lean:5569:lemma boxSubCoeff_poly_eq (cert : LocalPosCert) {betaSum : Nat}
BaoFour/HTaylor5.lean:5570:    (hb : betaSum = sum5 cert.beta) (x : Fin 5 → ℝ) :
BaoFour/HTaylor5.lean:5571:    (∑ s ∈ Finset.range N_SLOTS, (boxSubCoeff cert betaSum s : ℝ) / S_REAL * monom 4 s x) =
BaoFour/HTaylor5.lean:5572:    -(∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL * (x k) ^ 2) *
BaoFour/HTaylor5.lean:5573:      (∑ i : Fin 5, ∑ j : Fin 5, (cert.A2 i j : ℝ) / S32_REAL * x i * x j) := by
BaoFour/HTaylor5.lean:5575:  · have hbk : ∀ k : Fin 5, cert.beta k = 0 := by
BaoFour/HTaylor5.lean:5578:        have := Finset.single_le_sum (f := cert.beta) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
BaoFour/HTaylor5.lean:5583:    have hpt : ∀ s, (boxSubCoeff cert betaSum s : ℝ) / S_REAL * monom 4 s x =
BaoFour/HTaylor5.lean:5586:            -((cert.beta k : ℝ) / S32_REAL) * ((cert.A2 i j : ℝ) / S32_REAL) * monom 4 s x
BaoFour/HTaylor5.lean:5620:@[inline] def subCoeff (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat) (m : Fin 8) (s : Nat) : Int :=
BaoFour/HTaylor5.lean:5622:  | 2 => sosCoeff G 2 s + quadSubCoeff cert s
BaoFour/HTaylor5.lean:5624:  | 4 => sosCoeff G 4 s + boxSubCoeff cert betaSum s
BaoFour/HTaylor5.lean:5631:lemma slotSigned_cast (t : HTaylor5) (m : Fin 8) (s : Nat) :
BaoFour/HTaylor5.lean:5652:def sliceUMid (wM : Mat5 Int) (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5657:    Int.mul (hMult d β i j : Int) (Int.sub (slotSigned t m s) (subCoeff cert G betaSum m s))
BaoFour/HTaylor5.lean:5661:lemma sliceUMid_symm (wM : Mat5 Int) (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int))
BaoFour/HTaylor5.lean:5663:    Mat5.get (sliceUMid wM t cert G betaSum m β) a b =
BaoFour/HTaylor5.lean:5664:      Mat5.get (sliceUMid wM t cert G betaSum m β) b a :=
BaoFour/HTaylor5.lean:5668:def sliceU (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5673:    (hMult d β i j : Int) * (slotSigned t m s - subCoeff cert G betaSum m s)
BaoFour/HTaylor5.lean:5674:  let cMid : Mat5 Int := conjWTBW cert.W bMid
BaoFour/HTaylor5.lean:5680:    let cRad : Mat5 Nat := conjAbsWTBW cert.W bRad
BaoFour/HTaylor5.lean:5683:lemma sliceU_symm (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5685:    Mat5.get (sliceU t cert G betaSum m β) a b = Mat5.get (sliceU t cert G betaSum m β) b a := by
BaoFour/HTaylor5.lean:5690:       subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))
BaoFour/HTaylor5.lean:5691:  have hcm := conjWTBW_symm cert.W (Mat5.ofSym_symm _) a b (B := bMid)
BaoFour/HTaylor5.lean:5695:    have hcr := conjAbsWTBW_symm cert.W (Mat5.ofSym_symm _) a b (B := bRad)
BaoFour/HTaylor5.lean:5701:def degU (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat) (m : Fin 8) : Mat5 Nat :=
BaoFour/HTaylor5.lean:5707:      let wM := Mat5.ofFn cert.W
BaoFour/HTaylor5.lean:5708:      (slotList d).foldl (fun acc β => Mat5.addNatSym acc (sliceUMid wM t cert G betaSum m β)) Mat5.zeroNat
BaoFour/HTaylor5.lean:5713:    Mat5.addNatSym uMid (conjAbsWTBW cert.W bRadSum)
BaoFour/HTaylor5.lean:5727:lemma degU_get (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5729:    Mat5.get (degU t cert G betaSum m) a b =
BaoFour/HTaylor5.lean:5730:      ((slotList (m.val - 2)).map fun β => Mat5.get (sliceU t cert G betaSum m β) a b).sum := by
BaoFour/HTaylor5.lean:5734:      Mat5.get (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β) a b =
BaoFour/HTaylor5.lean:5735:        (Mat5.get (conjWTBW cert.W (Mat5.ofSym fun i j =>
BaoFour/HTaylor5.lean:5738:             subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j))))) a b).natAbs := by
BaoFour/HTaylor5.lean:5744:         subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))
BaoFour/HTaylor5.lean:5745:    have hcm_sym : ∀ p q, (Mat5.get (conjWTBWSym (Mat5.ofFn cert.W) bMid) p q).natAbs =
BaoFour/HTaylor5.lean:5746:        (Mat5.get (conjWTBWSym (Mat5.ofFn cert.W) bMid) q p).natAbs := fun p q => by
BaoFour/HTaylor5.lean:5747:      rw [conjWTBWSym_get cert.W (Mat5.ofSym_symm _), conjWTBWSym_get cert.W (Mat5.ofSym_symm _),
BaoFour/HTaylor5.lean:5751:    change Mat5.get (Mat5.ofSym fun p q => (Mat5.get (conjWTBWSym (Mat5.ofFn cert.W) bMid) p q).natAbs) a b = _
BaoFour/HTaylor5.lean:5752:    rw [Mat5.get_ofSym hcm_sym, conjWTBWSym_get cert.W (Mat5.ofSym_symm _), conjWTBW_get]
BaoFour/HTaylor5.lean:5759:      (slotList d).foldl (fun acc β => Mat5.addNatSym acc (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β)) Mat5.zeroNat
BaoFour/HTaylor5.lean:5766:          Mat5.get (l.foldl (fun acc β => Mat5.addNatSym acc (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β)) init) p q =
BaoFour/HTaylor5.lean:5767:          Mat5.get (l.foldl (fun acc β => Mat5.addNatSym acc (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β)) init) q p := by
BaoFour/HTaylor5.lean:5774:        (Mat5.get (conjWTBW cert.W (Mat5.ofSym fun i j =>
BaoFour/HTaylor5.lean:5777:             subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j))))) a b).natAbs).sum := by
BaoFour/HTaylor5.lean:5786:      have hsub0 : ∀ s, subCoeff cert G betaSum m s = 0 := by
BaoFour/HTaylor5.lean:5791:          cert.W i a * Mat5.get (Mat5.ofSym fun i j =>
BaoFour/HTaylor5.lean:5794:               subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))) i j *
BaoFour/HTaylor5.lean:5795:          cert.W j b) = 0 := by
BaoFour/HTaylor5.lean:5800:               subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))) i j = 0 := by
BaoFour/HTaylor5.lean:5810:    else Mat5.addNatSym uMid (conjAbsWTBW cert.W (Mat5.ofSym fun i j => Nat.mul (hMultSum d i j) (t.rad.get m)))) a b = _
BaoFour/HTaylor5.lean:5819:    rw [Mat5.get_addNatSym huMid_sym (conjAbsWTBW_symm cert.W (Mat5.ofSym_symm _)), huMid_get]
BaoFour/HTaylor5.lean:5820:    have hrad_sum : Mat5.get (conjAbsWTBW cert.W (Mat5.ofSym fun i j => Nat.mul (hMultSum d i j) (t.rad.get m))) a b =
BaoFour/HTaylor5.lean:5822:          Mat5.get (conjAbsWTBW cert.W (Mat5.ofSym fun i j => Nat.mul (hMult d β i j) (t.rad.get m))) a b).sum := by
BaoFour/HTaylor5.lean:5848:      rw [hmul_right (slotList d) (fun β => (cert.W i a).natAbs * (hMult d β i j * t.rad.get m)) (cert.W j b).natAbs,
BaoFour/HTaylor5.lean:5849:          hmul_const (slotList d) (fun β => hMult d β i j * t.rad.get m) (cert.W i a).natAbs,
BaoFour/HTaylor5.lean:5863:lemma degU_symm (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5865:    Mat5.get (degU t cert G betaSum m) a b = Mat5.get (degU t cert G betaSum m) b a := by
BaoFour/HTaylor5.lean:5866:  rw [degU_get t cert G betaSum hm, degU_get t cert G betaSum hm]
BaoFour/HTaylor5.lean:5867:  congr 1; refine List.map_congr_left fun β _ => sliceU_symm t cert G betaSum m β a b
BaoFour/HTaylor5.lean:5870:def degEps (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat) (m : Fin 8) : Nat :=
BaoFour/HTaylor5.lean:5871:  let u := degU t cert G betaSum m
BaoFour/HTaylor5.lean:5881:lemma isSym5_iff {A : Fin 5 → Fin 5 → Int} :
BaoFour/HTaylor5.lean:5886:    When `checkLocalPos5 t cert = true` (and `f` vanishes to 1st order at `0`),
BaoFour/HTaylor5.lean:5888:def checkLocalPos5 (t : HTaylor5) (cert : LocalPosCert) : Bool :=
BaoFour/HTaylor5.lean:5890:  else if !isSym5 cert.A2 then false
BaoFour/HTaylor5.lean:5892:    let betaSum := sum5 cert.beta
BaoFour/HTaylor5.lean:5894:    if !Nat.blt drop cert.cNum then false
BaoFour/HTaylor5.lean:5896:      let cEff := Nat.sub cert.cNum drop
BaoFour/HTaylor5.lean:5897:      let coreA : Mat5 Int := Mat5.ofSym fun i j => (cEff : Int) * cert.A2 i j
BaoFour/HTaylor5.lean:5898:      let m0 : Mat5 Int := conjWTBW cert.W coreA
BaoFour/HTaylor5.lean:5902:        let G := gramMatrix cert.cRows
BaoFour/HTaylor5.lean:5903:        let e2 := degEps t cert G betaSum 2
BaoFour/HTaylor5.lean:5904:        let e3 := degEps t cert G betaSum 3
BaoFour/HTaylor5.lean:5905:        let e4 := degEps t cert G betaSum 4
BaoFour/HTaylor5.lean:5906:        let e5 := degEps t cert G betaSum 5
BaoFour/HTaylor5.lean:5907:        let e6 := degEps t cert G betaSum 6
BaoFour/HTaylor5.lean:5908:        let e7 := degEps t cert G betaSum 7
BaoFour/HTaylor5.lean:5909:        let gw : Mat5 Nat := Mat5.ofSym fun a b => (sum5 fun i => cert.W i a * cert.W i b).natAbs
BaoFour/HTaylor5.lean:5917:    (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5920:    let x : Fin 5 → ℝ := fun i => ∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k
BaoFour/HTaylor5.lean:5923:      (a m (β + unitSlot i + unitSlot j) - (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5925:    (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get (sliceU t cert G betaSum m β) p q : Nat) : ℝ) * |w p| * |w q|) /
BaoFour/HTaylor5.lean:5932:    (hMult d β i j : Int) * (slotSigned t m s - subCoeff cert G betaSum m s)
BaoFour/HTaylor5.lean:5937:  set cMid : Mat5 Int := conjWTBW cert.W bMid
BaoFour/HTaylor5.lean:5947:        (a m (β + unitSlot i + unitSlot j) - (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5958:            (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5964:              (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5965:            ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q) := by
BaoFour/HTaylor5.lean:5979:              (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5980:            ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q)) =
BaoFour/HTaylor5.lean:5984:              (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5985:            ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q) := by
BaoFour/HTaylor5.lean:5989:                (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5990:              ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q)) =
BaoFour/HTaylor5.lean:5994:                (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5995:              ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q) := by
BaoFour/HTaylor5.lean:6031:    have hsu : ∀ p q, Mat5.get (sliceU t cert G betaSum m β) p q = (Mat5.get cMid p q).natAbs := by
BaoFour/HTaylor5.lean:6037:    set cRad : Mat5 Nat := conjAbsWTBW cert.W bRad
BaoFour/HTaylor5.lean:6045:      have hx_abs : ∀ i : Fin 5, |x i| ≤ ∑ p : Fin 5, ((cert.W i p).natAbs : ℝ) / S32_REAL * |w p| := by
BaoFour/HTaylor5.lean:6055:            (∑ p : Fin 5, ((cert.W i p).natAbs : ℝ) / S32_REAL * |w p|) *
BaoFour/HTaylor5.lean:6056:            (∑ q : Fin 5, ((cert.W j q).natAbs : ℝ) / S32_REAL * |w q|) := by
BaoFour/HTaylor5.lean:6065:            (∑ p : Fin 5, ((cert.W i p).natAbs : ℝ) / S32_REAL * |w p|) :=
BaoFour/HTaylor5.lean:6075:            (((cert.W i p).natAbs : ℝ) / S32_REAL * |w p|) *
BaoFour/HTaylor5.lean:6076:            (((cert.W j q).natAbs : ℝ) / S32_REAL * |w q|) := by
Results truncated to 250 lines (total: 480). Use offset=250 to see more.

</details>

<details><summary>Thinking</summary>

I have enough for a status summary. The verification engine (HTaylor5) has a `checkLocalPos5` and presumably a final soundness theorem near line 7000+ ("function on [-1/16,1/16]^5 \ {0} purely via decide +kernel"). Let me quickly grep the tail for the final theorem names.

</details>

#### Tool Call: Grep (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)
<!-- call_id: tool_bZ7ohfNL8CzaRT6hOGCP8uR3 -->
```json
{
  "-n": true,
  "output_mode": "content",
  "path": "/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean",
  "pattern": "^theorem|^lemma|#eval|verify|cert",
  "type": "lean"
}
```

<details><summary>Tool Result: Grep (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)</summary>

<!-- call_id: tool_bZ7ohfNL8CzaRT6hOGCP8uR3 -->
BaoFour/HTaylor5.lean:58:lemma SCALE_eq : SCALE = 2 ^ 64 := by decide
BaoFour/HTaylor5.lean:59:lemma BASE_eq : BASE = 2 ^ W := by decide
BaoFour/HTaylor5.lean:60:lemma HALF_eq : HALF = 2 ^ W1 := by decide
BaoFour/HTaylor5.lean:61:lemma M_LIMIT_eq : M_LIMIT = 2 ^ 120 := by decide
BaoFour/HTaylor5.lean:63:lemma S_REAL_pos : (0 : ℝ) < S_REAL := by
BaoFour/HTaylor5.lean:66:lemma cast_SCALE : (SCALE : ℝ) = S_REAL := rfl
BaoFour/HTaylor5.lean:68:lemma S_REAL_eq_two_pow : S_REAL = (2 : ℝ) ^ (64 : Nat) := by
BaoFour/HTaylor5.lean:75:lemma slot_eq_div_mod (x s : Nat) : slot x s = (x / 2 ^ (s * W)) % 2 ^ W := by
BaoFour/HTaylor5.lean:78:lemma slot_lt (x s : Nat) : slot x s < 2 ^ W := by
BaoFour/HTaylor5.lean:82:lemma slot_zero (s : Nat) : slot 0 s = 0 := by
BaoFour/HTaylor5.lean:85:lemma slot_eq_zero_of_lt {x s : Nat} (hx : x < 2 ^ (s * W)) : slot x s = 0 := by
BaoFour/HTaylor5.lean:88:lemma slot_div_base (x s : Nat) : slot (x / 2 ^ W) s = slot x (s + 1) := by
BaoFour/HTaylor5.lean:92:lemma testBit_slot (x s j : Nat) :
BaoFour/HTaylor5.lean:97:lemma sum_slot_eq (n : Nat) : ∀ x : Nat, x < 2 ^ (n * W) →
BaoFour/HTaylor5.lean:122:lemma slot_sum_base_lt (n : Nat) (c : Nat → Nat) (hc : ∀ s < n, c s < 2 ^ W) :
BaoFour/HTaylor5.lean:163:lemma slot_add_of_lt {a b : Nat} (h : ∀ s, slot a s + slot b s < 2 ^ W) :
BaoFour/HTaylor5.lean:184:lemma add_lt_of_slot_add_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
BaoFour/HTaylor5.lean:205:lemma sub_lt_of_slot_le {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
BaoFour/HTaylor5.lean:231:lemma slot_land (a b s : Nat) : slot (a &&& b) s = (slot a s) &&& (slot b s) := by
BaoFour/HTaylor5.lean:237:lemma land_lt_of_left_lt {a b B : Nat} (ha : a < B) : a &&& b < B :=
BaoFour/HTaylor5.lean:241:lemma slot_mul_of_sum_lt {n a b : Nat} (ha : a < 2 ^ (n * W)) (hb : b < 2 ^ (n * W))
BaoFour/HTaylor5.lean:351:lemma repSlots_spec (k atom : Nat) (ha : atom < 2 ^ W) :
BaoFour/HTaylor5.lean:426:lemma TOP_BITS_spec :
BaoFour/HTaylor5.lean:434:lemma ALL_LO_spec :
BaoFour/HTaylor5.lean:444:lemma MASK_KEEP_spec :
BaoFour/HTaylor5.lean:460:lemma shiftSlots_spec {x : Nat} (hx : x < 2 ^ (N_SLOTS * W)) :
BaoFour/HTaylor5.lean:519:lemma cancelOnly_spec {p n : Nat}
BaoFour/HTaylor5.lean:653:lemma cancelAndShift_spec {p n : Nat}
BaoFour/HTaylor5.lean:677:lemma sumSlots_spec : ∀ (k x : Nat),
BaoFour/HTaylor5.lean:796:lemma slotIdx_decode {e0 e1 e2 e3 : Nat} (h0 : e0 < 8) (h1 : e1 < 8) (h2 : e2 < 8) (h3 : e3 < 8) :
BaoFour/HTaylor5.lean:824:lemma slot_reconstruct {s : Nat} (hs : s < N_SLOTS) :
BaoFour/HTaylor5.lean:838:lemma mem_slotList_iff {d s : Nat} (hd : d ≤ 7) : s ∈ slotList d ↔ validSlot d s := by
BaoFour/HTaylor5.lean:854:lemma validSlot_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
BaoFour/HTaylor5.lean:879:lemma monom_add {d1 d2 i j : Nat} (hd : d1 + d2 ≤ 7)
BaoFour/HTaylor5.lean:890:lemma abs_le_normInf (x : Fin 5 → ℝ) (i : Fin 5) : |x i| ≤ normInf x :=
BaoFour/HTaylor5.lean:893:lemma normInf_nonneg (x : Fin 5 → ℝ) : 0 ≤ normInf x :=
BaoFour/HTaylor5.lean:896:lemma normInf_le_iff {x : Fin 5 → ℝ} {r : ℝ} :
BaoFour/HTaylor5.lean:902:lemma normInf_pos_of_ne_zero {x : Fin 5 → ℝ} (hx : ∃ i, x i ≠ 0) : 0 < normInf x := by
BaoFour/HTaylor5.lean:906:lemma abs_monom_le {d s : Nat} (hs : validSlot d s) (x : Fin 5 → ℝ) :
BaoFour/HTaylor5.lean:942:lemma card_validSlot_le (d : Fin 8) :
BaoFour/HTaylor5.lean:985:lemma Deg8.get_add (a b : Deg8) (d : Fin 8) : (a.add b).get d = a.get d + b.get d := by
BaoFour/HTaylor5.lean:988:lemma Deg8.get_scaleNat (k : Nat) (a : Deg8) (d : Fin 8) :
BaoFour/HTaylor5.lean:992:lemma Deg8.allLe_iff {a : Deg8} {lim : Nat} :
BaoFour/HTaylor5.lean:1051:lemma HPoly5.Valid.slot_pos_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
BaoFour/HTaylor5.lean:1062:lemma HPoly5.Valid.slot_neg_lt_half {h : HPoly5} {m : Deg8} (hv : h.Valid m)
BaoFour/HTaylor5.lean:1092:lemma mulCeilS_spec (a b : Nat) :
BaoFour/HTaylor5.lean:1108:lemma divCeil_spec {a b : Nat} (hb : 0 < b) :
BaoFour/HTaylor5.lean:1120:lemma rPowS_spec {r : Nat} {r_real : ℝ} (h0 : 0 ≤ r_real) (hr : r_real ≤ (r : ℝ) / S_REAL) :
BaoFour/HTaylor5.lean:1134:lemma lt_of_slot_eq_zero_ge {x : Nat} (hx : x < 2 ^ ((2 * N_SLOTS) * W))
BaoFour/HTaylor5.lean:1193:lemma mulNat_homog_spec {d1 d2 x y : Nat} (hd : d1 + d2 ≤ 7)
BaoFour/HTaylor5.lean:1228:lemma mulPair_spec {d1 d2 ap an bp bn m1 m2 : Nat} (hd : d1 + d2 ≤ 7)
BaoFour/HTaylor5.lean:1323:lemma addPair_spec {d p1 n1 p2 n2 L1 L2 : Nat}
BaoFour/HTaylor5.lean:1377:lemma cancelAndShift_real_err {p n : Nat}
BaoFour/HTaylor5.lean:1476:lemma SoundWith.sum_abs_a_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:1527:lemma SoundWith.abs_deg_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:1552:lemma SoundWith.abs_poly_le {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:1611:lemma Sound.evalBound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:1829:lemma const_sound {cPos cNeg rad0 r : Nat} {r_real c : ℝ}
BaoFour/HTaylor5.lean:1913:lemma constInt_sound (k : Int) {r : Nat} {r_real : ℝ}
BaoFour/HTaylor5.lean:1938:lemma constRat_sound (p : Int) {q r : Nat} {r_real : ℝ}
BaoFour/HTaylor5.lean:1983:lemma unitSlot_valid (i : Fin 5) : validSlot 1 (unitSlot i) := by
BaoFour/HTaylor5.lean:1986:lemma unitSlot_lt (i : Fin 5) : unitSlot i < N_SLOTS := (unitSlot_valid i).1
BaoFour/HTaylor5.lean:1988:lemma unitSlot_inj : Function.Injective unitSlot := by
BaoFour/HTaylor5.lean:1991:lemma monom_unitSlot (i : Fin 5) (x : Fin 5 → ℝ) : monom 1 (unitSlot i) x = x i := by
BaoFour/HTaylor5.lean:1995:lemma validSlot_one_iff {s : Nat} : validSlot 1 s ↔ ∃ i : Fin 5, s = unitSlot i := by
BaoFour/HTaylor5.lean:2023:lemma var_sound (i : Fin 5) {cPos cNeg rad0 r : Nat} {r_real c : ℝ}
BaoFour/HTaylor5.lean:2147:lemma coord_sound (i : Fin 5) {r : Nat} {r_real : ℝ}
BaoFour/HTaylor5.lean:2173:lemma neg_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:2317:lemma add_sound {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:2384:lemma sub_sound {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:2438:lemma scaleNat_sound (k : Nat) {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:2527:lemma scaleInt_sound (k : Int) {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:2552:lemma shiftCeilS_spec (n : Nat) :
BaoFour/HTaylor5.lean:3396:lemma mul_sound {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3561:lemma scale_sound {cPos cNeg cRad : Nat} {t : HTaylor5} {r_real c : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3572:lemma scaleRat_sound (p : Int) {q : Nat} {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3581:lemma sq_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3591:lemma cube_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3825:lemma invOneAdd_sound {ty : HTaylor5} {r_real : ℝ} {y : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3883:lemma invNatAdd_sound {c0 : Nat} {ty : HTaylor5} {r_real : ℝ} {y : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:3938:lemma SoundWith.a0_eq_zero_of_eval_zero {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:4102:lemma SoundWith.vanishes_deg01_of_quad {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:4139:lemma SoundWith.vanishes_deg01_of_hasDerivAt {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
BaoFour/HTaylor5.lean:4194:/-- Fixed-point scale `2^32` for certificate entries (`S32 * S32 = SCALE = 2^64`). -/
BaoFour/HTaylor5.lean:4200:lemma S32_eq : S32 = 2 ^ 32 := by decide
BaoFour/HTaylor5.lean:4202:lemma S32_sq_eq_SCALE : S32 * S32 = SCALE := by decide
BaoFour/HTaylor5.lean:4204:lemma S32_REAL_pos : (0 : ℝ) < S32_REAL := by
BaoFour/HTaylor5.lean:4207:lemma S32_REAL_sq : S32_REAL * S32_REAL = S_REAL := by
BaoFour/HTaylor5.lean:4238:lemma basis_valid (p : Fin 20) : validSlot (basisDeg p) (basisSlot p) := by
BaoFour/HTaylor5.lean:4241:lemma basisDeg_bounds (p : Fin 20) : 1 ≤ basisDeg p ∧ basisDeg p ≤ 2 := by
BaoFour/HTaylor5.lean:4259:lemma hMult_symm (d β : Nat) (i j : Fin 5) : hMult d β i j = hMult d β j i := by
BaoFour/HTaylor5.lean:4349:lemma slotList_nodup (d : Fin 8) : (slotList d.val).Nodup := by
BaoFour/HTaylor5.lean:4412:lemma sum_range_eq_slotList_sum {d : Fin 8} {g : Nat → ℝ}
BaoFour/HTaylor5.lean:4427:lemma euler_decomp {m : Fin 8} (hm : 2 ≤ m.val) {c : Nat → ℝ}
BaoFour/HTaylor5.lean:4579:lemma quad_form_gersh_lower {M : Fin 5 → Fin 5 → ℝ} (hsym : ∀ a b, M a b = M b a)
BaoFour/HTaylor5.lean:4653:lemma quad_form_gersh_upper {U : Fin 5 → Fin 5 → ℝ} (hnn : ∀ a b, 0 ≤ U a b)
BaoFour/HTaylor5.lean:4688:lemma quad_form_frob_upper {U : Fin 5 → Fin 5 → ℝ}
BaoFour/HTaylor5.lean:4717:lemma surjective_of_quad_pos {W A : Fin 5 → Fin 5 → ℝ}
BaoFour/HTaylor5.lean:4760:lemma Vec5.get_ofFn {α : Type} (f : Fin 5 → α) (i : Fin 5) : (Vec5.ofFn f).get i = f i := by
BaoFour/HTaylor5.lean:4772:lemma Mat5.get_ofFn {α : Type} (f : Fin 5 → Fin 5 → α) (i j : Fin 5) :
BaoFour/HTaylor5.lean:4789:lemma Mat5.get_ofSym {α : Type} {f : Fin 5 → Fin 5 → α} (hsym : ∀ i j, f i j = f j i)
BaoFour/HTaylor5.lean:4794:lemma Mat5.ofSym_symm {α : Type} (f : Fin 5 → Fin 5 → α) (i j : Fin 5) :
BaoFour/HTaylor5.lean:4803:lemma Mat5.get_addNat (A B : Mat5 Nat) (i j : Fin 5) :
BaoFour/HTaylor5.lean:4811:lemma Mat5.get_addNatSym {A B : Mat5 Nat}
BaoFour/HTaylor5.lean:4818:lemma Mat5.addNatSym_symm (A B : Mat5 Nat) (i j : Fin 5) :
BaoFour/HTaylor5.lean:4835:lemma conjWTBWSym_get (W : Fin 5 → Fin 5 → Int) {B : Mat5 Int}
BaoFour/HTaylor5.lean:4868:lemma sum5_eq {α : Type} [AddCommMonoid α] (f : Fin 5 → α) : sum5 f = ∑ i : Fin 5, f i :=
BaoFour/HTaylor5.lean:4876:lemma conjWTBW_get (W : Fin 5 → Fin 5 → Int) (B : Mat5 Int) (a b : Fin 5) :
BaoFour/HTaylor5.lean:4884:lemma conjWTBW_symm (W : Fin 5 → Fin 5 → Int) {B : Mat5 Int}
BaoFour/HTaylor5.lean:4897:lemma conjAbsWTBW_get (W : Fin 5 → Fin 5 → Int) (B : Mat5 Nat) (a b : Fin 5) :
BaoFour/HTaylor5.lean:4905:lemma conjAbsWTBW_symm (W : Fin 5 → Fin 5 → Int) {B : Mat5 Nat}
BaoFour/HTaylor5.lean:4918:lemma gershLower5_le (M : Mat5 Int) (a : Fin 5) :
BaoFour/HTaylor5.lean:4953:lemma gershUpper5_ge (U : Mat5 Nat) (a : Fin 5) :
BaoFour/HTaylor5.lean:4972:lemma frobUpper5_sq_ge (U : Mat5 Nat) :
BaoFour/HTaylor5.lean:4994:lemma specBound5_spec {U : Mat5 Nat} (hsym : ∀ a b, Mat5.get U a b = Mat5.get U b a) (w : Fin 5 → ℝ) :
BaoFour/HTaylor5.lean:5015:lemma dotList_map (cRows : List (List Int)) (f g : List Int → Int) :
BaoFour/HTaylor5.lean:5035:lemma gramGet_gramMatrix (cRows : List (List Int)) (p q : Fin 20) :
BaoFour/HTaylor5.lean:5177:lemma sosCoeff_eq_sum (cRows : List (List Int)) (m : Nat) (hm : m = 2 ∨ m = 3 ∨ m = 4) (s : Nat) :
BaoFour/HTaylor5.lean:5372:lemma sos_poly_eq_sum_sq (cRows : List (List Int)) (x : Fin 5 → ℝ) :
BaoFour/HTaylor5.lean:5483:def quadSubCoeff (cert : LocalPosCert) (s : Nat) : Int :=
BaoFour/HTaylor5.lean:5484:  (cert.cNum : Int) * quadSlotVal cert.A2 s
BaoFour/HTaylor5.lean:5486:private lemma quadSubCoeff_eq_sum (cert : LocalPosCert) (s : Nat) :
BaoFour/HTaylor5.lean:5487:    quadSubCoeff cert s =
BaoFour/HTaylor5.lean:5488:      (cert.cNum : Int) * sum5 fun i => sum5 fun j =>
BaoFour/HTaylor5.lean:5489:        if Nat.beq (Nat.add (unitSlot i) (unitSlot j)) s then cert.A2 i j else 0 := by
BaoFour/HTaylor5.lean:5494:lemma quadSubCoeff_poly_eq (cert : LocalPosCert) (x : Fin 5 → ℝ) :
BaoFour/HTaylor5.lean:5495:    (∑ s ∈ Finset.range N_SLOTS, (quadSubCoeff cert s : ℝ) / S_REAL * monom 2 s x) =
BaoFour/HTaylor5.lean:5496:    (cert.cNum : ℝ) / S32_REAL *
BaoFour/HTaylor5.lean:5497:      ∑ i : Fin 5, ∑ j : Fin 5, (cert.A2 i j : ℝ) / S32_REAL * x i * x j := by
BaoFour/HTaylor5.lean:5498:  have hpt : ∀ s, (quadSubCoeff cert s : ℝ) / S_REAL * monom 2 s x =
BaoFour/HTaylor5.lean:5501:          ((cert.cNum : ℝ) / S32_REAL) * ((cert.A2 i j : ℝ) / S32_REAL) * monom 2 s x
BaoFour/HTaylor5.lean:5528:def boxSubCoeff (cert : LocalPosCert) (betaSum : Nat) (s : Nat) : Int :=
BaoFour/HTaylor5.lean:5531:    let bk := cert.beta k
BaoFour/HTaylor5.lean:5534:    else Int.mul (bk : Int) (quadSlotVal cert.A2 (Nat.sub s u2)))
BaoFour/HTaylor5.lean:5536:private lemma boxSubCoeff_eq_sum (cert : LocalPosCert) (betaSum s : Nat) :
BaoFour/HTaylor5.lean:5537:    boxSubCoeff cert betaSum s =
BaoFour/HTaylor5.lean:5540:        (cert.beta k : Int) * sum5 fun i => sum5 fun j =>
BaoFour/HTaylor5.lean:5541:          if Nat.beq (Nat.add (Nat.mul 2 (unitSlot k)) (Nat.add (unitSlot i) (unitSlot j))) s then cert.A2 i j else 0) := by
BaoFour/HTaylor5.lean:5549:    by_cases hbk : cert.beta k = 0
BaoFour/HTaylor5.lean:5555:            if 2 * unitSlot k + (unitSlot i + unitSlot j) = s then cert.A2 i j else 0) = 0 := by
BaoFour/HTaylor5.lean:5562:        change (cert.beta k : Int) * _ = _
BaoFour/HTaylor5.lean:5563:        apply congrArg ((cert.beta k : Int) * ·)
BaoFour/HTaylor5.lean:5569:lemma boxSubCoeff_poly_eq (cert : LocalPosCert) {betaSum : Nat}
BaoFour/HTaylor5.lean:5570:    (hb : betaSum = sum5 cert.beta) (x : Fin 5 → ℝ) :
BaoFour/HTaylor5.lean:5571:    (∑ s ∈ Finset.range N_SLOTS, (boxSubCoeff cert betaSum s : ℝ) / S_REAL * monom 4 s x) =
BaoFour/HTaylor5.lean:5572:    -(∑ k : Fin 5, (cert.beta k : ℝ) / S32_REAL * (x k) ^ 2) *
BaoFour/HTaylor5.lean:5573:      (∑ i : Fin 5, ∑ j : Fin 5, (cert.A2 i j : ℝ) / S32_REAL * x i * x j) := by
BaoFour/HTaylor5.lean:5575:  · have hbk : ∀ k : Fin 5, cert.beta k = 0 := by
BaoFour/HTaylor5.lean:5578:        have := Finset.single_le_sum (f := cert.beta) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
BaoFour/HTaylor5.lean:5583:    have hpt : ∀ s, (boxSubCoeff cert betaSum s : ℝ) / S_REAL * monom 4 s x =
BaoFour/HTaylor5.lean:5586:            -((cert.beta k : ℝ) / S32_REAL) * ((cert.A2 i j : ℝ) / S32_REAL) * monom 4 s x
BaoFour/HTaylor5.lean:5620:@[inline] def subCoeff (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat) (m : Fin 8) (s : Nat) : Int :=
BaoFour/HTaylor5.lean:5622:  | 2 => sosCoeff G 2 s + quadSubCoeff cert s
BaoFour/HTaylor5.lean:5624:  | 4 => sosCoeff G 4 s + boxSubCoeff cert betaSum s
BaoFour/HTaylor5.lean:5631:lemma slotSigned_cast (t : HTaylor5) (m : Fin 8) (s : Nat) :
BaoFour/HTaylor5.lean:5652:def sliceUMid (wM : Mat5 Int) (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5657:    Int.mul (hMult d β i j : Int) (Int.sub (slotSigned t m s) (subCoeff cert G betaSum m s))
BaoFour/HTaylor5.lean:5661:lemma sliceUMid_symm (wM : Mat5 Int) (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int))
BaoFour/HTaylor5.lean:5663:    Mat5.get (sliceUMid wM t cert G betaSum m β) a b =
BaoFour/HTaylor5.lean:5664:      Mat5.get (sliceUMid wM t cert G betaSum m β) b a :=
BaoFour/HTaylor5.lean:5668:def sliceU (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5673:    (hMult d β i j : Int) * (slotSigned t m s - subCoeff cert G betaSum m s)
BaoFour/HTaylor5.lean:5674:  let cMid : Mat5 Int := conjWTBW cert.W bMid
BaoFour/HTaylor5.lean:5680:    let cRad : Mat5 Nat := conjAbsWTBW cert.W bRad
BaoFour/HTaylor5.lean:5683:lemma sliceU_symm (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5685:    Mat5.get (sliceU t cert G betaSum m β) a b = Mat5.get (sliceU t cert G betaSum m β) b a := by
BaoFour/HTaylor5.lean:5690:       subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))
BaoFour/HTaylor5.lean:5691:  have hcm := conjWTBW_symm cert.W (Mat5.ofSym_symm _) a b (B := bMid)
BaoFour/HTaylor5.lean:5695:    have hcr := conjAbsWTBW_symm cert.W (Mat5.ofSym_symm _) a b (B := bRad)
BaoFour/HTaylor5.lean:5701:def degU (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat) (m : Fin 8) : Mat5 Nat :=
BaoFour/HTaylor5.lean:5707:      let wM := Mat5.ofFn cert.W
BaoFour/HTaylor5.lean:5708:      (slotList d).foldl (fun acc β => Mat5.addNatSym acc (sliceUMid wM t cert G betaSum m β)) Mat5.zeroNat
BaoFour/HTaylor5.lean:5713:    Mat5.addNatSym uMid (conjAbsWTBW cert.W bRadSum)
BaoFour/HTaylor5.lean:5727:lemma degU_get (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5729:    Mat5.get (degU t cert G betaSum m) a b =
BaoFour/HTaylor5.lean:5730:      ((slotList (m.val - 2)).map fun β => Mat5.get (sliceU t cert G betaSum m β) a b).sum := by
BaoFour/HTaylor5.lean:5734:      Mat5.get (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β) a b =
BaoFour/HTaylor5.lean:5735:        (Mat5.get (conjWTBW cert.W (Mat5.ofSym fun i j =>
BaoFour/HTaylor5.lean:5738:             subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j))))) a b).natAbs := by
BaoFour/HTaylor5.lean:5744:         subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))
BaoFour/HTaylor5.lean:5745:    have hcm_sym : ∀ p q, (Mat5.get (conjWTBWSym (Mat5.ofFn cert.W) bMid) p q).natAbs =
BaoFour/HTaylor5.lean:5746:        (Mat5.get (conjWTBWSym (Mat5.ofFn cert.W) bMid) q p).natAbs := fun p q => by
BaoFour/HTaylor5.lean:5747:      rw [conjWTBWSym_get cert.W (Mat5.ofSym_symm _), conjWTBWSym_get cert.W (Mat5.ofSym_symm _),
BaoFour/HTaylor5.lean:5751:    change Mat5.get (Mat5.ofSym fun p q => (Mat5.get (conjWTBWSym (Mat5.ofFn cert.W) bMid) p q).natAbs) a b = _
BaoFour/HTaylor5.lean:5752:    rw [Mat5.get_ofSym hcm_sym, conjWTBWSym_get cert.W (Mat5.ofSym_symm _), conjWTBW_get]
BaoFour/HTaylor5.lean:5759:      (slotList d).foldl (fun acc β => Mat5.addNatSym acc (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β)) Mat5.zeroNat
BaoFour/HTaylor5.lean:5766:          Mat5.get (l.foldl (fun acc β => Mat5.addNatSym acc (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β)) init) p q =
BaoFour/HTaylor5.lean:5767:          Mat5.get (l.foldl (fun acc β => Mat5.addNatSym acc (sliceUMid (Mat5.ofFn cert.W) t cert G betaSum m β)) init) q p := by
BaoFour/HTaylor5.lean:5774:        (Mat5.get (conjWTBW cert.W (Mat5.ofSym fun i j =>
BaoFour/HTaylor5.lean:5777:             subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j))))) a b).natAbs).sum := by
BaoFour/HTaylor5.lean:5786:      have hsub0 : ∀ s, subCoeff cert G betaSum m s = 0 := by
BaoFour/HTaylor5.lean:5791:          cert.W i a * Mat5.get (Mat5.ofSym fun i j =>
BaoFour/HTaylor5.lean:5794:               subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))) i j *
BaoFour/HTaylor5.lean:5795:          cert.W j b) = 0 := by
BaoFour/HTaylor5.lean:5800:               subCoeff cert G betaSum m (Nat.add (Nat.add β (unitSlot i)) (unitSlot j)))) i j = 0 := by
BaoFour/HTaylor5.lean:5810:    else Mat5.addNatSym uMid (conjAbsWTBW cert.W (Mat5.ofSym fun i j => Nat.mul (hMultSum d i j) (t.rad.get m)))) a b = _
BaoFour/HTaylor5.lean:5819:    rw [Mat5.get_addNatSym huMid_sym (conjAbsWTBW_symm cert.W (Mat5.ofSym_symm _)), huMid_get]
BaoFour/HTaylor5.lean:5820:    have hrad_sum : Mat5.get (conjAbsWTBW cert.W (Mat5.ofSym fun i j => Nat.mul (hMultSum d i j) (t.rad.get m))) a b =
BaoFour/HTaylor5.lean:5822:          Mat5.get (conjAbsWTBW cert.W (Mat5.ofSym fun i j => Nat.mul (hMult d β i j) (t.rad.get m))) a b).sum := by
BaoFour/HTaylor5.lean:5848:      rw [hmul_right (slotList d) (fun β => (cert.W i a).natAbs * (hMult d β i j * t.rad.get m)) (cert.W j b).natAbs,
BaoFour/HTaylor5.lean:5849:          hmul_const (slotList d) (fun β => hMult d β i j * t.rad.get m) (cert.W i a).natAbs,
BaoFour/HTaylor5.lean:5863:lemma degU_symm (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5865:    Mat5.get (degU t cert G betaSum m) a b = Mat5.get (degU t cert G betaSum m) b a := by
BaoFour/HTaylor5.lean:5866:  rw [degU_get t cert G betaSum hm, degU_get t cert G betaSum hm]
BaoFour/HTaylor5.lean:5867:  congr 1; refine List.map_congr_left fun β _ => sliceU_symm t cert G betaSum m β a b
BaoFour/HTaylor5.lean:5870:def degEps (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat) (m : Fin 8) : Nat :=
BaoFour/HTaylor5.lean:5871:  let u := degU t cert G betaSum m
BaoFour/HTaylor5.lean:5881:lemma isSym5_iff {A : Fin 5 → Fin 5 → Int} :
BaoFour/HTaylor5.lean:5886:    When `checkLocalPos5 t cert = true` (and `f` vanishes to 1st order at `0`),
BaoFour/HTaylor5.lean:5888:def checkLocalPos5 (t : HTaylor5) (cert : LocalPosCert) : Bool :=
BaoFour/HTaylor5.lean:5890:  else if !isSym5 cert.A2 then false
BaoFour/HTaylor5.lean:5892:    let betaSum := sum5 cert.beta
BaoFour/HTaylor5.lean:5894:    if !Nat.blt drop cert.cNum then false
BaoFour/HTaylor5.lean:5896:      let cEff := Nat.sub cert.cNum drop
BaoFour/HTaylor5.lean:5897:      let coreA : Mat5 Int := Mat5.ofSym fun i j => (cEff : Int) * cert.A2 i j
BaoFour/HTaylor5.lean:5898:      let m0 : Mat5 Int := conjWTBW cert.W coreA
BaoFour/HTaylor5.lean:5902:        let G := gramMatrix cert.cRows
BaoFour/HTaylor5.lean:5903:        let e2 := degEps t cert G betaSum 2
BaoFour/HTaylor5.lean:5904:        let e3 := degEps t cert G betaSum 3
BaoFour/HTaylor5.lean:5905:        let e4 := degEps t cert G betaSum 4
BaoFour/HTaylor5.lean:5906:        let e5 := degEps t cert G betaSum 5
BaoFour/HTaylor5.lean:5907:        let e6 := degEps t cert G betaSum 6
BaoFour/HTaylor5.lean:5908:        let e7 := degEps t cert G betaSum 7
BaoFour/HTaylor5.lean:5909:        let gw : Mat5 Nat := Mat5.ofSym fun a b => (sum5 fun i => cert.W i a * cert.W i b).natAbs
BaoFour/HTaylor5.lean:5917:    (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
BaoFour/HTaylor5.lean:5920:    let x : Fin 5 → ℝ := fun i => ∑ k : Fin 5, (cert.W i k : ℝ) / S32_REAL * w k
BaoFour/HTaylor5.lean:5923:      (a m (β + unitSlot i + unitSlot j) - (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5925:    (∑ p : Fin 5, ∑ q : Fin 5, ((Mat5.get (sliceU t cert G betaSum m β) p q : Nat) : ℝ) * |w p| * |w q|) /
BaoFour/HTaylor5.lean:5932:    (hMult d β i j : Int) * (slotSigned t m s - subCoeff cert G betaSum m s)
BaoFour/HTaylor5.lean:5937:  set cMid : Mat5 Int := conjWTBW cert.W bMid
BaoFour/HTaylor5.lean:5947:        (a m (β + unitSlot i + unitSlot j) - (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5958:            (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5964:              (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5965:            ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q) := by
BaoFour/HTaylor5.lean:5979:              (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5980:            ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q)) =
BaoFour/HTaylor5.lean:5984:              (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5985:            ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q) := by
BaoFour/HTaylor5.lean:5989:                (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5990:              ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q)) =
BaoFour/HTaylor5.lean:5994:                (subCoeff cert G betaSum m (β + unitSlot i + unitSlot j) : ℝ) / S_REAL) *
BaoFour/HTaylor5.lean:5995:              ((cert.W i p : ℝ) / S32_REAL * w p) * ((cert.W j q : ℝ) / S32_REAL * w q) := by
BaoFour/HTaylor5.lean:6031:    have hsu : ∀ p q, Mat5.get (sliceU t cert G betaSum m β) p q = (Mat5.get cMid p q).natAbs := by
BaoFour/HTaylor5.lean:6037:    set cRad : Mat5 Nat := conjAbsWTBW cert.W bRad
BaoFour/HTaylor5.lean:6045:      have hx_abs : ∀ i : Fin 5, |x i| ≤ ∑ p : Fin 5, ((cert.W i p).natAbs : ℝ) / S32_REAL * |w p| := by
BaoFour/HTaylor5.lean:6055:            (∑ p : Fin 5, ((cert.W i p).natAbs : ℝ) / S32_REAL * |w p|) *
BaoFour/HTaylor5.lean:6056:            (∑ q : Fin 5, ((cert.W j q).natAbs : ℝ) / S32_REAL * |w q|) := by
BaoFour/HTaylor5.lean:6065:            (∑ p : Fin 5, ((cert.W i p).natAbs : ℝ) / S32_REAL * |w p|) :=
BaoFour/HTaylor5.lean:6075:            (((cert.W i p).natAbs : ℝ) / S32_REAL * |w p|) *
BaoFour/HTaylor5.lean:6076:            (((cert.W j q).natAbs : ℝ) / S32_REAL * |w q|) := by
Results truncated to 250 lines (total: 480). Use offset=250 to see more.

</details>

<details><summary>Thinking</summary>

The grep output keeps getting truncated at 250 lines. Let me get the tail (offset=250) to see the final theorems (lines 6076-7136).

</details>

#### Tool Call: Grep (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)
<!-- call_id: tool_FBAUxncAN1PlQdOsRJzKk2N4 -->
```json
{
  "-n": true,
  "offset": 250,
  "output_mode": "content",
  "path": "/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean",
  "pattern": "^theorem|^lemma|^def check|^def localCert|^#eval",
  "type": "lean"
}
```

<details><summary>Tool Result: Grep (`/home/ame/文档/ChatGPT/math/BaoFour/HTaylor5.lean`)</summary>

<!-- call_id: tool_FBAUxncAN1PlQdOsRJzKk2N4 -->
No non-sensitive matches found

</details>

#### Tool Call: Bash (`grep -n '^theorem\|^lemma\|^/--\|checkLocalPos5_spec\|localB…`)
<!-- call_id: tool_HlBPAvbvbPE4pg8rrOJm3IBc -->
```json
{
  "command": "grep -n '^theorem\\|^lemma\\|^/--\\|checkLocalPos5_spec\\|localBound' BaoFour/HTaylor5.lean | sed -n '230,480p'"
}
```

<details><summary>Tool Result: Bash (`grep -n '^theorem\|^lemma\|^/--\|checkLocalPos5_spec\|localB…`)</summary>

<!-- call_id: tool_HlBPAvbvbPE4pg8rrOJm3IBc -->
4953:lemma gershUpper5_ge (U : Mat5 Nat) (a : Fin 5) :
4966:/-- Ceiling Frobenius norm `⌈‖U‖_F⌉` on `Mat5 Nat` (pure integer `Nat.sqrt`, zero `Real.sqrt`!). -/
4972:lemma frobUpper5_sq_ge (U : Mat5 Nat) :
4990:/-- Tight spectral upper bound `min(Gershgorin, ⌈Frobenius⌉)` on a symmetric `Mat5 Nat`. -/
4994:lemma specBound5_spec {U : Mat5 Nat} (hsym : ∀ a b, Mat5.get U a b = Mat5.get U b a) (w : Fin 5 → ℝ) :
5005:/-- Safe index into a 20-element SOS row. -/
5009:/-- Dot product of two integer lists. -/
5015:lemma dotList_map (cRows : List (List Int)) (f g : List Int → Int) :
5021:/-- Precomputed 20×20 Gram matrix `C^T C` stored as 20 rows of 20 exact `Int`s (scale `2^64`). -/
5035:lemma gramGet_gramMatrix (cRows : List (List Int)) (p q : Fin 20) :
5065:/-- O(1) inverse lookup of a degree-2 SOS basis index `q ∈ {5..19}` from its Kronecker slot. -/
5120:/-- Fast degree-`m` SOS monomial coefficient from precomputed `G = gramMatrix cRows` (scale `2^64`).
5177:lemma sosCoeff_eq_sum (cRows : List (List Int)) (m : Nat) (hm : m = 2 ∨ m = 3 ∨ m = 4) (s : Nat) :
5370:/-- Exact algebraic identity: the degree-2,3,4 polynomial with coefficients `sosCoeff (gramMatrix cRows)`
5372:lemma sos_poly_eq_sum_sq (cRows : List (List Int)) (x : Fin 5 → ℝ) :
5449:/-- O(1) lookup of `∑_{i, j : Fin 5, unitSlot i + unitSlot j = t} A2 i j`. -/
5482:/-- Quadratic core subtraction `c * (x^T A2 x)` monomial coefficient at degree 2, slot `s` (scale `2^64`). -/
5494:lemma quadSubCoeff_poly_eq (cert : LocalPosCert) (x : Fin 5 → ℝ) :
5526:/-- Box-quartic subtraction `- (∑_k β_k x_k^2) (x^T A2 x)` coefficient at degree 4, slot `s` (scale `2^64`).
5569:lemma boxSubCoeff_poly_eq (cert : LocalPosCert) {betaSum : Nat}
5619:/-- Combined degree-`m` subtracted polynomial coefficient (scale `2^64`). -/
5627:/-- Extract signed integer midpoint `slot(pos) - slot(neg)` at degree `m`, slot `s` (scale `2^64`). -/
5631:lemma slotSigned_cast (t : HTaylor5) (m : Fin 8) (s : Nat) :
5635:/-- Exact closed-form sum `∑_{β ∈ slotList d} hMult d β i j = (1 + δ_{ij}) * C(d + 6, 6)` for `d ≤ 5`. -/
5651:/-- Fast midpoint-only whitened slice `|W^T B_β W|` using pre-unboxed `wM` and 15-entry symmetry. -/
5661:lemma sliceUMid_symm (wM : Mat5 Int) (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int))
5667:/-- Build the whitened residual bound matrix `U_β` for a single degree-`(m-2)` slice `β` (scale `2^128`). -/
5683:lemma sliceU_symm (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
5698:/-- Fast degree-`m` accumulated whitened residual matrix `U_m` (scale `2^128`):
5727:lemma degU_get (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
5863:lemma degU_symm (t : HTaylor5) (cert : LocalPosCert) (G : List (List Int)) (betaSum : Nat)
5869:/-- Degree-`m` perturbation bound `eps_m` in scale `2^128` (`m ∈ {2..7}`). -/
5877:/-- Check that a 5×5 `Int` function is symmetric. -/
5881:lemma isSym5_iff {A : Fin 5 → Fin 5 → Int} :
5885:/-- Decidable pure-kernel 20×20 weighted-box SOS + Gershgorin/Frobenius local positivity verifier!
6419:/-- Main verified local positivity theorem: if `t` rigorously encloses `f` on `[-r, r]^5`,
6422:theorem checkLocalPos5_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6756:/-- Convenience wrapper for `checkLocalPos5_sound` using quadratic vanishing along the 5 axes. -/
6757:theorem checkLocalPos5_sound_of_quad {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6767:/-- Convenience wrapper for `checkLocalPos5_sound` using zero partial derivatives at `0`. -/
6768:theorem checkLocalPos5_sound_of_hasDerivAt {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6785:lemma ok_of_checkLocalPos5 {t : HTaylor5} {cert : LocalPosCert}
6792:lemma ok_of_add_left {t u : HTaylor5} (h : (add t u).ok = true) : t.ok = true :=
6795:lemma ok_of_add_right {t u : HTaylor5} (h : (add t u).ok = true) : u.ok = true :=
6798:lemma ok_of_neg {t : HTaylor5} (h : (neg t).ok = true) : t.ok = true := h
6800:lemma ok_of_sub_left {t u : HTaylor5} (h : (sub t u).ok = true) : t.ok = true :=
6803:lemma ok_of_sub_right {t u : HTaylor5} (h : (sub t u).ok = true) : u.ok = true :=
6806:lemma ok_of_mul_left {t u : HTaylor5} (h : (mul t u).ok = true) : t.ok = true :=
6809:lemma ok_of_mul_right {t u : HTaylor5} (h : (mul t u).ok = true) : u.ok = true :=
6812:lemma ok_of_sq {t : HTaylor5} (h : (sq t).ok = true) : t.ok = true :=
6815:lemma ok_of_cube {t : HTaylor5} (h : (cube t).ok = true) : t.ok = true :=
6818:lemma ok_of_scaleNat {k : Nat} (hk : k ≠ 0) {t : HTaylor5} (h : (scaleNat k t).ok = true) :
6826:lemma ok_of_scaleInt {k : Int} (hk : k ≠ 0) {t : HTaylor5} (h : (scaleInt k t).ok = true) :
6834:lemma ok_of_scale {cPos cNeg cRad : Nat} {t : HTaylor5} (h : (scale cPos cNeg cRad t).ok = true) :
6838:lemma ok_of_scaleRat {p : Int} {q : Nat} {t : HTaylor5} (h : (scaleRat p q t).ok = true) :
6842:lemma ok_of_invOneAdd {ty : HTaylor5} (h : (invOneAdd ty).ok = true) : ty.ok = true := by
6847:lemma ok_of_invNatAdd {c0 : Nat} {ty : HTaylor5} (h : (invNatAdd c0 ty).ok = true) :
6854:/-- Guarded soundness: `t.ok = true → Sound t r_real f`. Composes across arbitrary expression trees
6861:lemma of_sound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6864:lemma congr {t : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
6870:lemma const {cPos cNeg rad0 r : Nat} {r_real c : ℝ}
6876:lemma constInt (k : Int) {r : Nat} {r_real : ℝ}
6881:lemma constRat (p : Int) {q r : Nat} {r_real : ℝ}
6886:lemma var (i : Fin 5) {cPos cNeg rad0 r : Nat} {r_real c : ℝ}
6892:lemma coord (i : Fin 5) {r : Nat} {r_real : ℝ}
6897:lemma neg {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6901:lemma add {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
6906:lemma sub {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
6911:lemma scaleNat (k : Nat) {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6916:lemma scaleInt (k : Int) {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6921:lemma scale {cPos cNeg cRad : Nat} {t : HTaylor5} {r_real c : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6927:lemma scaleRat (p : Int) {q : Nat} {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6932:lemma mul {t u : HTaylor5} {r_real : ℝ} {f g : (Fin 5 → ℝ) → ℝ}
6937:lemma sq {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6942:lemma cube {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6947:lemma invOneAdd {ty : HTaylor5} {r_real : ℝ} {y : (Fin 5 → ℝ) → ℝ}
6952:lemma invNatAdd {c0 : Nat} {ty : HTaylor5} {r_real : ℝ} {y : (Fin 5 → ℝ) → ℝ}
6959:/-- One-shot local positivity from `SoundIfOk` + quadratic axis vanishing + `checkLocalPos5 = true`. -/
6960:theorem checkLocalPos5_sound_ifOk_of_quad {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
6968:/-- One-shot local positivity from `SoundIfOk` + zero partial derivatives + `checkLocalPos5 = true`. -/
6969:theorem checkLocalPos5_sound_ifOk_of_hasDerivAt {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
7042:/-- End-to-end self-test: proves strict positivity of a 5-variable rational + cubic/quartic
7044:theorem selfTest_pos :


</details>

<details><summary>Thinking</summary>

Now I have a complete picture. HTaylor5.lean ends with `selfTest_pos` — a self-test of the local positivity verifier, but the actual `hLocalT1`/`hLocalT0` certificates (concrete HTaylor5 models of the chart function) are not yet instantiated. PhiHorner header mentions "imported by both LocalT1T0Cert.lean (HTaylor5...) and Bulk5DCert*.lean (TM5Kernel/TM5SWAR)" — files that don't exist yet.

Also check whether the project currently builds — I shouldn't run a full build (expensive, ~34k lines with Mathlib; .lake exists so probably cached). I could mention that I didn't rebuild. Maybe check git log dates. There's only one commit "Initial import" plus 8 untracked files — clearly active WIP.

Let me also quickly confirm what the committed Reduction.lean chain established vs the new approach. The untracked ConjectureAssembly.lean is the newest top-level: it reduces BaoFourConjecture to four 5D chart inequalities as hypotheses. FiveDimChart provides the charts and rigidity. SOSCert6to4 proves sum_phi4_le_oct (the 6→4 SOS reduction) — that's a complete, proven piece.

Summarize in Chinese.

</details>

我梳理了一遍仓库。整体情况如下：

## 目标

形式化 Bao 四点/六点球面度猜想（`BaoFourConjecture`，见 `BaoFour/Sphericity.lean:51`）：六点配置的 meanSphericity 有正八面体上界 `16π / (5(2+√3)³)`，且等号当且仅当 `IsOctahedron`。

## 已完成（有完整证明，无 sorry）

全库搜索 `sorry`/`admit`/自定义 `axiom` 均为零（只有注释里的提及）。已证明的部分：

- **六点 → 四点的 SOS 约化**（`SOSCert6to4.lean`）：精确的 ℚ(√3) 5-平方 SOS 证书，证明了 `sum_phi4_le_oct`（∑ phi4 ≤ 6/(2+√3)³）、phi4 的 O(3) 与 S₄ 不变性、以及在 T₁/T₀ 代表点处的精确取值。
- **5D 有理球极投影坐标图**（`FiveDimChart.lean`）：`chart5S`/`chart5N` 两张图覆盖所有四点构型（模 O(3)×S₄），以及等号刚性的点积刻画。
- **顶层组装**（`ConjectureAssembly.lean`）：`baoFourConjecture_of_chart5_bounds` 把整个猜想（含等号刚性）归约为 4 个 5D 坐标图上的严格不等式。
- **验证引擎**：
  - `HTaylor5.lean`（约 7100 行）：纯内核（`decide +kernel`）5 变量 7 次 Taylor 模型 + 20×20 SOS/Gershgorin 局部正性验证器，主定理 `checkLocalPos5_sound`（`HTaylor5.lean:6422`）已证，末尾有一个 `selfTest_pos` 自检测试；
  - `TM5Kernel.lean` / `TM5SWAR.lean`：纯 Nat 定点（2^50）+ SWAR 打包的 5D 分支定界 Taylor 模型引擎，用于 bulk 区域；
  - `PhiHorner.lean`、`LocalMinorant.lean`：常数的二进制区间包络、phi4 的 Horner 形式、√t 的多项式下界等桥梁引理。

## 尚未完成

**`ConjectureAssembly.lean` 中的 4 个坐标图界目前只是假设（hypothesis），还没有被实例化证明**：

1. `hLocalT1`：T₁ 附近的局部去心邻域；
2. `hLocalT0`：T₀ 附近的局部去心邻域；
3. `hBulkS`：`InDomain5S` 中两个局部邻域之外的区域；
4. `hBulkN`：整个 `InDomain5N`。

`PhiHorner.lean` 的头注释提到计划中的 `LocalT1T0Cert.lean`（用 HTaylor5 证 1、2）和 `Bulk5DCert*.lean`（用 TM5Kernel/TM5SWAR 证 3、4），这些文件还不存在——即引擎和桥梁已就绪，但具体证书（Taylor 模型数据 + `checkLocalPos5 = true` 的计算验证）还没跑起来。

## 仓库状态

只有一个提交 `4d43652 Initial import`；上述归约链最关键的 8 个文件（`ConjectureAssembly`、`FiveDimChart`、`HTaylor5`、`TM5Kernel`、`TM5SWAR`、`SOSCert6to4`、`PhiHorner`、`LocalMinorant`）都是未跟踪的新文件，处于活跃开发中。我没有重新编译验证（全库 + Mathlib 构建耗时较长）；如果你需要，我可以跑一次 `lake build` 确认当前代码全部通过。

## Turn 2

### User

/modedl

## Turn 3

### User

我们先不证明，我的目标是：1.把BaoFour这个傻逼命名全局替换为Protect4 2.精简现有的lean代码 开工

### Assistant

<details><summary>Thinking</summary>

The user wants:
1. Globally rename `BaoFour` to `Protect4` throughout the repo.
2. Slim down the existing Lean code.

Then "/modedl" (typo, probably nothing meaningful — likely they typed something; ignore or treat as noise). They said "开工" (get to work).

Rename scope: `BaoFour` appears as:
- Directory name `BaoFour/`
- File names `BaoFour.lean` (root import file), `BaoFour/*.lean`
- Namespace `namespace BaoFour`, `BaoFour.HTaylor5` etc.
- Imports `import BaoFour.Basic` etc.
- lakefile.toml package name
- lake-manifest.json (package name references)
- scripts/check_matching_counterexample.py (probably references)
- .github/ workflows maybe

"精简现有的lean代码" (slim down existing Lean code) — that's vaguer. Renaming is clear. For slimming, I should be careful — 34k lines. Perhaps it means after renaming, simplify? Or remove dead code? This is a big ambiguous task. I could do the rename first, then ask about what "精简" means concretely? Auto mode says don't use AskUserQuestion. "Do NOT call AskUserQuestion while auto mode is active; decide and continue."

Hmm, but slimming could mean many things: removing redundant files, shortening proofs, removing unused lemmas. A safe interpretation: do the rename (mechanical, clear), then for 精简 — I should decide something reasonable. But aggressively deleting/rewriting proofs risks breaking the build. Given the goal "先不证明" (don't prove anything new), maybe 精简 means remove redundant/dead code, unify duplicate lemmas, etc.

Actually, careful: user typed "/modedl" — maybe a mistyped slash command. Then "我们先不证明" - we're not proving for now. The two goals are clear-ish. For 精简, I'll do a reasonable pass: after renaming, look for obvious redundancy? That's a huge job. Let me be pragmatic:

Step 1: global rename BaoFour → Protect4:
- git mv BaoFour/ → Protect4/
- Rename BaoFour.lean → Protect4.lean
- sed replace in all lean files: `BaoFour` → `Protect4`
- Update lakefile.toml package name, lake-manifest.json package name
- Check scripts and .github
- Rebuild to verify.

Note: identifiers like `baoFourConjecture`, `sum_phi4_le_oct`... `baoFourConjecture_of_chart5_bounds` contains `baoFour` (lowercase). User said "BaoFour这个傻逼命名全局替换为Protect4". Global replace of "BaoFour" — what about lowercase `baoFourConjecture`? "全局替换" suggests replacing the naming everywhere; I'd also replace `baoFour` → `protect4`? Hmm. The def is `BaoFourConjecture`. There's `baoFourConjecture_of_chart5_bounds`. A case-preserving replace: BaoFour→Protect4, baoFour→protect4? That seems reasonable for consistency. But maybe safer to only replace exact "BaoFour" as the user said. But then `baoFourConjecture_of_chart5_bounds` stays weird. I'd do case-preserving rename since it's the same naming. Actually let me check what lowercase variants exist.

Step 2: 精简代码 — this is subjective. Given ambiguity and scale, I think a reasonable deliverable: after rename, run build, and do a targeted simplification pass... but with 34k lines, I can't rewrite everything. Perhaps 精简 means: remove the WIP/experimental files? Like the huge verification engines? No — that would destroy their work.

Hmm. Maybe I should interpret 精简 as: simplify proof code where obviously redundant? That's risky and endless. 

Given auto mode prohibits AskUserQuestion, I must decide. I could do a moderate pass: replace the verbose, repetitive patterns? Too risky.

Alternative: maybe the user wants to slim because files are huge with repetitive boilerplate. A safer interpretation: do the rename + build check, and report that 精简 needs concrete direction, offering examples of what could be trimmed (e.g., unused lemmas via `#print axioms`? no). Actually I can find unused definitions: many `private` lemmas, or lemmas never referenced elsewhere. Deleting unreferenced lemmas is a safe-ish slimming. But Lean doesn't have easy dead-code detection; I can grep for each lemma name usage. With ~hundreds of lemmas that's heavy but scriptable.

Plan:
1. Rename everything (files, dirs, content, lakefile, manifest, scripts, github).
2. Build to verify rename.
3. Slimming: script-based detection of unused non-exported declarations? Careful: some lemmas are API (used in headers/docs). Deleting things the user may want as API is risky. 

Given "开工" and two goals, I'll do goal 1 fully, then do a conservative slimming: remove clearly dead code (unreferenced private lemmas and unused defs), verified by successful rebuild. Report what was removed.

Actually wait — also `.lake/` build artifacts contain old names but that's fine, rebuild regenerates.

Also there might be references in scripts/check_matching_counterexample.py. Check.

Let me start. First survey occurrences of BaoFour/baoFour in non-lean files.

Given the scale, maybe I should use subagents? User didn't ask for multi-agent. Do it myself.

Let me check the various file contents first.

</details>

开工。第一步先摸清 `BaoFour`（含小写变体）在哪些文件里出现，然后做全局重命名。

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && grep -rl 'BaoFour\|baoFour' …`)
<!-- call_id: tool_nkfquFpMJux2iESAjYuvwdBH -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && grep -rl 'BaoFour\\|baoFour' --exclude-dir=.lake --exclude-dir=.git . ; echo '--- 非 lean 文件中的出现：'; grep -rn 'BaoFour\\|baoFour' --include='*.toml' --include='*.py' --include='*.yml' --include='*.yaml' --include='*.json' --include='*.md' . 2>/dev/null | grep -v lake-manifest | head -30"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && grep -rl 'BaoFour\|baoFour' …`)</summary>

<!-- call_id: tool_nkfquFpMJux2iESAjYuvwdBH -->
./lake-manifest.json
./BaoFour.lean
./lakefile.toml
./BaoFour/CenterReduction.lean
./BaoFour/Continuity.lean
./BaoFour/LowVolume.lean
./BaoFour/GramChart.lean
./BaoFour/Relabeling.lean
./BaoFour/TightFramePhases.lean
./BaoFour/Covariance.lean
./BaoFour/ShapeDeficit.lean
./BaoFour/CenterGeometry.lean
./BaoFour/VolumeCut.lean
./BaoFour/LocalOctahedron.md
./BaoFour/SOSCert6to4.lean
./BaoFour/CenterBound.lean
./BaoFour/TightFrameGeometry.lean
./BaoFour/TM5Kernel.lean
./BaoFour/LocalFrame.lean
./BaoFour/LocalUniform.lean
./BaoFour/LocalMinorant.lean
./BaoFour/PhiHorner.lean
./BaoFour/RepeatedLabels.lean
./BaoFour/ScoreBounds.lean
./BaoFour/FirstVariation.lean
./BaoFour/Matching.lean
./BaoFour/HTaylor5.lean
./BaoFour/MatrixCore.lean
./BaoFour/MatchingCounterexample.lean
./BaoFour/TightFrameTheorem.lean
./BaoFour/GramScore.lean
./BaoFour/CenterTheorem.lean
./BaoFour/GlobalBound.lean
./BaoFour/TightFrameClassification.lean
./BaoFour/FaceSeparation.lean
./BaoFour/TightFrameComplement.lean
./BaoFour/GramRealization.lean
./BaoFour/TM5SWAR.lean
./BaoFour/TetrahedronBound.lean
./BaoFour/Sphericity.lean
./BaoFour/WhiteningAlgebra.lean
./BaoFour/BoxCuts.lean
./BaoFour/ProofCore.lean
./BaoFour/GlobalIdentity.lean
./BaoFour/ConjectureAssembly.lean
./BaoFour/Octahedron.lean
./BaoFour/ShortChord.lean
./BaoFour/AntipodalScore.lean
./BaoFour/OppositeEdges.lean
./BaoFour/GramVariation.lean
./BaoFour/FiveDimChart.lean
./BaoFour/AreaPolynomial.lean
./BaoFour/TightFrameBound.lean
./BaoFour/NearVolume.lean
./BaoFour/CenterAlgebra.lean
./BaoFour/Reduction.lean
./BaoFour/LocalNeighborhood.lean
./BaoFour/LocalJet.lean
--- 非 lean 文件中的出现：
./.lake/build/ir/BaoFour.setup.json:2: "package": "BaoFour",
./.lake/build/ir/BaoFour.setup.json:8: "name": "BaoFour",
./.lake/build/ir/BaoFour.setup.json:53921:  "BaoFour.WhiteningAlgebra":
./.lake/build/ir/BaoFour.setup.json:53922:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/WhiteningAlgebra.olean"]],
./.lake/build/ir/BaoFour.setup.json:53923:  "BaoFour.TightFrameTheorem":
./.lake/build/ir/BaoFour.setup.json:53924:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/TightFrameTheorem.olean"]],
./.lake/build/ir/BaoFour.setup.json:53925:  "BaoFour.TightFramePhases":
./.lake/build/ir/BaoFour.setup.json:53926:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/TightFramePhases.olean"]],
./.lake/build/ir/BaoFour.setup.json:53927:  "BaoFour.TightFrameGeometry":
./.lake/build/ir/BaoFour.setup.json:53928:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/TightFrameGeometry.olean"]],
./.lake/build/ir/BaoFour.setup.json:53929:  "BaoFour.TightFrameComplement":
./.lake/build/ir/BaoFour.setup.json:53930:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/TightFrameComplement.olean"]],
./.lake/build/ir/BaoFour.setup.json:53931:  "BaoFour.TightFrameClassification":
./.lake/build/ir/BaoFour.setup.json:53932:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/TightFrameClassification.olean"]],
./.lake/build/ir/BaoFour.setup.json:53933:  "BaoFour.TightFrameBound":
./.lake/build/ir/BaoFour.setup.json:53934:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/TightFrameBound.olean"]],
./.lake/build/ir/BaoFour.setup.json:53935:  "BaoFour.Sphericity":
./.lake/build/ir/BaoFour.setup.json:53936:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/Sphericity.olean"]],
./.lake/build/ir/BaoFour.setup.json:53937:  "BaoFour.ShapeDeficit":
./.lake/build/ir/BaoFour.setup.json:53938:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/ShapeDeficit.olean"]],
./.lake/build/ir/BaoFour.setup.json:53939:  "BaoFour.ScoreBounds":
./.lake/build/ir/BaoFour.setup.json:53940:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/ScoreBounds.olean"]],
./.lake/build/ir/BaoFour.setup.json:53941:  "BaoFour.Relabeling":
./.lake/build/ir/BaoFour.setup.json:53942:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/Relabeling.olean"]],
./.lake/build/ir/BaoFour.setup.json:53943:  "BaoFour.Reduction":
./.lake/build/ir/BaoFour.setup.json:53944:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/Reduction.olean"]],
./.lake/build/ir/BaoFour.setup.json:53945:  "BaoFour.ProofCore":
./.lake/build/ir/BaoFour.setup.json:53946:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/ProofCore.olean"]],
./.lake/build/ir/BaoFour.setup.json:53947:  "BaoFour.OppositeEdges":
./.lake/build/ir/BaoFour.setup.json:53948:  [["/home/ame/文档/ChatGPT/math/.lake/build/lib/lean/BaoFour/OppositeEdges.olean"]],


</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && grep -n 'BaoFour\|baoFour' l…`)
<!-- call_id: tool_IWhLBDoDlCeibiYhCBghhNHw -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && grep -n 'BaoFour\\|baoFour' lakefile.toml lake-manifest.json scripts/check_matching_counterexample.py BaoFour.lean .github/* 2>/dev/null | head -20; echo '--- 小写 baoFour 在 lean 中的出现：'; grep -rn 'baoFour' BaoFour/ BaoFour.lean | head; echo '--- lakefile:'; cat lakefile.toml; echo '--- LocalOctahedron.md:'; grep -n 'BaoFour' BaoFour/LocalOctahedron.md | head -5"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && grep -n 'BaoFour\|baoFour' l…`)</summary>

<!-- call_id: tool_IWhLBDoDlCeibiYhCBghhNHw -->
lakefile.toml:1:name = "BaoFour"
lakefile.toml:4:defaultTargets = ["BaoFour"]
lakefile.toml:18:name = "BaoFour"
lake-manifest.json:94: "name": "BaoFour",
BaoFour.lean:1:import BaoFour.Basic
BaoFour.lean:2:import BaoFour.ProofCore
BaoFour.lean:3:import BaoFour.MatrixCore
BaoFour.lean:4:import BaoFour.Matching
BaoFour.lean:5:import BaoFour.GlobalIdentity
BaoFour.lean:6:import BaoFour.CenterAlgebra
BaoFour.lean:7:import BaoFour.CenterReduction
BaoFour.lean:8:import BaoFour.Octahedron
BaoFour.lean:9:import BaoFour.Sphericity
BaoFour.lean:10:import BaoFour.GlobalBound
BaoFour.lean:11:import BaoFour.CenterGeometry
BaoFour.lean:12:import BaoFour.AntipodalScore
BaoFour.lean:13:import BaoFour.CenterTheorem
BaoFour.lean:14:import BaoFour.Relabeling
BaoFour.lean:15:import BaoFour.ShapeDeficit
BaoFour.lean:16:import BaoFour.MatchingCounterexample
--- 小写 baoFour 在 lean 中的出现：
BaoFour/ConjectureAssembly.lean:180:theorem baoFourConjecture_of_chart5_bounds
--- lakefile:
name = "BaoFour"
version = "0.1.0"
keywords = ["math"]
defaultTargets = ["BaoFour"]

[leanOptions]
pp.unicode.fun = true # pretty-prints `fun a ↦ b`
relaxedAutoImplicit = false
weak.linter.mathlibStandardSet = true
maxSynthPendingDepth = 3

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.36.0"

[[lean_lib]]
name = "BaoFour"
--- LocalOctahedron.md:
74:把扰动写成单位方向 $v$ 与尺度 $t$。每个 $v_0$ 的邻域里，二阶余项可写成 $t^2r(t,v)$，且 $r$ 在 $(0,v_0)$ 连续并等于零。切片单位方向集紧致，因此所有单位方向共用一个足够小的尺度区间，保证非零扰动的分值严格下降。对旋转和重新标记后的每个正八面体应用该论证，得到整个八面体构型集合的开邻域。Lean 中的定理为 `BaoFour.Local.octahedral_neighborhood` 和 `BaoFour.Local.nearMaxVolume_le`。


</details>

<details><summary>Thinking</summary>

Now do the rename. Plan:

1. `git mv BaoFour BaoFour_tmp`? Simpler: `mv BaoFour Protect4` and `git add -A` will record renames (untracked files anyway for 8 of them). Note: most files are committed, 8 are untracked.
2. `mv BaoFour.lean Protect4.lean`
3. Content replacement in all .lean files: `BaoFour` → `Protect4`, `baoFour` → `protect4` (only one occurrence: `baoFourConjecture_of_chart5_bounds`).
4. `sed` lakefile.toml: name "BaoFour" → "Protect4", defaultTargets, [[lean_lib]] name.
5. lake-manifest.json line 94 `"name": "BaoFour"` → Protect4. Actually manifest's self package entry — regenerates on build anyway, but update it too.
6. LocalOctahedron.md: `BaoFour.Local...` → `Protect4.Local...`.
7. scripts/check_matching_counterexample.py — grep showed no match there? It didn't appear in output. Let me check it separately. The grep list included it in `-l` list? The -l list included `./scripts/check_matching_counterexample.py`? Looking at the list... no, it wasn't in the -l list actually. Files list shows only lake-manifest.json, BaoFour.lean, lakefile.toml + BaoFour/*. Good.

8. .github/ — grep showed nothing.

9. .lake build artifacts: old oleans reference BaoFour module names; after rename the module names change, so a full rebuild is needed. Old artifacts for BaoFour.* would remain but unused; new ones build. That's fine, but stale `BaoFour.setup.json` etc. remain in .lake — harmless, gitignored presumably. Actually to be safe, could leave .lake alone; lake will rebuild Protect4.* from scratch since module names changed. That could take a while (Mathlib cached, so just our 34k lines — probably a few minutes).

Also check `BaoFour` occurrences with different case like `BAOFOUR`? Unlikely.

Then rebuild with `lake build` in background.

Then 精简 — after build passes. I'll plan the slimming separately.

Execute rename now.

</details>

开始重命名：目录、根文件、所有 lean 源码、lakefile、manifest、md 文档。

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && mv BaoFour Protect4 && mv Ba…`)
<!-- call_id: tool_Pt3vEbsndTJl21pNWEZfPnAq -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && mv BaoFour Protect4 && mv BaoFour.lean Protect4.lean && grep -rl 'BaoFour\\|baoFour' Protect4/ Protect4.lean lakefile.toml lake-manifest.json | while read f; do sed -i 's/BaoFour/Protect4/g; s/baoFour/protect4/g' \"$f\"; done && grep -rn 'BaoFour\\|baoFour' --exclude-dir=.lake --exclude-dir=.git . | head"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && mv BaoFour Protect4 && mv Ba…`)</summary>

<!-- call_id: tool_Pt3vEbsndTJl21pNWEZfPnAq -->
Command executed successfully.

</details>

<details><summary>Thinking</summary>

Rename complete, zero remaining occurrences (outside .lake). Now verify the sed didn't break anything weird — check `protect4` replaced correctly and `Protect4` count sanity, and look at lakefile.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && head -20 lakefile.toml && gr…`)
<!-- call_id: tool_3TM2sfkF0mEvioV3v0ZhiyhH -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && head -20 lakefile.toml && grep -c 'Protect4' Protect4/ConjectureAssembly.lean && grep -n 'protect4' Protect4/ConjectureAssembly.lean | head -3 && head -3 Protect4.lean && grep -rn 'import Protect4' Protect4/*.lean | wc -l"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && head -20 lakefile.toml && gr…`)</summary>

<!-- call_id: tool_3TM2sfkF0mEvioV3v0ZhiyhH -->
name = "Protect4"
version = "0.1.0"
keywords = ["math"]
defaultTargets = ["Protect4"]

[leanOptions]
pp.unicode.fun = true # pretty-prints `fun a ↦ b`
relaxedAutoImplicit = false
weak.linter.mathlibStandardSet = true
maxSynthPendingDepth = 3

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.36.0"

[[lean_lib]]
name = "Protect4"
11
180:theorem protect4Conjecture_of_chart5_bounds
import Protect4.Basic
import Protect4.ProofCore
import Protect4.MatrixCore
85


</details>

<details><summary>Thinking</summary>

Rename looks good. Now rebuild in background — this validates everything (module names changed so full re-elaboration of our code, Mathlib cached).

</details>

重命名落地。后台跑一次完整构建验证。

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | tail -40`)
<!-- call_id: tool_5PkJAH8wH3UHeDN0NOw1XXqK -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | tail -40",
  "description": "lake build 验证重命名",
  "run_in_background": true,
  "timeout": 3600
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | tail -40`)</summary>

<!-- call_id: tool_5PkJAH8wH3UHeDN0NOw1XXqK -->
task_id: bash-gbx8r07j
pid: 204891
description: lake build 验证重命名
status: running
automatic_notification: true
next_step: The completion arrives automatically in a later turn — do NOT wait, poll, or call TaskOutput on it; continue with your current work.
next_step: Use TaskStop only if the task must be cancelled.
human_shell_hint: The task is visible in the background-task panel.

</details>

<details><summary>Thinking</summary>

While the build runs, plan the 精简 (slimming). Let me think about what's safely trimmable.

The codebase is ~34k lines. Slimming options:

1. Dead code removal: lemmas/defs never referenced. Risky to determine by grep (Lean name resolution, `open` namespaces, dot notation). I can script: extract declared names per file, grep usage counts elsewhere. For private lemmas it's contained per-file.

2. The user said "精简现有的lean代码" — maybe they just want less verbose code. Without more direction, I should pick something concrete and defensible: remove unused declarations, and possibly collapse the verbose repetitive proof patterns? That's too invasive.

Actually, wait — maybe I shouldn't guess too hard. But auto mode forbids AskUserQuestion. Hmm, the instruction says do not call AskUserQuestion while auto mode is active; decide and continue. So I decide: conservative dead-code removal is the most useful "精简" that doesn't change provable content.

Approach for dead code detection: it's error-prone via grep. A safer automated way in Lean: there isn't a built-in dead-code linter that deletes. Lean has `--load-dynlib`... Actually Lean 4 has a linter option? There's `linter.unusedVariables` but not unused declarations.

Alternative pragmatic approach: focus on the biggest files (HTaylor5 7k lines, TM5Kernel, TM5SWAR, etc.) and look for structural redundancy... still risky.

Let me think about what gives real value: the user finds the code bloated. Common bloat in this repo: the huge `linarith [abs_add_le ...]` chains (like the 100-line triangle inequality in Sound.evalBound), repeated `have h1..h7` blocks, etc. Rewriting those into loops/`calc` with `Finset.sum` bounds would slim a lot but risks breakage — though the build verifies each change.

Hmm, but honestly, a full manual slimming of 34k lines is enormous. Realistic plan:
1. Wait for rename build to pass.
2. Dead-code analysis via script: for each declaration in each file, count references across the repo (word-boundary grep). Candidates = names referenced zero times outside their own declaration file. Then manually verify and delete in batches, rebuilding.
3. Report.

Also "private lemma" ones only used internally. Note: some theorems are "API" even if unused (like selfTest_pos, checkLocalPos5_sound...). Deleting proved theorems that are endpoints is also fine for slimming? The user wants slim code; the verification engine theorems like `checkLocalPos5_sound` will be needed later for certs. Dead-code removal should probably target only `private` declarations and non-API lemmas. This needs judgment per candidate; could be dozens. I'll list candidates first.

Also there's potential structural duplication: HTaylor5 vs TM5Kernel vs TM5SWAR are three overlapping verification engines (scale 2^64 SWAR HTaylor5; scale 2^50 TM5Kernel; SWAR TM5SWAR). TM5Kernel and TM5SWAR overlap heavily — maybe TM5Kernel is superseded by TM5SWAR? If TM5SWAR doesn't import TM5Kernel... let me check dependency graph. If TM5Kernel is entirely unused by the assembly chain, removing it could cut thousands of lines. Similarly check which files are imported by Protect4.lean root vs the new chain.

Actually the root Protect4.lean imports the committed chain; the untracked new files (HTaylor5, TM5Kernel, TM5SWAR, FiveDimChart, SOSCert6to4, PhiHorner, LocalMinorant, ConjectureAssembly) — ConjectureAssembly imports SOSCert6to4, FiveDimChart, Relabeling, Octahedron. FiveDimChart imports? Need to check. And whether anything imports TM5Kernel or TM5SWAR — if nothing, they're standalone engines awaiting certs (PhiHorner header says Bulk5DCert* will import them). Deleting them would be destroying WIP the user may want. "精简" is not "删除未完成的工作" — risky. I'll not delete whole engines; I'll flag them.

Plan for slimming:
- Compute import graph; identify files/declarations not reachable from the two roots (Protect4.lean and ConjectureAssembly).
- Dead declarations within files (unused lemmas).
- Present findings, apply safe deletions, rebuild.

Given the scale, maybe use a script to extract declaration names and count usages. Let me start by checking the build status later; meanwhile compute the import graph.

Actually — for counting usages correctly, need to handle dot-notation and namespaced references (e.g. `HTaylor5.mulCeilS_spec` used as `mulCeilS_spec` inside namespace, or `slot_land` etc.). Word-boundary grep for the short name across all files handles both. Risk: name collisions (same short name in different namespaces). Handle by checking collisions.

Let me write a Python script:
1. Parse each .lean file for declaration lines: `theorem NAME`, `lemma NAME`, `def NAME`, `structure NAME`, `inductive`, `abbrev`, `instance`, plus `private lemma NAME`.
2. For each name, grep -rw across Protect4/ + Protect4.lean, excluding its definition line(s).
3. Report names with count 0 (excluding the root file itself? no—Protect4.lean only has imports).

Names with zero external+internal references are dead (except entry points like `protect4Conjecture` def, `selfTest_pos`, things meant for future use). I'll generate the list, then eyeball before deleting.

Wait — instance declarations and `def`s used via typeclass or notation need care; `instance` names are auto-generated or rarely referenced — skip instances. Also `@[inline] def`s used in proofs are referenced. Structures' projections referenced by field name...

Let me just do it and carefully review the candidate list.

While build runs, do the import graph and script. Actually the build will occupy CPU; fine.

Also: the build task might take 10-30 min. Meanwhile I can run the analysis. Let me create the todo list first.

</details>

#### Tool Call: TodoList
<!-- call_id: tool_Wnm63PEYTEQ0xR7ECMF2cSGY -->
```json
{
  "todos": [
    {
      "status": "done",
      "title": "全局重命名 BaoFour → Protect4（文件+内容+lakefile）"
    },
    {
      "status": "in_progress",
      "title": "lake build 验证重命名"
    },
    {
      "status": "pending",
      "title": "分析导入图与未使用声明"
    },
    {
      "status": "pending",
      "title": "删除确认无引用的死代码并重建验证"
    }
  ]
}
```

<details><summary>Tool Result: TodoList</summary>

<!-- call_id: tool_Wnm63PEYTEQ0xR7ECMF2cSGY -->
Todo list updated.
Current todo list:
  [done] 全局重命名 BaoFour → Protect4（文件+内容+lakefile）
  [in_progress] lake build 验证重命名
  [pending] 分析导入图与未使用声明
  [pending] 删除确认无引用的死代码并重建验证

When "lake build 验证重命名" is finished, mark it done and set the next item in_progress; that update can go in the same response as your next tool call.

</details>

<details><summary>Thinking</summary>

Now, while build runs, analyze imports and dead code. First the import graph: which files are roots, what's reachable.

</details>

构建跑着的同时，先分析导入图，确认哪些模块处于活跃链条上。

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && grep -h '^import ' Protect4/…`)
<!-- call_id: tool_ErQpnFNAGg3kXOuepOlf5FtH -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && grep -h '^import ' Protect4/*.lean | sort | uniq -c | sort -rn | head -20; echo '=== 各新文件 import 了谁 ==='; for f in ConjectureAssembly FiveDimChart SOSCert6to4 PhiHorner LocalMinorant HTaylor5 TM5Kernel TM5SWAR; do echo \"--- $f:\"; grep '^import ' Protect4/$f.lean; done"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && grep -h '^import ' Protect4/…`)</summary>

<!-- call_id: tool_ErQpnFNAGg3kXOuepOlf5FtH -->
     10 import Mathlib
      8 import Protect4.GramScore
      6 import Protect4.Sphericity
      5 import Protect4.Octahedron
      5 import Protect4.FiveDimChart
      5 import Protect4.Continuity
      4 import Protect4.Relabeling
      3 import Protect4.ScoreBounds
      3 import Protect4.Reduction
      3 import Protect4.CenterGeometry
      2 import Protect4.TightFrameTheorem
      2 import Protect4.SOSCert6to4
      2 import Protect4.ProofCore
      2 import Protect4.NearVolume
      2 import Protect4.MatrixCore
      2 import Protect4.Matching
      2 import Protect4.LocalMinorant
      2 import Protect4.LocalJet
      2 import Protect4.GlobalBound
      2 import Protect4.FaceSeparation
=== 各新文件 import 了谁 ===
--- ConjectureAssembly:
import Protect4.SOSCert6to4
import Protect4.FiveDimChart
import Protect4.Relabeling
import Protect4.Octahedron
--- FiveDimChart:
import Protect4.GramScore
import Protect4.Octahedron
--- SOSCert6to4:
import Protect4.Sphericity
import Protect4.GramScore
import Protect4.FiveDimChart
import Protect4.Continuity
--- PhiHorner:
import Protect4.SOSCert6to4
import Protect4.FiveDimChart
--- LocalMinorant:
import Protect4.GramScore
import Protect4.ScoreBounds
--- HTaylor5:
import Mathlib
--- TM5Kernel:
import Protect4.FiveDimChart
import Protect4.LocalMinorant
--- TM5SWAR:
import Protect4.FiveDimChart
import Protect4.LocalMinorant
import Protect4.TM5Kernel


</details>

<details><summary>Thinking</summary>

Dependency structure:
- Root `Protect4.lean` imports the old committed chain (Basic, ProofCore, MatrixCore, Matching, ..., Sphericity, GlobalBound, TightFrame*, Center*, etc.)
- New chain: ConjectureAssembly → SOSCert6to4, FiveDimChart, Relabeling, Octahedron. SOSCert6to4 → Sphericity, GramScore, FiveDimChart, Continuity. FiveDimChart → GramScore, Octahedron.
- HTaylor5: standalone (Mathlib only) — engine for future LocalT1T0Cert.
- TM5SWAR imports TM5Kernel + FiveDimChart + LocalMinorant — engines for future Bulk5DCert.
- PhiHorner imports SOSCert6to4, FiveDimChart — bridge for future cert files.
- LocalMinorant imports GramScore, ScoreBounds.

Everything is reachable from either Protect4.lean root or the future cert chain (PhiHorner/HTaylor5/TM5SWAR). TM5Kernel is used by TM5SWAR. So no whole-file deletion is obviously safe — the engines are WIP but the user said "先不证明" (not proving now), and slimming shouldn't delete their verification engines. I'll note this.

Now the dead-declaration analysis. Write a Python script:
- Extract declarations: lines matching `^(?:private |protected |@[^ ]+ )*(?:theorem|lemma|def|structure|inductive|abbrev|instance)\s+([A-Za-z0-9_'.]+)` — careful with namespaced names like `lemma HPoly5.Valid.slot_pos_lt_half`.
- Skip `instance` (auto-used).
- For each name (use last component for grep? No — grep the full declared name as it appears in code: inside the namespace, usages use the short name; outside, `Namespace.name`. Simplest: take the "short" final component and word-boundary grep whole repo; but collisions across namespaces produce false "used". Handle: group by short name; if a short name is declared in multiple namespaces, mark ambiguous and skip from deletion candidates.)
- Count occurrences excluding the declaration's own file? No — include own file but exclude the definition line itself and lines that are just the declaration signature (multi-line signatures complicate). Simpler: count occurrences of `\bname\b` in all files except the declaring file; if 0, it's only possibly used in its own file. Then check within own file excluding declaration.

This gets fiddly but workable. Given hundreds of lemmas, let me write the script carefully, then manually review the output before deleting anything. Also skip: declarations in HTaylor5/TM5Kernel/TM5SWAR/PhiHorner engines that are future-API (like checkLocalPos5_sound) — I'll review the list and only delete clearly-internal dead ones.

Actually, let me reconsider scope: "精简现有的lean代码" might also mean simplify verbose proofs. But given risk and my judgment, dead-code removal + maybe collapsing the most egregious repetitive blocks if time permits. I'll deliver dead-code removal first.

Let me write the script.

</details>

#### Tool Call: Write (`/home/ame/文档/ChatGPT/math/scripts/find_dead_decls.py`)
<!-- call_id: tool_MndGsojrMRywLV9rS2Z4OlV5 -->
```json
{
  "content": "#!/usr/bin/env python3\n\"\"\"Find Lean declarations that are never referenced anywhere in the repo.\"\"\"\nimport os, re, subprocess, sys\nfrom collections import defaultdict\n\nROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))\nSRC = os.path.join(ROOT, \"Protect4\")\n\ndecl_re = re.compile(\n    r'^(?:private\\s+|protected\\s+|noncomputable\\s+|@[a-zA-Z0-9_.\\[\\] ]+\\s+)*'\n    r'(?:theorem|lemma|def|structure|abbrev|inductive)\\s+([A-Za-z_][A-Za-z0-9_\\'.]*)')\n\ndecls = []  # (file, lineno, kind, name)\nfor dirpath, _, files in os.walk(SRC):\n    for fn in sorted(files):\n        if not fn.endswith(\".lean\"):\n            continue\n        path = os.path.join(dirpath, fn)\n        rel = os.path.relpath(path, ROOT)\n        with open(path) as f:\n            for i, line in enumerate(f, 1):\n                m = decl_re.match(line)\n                if m:\n                    kind = re.match(r'.*?\\b(theorem|lemma|def|structure|abbrev|inductive)\\b', line).group(1)\n                    decls.append((rel, i, kind, m.group(1)))\n\n# short name -> list of decls (collision detection)\nby_short = defaultdict(list)\nfor d in decls:\n    by_short[d[3].split(\".\")[-1]].append(d)\n\n# read all file contents once\ncontents = {}\nfor dirpath, _, files in os.walk(SRC):\n    for fn in files:\n        if fn.endswith(\".lean\"):\n            p = os.path.join(dirpath, fn)\n            with open(p) as f:\n                contents[os.path.relpath(p, ROOT)] = f.read()\nroot_file = os.path.join(ROOT, \"Protect4.lean\")\nwith open(root_file) as f:\n    contents[\"Protect4.lean\"] = f.read()\n\ndef count_refs(short, exclude_decl_lines):\n    total = 0\n    for rel, text in contents.items():\n        if rel == \"Protect4.lean\":\n            continue\n        for m in re.finditer(r\"\\b%s\\b\" % re.escape(short), text):\n            total += 1\n    return total\n\ncandidates = []\nfor short, ds in by_short.items():\n    if len(ds) > 1:\n        continue  # ambiguous short name\n    rel, lineno, kind, name = ds[0]\n    text = contents[rel]\n    lines = text.split(\"\\n\")\n    # count occurrences in declaring file excluding the declaration line itself\n    occ = 0\n    for i, line in enumerate(lines, 1):\n        if i == lineno:\n            continue\n        occ += len(re.findall(r\"\\b%s\\b\" % re.escape(short), line))\n    # count occurrences in other files\n    occ_other = 0\n    for rel2, text2 in contents.items():\n        if rel2 == rel or rel2 == \"Protect4.lean\":\n            continue\n        occ_other += len(re.findall(r\"\\b%s\\b\" % re.escape(short), text2))\n    if occ == 0 and occ_other == 0:\n        candidates.append((rel, lineno, kind, name))\n\nfor rel, lineno, kind, name in sorted(candidates):\n    print(f\"{rel}:{lineno}: {kind} {name}\")\nprint(f\"\\n# total decls: {len(decls)}, unused candidates: {len(candidates)}\", file=sys.stderr)\n",
  "path": "/home/ame/文档/ChatGPT/math/scripts/find_dead_decls.py"
}
```

<details><summary>Tool Result: Write (`/home/ame/文档/ChatGPT/math/scripts/find_dead_decls.py`)</summary>

<!-- call_id: tool_MndGsojrMRywLV9rS2Z4OlV5 -->
Wrote 2778 bytes to /home/ame/文档/ChatGPT/math/scripts/find_dead_decls.py

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && python3 scripts/find_dead_de…`)
<!-- call_id: tool_JI6doclEfqqwYYzgYvJgNeYw -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && python3 scripts/find_dead_decls.py 2>&1 | tail -80"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && python3 scripts/find_dead_de…`)</summary>

<!-- call_id: tool_JI6doclEfqqwYYzgYvJgNeYw -->
Protect4/PhiHorner.lean:149: theorem regTetBound_enclosure_50
Protect4/PhiHorner.lean:156: theorem areaC0_enclosure_50
Protect4/PhiHorner.lean:162: theorem areaC1_enclosure_50
Protect4/PhiHorner.lean:168: theorem areaC2_enclosure_50
Protect4/PhiHorner.lean:174: theorem areaC3_enclosure_50
Protect4/PhiHorner.lean:182: theorem sqrt3_enclosure_64
Protect4/PhiHorner.lean:188: theorem inv_sqrt3_enclosure_64
Protect4/PhiHorner.lean:195: theorem octConst15_enclosure_64
Protect4/PhiHorner.lean:201: theorem w1_enclosure_64
Protect4/PhiHorner.lean:206: theorem w2_enclosure_64
Protect4/PhiHorner.lean:210: theorem w3_enclosure_64
Protect4/PhiHorner.lean:215: theorem w4_enclosure_64
Protect4/PhiHorner.lean:220: theorem w5_enclosure_64
Protect4/PhiHorner.lean:224: theorem w1_div3_enclosure_64
Protect4/PhiHorner.lean:231: theorem w2_div3_enclosure_64
Protect4/PhiHorner.lean:235: theorem w3_div3_enclosure_64
Protect4/PhiHorner.lean:242: theorem w4_div3_enclosure_64
Protect4/PhiHorner.lean:249: theorem w5_div3_enclosure_64
Protect4/PhiHorner.lean:253: theorem regTetBound_enclosure_64
Protect4/PhiHorner.lean:260: theorem areaC0_enclosure_64
Protect4/PhiHorner.lean:266: theorem areaC1_enclosure_64
Protect4/PhiHorner.lean:272: theorem areaC2_enclosure_64
Protect4/PhiHorner.lean:278: theorem areaC3_enclosure_64
Protect4/PhiHorner.lean:499: lemma tetDet_eq_det3_sum
Protect4/PhiHorner.lean:504: lemma dot_0_of_sparse
Protect4/PhiHorner.lean:508: lemma dot_12_of_sparse
Protect4/PhiHorner.lean:512: lemma dot_23_of_sparse
Protect4/PhiHorner.lean:517: theorem unit_faceDoubleAreaSq_eq
Protect4/PhiHorner.lean:540: theorem chart5S_det3_012
Protect4/PhiHorner.lean:545: theorem chart5S_det3_013
Protect4/PhiHorner.lean:550: theorem chart5S_det3_023
Protect4/PhiHorner.lean:555: theorem chart5S_det3_123
Protect4/PhiHorner.lean:562: theorem chart5N_det3_012
Protect4/PhiHorner.lean:567: theorem chart5N_det3_013
Protect4/PhiHorner.lean:572: theorem chart5N_det3_023
Protect4/PhiHorner.lean:577: theorem chart5N_det3_123
Protect4/ProofCore.lean:52: lemma reciprocal_cube_sum_identity
Protect4/ProofCore.lean:75: lemma orthogonal_pair_value
Protect4/Reduction.lean:41: theorem conjecture_iff_strict_for_remaining_configurations
Protect4/SOSCert6to4.lean:160: lemma fSym4_eq_basis
Protect4/SOSCert6to4.lean:165: lemma fSym5_eq_basis
Protect4/SOSCert6to4.lean:463: lemma vdot_comm'
Protect4/ShapeDeficit.lean:118: theorem sixShapeDeficit_ge_16
Protect4/ShapeDeficit.lean:124: theorem sixShapeDeficit_eq_16_iff
Protect4/ShortChord.lean:239: theorem sqDist_gt_of_octahedral_score
Protect4/TM5Kernel.lean:206: lemma radReal_mono
Protect4/TM5Kernel.lean:221: lemma toReal_one
Protect4/TM5Kernel.lean:224: lemma toReal_neg_one
Protect4/TM5Kernel.lean:227: lemma toReal_half
Protect4/TM5Kernel.lean:317: lemma inRange_zero
Protect4/TM5Kernel.lean:318: lemma inRange_one
Protect4/TM5Kernel.lean:319: lemma inRange_neg_one
Protect4/TM5Kernel.lean:320: lemma inRange_half
Protect4/TM5Kernel.lean:909: def MIv.ofCenterRad
Protect4/TM5Kernel.lean:1015: lemma MIv.isNeg_sound
Protect4/TM5Kernel.lean:8069: lemma Box5.coordTM2_sound
Protect4/TM5Kernel.lean:8084: lemma Box5.coordTM3_sound
Protect4/TM5Kernel.lean:8169: theorem verifyCertTree_sound
Protect4/TM5Kernel.lean:8224: theorem kernelSelfTest_ok
Protect4/TM5SWAR.lean:69: theorem tetScore_lt_of_mul_cube_sub_pos
Protect4/TM5SWAR.lean:84: theorem tetScore_le_area_div_108_edge
Protect4/TM5SWAR.lean:383: lemma boxCoordIv_sound
Protect4/TM5SWAR.lean:393: lemma ivMin_sound
Protect4/TM5SWAR.lean:415: lemma ivDiv_sound
Protect4/TM5SWAR.lean:423: lemma ivCube_sound
Protect4/TM5SWAR.lean:952: lemma maskOfSlots_spec
Protect4/TM5SWAR.lean:1341: def mBase
# total decls: 1958, unused candidates: 151

Protect4/TM5SWAR.lean:2189: lemma sum_range_mul_real
Protect4/TM5SWAR.lean:2881: lemma boxCoordSWAR_sound
Protect4/TM5SWAR.lean:2906: lemma SwarTM.tighten_sound
Protect4/TM5SWAR.lean:5008: lemma SwarTM.sqrtSafe_sound
Protect4/TM5SWAR.lean:5092: lemma monVal_sub_delta_mul
Protect4/TM5SWAR.lean:5778: theorem verifyCertTreeSWAR_sound
Protect4/TM5SWAR.lean:5852: theorem swarSelfTest_ok
Protect4/TightFrameGeometry.lean:33: lemma face_mixed'
Protect4/TightFrameGeometry.lean:83: lemma score_two_two'
Protect4/VolumeCut.lean:168: theorem meanSphericity_lt_of_small_tetraSqSum
Protect4/WhiteningAlgebra.lean:91: theorem whitening_latitude_coefficient_pos


</details>

<details><summary>Thinking</summary>

The output was truncated at head — actually tail -80 showed only part (151 candidates total). Many are API endpoints (enclosures in PhiHorner are meant for future cert files! PhiHorner header says "Shared verification bridge imported by both LocalT1T0Cert.lean and Bulk5DCert*.lean" — the `_50`/`_64` enclosures are future-API, NOT dead). Same for TM5Kernel/TM5SWAR soundness theorems (verifyCertTree_sound, *_sound lemmas) — those are the engine APIs awaiting certs.

So blanket dead-code deletion is dangerous here: this repo has lots of intentionally-unused API. Deleting enclosures would defeat the WIP purpose.

Let me get the full list to judge. Output 151 candidates; I saw ~80. Let me see the rest (head part).

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && python3 scripts/find_dead_de…`)
<!-- call_id: tool_XyncqgyjYiG0jEeM5H3RmhqF -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && python3 scripts/find_dead_decls.py 2>/dev/null | head -75",
  "timeout": 120
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && python3 scripts/find_dead_de…`)</summary>

<!-- call_id: tool_XyncqgyjYiG0jEeM5H3RmhqF -->
Protect4/AreaPolynomial.lean:236: theorem tetScore_le_polynomial
Protect4/AreaPolynomial.lean:283: theorem areaScaledMinorant_eq_of_oct_face
Protect4/AreaPolynomial.lean:335: theorem tetScore_le_scaled_minorant
Protect4/Basic.lean:1: def hello
Protect4/BoxCuts.lean:20: theorem box_lower_tetArea
Protect4/BoxCuts.lean:68: theorem sixScore_le_weighted_box
Protect4/BoxCuts.lean:89: theorem sixScore_le_box_with_zero_area
Protect4/CenterAlgebra.lean:11: lemma sqrt_three_pos
Protect4/CenterAlgebra.lean:51: lemma orthogonal_slice_bound
Protect4/CenterReduction.lean:30: lemma fourth_root_le_half_add_of_sqrt_bounds
Protect4/CenterReduction.lean:40: lemma uv_square_sum
Protect4/CenterReduction.lean:82: lemma gram_delta_decomposition
Protect4/CenterReduction.lean:99: lemma uv_each_square_lower
Protect4/CenterReduction.lean:160: lemma center_reduced_product_lower
Protect4/ConjectureAssembly.lean:180: theorem protect4Conjecture_of_chart5_bounds
Protect4/Continuity.lean:95: theorem continuous_cfg_x
Protect4/Continuity.lean:99: theorem continuous_cfg_y
Protect4/Continuity.lean:103: theorem continuous_cfg_z
Protect4/Continuity.lean:319: lemma continuous_sphereTetDetTerm
Protect4/Continuity.lean:347: theorem exists_meanSphericity_max
Protect4/Covariance.lean:14: lemma centered6_sum_zero
Protect4/FaceSeparation.lean:96: theorem exists_uniform_faceDoubleArea_lower_bound
Protect4/GramChart.lean:308: theorem exists_rational_gram_chart
Protect4/GramRealization.lean:131: theorem conjecture_iff_gram
Protect4/GramScore.lean:102: theorem configurationGram_fourMinor_zero
Protect4/GramScore.lean:142: theorem unitTriangle_faceDoubleArea_pos
Protect4/GramVariation.lean:247: theorem globalMeanMax_directionalGram_linear_zero
Protect4/GramVariation.lean:261: theorem globalMeanMax_directionalGram_quadratic_nonpos
Protect4/HTaylor5.lean:902: lemma normInf_pos_of_ne_zero
Protect4/HTaylor5.lean:1051: lemma HPoly5.Valid.slot_pos_lt_half
Protect4/HTaylor5.lean:1062: lemma HPoly5.Valid.slot_neg_lt_half
Protect4/HTaylor5.lean:1611: lemma Sound.evalBound
Protect4/HTaylor5.lean:1988: lemma unitSlot_inj
Protect4/HTaylor5.lean:4803: lemma Mat5.get_addNat
Protect4/HTaylor5.lean:6861: lemma of_sound
Protect4/HTaylor5.lean:6969: theorem checkLocalPos5_sound_ifOk_of_hasDerivAt
Protect4/HTaylor5.lean:7044: theorem selfTest_pos
Protect4/LocalJet.lean:414: theorem tangentModes_surj
Protect4/LocalJet.lean:576: theorem chart_decreases_along_nonrotation
Protect4/LocalMinorant.lean:22: theorem P3_div_sqrt3_le_sqrt
Protect4/LocalMinorant.lean:49: theorem P4_div_two_le_sqrt
Protect4/LocalMinorant.lean:76: lemma sqDist_comm
Protect4/LocalMinorant.lean:104: theorem tetScore_le_collapsed_face_cut
Protect4/LocalMinorant.lean:144: theorem tetScore_le_face_prod_div
Protect4/LocalMinorant.lean:271: theorem tetScore_le_sharp_diameter
Protect4/LocalMinorant.lean:840: theorem tetScore_le_area_div_108_edgeSq
Protect4/LocalMinorant.lean:1976: theorem tetScore_le_sharp_diameter_100
Protect4/LocalNeighborhood.lean:236: theorem nearMaxVolume_vec3
Protect4/LowVolume.lean:10: theorem positive_volume_threshold
Protect4/Matching.lean:80: theorem signed_four_square_identity
Protect4/Matching.lean:93: theorem matchingSqSum_nonneg
Protect4/MatchingCounterexample.lean:160: theorem real_sub
Protect4/MatchingCounterexample.lean:162: theorem real_neg
Protect4/MatchingCounterexample.lean:368: theorem not_exists_monotone_matching
Protect4/MatrixCore.lean:100: lemma det_diagonal_three_le_eight
Protect4/Octahedron.lean:16: theorem octahedron_representative_tetDet
Protect4/Octahedron.lean:21: theorem octahedron_degenerate_tetDet
Protect4/Octahedron.lean:31: theorem octahedron_matching_sq_sum
Protect4/Octahedron.lean:42: lemma octahedron_isOctahedron
Protect4/OppositeEdges.lean:22: theorem twice_sixOppositeEdgeSum
Protect4/PhiHorner.lean:78: theorem sqrt3_enclosure_50
Protect4/PhiHorner.lean:84: theorem inv_sqrt3_enclosure_50
Protect4/PhiHorner.lean:91: theorem octConst15_enclosure_50
Protect4/PhiHorner.lean:97: theorem w1_enclosure_50
Protect4/PhiHorner.lean:102: theorem w2_enclosure_50
Protect4/PhiHorner.lean:106: theorem w3_enclosure_50
Protect4/PhiHorner.lean:111: theorem w4_enclosure_50
Protect4/PhiHorner.lean:116: theorem w5_enclosure_50
Protect4/PhiHorner.lean:120: theorem w1_div3_enclosure_50
Protect4/PhiHorner.lean:127: theorem w2_div3_enclosure_50
Protect4/PhiHorner.lean:131: theorem w3_div3_enclosure_50
Protect4/PhiHorner.lean:138: theorem w4_div3_enclosure_50
Protect4/PhiHorner.lean:145: theorem w5_div3_enclosure_50
Protect4/PhiHorner.lean:149: theorem regTetBound_enclosure_50
Protect4/PhiHorner.lean:156: theorem areaC0_enclosure_50


</details>

<details><summary>Thinking</summary>

The analysis confirms my concern: the "unused" list is dominated by intentional API:

- `PhiHorner` enclosures — future cert bridge API, keep.
- Engine soundness theorems in TM5Kernel/TM5SWAR/HTaylor5 — API for future certs, keep.
- Top-level theorems (`protect4Conjecture_of_chart5_bounds`, `conjecture_iff_gram`, `exists_meanSphericity_max`, `not_exists_monotone_matching`, etc.) — these are the *results* of the development; the user won't want the main theorems deleted.
- `Basic.lean: def hello` — that's a template leftover! Definitely deletable.

So pure dead-code removal yields almost nothing safe. The real bloat is in *proof verbosity*, and the biggest offenders are the giant engines (HTaylor5 7.1k, TM5Kernel 8.3k, TM5SWAR 5.9k, LocalMinorant 2k, Continuity, etc.) — 34k lines total.

Rethink "精简": realistic high-value actions:
1. Delete `def hello` in Basic.lean (template junk).
2. Remove the root `Protect4.lean`'s import of obsolete chain? No — don't know user's intent.

Honestly, maybe I misread the user's goal. "精简现有的lean代码" — with "先不证明" context: they paused proving and want housekeeping: rename + slim down code. Since engines' APIs must stay, the slimming must come from rewriting verbose proofs.

What's mechanically slim-able with low risk?
- The giant `linarith [abs_add_le ...]` towers: e.g., HTaylor5 Sound.evalBound's `htri` — replace with a general lemma `abs_sum_le` style: `|∑_{i<n} a_i| ≤ ∑ |a_i|` via `Finset.abs_sum_le_sum_abs`? The expression is a nested sum of 9 terms; `Finset.sum` over `Fin 9`... but the terms are heterogeneous expressions (not a function of an index). Rewriting to `Fin.sum_univ_nine`? Doesn't exist; Fin.sum_univ_eight exists. Could restructure: define `g : Fin 9 → ℝ`? Fin 9 sum lemmas exist for small n? There are `Fin.sum_univ_three`... up to `Fin.sum_univ_eight`? Mathlib has up to `sum_univ_ten`? Actually Mathlib has Fin.sum_univ_two, three, ..., up to some number via metaprogram? I believe there's `Fin.sum_univ_five`... and for larger, there's `finSumFinEquiv`. Risky.

Actually there's a much simpler approach for that specific pattern: the goal after `rw [heq]` is `|a + b + c + ...| ≤ |a| + |b| + ...`; `gcongr`? No. Could do: `have := abs_add_le ...` chain — the current code. Alternatively `calc` with repeated abs_add_le. A cleaner way: `refine le_trans (abs_sum_le_sum_abs ...) ?_`? The RHS isn't a Finset.sum form.

Honestly, per-proof aesthetic slimming across 34k lines is a multi-day manual effort. Within this session, a reasonable, bounded contribution:

A. Delete genuine junk: `def hello` in Basic.lean (and whatever else is template cruft).
B. Spot-slim the most egregious repetitive blocks I can verify by rebuild. But each change in HTaylor5 (7k-line file, and it elaborates slowly) makes iteration expensive. And build is currently running.

Wait — is build done? It started a few minutes ago. Let me check status. Actually I shouldn't poll; the notification comes automatically. But I need build results before making further edits (edits during build = the build might pick up half-edited files... Lake reads files as it compiles modules; editing files mid-build can corrupt the verification). I should wait for the build to finish before editing. Meanwhile I can plan.

Actually, let me reconsider what "精简" should concretely deliver. Given constraints, I'll propose/deliver:

1. Rename (done, awaiting build).
2. Remove obvious junk (def hello).
3. Merge genuinely duplicated utility code? e.g., HTaylor5 and TM5SWAR both define sqrt secant lemmas (`sqrt_secant_le` in TM5SWAR, P3/P4 minorants in LocalMinorant) — cross-file dedup is risky and low value.
4. The pragmatic big win: many files in the committed chain are exploratory dead-ends relative to the new 5D chart strategy. But deleting files = deleting proved math the user may cherish. NOT my call without asking. I can't ask (auto mode)... I can state it in the final message as an option.

So the deliverable: rename + junk removal + a careful slimming pass on a few high-impact, safe patterns + report. Let me look at what `def hello` is, and scan for other junk (e.g., `#eval` debug leftovers, `example` blocks, commented-out code, `set_option ... in` debugging).

Also check for large blocks of commented-out code and `/-` old proof attempts — deleting those is safe slimming. Let me search.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && head -20 Protect4/Basic.lean…`)
<!-- call_id: tool_3LxTHzYJNTpTdszRLgYwgsn8 -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && head -20 Protect4/Basic.lean; echo '=== #eval/#guard/example/set_option 分布 ==='; grep -rn '^#eval\\|^#guard\\|^example\\|set_option maxHeartbeats\\|set_option profiler' Protect4/*.lean | head -30"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && head -20 Protect4/Basic.lean…`)</summary>

<!-- call_id: tool_3LxTHzYJNTpTdszRLgYwgsn8 -->
def hello := "world"
=== #eval/#guard/example/set_option 分布 ===
Protect4/Continuity.lean:238:set_option maxHeartbeats 1000000 in
Protect4/Continuity.lean:309:set_option maxHeartbeats 1000000 in
Protect4/Continuity.lean:317:set_option maxHeartbeats 1000000 in
Protect4/Continuity.lean:327:set_option maxHeartbeats 1000000 in
Protect4/GlobalIdentity.lean:5:set_option maxHeartbeats 4000000
Protect4/LocalJet.lean:437:set_option maxHeartbeats 20000000 in
Protect4/LocalJet.lean:458:set_option maxHeartbeats 8000000 in
Protect4/LocalUniform.lean:251:set_option maxHeartbeats 2000000 in
Protect4/LocalUniform.lean:310:set_option maxHeartbeats 2000000 in
Protect4/MatchingCounterexample.lean:308:set_option maxHeartbeats 4000000 in
Protect4/MatchingCounterexample.lean:324:set_option maxHeartbeats 4000000 in
Protect4/MatchingCounterexample.lean:350:set_option maxHeartbeats 4000000 in
Protect4/Matching.lean:4:set_option maxHeartbeats 2000000
Protect4/NearVolume.lean:60:set_option maxHeartbeats 1000000 in
Protect4/Relabeling.lean:22:set_option maxHeartbeats 4000000 in
Protect4/RepeatedLabels.lean:28:set_option maxHeartbeats 1000000 in
Protect4/ShortChord.lean:175:set_option maxHeartbeats 1000000 in
Protect4/Sphericity.lean:65:set_option maxHeartbeats 5000000 in
Protect4/TetrahedronBound.lean:56:set_option maxHeartbeats 2000000 in
Protect4/TetrahedronBound.lean:102:set_option maxHeartbeats 2000000 in
Protect4/TightFrameBound.lean:93:set_option maxHeartbeats 5000000 in
Protect4/TightFrameBound.lean:213:set_option maxHeartbeats 1000000 in
Protect4/TightFrameGeometry.lean:101:set_option maxHeartbeats 2000000 in


</details>

<details><summary>Thinking</summary>

`Basic.lean` is literally just `def hello := "world"` — the whole file is template junk! But `import Protect4.Basic` is the first import in root and possibly elsewhere. I could delete the file and its imports, or leave the file empty. Check who imports Basic: earlier uniq -c didn't show Basic (count 1, maybe only root). Let me check.

Also scan for commented-out code blocks (`/-` multi-line comments that aren't docstrings) and repeated proof boilerplate. Let me check import of Basic, and count sizes of `/-!` doc blocks vs commented dead code (`/-` non-doc).

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && grep -rn 'import Protect4.Ba…`)
<!-- call_id: tool_ALEszVS08JnLdSuiMcqAsPao -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && grep -rn 'import Protect4.Basic' Protect4/ Protect4.lean; echo '=== 非文档注释块(可能是废弃代码) ==='; python3 - <<'EOF'\nimport os, re\nfor dirpath, _, files in os.walk('Protect4'):\n    for fn in sorted(files):\n        if not fn.endswith('.lean'): continue\n        p = os.path.join(dirpath, fn)\n        text = open(p).read()\n        # find /- ... -/ blocks not starting with /-! or /--\n        for m in re.finditer(r'/-(?! |-)(.*?) -/', text, re.S):\n            body = m.group(1)\n            lines = body.count('\\n')\n            if lines >= 3:\n                ln = text[:m.start()].count('\\n') + 1\n                print(f\"{p}:{ln}: {lines} lines\")\nEOF"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && grep -rn 'import Protect4.Ba…`)</summary>

<!-- call_id: tool_ALEszVS08JnLdSuiMcqAsPao -->
Protect4/MatrixCore.lean:2:import Protect4.Basic
Protect4.lean:1:import Protect4.Basic
=== 非文档注释块(可能是废弃代码) ===
Protect4/ConjectureAssembly.lean:6: 15 lines
Protect4/FiveDimChart.lean:4: 3 lines
Protect4/HTaylor5.lean:3: 10 lines
Protect4/HTaylor5.lean:6777: 78 lines
Protect4/HTaylor5.lean:6976: 67 lines
Protect4/LocalMinorant.lean:4: 3 lines
Protect4/Matching.lean:71: 28 lines
Protect4/MatrixCore.lean:7: 91 lines
Protect4/Octahedron.lean:3: 33 lines
Protect4/PhiHorner.lean:4: 21 lines
Protect4/SOSCert6to4.lean:6: 20 lines
Protect4/TM5Kernel.lean:4: 7 lines
Protect4/TM5SWAR.lean:5: 14 lines
Protect4/WhiteningAlgebra.lean:3: 64 lines


</details>

<details><summary>Thinking</summary>

Most of those are module docstrings written as `/- ... -/` instead of `/-! ... -/` (e.g. ConjectureAssembly:6 15 lines is the module doc I saw — it starts with `/*!`? It started `/*!` per my earlier read: line 6 `/*!`. My regex excluded `/-!` via negative lookahead `(?! |-)`... `/-!` → after `/` comes `-`, then `!`. My regex `/-(?! |-)` checks char after `/-` is not space or `-`; `!` passes, so docstrings with `/-!` are flagged. So these are all doc comments, not dead code. Fine — no commented-out code blocks of significance. Let me quickly verify HTaylor5:6777 and 6976 (78/67 lines inside file — could be section docs).

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && sed -n '6775,6780p' Protect4…`)
<!-- call_id: tool_phuxLQxMDk5cK7XOI0ztO6kg -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && sed -n '6775,6780p' Protect4/HTaylor5.lean && sed -n '6974,6980p' Protect4/HTaylor5.lean && sed -n '69,75p' Protect4/Matching.lean && sed -n '5,10p' Protect4/MatrixCore.lean"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && sed -n '6775,6780p' Protect4…`)</summary>

<!-- call_id: tool_phuxLQxMDk5cK7XOI0ztO6kg -->
  exact checkLocalPos5_sound hs ha0 ha1 cert hchk

/-! ## Section 5: Compositional `SoundIfOk` API & End-to-End Pure-Kernel Self-Test

`SoundIfOk t r_real f` (`t.ok = true → Sound t r_real f`) lets callers build large rational
expression trees with **zero** manual `.ok = true` threading; the single top-level call
  checkLocalPos5_sound_of_hasDerivAt (ht (ok_of_checkLocalPos5 hchk)) hr hf0 hderiv cert hchk

/-! ### End-to-End Pure-Kernel Self-Test (`decide +kernel`)

Exercises EVERY component of the engine in a single pure-kernel check:
- Rational Taylor model via `coord`, `sq`, `add`, `mul`, `scaleNat`, and zero-calculus `invOneAdd`;
- Nontrivial 20×20 SOS cancellation across all three degrees `2, 3, 4` (`(x_0 + 8 x_1^2 + 6 x_2 x_3)^2`);
  tetDet x2 x3 x4 x5 ^ 2

/-!  The four-sign square identity behind the matched-pair expansion.

If a determinant attached to a matched pair has the form
`2 (A + σ B + τ C + σ τ E)`, summing over the four signs removes all
mixed terms.  This is the exact algebraic part of the antipodalisation
namespace Protect4

/-!
A polynomial certificate for the determinant bound in terms of the
nonnegative diagonal entries and a principal two-by-two minor.
-/


</details>

<details><summary>Thinking</summary>

All documentation. So no commented-out dead code. The slimming must come from actual code.

Let me wait for the build to finish before editing (editing mid-build risks a corrupted verification). While waiting, plan precisely what to slim with high safety:

Candidate 1: `Basic.lean` = `def hello := "world"` only. Delete file, remove 2 imports (MatrixCore, root). Save 3 lines, kills template junk. Trivial.

Candidate 2: The `htri` monster in `Sound.evalBound` (HTaylor5.lean:1682-1746, ~65 lines of nested abs_add_le) — replace with a compact general lemma. There are likely several such towers. But editing HTaylor5 means that 7k-line file re-elaborates; the current build is validating the rename of everything. After it passes, targeted edits + `lake build Protect4.HTaylor5` (single module rebuild) are feasible.

How to compact the tower robustly? Pattern: goal `|A₁ + A₂ + ... + A₉| ≤ |A₁| + ... + |A₉|`. In Lean, `abs_add_le` iterated. A generic tactic-free approach: `have key : ∀ n : Nat, ...`? Simpler: use `Finset.sum`? The expressions are fixed terms, not an indexed family. 

Trick: `refine (abs_sum_le_sum_abs ... )`? Needs Finset.sum shape.

Alternative compact proof: induction-free one-liner via `abs_add_le` + `add_le_add`:
```
calc |X| ≤ ... 
```
still long.

Better: general helper lemma:
```
theorem abs_sum9_le (a b c d e f g h i : ℝ) :
    |a + b + c + d + e + f + g + h + i| ≤ |a| + |b| + ... + |i|
```
proved once by repeated `abs_add_le`/`add_le_add` (still ~10 lines) and reused via `exact key _ _ ...`. That converts 65 lines to 2 at use sites. Sound.evalBound is one use site. Is it worth it for one site? Marginal.

Given the scale and risk, honest reassessment: within this session the responsible "精简" I can deliver:

1. Junk removal (Basic.lean hello + imports).
2. Wait for rename build green.
3. A modest, verified pass: collapse the worst repetitive proof towers where a generic lemma applies, module by module, rebuilding each module after edit.

But wait — how many such towers exist? The `abs_add_le` tower pattern: grep. Also `fin_cases i <;> fin_cases j <;> norm_num` blocks are fine. Repetitive `have h1..h7` blocks in abs_poly_le/evalBound (hterm for each of 8 degrees) — could be replaced by a `Finset.sum` over Fin 8... but the final `linarith` needs individual haves anyway... actually could do `have hterm : ∀ d : Fin 8, ... := fun d => by ... calc ...` — it already is `∀ d`! Then h1..h7 are just specializations. The `change ... ; linarith` could become `linarith [Finset.sum_le_sum ...]`? Eh — the h1..h7 haves are 8 lines replacing 8 applications; compacting to `simpa using Finset.abs_sum_le_sum_abs`? No, RHS is a flat sum, not Finset.sum.

OK here's my decision: do the mechanical safe stuff now (junk), and then do a focused slim of HTaylor5's Sound.evalBound tower + similar `abs_add_le` towers found by grep, using one helper lemma per arity. Let me count occurrences of the pattern first.

Also another common bloat: `SoundWith.abs_poly_le` and `Sound.evalBound` duplicate the same `hterm`/`mulCeilS` bounding chains (lines 1558-1592 vs 1642-1654 & 1675-1681). abs_poly_le is itself unused (only evalBound matters)... wait is abs_poly_le used? It wasn't in dead list, so something uses it. Actually polyAbsBound might be future-API.

Let me grep for the abs_add_le tower count and look at sizes.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && grep -c 'abs_add_le' Protect…`)
<!-- call_id: tool_yZWzexqdWMnMmqUoxd6hvL1u -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && grep -c 'abs_add_le' Protect4/*.lean | grep -v ':0' ; echo '=== build 状态 ==='; tail -c 400 .lake/build 2>/dev/null; ls -la .lake/build/lib/lean/Protect4/*.olean 2>/dev/null | head -5"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && grep -c 'abs_add_le' Protect…`)</summary>

<!-- call_id: tool_yZWzexqdWMnMmqUoxd6hvL1u -->
Protect4/HTaylor5.lean:57
Protect4/LocalMinorant.lean:1
Protect4/ScoreBounds.lean:1
Protect4/TM5Kernel.lean:69
Protect4/TM5SWAR.lean:9
=== build 状态 ===
-rw-rw-r-- 1 ame ame  15059368 12月12日 10:18 .lake/build/lib/lean/Protect4/AntipodalScore.olean
-rw-rw-r-- 1 ame ame   4519832 12月12日 10:18 .lake/build/lib/lean/Protect4/AreaPolynomial.olean
-rw-rw-r-- 1 ame ame      4704 12月12日 10:15 .lake/build/lib/lean/Protect4/Basic.olean
-rw-rw-r-- 1 ame ame    374696 12月12日 10:15 .lake/build/lib/lean/Protect4/CenterAlgebra.olean
-rw-rw-r-- 1 ame ame   5195704 12月12日 10:16 .lake/build/lib/lean/Protect4/CenterBound.olean


</details>

<details><summary>Thinking</summary>

Build is progressing (oleans being produced with new Protect4 paths). Good. `abs_add_le` appears 57 times in HTaylor5 and 69 in TM5Kernel — mostly inside those big towers.

Rather than wait idle, plan the helper-lemma slimming. But edits must wait until the running build finishes (it compiles modules in parallel; touching files mid-build could break it). Actually — will it? Lake computes the build plan up front and reads files when compiling each module. If I edit HTaylor5.lean now, and the build hasn't reached HTaylor5 yet (imports Mathlib only, and HTaylor5 likely builds early alphabetically? Lake builds in dependency order; HTaylor5 depends only on Mathlib → it's in the first wave). Editing it now would likely cause the running build to fail or read inconsistent content. Don't touch files until the build completes.

Meanwhile, design the compact replacement for the towers.

Pattern in Sound.evalBound (HTaylor5:1682-1746): prove `|A1+...+A9| ≤ |A1|+...+|A9|` via nested abs_add_le with linarith. Compact approach — general lemma:

```lean
theorem abs_add9_le (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℝ) :
    |a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉| ≤
      |a₁| + |a₂| + |a₃| + |a₄| + |a₅| + |a₆| + |a₇| + |a₈| + |a₉| := by
  have h := abs_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈) a₉
  ... 
```
Still needs the chain. Alternative: induction on a list! Cleanest generic:

```lean
theorem abs_list_sum_le (l : List ℝ) :
    |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons a t ih => calc |a + t.sum| ≤ |a| + |t.sum| := abs_add_le _ _
    _ ≤ |a| + (t.map abs).sum := add_le_add_left ih _
    _ = (map abs (a :: t)).sum := rfl
```
Hmm `(a :: t).map abs |>.sum = |a| + (t.map abs).sum` by simp. Then usage: `have := abs_list_sum_le [A1, ..., A9]` gives `|[A1,...,A9].sum| ≤ ...` where `[...].sum` reduces definitionally? Not definitionally to `A1 + (A2 + ...)`: List.sum is `foldr`, so `[a,b].sum = a + b + 0`? List.sum = foldr (·+·) 0, so `[a,b,c].sum` reduces to `a + (b + (c + 0))`. Our term is `a + b + c` = `((a+b)+c)` — left-associated, mismatch. Need `List.sum` on... `a + b + c` with left assoc vs foldr right assoc. `show` won't work directly; `simp only [List.sum_cons, List.sum_nil, add_zero, add_assoc]` can rewrite. Then usage: 

```
have h := abs_list_sum_le [t1, ..., t9]
simp only [List.sum_cons, List.sum_nil, add_zero, add_assoc] at h
```
`add_assoc` rewriting turns right-assoc into left-assoc: `a + (b + (c + 0))` → `((a + b) + c) + 0` → add_zero. Then h : |t1 + t2 + ... | ≤ |t1| + |t2| + ... — exact match with the goal. 

That's ONE helper lemma (~8 lines) replacing each tower with 2-3 lines. The towers: let me count how many distinct big towers there are: grep abs_add_le count 57 in HTaylor5 — but many are inside `linarith [abs_add_le ...]` lists (the tower is one giant term). Let me look at the structure of occurrences: the pattern `linarith [abs_add_le` with nested calls = the tower. Count `linarith \[abs_add_le`: 

Also in TM5Kernel 69 occurrences — similar towers? Check pattern later.

Alternatively a tactic: since goal is `|X| ≤ Y` with X,Y sums, `gcongr`? No.

Actually simplest robust tactic for these: 
```
refine (abs_add_le _ _).trans ?_
...
```
still a chain per term.

Better: generalize via `abs_sum_le_sum_abs`? If I can express both sides as Finset sums... no.

The list lemma is good. Usage sites need the terms in a list literal — but terms contain `∑ s ∈ ..., ...` expressions with commas inside — list literal `[A, B]` where A contains commas inside ∑ binder notation... `∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x` — the comma inside is fine in term position within list literal? List literal `[x, y]` parses terms; the ∑ notation contains a comma but it's inside term syntax, no ambiguity. Yes fine.

OK. But how many usage sites? Let me find `linarith [abs_add_le` occurrences and multi-line towers. Also check TM5Kernel towers shape. Do this analysis now (read-only, safe during build).

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && grep -n 'linarith \[abs_add_…`)
<!-- call_id: tool_JfnbCXaEyPWAPvLhFKi5iaX2 -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && grep -n 'linarith \\[abs_add_le\\|linarith \\[abs_add' Protect4/HTaylor5.lean Protect4/TM5Kernel.lean Protect4/TM5SWAR.lean | head; echo '==='; awk '/abs_add_le/ {print FILENAME\": \"NR\": \"substr($0,1,60)}' Protect4/TM5Kernel.lean | head -15"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && grep -n 'linarith \[abs_add_…`)</summary>

<!-- call_id: tool_JfnbCXaEyPWAPvLhFKi5iaX2 -->
Protect4/HTaylor5.lean:1693:    linarith [abs_add_le
Protect4/HTaylor5.lean:3197:        linarith [abs_add_le (Pa 1 * Pb 7 + Pa 2 * Pb 6 + Pa 3 * Pb 5 + Pa 4 * Pb 4 + Pa 5 * Pb 3 + Pa 6 * Pb 2) (Pa 7 * Pb 1),
Protect4/HTaylor5.lean:3221:        linarith [abs_add_le (Pa 2 * Pb 7 + Pa 3 * Pb 6 + Pa 4 * Pb 5 + Pa 5 * Pb 4 + Pa 6 * Pb 3) (Pa 7 * Pb 2),
Protect4/HTaylor5.lean:3243:        linarith [abs_add_le (Pa 3 * Pb 7 + Pa 4 * Pb 6 + Pa 5 * Pb 5 + Pa 6 * Pb 4) (Pa 7 * Pb 3),
Protect4/HTaylor5.lean:3262:        linarith [abs_add_le (Pa 4 * Pb 7 + Pa 5 * Pb 6 + Pa 6 * Pb 5) (Pa 7 * Pb 4),
Protect4/HTaylor5.lean:3278:        linarith [abs_add_le (Pa 5 * Pb 7 + Pa 6 * Pb 6) (Pa 7 * Pb 5), abs_add_le (Pa 5 * Pb 7) (Pa 6 * Pb 6)]
Protect4/HTaylor5.lean:3334:    linarith [abs_add_le (T8 + T9 + T10 + T11 + T12 + T13 + T14) (Ea * PB + PA * Eb + Ea * Eb),
===
Protect4/TM5Kernel.lean: 739:     rw [this]; exact abs_add_le _ _
Protect4/TM5Kernel.lean: 766:     rw [this]; exact abs_add_le _ _
Protect4/TM5Kernel.lean: 797:     rw [this]; exact abs_add_le _ _
Protect4/TM5Kernel.lean: 834:     rw [this]; exact abs_add_le _ _
Protect4/TM5Kernel.lean: 880:     rw [this]; exact abs_add_le _ _
Protect4/TM5Kernel.lean: 1408:     rw [this]; exact abs_add_le _ _
Protect4/TM5Kernel.lean: 1430:     rw [this]; exact abs_add_le _ _
Protect4/TM5Kernel.lean: 1844:   have ht := abs_add_le (toReal t.c1_0 * z 0 + toReal t.c1_1
Protect4/TM5Kernel.lean: 1846:   have ht1 := abs_add_le (toReal t.c1_0 * z 0 + toReal t.c1_
Protect4/TM5Kernel.lean: 1848:   have ht2 := abs_add_le (toReal t.c1_0 * z 0 + toReal t.c1_
Protect4/TM5Kernel.lean: 1849:   have ht3 := abs_add_le (toReal t.c1_0 * z 0) (toReal t.c1_
Protect4/TM5Kernel.lean: 1854:   have h1 := abs_add_le (a + b + c + d) e
Protect4/TM5Kernel.lean: 1855:   have h2 := abs_add_le (a + b + c) d
Protect4/TM5Kernel.lean: 1856:   have h3 := abs_add_le (a + b) c
Protect4/TM5Kernel.lean: 1857:   have h4 := abs_add_le a b


</details>

<details><summary>Thinking</summary>

The abs_add_le usages are mostly small, reasonable ones (two-term splits), not all giant towers. Only a handful of true monsters (HTaylor5:1693 tower is the big one; 3334 medium). So the "collapse towers" win is small (~100 lines). 

Reality check on slimming value: the 34k lines are mostly *inherent* verification-engine and proof code. There's no big junk pile. The honest, high-yield slimming actions:

1. Basic.lean hello junk (delete file + imports) — trivial, do it.
2. Spot-collapse the one 65-line tower in HTaylor5 + any similar 20+ line towers — modest.
3. Beyond that, real slimming = restructuring proofs/modules, which is a big, judgment-heavy effort. 

Given the user said 开工 (start work) on both goals, I'll deliver 1+2 now and report honestly that large-scale slimming needs their direction (which files/modules to attack, or whether to drop the old committed chain files that the new strategy superseded).

Wait — actually there's potentially one more significant slim: the old committed chain (Reduction, GlobalBound, Center*, TightFrame*, Gram*, Local*, Volume*, etc. — ~40 files, most of the 34k lines) was the *previous* proof strategy. The new strategy (5D charts) only needs: Sphericity, GramScore, FiveDimChart, Continuity, Octahedron, Relabeling, ScoreBounds, Matching... (from the new files' imports) + engines. If the user has moved on from the old approach, the old chain is dead weight. But deleting ~25 proved files is a huge, irreversible-content decision — the conjecture statement itself (BaoFourConjecture in Sphericity.lean) lives in the old chain. I should NOT delete those unilaterally; list them as a candidate and let the user decide. Auto mode says decide and continue... but "blast radius" guidance says confirm hard-to-undo actions. Deleting git-committed proved theorems is exactly that. I'll present the option.

Meanwhile: is the build done? It started ~5 min ago. The notification hasn't arrived. Let me check TaskOutput (non-blocking snapshot is allowed if needed — but guidance says prefer notifications; my next step needs the build green before editing files... I can prepare edits mentally but not write). Actually I can check status via TaskOutput snapshot since my next action depends on it.

</details>

#### Tool Call: TaskOutput (`bash-gbx8r07j`)
<!-- call_id: tool_6TP35GIcCPUhatsmspIf1hST -->
```json
{
  "task_id": "bash-gbx8r07j"
}
```

<details><summary>Tool Result: TaskOutput (`bash-gbx8r07j`)</summary>

<!-- call_id: tool_6TP35GIcCPUhatsmspIf1hST -->
Wall time: 210.864 seconds
retrieval_status: not_ready
task_id: bash-gbx8r07j
description: lake build 验证重命名
status: running
detached: true
timeout_ms: 3600000
kind: process
command: cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | tail -40
pid: 204891
parent_tool_call_id: tool_5PkJAH8wH3UHeDN0NOw1XXqK
output_size_bytes: 0
output_preview_bytes: 0
output_truncated: false
full_output_available: false

[output]
[no output available]

</details>

<details><summary>Thinking</summary>

Build still running (~3.5 min in). The HTaylor5/TM5SWAR self-tests with `decide +kernel` are probably the slow part — could take a long while (kernel reduction on huge Nat computations). While waiting, I can update the todo list to reflect actual progress and continue analysis that doesn't require editing files.

Todo list item 3 (分析导入图与未使用声明) is essentially done — I analyzed it. Item 4 needs reframing: dead-code removal turned out to be mostly intentional API; the real actionable slimming is: delete Basic.lean junk, collapse the big abs_add_le tower, and report file-level candidates for user decision. Let me update todos, then keep waiting for build. I should not edit files while the build runs.

Actually, while waiting I can also precisely identify the old-chain files NOT needed by the new strategy, as a proposal list (read-only). The new strategy needs (from imports): ConjectureAssembly → SOSCert6to4, FiveDimChart, Relabeling, Octahedron; SOSCert6to4 → Sphericity, GramScore, Continuity; FiveDimChart → GramScore, Octahedron; GramScore → ?; PhiHorner → SOSCert6to4, FiveDimChart; LocalMinorant → GramScore, ScoreBounds; TM5Kernel → FiveDimChart, LocalMinorant; TM5SWAR → TM5Kernel; HTaylor5 → Mathlib.

And the root Protect4.lean imports the full old chain. So old-chain files unreachable from the new roots = candidates for deletion IF user abandons old strategy. Let me compute reachability from {Protect4.lean, ConjectureAssembly, PhiHorner, HTaylor5, TM5SWAR} minus root... Actually root imports everything, so everything is reachable from root. The interesting set: files NOT reachable from the new-chain roots (ConjectureAssembly ∪ engines ∪ PhiHorner). Those are only pulled in by the old root. Let me compute that set now (read-only).

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && python3 - <<'EOF'
import os,…`)
<!-- call_id: tool_gttFrxPvhjwuHknPBZsrXxq8 -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && python3 - <<'EOF'\nimport os, re\ndeps = {}\nfor fn in os.listdir('Protect4'):\n    if fn.endswith('.lean'):\n        mod = 'Protect4.' + fn[:-5]\n        deps[mod] = set()\n        for line in open(f'Protect4/{fn}'):\n            m = re.match(r'import (Protect4\\.\\w+)', line)\n            if m: deps[mod].add(m.group(1))\nroots = ['Protect4.ConjectureAssembly', 'Protect4.PhiHorner', 'Protect4.HTaylor5', 'Protect4.TM5SWAR']\nreach = set()\nstack = list(roots)\nwhile stack:\n    m = stack.pop()\n    if m in reach: continue\n    reach.add(m)\n    stack.extend(deps.get(m, ()))\nallmods = set(deps) | {'Protect4'}\nunreach = sorted(allmods - reach)\ntotal = sum(len(open(f'Protect4/{m[9:]}.lean').read().splitlines()) for m in unreach if m in deps)\nprint(\"新链条（ConjectureAssembly/PhiHorner/HTaylor5/TM5SWAR）可达之外的模块：\")\nfor m in unreach:\n    if m in deps:\n        n = len(open(f'Protect4/{m[9:]}.lean').read().splitlines())\n        print(f\"  {m[9:]:30s} {n:6d} 行\")\nprint(f\"合计 {total} 行（仅被旧根 Protect4.lean 拉入）\")\nEOF"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && python3 - <<'EOF'
import os,…`)</summary>

<!-- call_id: tool_gttFrxPvhjwuHknPBZsrXxq8 -->
新链条（ConjectureAssembly/PhiHorner/HTaylor5/TM5SWAR）可达之外的模块：
  AreaPolynomial                    360 行
  Basic                               1 行
  BoxCuts                           126 行
  CenterAlgebra                      74 行
  Covariance                         42 行
  FaceSeparation                    120 行
  FirstVariation                    136 行
  GlobalBound                       146 行
  GlobalIdentity                     86 行
  GramChart                         400 行
  GramRealization                   164 行
  GramVariation                     275 行
  LocalFrame                        285 行
  LocalJet                          588 行
  LocalNeighborhood                 251 行
  LocalUniform                      462 行
  LowVolume                          27 行
  MatchingCounterexample            377 行
  MatrixCore                        108 行
  NearVolume                         86 行
  OppositeEdges                      35 行
  Reduction                          68 行
  RepeatedLabels                     91 行
  ShapeDeficit                      158 行
  ShortChord                        252 行
  TetrahedronBound                  199 行
  TightFrameBound                   404 行
  TightFrameClassification          180 行
  TightFrameComplement              202 行
  TightFrameGeometry                247 行
  TightFramePhases                  180 行
  TightFrameTheorem                  29 行
  VolumeCut                         192 行
  WhiteningAlgebra                   95 行
合计 6446 行（仅被旧根 Protect4.lean 拉入）


</details>

<details><summary>Thinking</summary>

6446 lines across 34 files are only reachable from the old root `Protect4.lean` — they're the old proof strategy. That's a concrete slimming proposal for the user.

Note: `Protect4.lean` root also pulls `Matching`, `ProofCore`, etc.? The reachable set from new roots includes: ConjectureAssembly, SOSCert6to4, FiveDimChart, Relabeling, Octahedron, Sphericity, GramScore, Continuity, ScoreBounds, LocalMinorant, TM5Kernel, TM5SWAR, PhiHorner, HTaylor5, Matching... wait Relabeling imports? It didn't show in deps output check. Whatever — 6446 lines is the candidate.

Now update the todo list and wait for build. Since I can't edit while building, I'll update todos to reflect:
1. done rename
2. in_progress build
3. done analysis (import graph + dead decls + old-chain candidate)
4. pending: junk removal + tower collapse after build; old-chain deletion awaiting user decision

Then wait for the build notification. I shouldn't do busy work. Let me update todos and end turn with a brief status.

</details>

#### Tool Call: TodoList
<!-- call_id: tool_eEFuUzUa7UNFFIDivCRcSL78 -->
```json
{
  "todos": [
    {
      "status": "done",
      "title": "全局重命名 BaoFour → Protect4（文件+内容+lakefile）"
    },
    {
      "status": "in_progress",
      "title": "lake build 验证重命名"
    },
    {
      "status": "done",
      "title": "分析导入图与未使用声明（结论：API 居多，旧链条 6446 行仅被旧根拉入）"
    },
    {
      "status": "pending",
      "title": "删除 Basic.lean 模板垃圾 + 折叠大段 abs_add_le 塔式证明"
    },
    {
      "status": "pending",
      "title": "等用户拍板：是否删除旧策略链条（34 个文件 / 6446 行）"
    }
  ]
}
```

<details><summary>Tool Result: TodoList</summary>

<!-- call_id: tool_eEFuUzUa7UNFFIDivCRcSL78 -->
Todo list updated.
Current todo list:
  [done] 全局重命名 BaoFour → Protect4（文件+内容+lakefile）
  [in_progress] lake build 验证重命名
  [done] 分析导入图与未使用声明（结论：API 居多，旧链条 6446 行仅被旧根拉入）
  [pending] 删除 Basic.lean 模板垃圾 + 折叠大段 abs_add_le 塔式证明
  [pending] 等用户拍板：是否删除旧策略链条（34 个文件 / 6446 行）

When "lake build 验证重命名" is finished, mark it done and set the next item in_progress; that update can go in the same response as your next tool call.

</details>

<details><summary>Thinking</summary>

Now I'm waiting for the build. I should end my turn with a brief status note since everything else requires the build to finish (can't edit files mid-build). Actually — can I do anything else useful read-only? I could pre-write the helper lemma design for the tower collapse. But writing it into the file must wait. I could stage the exact edit plan. Let me just end the turn with a concise status update; the build completion will notify me.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && ls .lake/build/lib/lean/Prot…`)
<!-- call_id: tool_fpumqul3Rc9AFYVb63RVqP3B -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && ls .lake/build/lib/lean/Protect4/*.olean 2>/dev/null | wc -l && ps aux | grep -c '[l]ake'"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && ls .lake/build/lib/lean/Prot…`)</summary>

<!-- call_id: tool_fpumqul3Rc9AFYVb63RVqP3B -->
25
5


</details>

<details><summary>Thinking</summary>

25/59 modules built so far (5 lake processes active). Still going. The kernel-heavy files (HTaylor5, TM5Kernel, TM5SWAR self-tests) will take the longest. I'll end the turn here; the completion notification will arrive.

</details>

构建进行中（25/59 个模块）。等构建完成的通知，随后立刻执行垃圾清理和证明折叠。

## Turn 4

### User

<notification id="task:bash-gbx8r07j:completed" category="task" type="task.completed" source_kind="background_task" source_id="bash-gbx8r07j">
Title: Background process completed
Severity: info
Wall time: 282.925 seconds
lake build 验证重命名 completed.
<output-file path="/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-gbx8r07j/output.log" bytes="1566">
Read the output file to retrieve the result: /home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-gbx8r07j/output.log
</output-file>
</notification>

### Assistant

#### Tool Call: Read (`/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b…`)
<!-- call_id: tool_uQFTKeTOBgwRqJdzbRDq7aj3 -->
```json
{
  "path": "/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-gbx8r07j/output.log"
}
```

<details><summary>Tool Result: Read (`/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b…`)</summary>

<!-- call_id: tool_uQFTKeTOBgwRqJdzbRDq7aj3 -->
1	
2	Note: This linter can be disabled with `set_option linter.style.header false`
3	✔ [18308/18322] Built Protect4.TightFrameComplement (3.0s)
4	⚠ [18310/18322] Built Protect4.TightFrameClassification (5.8s)
5	warning: Protect4/TightFrameClassification.lean:132:40: This simp argument is unused:
6	  norm_mul
7	
8	Hint: Omit it from the simp argument list.
9	  [apply] simp [m, hu1, hv1]
10	
11	Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
12	warning: Protect4/TightFrameClassification.lean:169:2: Unused tactic linter: `change (x (σ i)).dot (x (σ j)) = _` does not change the goal.
13	
14	Note: This linter can be disabled with `set_option linter.unusedTactic false`
15	⚠ [18312/18322] Built Protect4.TightFrameTheorem (2.4s)
16	warning: Protect4/TightFrameTheorem.lean:1:1: * `-/`:
17	Copyright too short!
18	
19	
20	Note: This linter can be disabled with `set_option linter.style.header false`
21	⚠ [18314/18322] Built Protect4.NearVolume (2.0s)
22	warning: Protect4/NearVolume.lean:1:1: * `-/`:
23	Copyright too short!
24	
25	
26	Note: This linter can be disabled with `set_option linter.style.header false`
27	⚠ [18316/18322] Built Protect4.Reduction (3.4s)
28	warning: Protect4/Reduction.lean:1:1: * `-/`:
29	Copyright too short!
30	
31	
32	Note: This linter can be disabled with `set_option linter.style.header false`
33	⚠ [18318/18322] Built Protect4.LowVolume (2.5s)
34	warning: Protect4/LowVolume.lean:1:1: * `-/`:
35	Copyright too short!
36	
37	
38	Note: This linter can be disabled with `set_option linter.style.header false`
39	✔ [18320/18322] Built Protect4 (2.4s)
40	Build completed successfully (18322 jobs).

</details>

<details><summary>Thinking</summary>

Rename build passed (only style warnings). Now execute the slimming:

1. Delete `Basic.lean` (`def hello`) and remove `import Protect4.Basic` from MatrixCore.lean and Protect4.lean root.
2. Collapse the big abs_add_le tower in HTaylor5 Sound.evalBound (lines ~1682-1746) using a generic list lemma.
3. Check other big towers? HTaylor5:3334 has a medium one — `linarith [abs_add_le (T8+...+T14) (...)...` — those one-liners are fine.
4. Rebuild.

For the tower collapse, add helper in HTaylor5 namespace (it's `BaoFour.HTaylor5`... now `Protect4.HTaylor5`). Actually the tower is in namespace `Protect4.HTaylor5` (section 3, inside the namespace). Helper lemma:

```lean
/-- Triangle inequality for a list of reals: `|∑ l| ≤ ∑ |l|`. -/
theorem abs_list_sum_le (l : List ℝ) : |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    calc |a + t.sum| ≤ |a| + |t.sum| := abs_add_le a t.sum
      _ ≤ |a| + (t.map abs).sum := add_le_add_left ih _
      _ = ((a :: t).map abs).sum := by simp [List.map_cons, List.sum_cons]
```

Wait: `((a::t).map abs).sum = |a| + (t.map abs).sum` by `simp` (map_cons, sum_cons gives `|a| + (t.map abs).sum + 0`? List.sum_cons : (a :: l).sum = a + l.sum. Actually in recent Mathlib, List.sum_cons : (a :: as).sum = a + as.sum. Good.

Then at the use site (HTaylor5:1682-1746):
```lean
  have htri : |f x - signedSlot t 0 0| ≤
      |A0| + ... + |A7| := by
    rw [heq]
    have h := abs_list_sum_le [A0term, ..., A7term]  -- 8 terms
    simpa only [List.map_cons, List.sum_cons, List.sum_nil, add_zero, add_assoc] using h
```
Careful: goal after rw [heq] is `|(A)+(B)+...| ≤ ...` where additions are left-assoc binary. List gives right-assoc `A + (B + (... + 0))`. simp only [add_assoc] normalizes left or right? `add_assoc : a + b + c = a + (b + c)` — simp with add_assoc as rewrite rule rewrites left-assoc to right-assoc. So `((a+b)+c)` → `a+(b+c)`. Good: with add_zero removing `+0`, the LHS/RHS become right-assoc, matching the list form. And |·| mapping: `map abs` on list of terms gives `|A| :: ...`, sum_cons expands. The `abs` in `map abs` — the function is `abs` (|·|). List.map abs [a,b] = [abs a, abs b] = [|a|, |b|] — displayed as |a|. simp only [List.map_cons, List.map_nil] handles.

But the current htri has 9 terms (f - sum, a00 - signedSlot, then 7 sums A1..A7). Let me write the replacement carefully against the actual code at 1682-1746.

Current:
```lean
  have htri : |f x - signedSlot t 0 0| ≤
      |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x| +
      |a 0 0 - signedSlot t 0 0| +
      |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
      ... (2..7) := by
    rw [heq]
    linarith [abs_add_le <huge nested tower>]
```

Replacement:
```lean
  have htri : |f x - signedSlot t 0 0| ≤
      |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x| +
      |a 0 0 - signedSlot t 0 0| +
      |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
      ... := by
    rw [heq]
    have h := abs_list_sum_le
      [f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x,
       a 0 0 - signedSlot t 0 0,
       ∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x,
       ... ]
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc] using h
```

Hmm — `simp only [add_assoc]` loops? add_assoc is confluent as simp rule (right-assoc normal form), fine.

One concern: after `simpa only [...] using h`, h's statement: `|[t1, t2, ..., t9].sum| ≤ (map abs [...]).sum`. sum_cons repeatedly → `t1 + (t2 + (... + (t9 + 0)))`; add_zero → drops the 0. add_assoc → right-assoc already, no-op. map: `abs t1 + (abs t2 + ...)`. So h becomes `|t1 + (t2 + ...)| ≤ |t1| + (|t2| + ...)`. Goal after rw[heq]: heq : f x - signedSlot = A1 + A2 + ... + A9 (left-assoc parse). simp-normalized goal? simpa also applies the simp set to the goal: goal gets normalized to right-assoc too. Then exact match. 

Risk: `simp only` on goal requires the goal's ≤ RHS to match syntactically after normalization. Both normalized with same rules → should match up to defeq. OK.

Also — will `abs` in `map abs` unify with `|·|`? `abs` is `Abs.abs` via `|x| = abs x` notation. Fine.

Where to put the helper: near top of HTaylor5 namespace, e.g., right after S_REAL section or just before `Sound.evalBound`. It's generic — could even be private. Name: `abs_list_sum_le`. Check no collision: my dead-decl script uses word-boundary grep — no existing `abs_list_sum_le`. 

Also similar tower at HTaylor5:3334? That one is `linarith [abs_add_le (T8+...) (...), abs_add_le ...]` one or two lines — fine as-is.

Are there other multi-line towers in HTaylor5? The 57 abs_add_le occurrences: most are small. Only the 1693 tower is giant. TM5Kernel's are small idioms.

Also Basic.lean deletion: MatrixCore imports Basic. Remove that import line; delete Basic.lean; remove from root Protect4.lean line 1.

Additionally, linter warnings exist (unused simp args, header copyright). Fixing those is cosmetic; skip except maybe not.

Bigger question: should I also proceed to delete the old chain? No — user decision pending. 

Execute now: 
1. Edit Basic removal.
2. Add helper + replace tower in HTaylor5.
3. Rebuild (full lake build; Basic deletion triggers rebuild of dependents — MatrixCore and everything importing it... root imports all anyway; changing HTaylor5 rebuilds it).

HTaylor5 takes how long to build? It was in the build that took ~5 min total for everything, so individually maybe 1-3 min (kernel self-test). Fine, background it.

</details>

#### Tool Call: TodoList
<!-- call_id: tool_eVsy8bS2LqKgdXxJmuAK8UNx -->
```json
{
  "todos": [
    {
      "status": "done",
      "title": "全局重命名 BaoFour → Protect4（文件+内容+lakefile）"
    },
    {
      "status": "done",
      "title": "lake build 验证重命名（通过，18322 jobs）"
    },
    {
      "status": "done",
      "title": "分析导入图与未使用声明（旧链条 6446 行仅被旧根拉入）"
    },
    {
      "status": "in_progress",
      "title": "删除 Basic.lean 模板垃圾 + 折叠大段 abs_add_le 塔式证明"
    },
    {
      "status": "pending",
      "title": "等用户拍板：是否删除旧策略链条（34 个文件 / 6446 行）"
    }
  ]
}
```

<details><summary>Tool Result: TodoList</summary>

<!-- call_id: tool_eVsy8bS2LqKgdXxJmuAK8UNx -->
Todo list updated.
Current todo list:
  [done] 全局重命名 BaoFour → Protect4（文件+内容+lakefile）
  [done] lake build 验证重命名（通过，18322 jobs）
  [done] 分析导入图与未使用声明（旧链条 6446 行仅被旧根拉入）
  [in_progress] 删除 Basic.lean 模板垃圾 + 折叠大段 abs_add_le 塔式证明
  [pending] 等用户拍板：是否删除旧策略链条（34 个文件 / 6446 行）

When "删除 Basic.lean 模板垃圾 + 折叠大段 abs_add_le 塔式证明" is finished, mark it done and set the next item in_progress; that update can go in the same response as your next tool call.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && git rm -q --cached Protect4/…`)
<!-- call_id: tool_jjnNfdp0g5wkNKssqKuGRIdz -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && git rm -q --cached Protect4/Basic.lean 2>/dev/null; rm Protect4/Basic.lean && sed -i '/^import Protect4\\.Basic$/d' Protect4/MatrixCore.lean Protect4.lean && head -3 Protect4/MatrixCore.lean && head -3 Protect4.lean && sed -n '1682,1696p' Protect4/HTaylor5.lean"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && git rm -q --cached Protect4/…`)</summary>

<!-- call_id: tool_jjnNfdp0g5wkNKssqKuGRIdz -->
import Mathlib
import Protect4.ProofCore

import Protect4.ProofCore
import Protect4.MatrixCore
import Protect4.Matching
  have htri : |f x - signedSlot t 0 0| ≤
      |f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x| +
      |a 0 0 - signedSlot t 0 0| +
      |∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| := by
    rw [heq]
    linarith [abs_add_le
      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
       (a 0 0 - signedSlot t 0 0) +
       (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x) +


</details>

<details><summary>Thinking</summary>

Basic.lean deleted. Now the tower replacement in HTaylor5. First add the helper lemma. Where? Just before `lemma Sound.evalBound` (line 1611) — inside namespace Protect4.HTaylor5, Mathlib imported. Then replace the htri proof (lines 1692-1744: `rw [heq]` + the giant linarith).

Let me view exact end of the tower to craft the Edit old_string precisely. The tower spans from `    rw [heq]` at 1692 to `  simp only [evalRad, nat_add_eq]; push_cast; simp only [add_div]` at 1745? No — htri ends with `linarith [...]` then line 1745 starts `simp only [evalRad...]`. Let me get exact lines 1740-1746.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && sed -n '1740,1747p' Protect4…`)
<!-- call_id: tool_vHls0oW2hzHxVA9RMOx7FfEe -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && sed -n '1740,1747p' Protect4/HTaylor5.lean"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && sed -n '1740,1747p' Protect4…`)</summary>

<!-- call_id: tool_vHls0oW2hzHxVA9RMOx7FfEe -->
       (a 0 0 - signedSlot t 0 0))
      (∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x),
      abs_add_le
      (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x)
      (a 0 0 - signedSlot t 0 0)]
  simp only [evalRad, nat_add_eq]; push_cast; simp only [add_div]
  linarith



</details>

<details><summary>Thinking</summary>

Now do the edits:

1. Insert helper lemma before `lemma Sound.evalBound` (line 1611). The text at 1606-1611:
```
private lemma sum_fin8_val (g : Fin 8 → Nat → ℝ) :
    (∑ d : Fin 8, g d d.val) =
      g 0 0 + g 1 1 + g 2 2 + g 3 3 + g 4 4 + g 5 5 + g 6 6 + g 7 7 := by
  rw [Fin.sum_univ_eight]; rfl

lemma Sound.evalBound ...
```
Insert between.

2. Replace `    rw [heq]\n    linarith [abs_add_le ...]` (lines 1692-1744) with the list-based proof.

The old_string for the tower is huge; I need it exactly. Instead, use sed with line ranges: replace lines 1693-1744 (the linarith tower) — safer with python. Actually the Edit tool needs exact text. Use python to do a line-range replacement — but the guidance prefers Edit tool... For a 52-line exact block, I'll construct old_string from what I've read (1692-1744). I have 1692-1696 and 1740-1744 but not 1697-1739 verbatim. Rather than reading all, use sed to delete line range and insert. Line numbers shift after first edit (helper insertion adds ~10 lines before 1692). Plan: do tower replacement FIRST (lines 1693-1744), then helper insertion (before old line 1611 → still 1611 since tower edit is after).

Tower replacement via sed: delete lines 1693-1744, insert new proof lines after line 1692. New proof:

```
    have h9 := abs_list_sum_le
      [f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x,
        a 0 0 - signedSlot t 0 0,
        ∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x]
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc] using h9
```

Careful about parsing: the list elements contain `∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, ...` — inside a list literal `[...]`, can a term contain top-level commas? The ∑ notation's commas are within term syntax, and list literals separate elements by commas at bracket level — Lean's parser handles this correctly since big operators' binders are parsed as part of the term. Yes, `[∑ x, f x, g]` is ambiguous?? Actually `[∑ x, f x, y]` — I recall list literals with terms containing commas at the same bracket level DO parse fine because `∑ x, f x` is one term and the parser continues after it expecting `,` or `]`. Hmm, actually there is a known pitfall: `![a, b, c]` vs terms with commas — it works because term parser is greedy and stops at the delimiting comma correctly. Big operator terms like `∑ x ∈ s, f x` end where the term ends. I'm fairly confident `[∑ i, f i, g]` parses as two elements. Let me double check with a tiny lean test later — safer: build only HTaylor5 and see.

Alternative safer approach avoiding the list: prove via `calc` using Fin 9? Or simply:

```
    rw [heq]
    iterate 8 refine (abs_add_le _ _).trans ?_  -- no such tactic
```

Another approach: `have := abs_add_le` chains... The list approach is cleanest; I'll test-compile.

Wait, actually simpler: there's a mathlib lemma `abs_sum_le_sum_abs`? For Finset: `Finset.abs_sum_le_sum_abs`. And `Fin.sum_univ_eight`-style: `Fin.sum_univ_nine`? Hmm, does Mathlib have sum_univ up to higher? Mathlib has `Fin.sum_univ_two` through `Fin.sum_univ_six`? Actually it has up to `Fin.sum_univ_ten`? Let me not rely on that.

Alternatively express the whole thing as: 
```
    rw [heq]
    have h : ∀ l : List ℝ, |l.sum| ≤ (l.map abs).sum := abs_list_sum_le
    ...
```
same thing.

OK go with the list; verify by compiling. Also need add_assoc direction: simp only [add_assoc] rewrites `(a+b)+c → a+(b+c)` repeatedly: normal form right-assoc. List.sum_cons produces right-assoc `t1 + (t2 + ... (t9 + 0))`, then add_zero: `t9 + 0 → t9`. But simp only add_zero rewrites any `x + 0 → x`. Good. map: `List.map abs (a :: l) → abs a :: map abs l` via map_cons; nil via map_nil. sum via sum_cons/sum_nil. 

The goal after rw[heq] is `|t1 + t2 + ... + t9| ≤ |t1| + ... + |t9|` — wait, no: htri's goal (before rw) is already stated with the RHS as flat sums; rw [heq] rewrites LHS `|f x - signedSlot t 0 0|` into `|t1 + ... + t9|` where heq's RHS is left-associated `A + B + ... `. simp only [add_assoc] on goal normalizes both sides to right-assoc. h9 normalized likewise. Should close by `exact` after simpa (simpa = simp then exact). 

One more check — `abs_add_le` signature: `theorem abs_add_le (a b : α) : |a + b| ≤ |a| + |b|`. In the helper: `abs_add_le a t.sum`. 

Helper lemma placement and form:

```lean
/-- Triangle inequality over a list: `|l.sum| ≤ (l.map abs).sum`. -/
private theorem abs_list_sum_le (l : List ℝ) : |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    calc |a + t.sum| ≤ |a| + |t.sum| := abs_add_le a t.sum
      _ ≤ |a| + (t.map abs).sum := add_le_add_left ih _
      _ = ((a :: t).map abs).sum := by simp
```

`private` since only used in this file... it's generic; but private avoids polluting API and avoids dead-decl warnings later. Use private.

Placement: right before `lemma Sound.evalBound {t : HTaylor5}` — insert after sum_fin8_val block.

Also — will `simp` in the nil case close `|(0:ℝ)| ≤ 0`? nil: goal `|([] : List ℝ).sum| ≤ ([].map abs).sum` → `|0| ≤ 0` → simp [abs_zero]. `simp` should do it (simp knows abs_zero? `abs_zero` is a simp lemma, yes).

Now execute: two edits via Edit tool.

Edit 1: insert helper before Sound.evalBound:
old_string: `  rw [Fin.sum_univ_eight]; rfl\n\nlemma Sound.evalBound`
Wait sum_fin8_val is private lemma:
```
private lemma sum_fin8_val (g : Fin 8 → Nat → ℝ) :
    (∑ d : Fin 8, g d d.val) =
      g 0 0 + g 1 1 + g 2 2 + g 3 3 + g 4 4 + g 5 5 + g 6 6 + g 7 7 := by
  rw [Fin.sum_univ_eight]; rfl

/-- Radius around the constant midpoint `signedSlot t 0 0` enclosing `f(x)` on `[-r, r]^5`. -/
def evalRad (t : HTaylor5) : Nat :=
```
Insert helper between `rw [Fin.sum_univ_eight]; rfl` and the evalRad doc. Anchor on unique text: `  rw [Fin.sum_univ_eight]; rfl` — is it unique? grep later. Just include the doc line in old_string for uniqueness.

Edit 2: replace tower. Lines 1693-1744. old_string would be 52 lines — I have exact content of 1693-1696 and 1740-1744 only. Use sed/python for this one. I'll use python with line numbers.

Actually cleaner: use python to replace lines 1693-1744 with the new 13 lines. Line 1692 is `    rw [heq]` — keep. Verify line 1693 is `    linarith [abs_add_le` and 1744 is `      (a 0 0 - signedSlot t 0 0)]`. Confirmed above (1743-1744: `(f x - ∑...)`, `(a 0 0 - signedSlot t 0 0)]`).

</details>

现在插入辅助引理并替换塔式证明。

#### Tool Call: Edit (`/home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean`)
<!-- call_id: tool_CQDu7mD1f9Zts1AM88GZ3NdP -->
```json
{
  "new_string": "  rw [Fin.sum_univ_eight]; rfl\n\n/-- Triangle inequality over a list: `|l.sum| ≤ (l.map abs).sum`. -/\nprivate theorem abs_list_sum_le (l : List ℝ) : |l.sum| ≤ (l.map abs).sum := by\n  induction l with\n  | nil => simp\n  | cons a t ih =>\n    calc |a + t.sum| ≤ |a| + |t.sum| := abs_add_le a t.sum\n      _ ≤ |a| + (t.map abs).sum := add_le_add_left ih _\n      _ = ((a :: t).map abs).sum := by simp\n\n/-- Radius around the constant midpoint `signedSlot t 0 0` enclosing `f(x)` on `[-r, r]^5`. -/\ndef evalRad (t : HTaylor5) : Nat :=",
  "old_string": "  rw [Fin.sum_univ_eight]; rfl\n\n/-- Radius around the constant midpoint `signedSlot t 0 0` enclosing `f(x)` on `[-r, r]^5`. -/\ndef evalRad (t : HTaylor5) : Nat :=",
  "path": "/home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean"
}
```

<details><summary>Tool Result: Edit (`/home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean`)</summary>

<!-- call_id: tool_CQDu7mD1f9Zts1AM88GZ3NdP -->
old_string not found in /home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean, the file contents may be out of date. Please use the Read Tool to reload the content.


</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && grep -n 'sum_fin8_val\|Radiu…`)
<!-- call_id: tool_QK3AtkMSKh41r3MEJyxxeoIg -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && grep -n 'sum_fin8_val\\|Radius around the constant' Protect4/HTaylor5.lean | head; sed -n '1606,1612p' Protect4/HTaylor5.lean"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && grep -n 'sum_fin8_val\|Radiu…`)</summary>

<!-- call_id: tool_QK3AtkMSKh41r3MEJyxxeoIg -->
1594:/-- Radius around the constant midpoint `signedSlot t 0 0` enclosing `f(x)` on `[-r, r]^5`. -/
1606:private lemma sum_fin8_val (g : Fin 8 → Nat → ℝ) :
1673:      rw [sum_fin8_val (fun d k => ∑ s ∈ Finset.range N_SLOTS, a d s * monom k s x), hdeg0]
2122:      rw [sum_fin8_val (fun d k => ∑ s ∈ Finset.range N_SLOTS,
private lemma sum_fin8_val (g : Fin 8 → Nat → ℝ) :
    (∑ d : Fin 8, g d d.val) =
      g 0 0 + g 1 1 + g 2 2 + g 3 3 + g 4 4 + g 5 5 + g 6 6 + g 7 7 := by
  rw [Fin.sum_univ_eight]; rfl

lemma Sound.evalBound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (hs0 : Sound t r_real f) {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :


</details>

<details><summary>Thinking</summary>

The evalRad def is at 1594, BEFORE sum_fin8_val (1606). So the order is: evalRad, then sum_fin8_val, then Sound.evalBound. Insert helper between sum_fin8_val and Sound.evalBound.

</details>

#### Tool Call: Edit (`/home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean`)
<!-- call_id: tool_WqciSO8rRrI9jd9U4Na1y6MJ -->
```json
{
  "new_string": "  rw [Fin.sum_univ_eight]; rfl\n\n/-- Triangle inequality over a list: `|l.sum| ≤ (l.map abs).sum`. -/\nprivate theorem abs_list_sum_le (l : List ℝ) : |l.sum| ≤ (l.map abs).sum := by\n  induction l with\n  | nil => simp\n  | cons a t ih =>\n    calc |a + t.sum| ≤ |a| + |t.sum| := abs_add_le a t.sum\n      _ ≤ |a| + (t.map abs).sum := add_le_add_left ih _\n      _ = ((a :: t).map abs).sum := by simp\n\nlemma Sound.evalBound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}",
  "old_string": "  rw [Fin.sum_univ_eight]; rfl\n\nlemma Sound.evalBound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}",
  "path": "/home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean"
}
```

<details><summary>Tool Result: Edit (`/home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean`)</summary>

<!-- call_id: tool_WqciSO8rRrI9jd9U4Na1y6MJ -->
Replaced 1 occurrence in /home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean

</details>

<details><summary>Thinking</summary>

Helper inserted (10 lines added before old line 1611, so tower now at ~1702-1754). Now replace the tower with python line-based edit. First re-locate the tower lines.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && grep -n 'linarith \[abs_add_…`)
<!-- call_id: tool_oPbPwVcy5lQpzb77Zo5xuPnb -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && grep -n 'linarith \\[abs_add_le$' Protect4/HTaylor5.lean"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && grep -n 'linarith \[abs_add_…`)</summary>

<!-- call_id: tool_oPbPwVcy5lQpzb77Zo5xuPnb -->
1702:    linarith [abs_add_le


</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && sed -n '1700,1703p' Protect4…`)
<!-- call_id: tool_XqlVeQ3R9eA3JU5FAHdL6fOa -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && sed -n '1700,1703p' Protect4/HTaylor5.lean && awk 'NR>=1702 && NR<=1754' Protect4/HTaylor5.lean | tail -3 && sed -n '1755,1758p' Protect4/HTaylor5.lean"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && sed -n '1700,1703p' Protect4…`)</summary>

<!-- call_id: tool_XqlVeQ3R9eA3JU5FAHdL6fOa -->
      |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| := by
    rw [heq]
    linarith [abs_add_le
      ((f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x) +
      (f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x)
      (a 0 0 - signedSlot t 0 0)]
  simp only [evalRad, nat_add_eq]; push_cast; simp only [add_div]
  linarith

/-! ### Section 3A: Constant, Variable, Negation, Addition, Subtraction, Integer Scaling -/



</details>

<details><summary>Thinking</summary>

Tower spans lines 1702-1753 (ends with `(a 0 0 - signedSlot t 0 0)]` at 1753), followed by line 1754 `  simp only [evalRad...]`. Replace lines 1702-1753 with the new proof.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && python3 - <<'EOF'
path = 'Pr…`)
<!-- call_id: tool_CNi2euqjSue67rzzZMUZssW0 -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && python3 - <<'EOF'\npath = 'Protect4/HTaylor5.lean'\nlines = open(path).read().split('\\n')\nassert lines[1701].strip() == 'linarith [abs_add_le', lines[1701]\nassert lines[1752].rstrip().endswith('(a 0 0 - signedSlot t 0 0)]'), lines[1752]\nnew = '''    have h9 := abs_list_sum_le\n      [f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x,\n        a 0 0 - signedSlot t 0 0,\n        ∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x,\n        ∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x,\n        ∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x,\n        ∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x,\n        ∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x,\n        ∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x,\n        ∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x]\n    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc] using h9'''.split('\\n')\nlines[1701:1753] = new\nopen(path, 'w').write('\\n'.join(lines))\nprint('replaced', 52, 'lines with', len(new))\nEOF\nsed -n '1698,1716p' Protect4/HTaylor5.lean"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && python3 - <<'EOF'
path = 'Pr…`)</summary>

<!-- call_id: tool_CNi2euqjSue67rzzZMUZssW0 -->
replaced 52 lines with 11
      |∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x| +
      |∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x| := by
    rw [heq]
    have h9 := abs_list_sum_le
      [f x - ∑ d : Fin 8, ∑ s ∈ Finset.range N_SLOTS, a d s * monom d.val s x,
        a 0 0 - signedSlot t 0 0,
        ∑ s ∈ Finset.range N_SLOTS, a 1 s * monom 1 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 2 s * monom 2 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 3 s * monom 3 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 4 s * monom 4 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 5 s * monom 5 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 6 s * monom 6 s x,
        ∑ s ∈ Finset.range N_SLOTS, a 7 s * monom 7 s x]
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc] using h9
  simp only [evalRad, nat_add_eq]; push_cast; simp only [add_div]
  linarith

/-! ### Section 3A: Constant, Variable, Negation, Addition, Subtraction, Integer Scaling -/


</details>

<details><summary>Thinking</summary>

Replacement looks right. Now rebuild HTaylor5 to verify (it only depends on Mathlib, so single-module build is quick-ish apart from the kernel self-test). Also build everything downstream (PhiHorner? nothing imports HTaylor5 yet; but full build ensures root still fine after Basic removal — MatrixCore and its dependents rebuild). Run full lake build in background.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | tail -25`)
<!-- call_id: tool_vieHbhWrCHRUEpp9UW4wBe0R -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | tail -25",
  "description": "重建验证瘦身修改",
  "run_in_background": true,
  "timeout": 3600
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | tail -25`)</summary>

<!-- call_id: tool_vieHbhWrCHRUEpp9UW4wBe0R -->
task_id: bash-fhl1x1iz
pid: 206226
description: 重建验证瘦身修改
status: running
automatic_notification: true
next_step: The completion arrives automatically in a later turn — do NOT wait, poll, or call TaskOutput on it; continue with your current work.
next_step: Use TaskStop only if the task must be cancelled.
human_shell_hint: The task is visible in the background-task panel.

</details>

<details><summary>Thinking</summary>

While that builds, are there other similar slimming targets worth doing in the same pass? Let me look at SoundWith.abs_poly_le (lines ~1562-1603): it has h0, h1..h7 haves + `change ... ; linarith`. The h1..h7 haves are 8 lines specializing hterm — could be inlined into linarith? linarith can use `hterm 1` etc. directly: `linarith [h0, hterm 1, hterm 2, ..., hterm 7]`? hterm is a ∀ d hypothesis; linarith accepts terms? linarith [hterm 1, hterm 2] — yes, list entries are terms of propositions. That would remove 8 `have` lines + the change. Savings ~10 lines; but the `change` is needed? linarith works up to ring normalization, so change unnecessary. Minor win; but I can't edit the file while it's being built right now — the build reads HTaylor5 early. Any further HTaylor5 edits must wait for this build to finish.

Meanwhile, look at other files for slimming candidates that aren't in the current build's dependency order? All files are being built; editing any .lean during the build risks inconsistency. So: pause edits, prepare analysis only.

Other candidates (read-only):
1. `SoundWith.abs_poly_le` h1..h7 specialization (HTaylor5, after build).
2. The same pattern might repeat in evalBound: h1..h7 at old 1675-1681 feeding htri? In evalBound, h1..h7 used only in htri which I just replaced! Are h1..h7 (old lines 1675-1681) still needed? htri was their only consumer! Now htri uses the list version. But wait — h1..h7 are also used in the final `linarith` at old 1746 (`linarith` with no args uses all hyps in scope? No — `linarith` without brackets uses hypotheses from context? `linarith` uses the hypotheses in the local context automatically? Actually `linarith` does use local hypotheses by default? Yes: "linarith uses all hypotheses of the context"? No — linarith by default uses hypotheses that are (in)equalities? Let me recall: `linarith` "searches for a contradiction" using the hypotheses in context — yes, linarith automatically includes hypotheses from the local context (unlike `nlinarith` needing them too, both use context). Hmm, actually in Lean4 Mathlib, `linarith` does use all hypotheses in the local context by default (config `useDuplication`... no that's different). Yes, linarith includes context hypotheses automatically.

So the final `simp only [...]; linarith` may rely on hrem, hc0, h1..h7, h9/htri etc. from context. h1..h7 bounds might feed the final linarith. So keep them.

But `SoundWith.abs_poly_le`'s h1..h7 feed only its final linarith — replace 8 haves with direct specialization in linarith args? `linarith [hterm 1, ..., hterm 7]` — saves 8 lines. Meh, marginal; do it if build passes and I'm already touching the file? Each edit costs a rebuild cycle of HTaylor5 (~2-3 min?). Let me batch: wait for build, then do abs_poly_le compaction + rebuild once more.

Actually, let me reconsider scope and value. These micro-slimmings save tens of lines out of 34k. The user asked to 精简现有的lean代码 — the meaningful lever really is the old-chain decision (6446 lines). I'll finish the current safe pass, verify, and deliver a clear summary + the decision question in final message. (AskUserQuestion is banned in auto mode; I'll pose it as a plain question in text.)

While waiting, do a final check of other tower-like patterns >15 lines that my list lemma could collapse (in files I can edit after build). Search for 'linarith \[abs_add_le' multi-line: only the one I fixed. Search TM5Kernel for big blocks: the 69 abs_add_le are idiomatic one-liners. 

OK — wait for build. End turn with brief note.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && grep -rn -- '-\->\|rw \[show…`)
<!-- call_id: tool_hVaiBBwhINITZRLMZcx2NCT8 -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && grep -rn -- '-\\->\\|rw \\[show\\|apply_fun' Protect4/*.lean | head -5; grep -c 'fin_cases' Protect4/*.lean | sort -t: -k2 -rn | head -5"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && grep -rn -- '-\->\|rw \[show…`)</summary>

<!-- call_id: tool_hVaiBBwhINITZRLMZcx2NCT8 -->
Protect4/CenterBound.lean:65:  rw [show 1 / x ^ 3 + 1 / y ^ 3 = (x ^ 3 + y ^ 3) / (x * y) ^ 3 by
Protect4/CenterReduction.lean:67:  rw [show (U * V) ^ 2 = U ^ 2 * V ^ 2 by ring, hu, hv]
Protect4/CenterTheorem.lean:20:    rw [show d = gramDelta (a.dot b) (a.dot c) (b.dot c) from rfl,
Protect4/Continuity.lean:91:    rw [show q 0 = 0 from Equiv.swap_apply_of_ne_of_ne (by decide) hpj.symm, hpi]
Protect4/Continuity.lean:93:    rw [show q 1 = p.symm j from Equiv.swap_apply_left _ _, Equiv.apply_symm_apply]
Protect4/HTaylor5.lean:44
Protect4/TM5SWAR.lean:15
Protect4/TM5Kernel.lean:10
Protect4/FiveDimChart.lean:8
Protect4/LocalNeighborhood.lean:7


</details>

<details><summary>Thinking</summary>

Nothing actionable while the build runs (edits would corrupt it). The todo list still matches. I'll just end the turn with a one-line status.

</details>

#### Tool Call: TodoList
<!-- call_id: tool_cbXNEXcHO8n5VuZa1BZLMGFO -->
```json
{
  "todos": [
    {
      "status": "done",
      "title": "全局重命名 BaoFour → Protect4（文件+内容+lakefile）"
    },
    {
      "status": "done",
      "title": "lake build 验证重命名（通过，18322 jobs）"
    },
    {
      "status": "done",
      "title": "分析导入图与未使用声明（旧链条 6446 行仅被旧根拉入）"
    },
    {
      "status": "in_progress",
      "title": "删除 Basic.lean + 折叠 abs_add_le 塔（已改完，等重建验证）"
    },
    {
      "status": "pending",
      "title": "等用户拍板：是否删除旧策略链条（34 个文件 / 6446 行）"
    }
  ]
}
```

<details><summary>Tool Result: TodoList</summary>

<!-- call_id: tool_cbXNEXcHO8n5VuZa1BZLMGFO -->
Todo list updated.
Current todo list:
  [done] 全局重命名 BaoFour → Protect4（文件+内容+lakefile）
  [done] lake build 验证重命名（通过，18322 jobs）
  [done] 分析导入图与未使用声明（旧链条 6446 行仅被旧根拉入）
  [in_progress] 删除 Basic.lean + 折叠 abs_add_le 塔（已改完，等重建验证）
  [pending] 等用户拍板：是否删除旧策略链条（34 个文件 / 6446 行）

When "删除 Basic.lean + 折叠 abs_add_le 塔（已改完，等重建验证）" is finished, mark it done and set the next item in_progress; that update can go in the same response as your next tool call.

</details>

<details><summary>Thinking</summary>

Build is running; nothing else to do without risking it. End turn with a brief status.

</details>

#### Tool Call: TaskOutput (`bash-fhl1x1iz`)
<!-- call_id: tool_rG9jGK2GYCHLu1jIvsoYRLcr -->
```json
{
  "task_id": "bash-fhl1x1iz"
}
```

<details><summary>Tool Result: TaskOutput (`bash-fhl1x1iz`)</summary>

<!-- call_id: tool_rG9jGK2GYCHLu1jIvsoYRLcr -->
Wall time: 23.216 seconds
retrieval_status: not_ready
task_id: bash-fhl1x1iz
description: 重建验证瘦身修改
status: running
detached: true
timeout_ms: 3600000
kind: process
command: cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | tail -25
pid: 206226
parent_tool_call_id: tool_vieHbhWrCHRUEpp9UW4wBe0R
output_size_bytes: 0
output_preview_bytes: 0
output_truncated: false
full_output_available: false

[output]
[no output available]

</details>

<details><summary>Thinking</summary>

Build still running (~23s in, but HTaylor5 has heavy kernel checks — will take a few minutes). End turn; notification will arrive.

</details>

构建进行中。等完成通知后我会确认结果并汇总。

## Turn 5

### User

<notification id="task:bash-fhl1x1iz:completed" category="task" type="task.completed" source_kind="background_task" source_id="bash-fhl1x1iz">
Title: Background process completed
Severity: info
Wall time: 126.107 seconds
重建验证瘦身修改 completed.
<output-file path="/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-fhl1x1iz/output.log" bytes="831">
Read the output file to retrieve the result: /home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-fhl1x1iz/output.log
</output-file>
</notification>

### Assistant

#### Tool Call: Read (`/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b…`)
<!-- call_id: tool_rzSiI8CGYYqKtEM7nTRPaCaE -->
```json
{
  "path": "/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-fhl1x1iz/output.log"
}
```

<details><summary>Tool Result: Read (`/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b…`)</summary>

<!-- call_id: tool_rzSiI8CGYYqKtEM7nTRPaCaE -->
1	warning: Protect4/TightFrameTheorem.lean:1:1: * `-/`:
2	Copyright too short!
3	
4	
5	Note: This linter can be disabled with `set_option linter.style.header false`
6	⚠ [18312/18320] Built Protect4.NearVolume (2.0s)
7	warning: Protect4/NearVolume.lean:1:1: * `-/`:
8	Copyright too short!
9	
10	
11	Note: This linter can be disabled with `set_option linter.style.header false`
12	⚠ [18314/18320] Built Protect4.Reduction (3.4s)
13	warning: Protect4/Reduction.lean:1:1: * `-/`:
14	Copyright too short!
15	
16	
17	Note: This linter can be disabled with `set_option linter.style.header false`
18	⚠ [18316/18320] Built Protect4.LowVolume (2.5s)
19	warning: Protect4/LowVolume.lean:1:1: * `-/`:
20	Copyright too short!
21	
22	
23	Note: This linter can be disabled with `set_option linter.style.header false`
24	✔ [18318/18320] Built Protect4 (2.3s)
25	Build completed successfully (18320 jobs).

</details>

<details><summary>Thinking</summary>

Build passed (18320 jobs — two fewer than before because Basic module is gone). The tower collapse + helper lemma + Basic removal all verified.

Now, do I want to squeeze the abs_poly_le h1..h7 compaction? Marginal (~10 lines) and costs another 2-min build cycle. Value is low; I'll skip it and deliver.

Wrap up: clean up the analysis script I created? scripts/find_dead_decls.py — it's a useful tool; keep it? It was my scaffolding. The guidance says delete files my runs created that the task doesn't need. It's borderline useful for future slimming. I'll keep it and mention it — actually it serves goal 2 (future dead-code checks). Keep, mention.

Also delete stale .lake artifacts referencing old BaoFour? .lake is gitignored build cache; stale BaoFour oleans remain but harmless. Lake build succeeded. Fine.

Check git status to report what changed. Then final summary with the old-chain decision question.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && git status --short | head -1…`)
<!-- call_id: tool_aMwNqlTbMYG1rcN529t3gx0E -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && git status --short | head -15 && git diff --stat HEAD | tail -3"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && git status --short | head -1…`)</summary>

<!-- call_id: tool_aMwNqlTbMYG1rcN529t3gx0E -->
 D BaoFour.lean
 D BaoFour/AntipodalScore.lean
 D BaoFour/AreaPolynomial.lean
 D BaoFour/Basic.lean
 D BaoFour/BoxCuts.lean
 D BaoFour/CenterAlgebra.lean
 D BaoFour/CenterBound.lean
 D BaoFour/CenterGeometry.lean
 D BaoFour/CenterReduction.lean
 D BaoFour/CenterTheorem.lean
 D BaoFour/Continuity.lean
 D BaoFour/Covariance.lean
 D BaoFour/FaceSeparation.lean
 D BaoFour/FirstVariation.lean
 D BaoFour/GlobalBound.lean
 lake-manifest.json                    |   2 +-
 lakefile.toml                         |   6 +-
 51 files changed, 4 insertions(+), 8695 deletions(-)


</details>

<details><summary>Thinking</summary>

Git sees the moves as deletes + untracked adds (unstaged). Fine — user can commit when ready; I was not asked to commit.

Now update todos to done and write the final summary, including the decision question about the old chain.

</details>

#### Tool Call: TodoList
<!-- call_id: tool_1V6Jwjr2puV2I1RGGMZxB8X2 -->
```json
{
  "todos": [
    {
      "status": "done",
      "title": "全局重命名 BaoFour → Protect4（文件+内容+lakefile）"
    },
    {
      "status": "done",
      "title": "lake build 验证（两次构建均通过）"
    },
    {
      "status": "done",
      "title": "分析导入图与未使用声明（旧链条 6446 行仅被旧根拉入）"
    },
    {
      "status": "done",
      "title": "删除 Basic.lean + 折叠 abs_add_le 塔（构建验证通过）"
    },
    {
      "status": "pending",
      "title": "等用户拍板：是否删除旧策略链条（34 个文件 / 6446 行）"
    }
  ]
}
```

<details><summary>Tool Result: TodoList</summary>

<!-- call_id: tool_1V6Jwjr2puV2I1RGGMZxB8X2 -->
Todo list updated.
Current todo list:
  [done] 全局重命名 BaoFour → Protect4（文件+内容+lakefile）
  [done] lake build 验证（两次构建均通过）
  [done] 分析导入图与未使用声明（旧链条 6446 行仅被旧根拉入）
  [done] 删除 Basic.lean + 折叠 abs_add_le 塔（构建验证通过）
  [pending] 等用户拍板：是否删除旧策略链条（34 个文件 / 6446 行）

No item is in_progress. Mark the one you are working on as in_progress.

</details>

两项任务都已落地，构建全部通过。汇总如下：

## 1. 全局重命名 BaoFour → Protect4 ✅

- 目录 `BaoFour/` → `Protect4/`，根文件 `BaoFour.lean` → `Protect4.lean`，56 个 lean 文件内容全部替换（含小写 `baoFourConjecture` → `protect4Conjecture`）
- `lakefile.toml`（包名、defaultTargets、lean_lib）、`lake-manifest.json`、`LocalOctahedron.md` 同步更新
- 全库已无 `BaoFour` 残留；`lake build` 通过（18322 jobs）

## 2. 精简 ✅（安全部分）+ 一个待你拍板的决定

**已做：**
- 删掉 `Basic.lean`——整个文件只有模板垃圾 `def hello := "world"`，并移除两处 `import Protect4.Basic`
- 折叠 `HTaylor5.lean` 中 `Sound.evalBound` 的 52 行 `linarith [abs_add_le ...]` 嵌套塔：新增一个 8 行辅助引理 `abs_list_sum_le`（List 版本三角不等式），使用处变成 11 行；净减约 40 行
- 写了 `scripts/find_dead_decls.py`（全库未引用声明扫描器），留作后续精简工具

**关键发现——真正的精简空间在这里：** 我做了全库未引用声明扫描（1958 个声明、151 个零引用），但其中绝大多数是**故意保留的 API**（PhiHorner 的常数区间包络、三个验证引擎的 soundness 定理、顶层主定理），不能删。真正的大头是不依赖分析解决不了的：

**旧策略链条共 34 个文件、6446 行**，只被旧根 `Protect4.lean` 拉入，新证明路线（ConjectureAssembly / PhiHorner / HTaylor5 / TM5SWAR）完全不需要它们。包括 `TightFrame*`（6 个文件）、`Local*`（4 个）、`GramChart`/`GramRealization`/`GramVariation`、`VolumeCut`/`NearVolume`/`LowVolume`、`BoxCuts`、`ShortChord`、`MatchingCounterexample` 等。

**要我把这 34 个旧文件删掉吗？**（同时精简 `Protect4.lean` 的 import 列表）这是不可逆地删除已证明的数学内容，所以等你确认。如果删，全库将从约 3.4 万行降到约 2.7 万行，构建也会快不少。

## Turn 6

### User

删掉

### Assistant

<details><summary>Thinking</summary>

User confirms: delete the 34 old-chain files. Plan:

1. Delete the 34 files listed by my reachability analysis (unreachable from ConjectureAssembly/PhiHorner/HTaylor5/TM5SWAR roots).
2. Fix imports: files that are KEPT but import deleted modules need their imports fixed. Also root Protect4.lean imports everything — rewrite its import list to only kept modules.
3. Rebuild.

Careful: my earlier reachability computation said these 34 are unreachable from the new roots. But kept files might import deleted ones! E.g., ScoreBounds imports? LocalMinorant imports ScoreBounds (kept). Does any kept file import a to-be-deleted file? The reachability analysis says no: anything reachable from new roots is kept; deleted set = unreachable. But kept files' imports were transitively followed, so no kept file imports a deleted one. Except — root Protect4.lean imports deleted modules; must trim.

Also the deleted list included files that kept files import? No — by construction unreachable means no kept file imports them.

Wait, one subtlety: the analysis treated `roots = [ConjectureAssembly, PhiHorner, HTaylor5, TM5SWAR]`, and Protect4.lean wasn't a node in deps (it's the root file with imports; my script built deps only from Protect4/ dir, and `allmods = set(deps) | {'Protect4'}` — Protect4 had no deps entry, fine).

Let me recompute the exact list freshly (files changed since), delete, rewrite Protect4.lean, check `lake build`.

Also Sphericity.lean — kept (SOSCert6to4 imports it, and it defines BaoFourConjecture... now Protect4Conjecture). Check its imports don't include deleted files — reachability says fine.

Steps:
1. Recompute unreachable set.
2. git rm / rm those files.
3. Rewrite Protect4.lean with only kept imports (in dependency-friendly order — actually order doesn't matter for imports).
4. Also check scripts/check_matching_counterexample.py references deleted modules? It's a python script; check it references BaoFour/Protect4 names — earlier grep showed no matches, but check again for module names of deleted files.
5. Rebuild.

Also LocalOctahedron.md references `BaoFour.Local.octahedral_neighborhood` (now Protect4.Local.*) — LocalNeighborhood.lean is being deleted! The md is documentation of the old approach. Should I delete the md too? It's inside Protect4/ dir — documentation for deleted module. I'll delete it as part of the old chain cleanup (it documents Protect4.Local which will be gone). Mention it.

Execute.

</details>

好，删除旧链条。先重新精确计算不可达集合，然后删文件、重写根 import、重建。

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && python3 - <<'EOF'
import os,…`)
<!-- call_id: tool_4HGkb4XmHCHgztPUWZIQEPe0 -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && python3 - <<'EOF'\nimport os, re, subprocess\ndeps = {}\nfor fn in os.listdir('Protect4'):\n    if fn.endswith('.lean'):\n        mod = 'Protect4.' + fn[:-5]\n        deps[mod] = set()\n        for line in open(f'Protect4/{fn}'):\n            m = re.match(r'import (Protect4\\.\\w+)', line)\n            if m: deps[mod].add(m.group(1))\nroots = ['Protect4.ConjectureAssembly', 'Protect4.PhiHorner', 'Protect4.HTaylor5', 'Protect4.TM5SWAR']\nreach, stack = set(), list(roots)\nwhile stack:\n    m = stack.pop()\n    if m in reach: continue\n    reach.add(m); stack.extend(deps.get(m, ()))\nunreach = sorted(set(deps) - reach)\nfor m in unreach:\n    subprocess.run(['rm', f'Protect4/{m[9:]}.lean'], check=True)\nprint('deleted:', len(unreach))\nprint('\\n'.join(m[9:] for m in unreach))\nprint('kept:', sorted(m[9:] for m in reach if m in deps))\nEOF"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && python3 - <<'EOF'
import os,…`)</summary>

<!-- call_id: tool_4HGkb4XmHCHgztPUWZIQEPe0 -->
deleted: 33
AreaPolynomial
BoxCuts
CenterAlgebra
Covariance
FaceSeparation
FirstVariation
GlobalBound
GlobalIdentity
GramChart
GramRealization
GramVariation
LocalFrame
LocalJet
LocalNeighborhood
LocalUniform
LowVolume
MatchingCounterexample
MatrixCore
NearVolume
OppositeEdges
Reduction
RepeatedLabels
ShapeDeficit
ShortChord
TetrahedronBound
TightFrameBound
TightFrameClassification
TightFrameComplement
TightFrameGeometry
TightFramePhases
TightFrameTheorem
VolumeCut
WhiteningAlgebra
kept: ['AntipodalScore', 'CenterBound', 'CenterGeometry', 'CenterReduction', 'CenterTheorem', 'ConjectureAssembly', 'Continuity', 'FiveDimChart', 'GramScore', 'HTaylor5', 'LocalMinorant', 'Matching', 'Octahedron', 'PhiHorner', 'ProofCore', 'Relabeling', 'SOSCert6to4', 'ScoreBounds', 'Sphericity', 'TM5Kernel', 'TM5SWAR']


</details>

<details><summary>Thinking</summary>

33 files deleted (Basic was already gone, so 34-1=33). Kept: 21 modules.

Now:
1. Rewrite Protect4.lean to import only kept modules.
2. Delete LocalOctahedron.md (documents deleted Protect4.Local).
3. Check kept files don't import deleted ones (by construction they don't, but CenterBound/CenterGeometry/CenterReduction/CenterTheorem/AntipodalScore/Matching/ProofCore — are these still needed? They're kept because reachable... wait, who imports Center*? Let me check: they were in `reach`. Which kept file imports CenterBound etc.? Probably ScoreBounds or Sphericity. Fine.)

But wait: are Center*/AntipodalScore/Matching/ProofCore reachable? Yes, listed kept. OK.

4. Check scripts/check_matching_counterexample.py for references to deleted modules.
5. Check kept files for imports of deleted modules (sanity grep).
6. Rebuild.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && ls Protect4/*.md 2>/dev/null…`)
<!-- call_id: tool_6JF2g1sX6tcBZn89jRC22kLG -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && ls Protect4/*.md 2>/dev/null; grep -n 'Protect4\\|BaoFour' scripts/check_matching_counterexample.py | head -5; echo '=== 检查保留文件是否引用了已删模块 ==='; grep -h '^import Protect4' Protect4/*.lean Protect4.lean | sort -u | sed 's/import //' | while read m; do [ -f \"Protect4/${m#Protect4.}.lean\" ] || echo \"MISSING: $m\"; done"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && ls Protect4/*.md 2>/dev/null…`)</summary>

<!-- call_id: tool_6JF2g1sX6tcBZn89jRC22kLG -->
Protect4/LocalOctahedron.md
=== 检查保留文件是否引用了已删模块 ===
MISSING: Protect4.AreaPolynomial
MISSING: Protect4.CenterAlgebra
MISSING: Protect4.GlobalBound
MISSING: Protect4.GlobalIdentity
MISSING: Protect4.GramRealization
MISSING: Protect4.LocalJet
MISSING: Protect4.LowVolume
MISSING: Protect4.MatchingCounterexample
MISSING: Protect4.MatrixCore
MISSING: Protect4.NearVolume
MISSING: Protect4.OppositeEdges
MISSING: Protect4.Reduction
MISSING: Protect4.ShapeDeficit
MISSING: Protect4.TightFrameTheorem
MISSING: Protect4.WhiteningAlgebra


</details>

<details><summary>Thinking</summary>

The MISSING imports come from `Protect4.lean` root (it imports everything). But wait — 16 missing, all from root? Let me verify no kept module imports a missing one: the loop checked all files' imports together; need per-file. Check which files reference them:

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && grep -ln 'import Protect4.Ar…`)
<!-- call_id: tool_pToF1I5q9nbBueyCn3jBaaGq -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && grep -ln 'import Protect4.AreaPolynomial\\|import Protect4.CenterAlgebra\\|import Protect4.GlobalBound\\|import Protect4.GlobalIdentity\\|import Protect4.GramRealization\\|import Protect4.LocalJet\\|import Protect4.LowVolume\\|import Protect4.MatchingCounterexample\\|import Protect4.MatrixCore\\|import Protect4.NearVolume\\|import Protect4.OppositeEdges\\|import Protect4.Reduction\\|import Protect4.ShapeDeficit\\|import Protect4.TightFrameTheorem\\|import Protect4.WhiteningAlgebra' Protect4/*.lean"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && grep -ln 'import Protect4.Ar…`)</summary>

<!-- call_id: tool_pToF1I5q9nbBueyCn3jBaaGq -->
Process exited with code 1
Command failed with exit code: 1.

</details>

<details><summary>Thinking</summary>

Exit code 1 = no matches in Protect4/*.lean — so all those MISSING imports are only in the root `Protect4.lean`. Wait, but earlier the missing list included e.g. Protect4.MatrixCore — and MatrixCore.lean was deleted; earlier MatrixCore imported ProofCore. But grep found no kept file importing MatrixCore. But ProofCore — does anything import ProofCore now? Earlier MatrixCore imported ProofCore and root imported ProofCore. Now MatrixCore is gone. Is ProofCore still imported by anyone? It's in kept list (reachable). Who imports it — maybe root only now. That's fine for compilation (unused import just a warning), but if ONLY root imports it, is it truly needed? Reachability said it's reachable from new roots... my reachability script followed deps of roots. ProofCore was in `reach`, so some chain from a root reaches it. E.g., ScoreBounds or CenterGeometry might import ProofCore. OK.

Now rewrite root Protect4.lean to import exactly the kept 21 modules (alphabetical, previous style was grouped; keep simple alphabetical list). Also delete LocalOctahedron.md. Then rebuild.

</details>

缺失引用全部来自根文件。重写 `Protect4.lean`，删除旧文档，重建。

#### Tool Call: Write (`/home/ame/文档/ChatGPT/math/Protect4.lean`)
<!-- call_id: tool_BZ0wZL7HHUZcLT2Z7AfkFEKF -->
```json
{
  "content": "import Protect4.AntipodalScore\nimport Protect4.CenterBound\nimport Protect4.CenterGeometry\nimport Protect4.CenterReduction\nimport Protect4.CenterTheorem\nimport Protect4.ConjectureAssembly\nimport Protect4.Continuity\nimport Protect4.FiveDimChart\nimport Protect4.GramScore\nimport Protect4.HTaylor5\nimport Protect4.LocalMinorant\nimport Protect4.Matching\nimport Protect4.Octahedron\nimport Protect4.PhiHorner\nimport Protect4.ProofCore\nimport Protect4.Relabeling\nimport Protect4.SOSCert6to4\nimport Protect4.ScoreBounds\nimport Protect4.Sphericity\nimport Protect4.TM5Kernel\nimport Protect4.TM5SWAR\n",
  "path": "/home/ame/文档/ChatGPT/math/Protect4.lean"
}
```

<details><summary>Tool Result: Write (`/home/ame/文档/ChatGPT/math/Protect4.lean`)</summary>

<!-- call_id: tool_BZ0wZL7HHUZcLT2Z7AfkFEKF -->
Wrote 588 bytes to /home/ame/文档/ChatGPT/math/Protect4.lean

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && rm Protect4/LocalOctahedron.…`)
<!-- call_id: tool_rSunomEcRlGbzLHC6R6GNYt8 -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && rm Protect4/LocalOctahedron.md && wc -l Protect4/*.lean Protect4.lean | tail -1 && lake build 2>&1 | tail -25",
  "description": "删除旧链条后重建",
  "run_in_background": true,
  "timeout": 3600
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && rm Protect4/LocalOctahedron.…`)</summary>

<!-- call_id: tool_rSunomEcRlGbzLHC6R6GNYt8 -->
task_id: bash-i1khys97
pid: 206975
description: 删除旧链条后重建
status: running
automatic_notification: true
next_step: The completion arrives automatically in a later turn — do NOT wait, poll, or call TaskOutput on it; continue with your current work.
next_step: Use TaskStop only if the task must be cancelled.
human_shell_hint: The task is visible in the background-task panel.

</details>

<details><summary>Thinking</summary>

Build running. Update todos. End turn, wait for notification.

</details>

#### Tool Call: TodoList
<!-- call_id: tool_0PKiTIKp6s5TSi9rJgZgz5RT -->
```json
{
  "todos": [
    {
      "status": "done",
      "title": "全局重命名 BaoFour → Protect4（文件+内容+lakefile）"
    },
    {
      "status": "done",
      "title": "lake build 验证（两次构建均通过）"
    },
    {
      "status": "done",
      "title": "分析导入图与未使用声明（旧链条 6446 行仅被旧根拉入）"
    },
    {
      "status": "done",
      "title": "删除 Basic.lean + 折叠 abs_add_le 塔（构建验证通过）"
    },
    {
      "status": "in_progress",
      "title": "删除旧策略链条 33 个文件 + 重写根 import（等重建验证）"
    }
  ]
}
```

<details><summary>Tool Result: TodoList</summary>

<!-- call_id: tool_0PKiTIKp6s5TSi9rJgZgz5RT -->
Todo list updated.
Current todo list:
  [done] 全局重命名 BaoFour → Protect4（文件+内容+lakefile）
  [done] lake build 验证（两次构建均通过）
  [done] 分析导入图与未使用声明（旧链条 6446 行仅被旧根拉入）
  [done] 删除 Basic.lean + 折叠 abs_add_le 塔（构建验证通过）
  [in_progress] 删除旧策略链条 33 个文件 + 重写根 import（等重建验证）

"删除旧策略链条 33 个文件 + 重写根 import（等重建验证）" is the last open item. Once it is finished, mark it done before you write your final message; if it stays blocked or unfinished, keep it in_progress and say what remains in your reply.

</details>

删除已完成，重建正在后台验证。等构建结果出来我再汇总。

## Turn 7

### User

<notification id="task:bash-i1khys97:completed" category="task" type="task.completed" source_kind="background_task" source_id="bash-i1khys97">
Title: Background process completed
Severity: info
Wall time: 351.132 seconds
删除旧链条后重建 completed.
<output-file path="/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-i1khys97/output.log" bytes="1103">
Read the output file to retrieve the result: /home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-i1khys97/output.log
</output-file>
</notification>

### Assistant

#### Tool Call: Read (`/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b…`)
<!-- call_id: tool_GvJdbIhaU4ZBfzBp4vUNwc1H -->
```json
{
  "path": "/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-i1khys97/output.log"
}
```

<details><summary>Tool Result: Read (`/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b…`)</summary>

<!-- call_id: tool_GvJdbIhaU4ZBfzBp4vUNwc1H -->
1	  27723 总计
2	dn : DegNorms := computeDegNorms cfg pOut nOut
3	hdn :
4	  have dn := dn;
5	  (∀ d ≤ cfg.K, degL1 cfg.K pOut d + degL1 cfg.K nOut d = dn.deg d) ∧
6	    dn.m0 = degL1 cfg.K pOut 0 + degL1 cfg.K nOut 0 ∧
7	      dn.total = ∑ s ∈ Finset.range (mNSlots cfg.K), slot pOut s + ∑ s ∈ Finset.range (mNSlots cfg.K), slot nOut s
8	hcap_ok : dn.total.ble L1_CAP = true
9	hok : True
10	w : Fin 5 → ℝ
11	hw : ∀ (i : Fin 5), |w i| ≤ 1
12	hc_eq : evalPoly cfg.K c.1 c.2 w = evalPoly cfg.K acc.1 acc.2 w
13	heval_acc : evalPoly cfg.K acc.1 acc.2 w = 2 ^ cfg.K * evalPoly cfg.K t.pos t.neg (halfSub ax right w)
14	hdiv_eq : evalPoly cfg.K c.1 c.2 w / 2 ^ cfg.K = evalPoly cfg.K t.pos t.neg (halfSub ax right w)
15	hdisj_c : ∀ (s : ℕ), slot c.1 s = 0 ∨ slot c.2 s = 0
16	hsh_err :
17	  |evalPoly cfg.K t.pos t.neg (halfSub ax right w) -
18	        evalPoly cfg.K (shiftSlotsByWith cfg.keepKMask c.1 cfg.K) (shiftSlotsByWith cfg.keepKMask c.2 cfg.K) w| ≤
19	    radReal cfg.nMon
20	i : Fin 5
21	h✝ : ¬i = ax
22	⊢ |w i| ≤ 1
23	Some required targets logged failures:
24	- Protect4.HTaylor5
25	- Protect4.TM5SWAR
26	error: build failed

</details>

<details><summary>Thinking</summary>

Build failed with errors in Protect4.HTaylor5 and Protect4.TM5SWAR. The log tail shows a `guard`/`trace` state dump from TM5SWAR — it looks like a `fail_if_success` or a tactic state printed with "Some required targets logged failures". Hmm — "Some required targets logged failures: - Protect4.HTaylor5 - Protect4.TM5SWAR" — that's lake's summary of failing modules. The dump above (hypothesis context with `h✝ : ¬i = ax ⊢ |w i| ≤ 1`) is a tactic failure state from TM5SWAR.

Wait — did MY edits break HTaylor5? My tower replacement passed the previous build (bash-fhl1x1iz succeeded AFTER my edits — yes, that build included my HTaylor5 changes and passed 18320 jobs). So HTaylor5 failure now must be caused by... nothing changed in HTaylor5 since that successful build. Unless the failure is due to deleted files? HTaylor5 imports only Mathlib. So why would HTaylor5 fail now?!

Unless the failure is flaky (resource exhaustion, e.g. OOM during parallel build making kernel decide fail?) — `decide +kernel` self-tests are heavy; "Some required targets logged failures" with a tactic state dump suggests a real tactic failure in TM5SWAR (the dumped goal `|w i| ≤ 1` with hyp `hw : ∀ i, |w i| ≤ 1` — looks like a `simp`/`linarith` that should close by `exact hw i`... the dumped context shows h✝ : ¬i = ax so it's inside a case split where `simp` didn't finish?).

Hmm wait, maybe these modules were ALREADY failing in previous builds?? The rename build (bash-gbx8r07j) tail showed "Build completed successfully (18322 jobs)". And the second build (bash-fhl1x1iz) also "Build completed successfully (18320 jobs)". Both included HTaylor5 and TM5SWAR with my edits. So they passed twice, ~10 minutes ago.

What changed since? Deletion of 33 files + root rewrite. HTaylor5 doesn't import any deleted file. So why fail? Possibilities:
1. Flaky/nondeterministic failure — `decide +kernel` heavy computations might exceed some memory limit when build parallelism changed (fewer modules now → different scheduling). Or a `native`/`decide` proof that depends on available RAM.
2. The error output above might actually be from an `#guard_msgs`-style or a tactic logging... Actually the dump looks like it's from a failing `∀`-intro case in TM5SWAR's self-test or a proof with `by_cases i = ax` where after `simp` the goal `|w i| ≤ 1` remains with hw in context — could be a `fin_cases`/interval_cases discharge that normally works.

Get the full log to see both errors. The output file only has tail (command was `| tail -25`). Need to rerun lake build to capture full errors. Let me just rerun `lake build` and capture more output.

</details>

构建失败了，报错在 `HTaylor5` 和 `TM5SWAR`——但这两个文件本轮根本没改过，之前两次构建都通过。先看完整错误。

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | grep -B5 -…`)
<!-- call_id: tool_hfXbsHid5FdtLFpvd8aiKmbZ -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | grep -B5 -A40 'error' | head -120",
  "timeout": 300
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | grep -B5 -…`)</summary>

<!-- call_id: tool_hfXbsHid5FdtLFpvd8aiKmbZ -->
task_id: bash-iehd5c2r
pid: 208482
description: Bash: cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | grep -B5 -…
status: running
automatic_notification: true
next_step: The task now runs in the background. You will be automatically notified when it completes — do NOT wait, poll, or call TaskOutput on it; continue with your current work.
human_shell_hint: The task is visible in the background-task panel.

</details>

#### Tool Call: TaskOutput (`bash-iehd5c2r`)
<!-- call_id: tool_R2nYLr3CHskRP3uCwmXfqTn8 -->
```json
{
  "task_id": "bash-iehd5c2r"
}
```

<details><summary>Tool Result: TaskOutput (`bash-iehd5c2r`)</summary>

<!-- call_id: tool_R2nYLr3CHskRP3uCwmXfqTn8 -->
Wall time: 302.429 seconds
retrieval_status: not_ready
task_id: bash-iehd5c2r
description: Bash: cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | grep -B5 -…
status: running
detached: true
timeout_ms: 300000
kind: process
command: cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | grep -B5 -A40 'error' | head -120
pid: 208482
parent_tool_call_id: tool_hfXbsHid5FdtLFpvd8aiKmbZ
output_size_bytes: 0
output_preview_bytes: 0
output_truncated: false
full_output_available: false

[output]
[no output available]

</details>

<details><summary>Thinking</summary>

The command hit its 300s foreground timeout and moved to background, still running (lake build takes ~6 min). Wait for its notification.

</details>

#### Tool Call: TaskOutput (`bash-iehd5c2r`)
<!-- call_id: tool_oBY9emhajFXQySWcg7Chiuxs -->
```json
{
  "task_id": "bash-iehd5c2r"
}
```

<details><summary>Tool Result: TaskOutput (`bash-iehd5c2r`)</summary>

<!-- call_id: tool_oBY9emhajFXQySWcg7Chiuxs -->
Wall time: 303.743 seconds
retrieval_status: success
task_id: bash-iehd5c2r
description: Bash: cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | grep -B5 -…
status: completed
detached: true
timeout_ms: 300000
kind: process
command: cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | grep -B5 -A40 'error' | head -120
pid: 208482
exit_code: 0
parent_tool_call_id: tool_hfXbsHid5FdtLFpvd8aiKmbZ
output_path: /home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-iehd5c2r/output.log
output_size_bytes: 5975
output_preview_bytes: 5975
output_truncated: false
full_output_available: true
full_output_tool: Read
full_output_hint: The preview above is the complete output. Use the Read tool with the output_path if you need to re-read the full log later (parameters: path, line_offset, n_lines; read about 300 lines per page).

[output]

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:1583:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
error: Protect4/HTaylor5.lean:1617:35: Type mismatch
  add_le_add_left ih ?m.87
has type
  |t.sum| + ?m.87 ≤ (List.map abs t).sum + ?m.87
but is expected to have type
  |a| + |t.sum| ≤ |a| + (List.map abs t).sum
error: Protect4/HTaylor5.lean:1620:6: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
warning: Protect4/HTaylor5.lean:1918:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:1934:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2008:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2094:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2097:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2190:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2219:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2224:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2239:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2280:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2281:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2367:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2380:100: This line exceeds the 100 character limit, please shorten it!

Note: This linter can be disabled with `set_option linter.style.longLine false`
warning: Protect4/HTaylor5.lean:2440:100: This line exceeds the 100 character limit, please shorten it!
--
warning: Protect4/TM5SWAR.lean:1:1: * `-/`:
Copyright too short!


Note: This linter can be disabled with `set_option linter.style.header false`
error: Protect4/TM5SWAR.lean:1430:44: unsolved goals
B r : ℕ
hB : 0 < B
hr : r < B ^ 4
hB2 : 0 < B ^ 2
hB3 : 0 < B ^ 3
h1 : B * (r / B) + r % B = r
h2 : B * (r / B / B) + r / B % B = r / B
h3 : B * (r / B ^ 2 / B) + r / B ^ 2 % B = r / B ^ 2
hd2 : r / B / B = r / B ^ 2
⊢ r / (B ^ 2 * B) = r / B ^ 3
error: Protect4/TM5SWAR.lean:2392:72: Type mismatch
  Nat.ble_eq
has type
  (Nat.ble ?m.4 ?m.5 = true) = (?m.4 ≤ ?m.5)
but is expected to have type
  BIAS.ble a = true ↔ BIAS ≤ a
error: Protect4/TM5SWAR.lean:2496:25: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ?m.799 / ↑SCALE ≤ ?m.800 / ↑SCALE
in the target expression
  ↑{s ∈ Finset.range (mNSlots cfg.K) | isValidSlot cfg.K s = true}.card * ↑C / 1125899906842624 ≤
    ↑C * ↑cfg.nMon / 1125899906842624

cfg : SwarCfg
hcfg : cfg.Valid
sh keepMask pc nc : ℕ
hsh : sh < SW
hmk_lt : keepMask < 2 ^ (mNSlots cfg.K * SW)
hmk : ∀ (s : ℕ), slot keepMask s = if s < mNSlots cfg.K then 2 ^ (SW - sh) - 1 else 0
hp : pc < 2 ^ (mNSlots cfg.K * SW)
hn : nc < 2 ^ (mNSlots cfg.K * SW)
hvp : ValidSupport cfg.K pc
hvn : ValidSupport cfg.K nc
z : Fin 5 → ℝ
hz : ∀ (i : Fin 5), |z i| ≤ 1
pOut : ℕ := shiftSlotsByWith keepMask pc sh
nOut : ℕ := shiftSlotsByWith keepMask nc sh
hsp :
  shiftSlotsByWith keepMask pc sh < 2 ^ (mNSlots cfg.K * SW) ∧
    ∀ (s : ℕ), slot (shiftSlotsByWith keepMask pc sh) s = slot pc s / 2 ^ sh
hsn :
  shiftSlotsByWith keepMask nc sh < 2 ^ (mNSlots cfg.K * SW) ∧
    ∀ (s : ℕ), slot (shiftSlotsByWith keepMask nc sh) s = slot nc s / 2 ^ sh
hdiff_eq :
  evalPoly cfg.K pc nc z / 2 ^ sh - evalPoly cfg.K pOut nOut z =
    ∑ s ∈ Finset.range (mNSlots cfg.K) with isValidSlot cfg.K s = true,
      (↑(slot pc s) / 2 ^ sh - ↑(slot pc s / 2 ^ sh) - (↑(slot nc s) / 2 ^ sh - ↑(slot nc s / 2 ^ sh))) / ↑SCALE *
        monVal cfg.K s z
hcard : ↑{s ∈ Finset.range (mNSlots cfg.K) | isValidSlot cfg.K s = true}.card ≤ ↑cfg.nMon
C : ℕ
hC : ∀ (s : ℕ), |↑(slot pc s) / 2 ^ sh - ↑(slot pc s / 2 ^ sh) - (↑(slot nc s) / 2 ^ sh - ↑(slot nc s / 2 ^ sh))| ≤ ↑C
hstep :
  ∑ s ∈ Finset.range (mNSlots cfg.K) with isValidSlot cfg.K s = true,
      |(↑(slot pc s) / 2 ^ sh - ↑(slot pc s / 2 ^ sh) - (↑(slot nc s) / 2 ^ sh - ↑(slot nc s / 2 ^ sh))) / ↑SCALE *
          monVal cfg.K s z| ≤
    ∑ _s ∈ Finset.range (mNSlots cfg.K) with isValidSlot cfg.K _s = true, ↑C / ↑SCALE
⊢ ↑{s ∈ Finset.range (mNSlots cfg.K) | isValidSlot cfg.K s = true}.card * ↑C / 1125899906842624 ≤
    ↑C * ↑cfg.nMon / 1125899906842624
error: Protect4/TM5SWAR.lean:2595:6: unsolved goals
case neg
cfg : SwarCfg
hcfg : cfg.Valid


</details>

## Turn 8

### User

<notification id="task:bash-iehd5c2r:completed" category="task" type="task.completed" source_kind="background_task" source_id="bash-iehd5c2r">
Title: Background process completed
Severity: info
Wall time: 303.743 seconds
Bash: cd /home/ame/文档/ChatGPT/math && lake build 2>&1 | grep -B5 -… completed.
<output-file path="/home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-iehd5c2r/output.log" bytes="5975">
Read the output file to retrieve the result: /home/ame/.kimi-code/sessions/wd_math_ff2e8a1912ff/session_b24df929-c985-4a00-90c6-dc1a2545eb03/agents/main/tasks/bash-iehd5c2r/output.log
</output-file>
</notification>

### Assistant

<details><summary>Thinking</summary>

Wait — this is very confusing. The errors are in code I did NOT touch:

1. `HTaylor5.lean:1617:35`: `add_le_add_left ih ?m.87` type mismatch — that's in MY helper lemma `abs_list_sum_le`! Line 1617 is my calc step `_ ≤ |a| + (t.map abs).sum := add_le_add_left ih _`. 

Wait: `add_le_add_left : a ≤ b → ∀ c, c + a ≤ c + b`. So `add_le_add_left ih (|a|)` gives `|a| + |t.sum| ≤ |a| + (t.map abs).sum` — that should be right... The error says it has type `|t.sum| + ?m.87 ≤ (List.map abs t).sum + ?m.87` — so `add_le_add_left` here has signature `a ≤ b → (c : α) → a + c ≤ b + c` (adding on the RIGHT)! In this Mathlib version, `add_le_add_left : a ≤ b → ∀ c, c + a ≤ c + b`? The elaborated result shows `|t.sum| + ?m ≤ ... + ?m`, meaning the argument order is `add_le_add_left (h : a ≤ b) (c) : a + c ≤ b + c`. So I need `add_le_add_right ih |a|`? Hmm wait, error shows the term `add_le_add_left ih ?m.87` has type `|t.sum| + ?m.87 ≤ (map abs t).sum + ?m.87`, expected `|a| + |t.sum| ≤ |a| + (map abs t).sum`. So this Mathlib's `add_le_add_left` adds on the right. Use `add_le_add_right`? No wait — to get `|a| + X ≤ |a| + Y` from `X ≤ Y`, with this order convention the lemma named `add_le_add_left` gives `X + c ≤ Y + c`. The one giving `c + X ≤ c + Y` would be `add_le_add_right`. Counterintuitive naming (named for which side is the variable?), but fine: use `add_le_add_right ih _`.

BUT — the previous build (bash-fhl1x1iz) succeeded with 18320 jobs! How?? My helper was in that build... 

OH WAIT. I see. Look at the second error: `HTaylor5.lean:1620:6: (kernel) deep recursion detected`. And the first error at 1617. Hmm, but the earlier build passed! Unless... the earlier build did NOT rebuild HTaylor5? No — my edits definitely changed it, and the build ran after. 18320 jobs (vs 18322) — only 2 fewer, consistent with Basic module removal... 

Hmm wait, actually. Let me re-check: bash-fhl1x1iz ran `lake build` after my edits and printed "Build completed successfully (18320 jobs)". If HTaylor5 had errors, it would have failed. So HTaylor5 with my helper PASSED at that point?! But now the same file fails at 1617 with a type mismatch in my helper?

Unless... line 1617 NOW is different from then! The TM5SWAR errors (1430, 2392, 2496, 2595) are in code I never touched, and they look like REAL pre-existing errors ("unsolved goals", "Type mismatch Nat.ble_eq", rewrite failures). These can't have passed 10 minutes ago and fail now — the file didn't change!

Unless the earlier "successful" builds were building STALE oleans! Key insight: Lake hashes file contents. If mtime/content unchanged, it reuses oleans. I did edit files, so hash changed...

Hold on — alternative explanation: the earlier builds succeeded because they used `lake build` which respects `defaultTargets`... no.

Hmm, actually wait. Maybe the earlier successful builds never rebuilt these files at all: did my `sed -i` on all files update mtimes? Yes. Content changed (BaoFour→Protect4). So Lake rebuilt everything, and it succeeded.

So how can TM5SWAR now have "unsolved goals" at line 1430 in code I never touched?? 

...Unless the module previously compiled had DIFFERENT content: is it possible that the sed replace changed something semantically? `BaoFour` → `Protect4` is purely nominal. TM5SWAR line 1430 error: `⊢ r / (B ^ 2 * B) = r / B ^ 3` unsolved — some `ring`-ish/norm_num failure. Line 2392: `Nat.ble_eq` type mismatch with `BIAS.ble`. Hmm `BIAS.ble a = true ↔ BIAS ≤ a` — BIAS is an abbrev for a Nat? `BIAS.ble`?? That's weird: `BIAS.ble a` — BIAS is a Nat (19342813113834066795298816), and `Nat.ble BIAS a`? The expected type shows `BIAS.ble a = true ↔ BIAS ≤ a` where BIAS is treated as a function?? If BIAS is `abbrev BIAS : Nat := ...`, then `BIAS.ble` unfolds to `Nat.ble BIAS`... and the rewrite with `Nat.ble_eq` should work up to unfolding. "Did not find pattern" suggests `BIAS.ble a` is not syntactically `Nat.ble BIAS a`?? With `abbrev` it should unfold during elaboration... These are elaboration-order fragilities.

WAIT. Critical realization: TM5Kernel.lean — TM5SWAR imports TM5Kernel. TM5Kernel was DELETED?? No — TM5Kernel is KEPT (in kept list). TM5Kernel.lean still exists. OK.

Hmm, what about `Protect4.LocalMinorant`? TM5SWAR imports LocalMinorant — kept.

So why would TM5SWAR now fail?? Let me think about what changed between the successful build fhl1x1iz and now:
1. Deleted 33 files.
2. Rewrote Protect4.lean.
3. Deleted LocalOctahedron.md.

None affect TM5SWAR's compilation... UNLESS the earlier builds never actually compiled TM5SWAR/HTaylor5! Check: 18320 jobs "completed successfully" — but maybe those modules were already built as oleans during... no wait, they were built during the rename build gbx8r07j (18322 jobs, success). Both engines' oleans existed from ~30 min ago. Between gbx8r07j and fhl1x1iz, I edited HTaylor5 (helper + tower) — so fhl1x1iz must have rebuilt HTaylor5... and it succeeded?!

Actually did it? My helper at the time — `add_le_add_left ih _` — if that were a type error, fhl1x1iz would have failed. It succeeded. So `add_le_add_left ih _` typechecked THEN. And now the SAME line errors?? That means the file CHANGED since fhl1x1iz... I haven't touched HTaylor5 since!

Unless... the error line numbers shifted and 1617 is NOT my helper. Let me check what's at HTaylor5:1617 and TM5SWAR:1430 now. Also "kernel deep recursion" at 1620.

OR: the successful fhl1x1iz build raced with my edits? No — fhl1x1iz STARTED after my edits completed.

Hmm wait, actually — did fhl1x1iz really rebuild HTaylor5? Output said "Build completed successfully (18320 jobs)". If HTaylor5 failed there, we'd see error. So it passed. 

Now, could the CURRENT failure be due to Lake rebuilding with a different environment — e.g., `lake build` (default target) vs building specific modules? No.

One more possibility: **the olean cache tricked the earlier build**. After my edits to HTaylor5, lake rebuilds it. It succeeded (fhl1x1iz). Fine.

Then I deleted files and rewrote root. Now lake rebuilds... why would it rebuild HTaylor5 and TM5SWAR at all? Their hashes didn't change! Unless `lake build` (default target) — the failures reported "Protect4.HTaylor5" and "Protect4.TM5SWAR" as "required targets logged failures". The previous failing build (i1khys97) showed those two modules failing. So SOMETHING invalidated them. What? Mathlib version? No.

OH. I bet I know: **i1khys97's `wc -l` and `rm` ran, then `lake build`**. Lake stores trace hashes including... the Lean toolchain and Mathlib. Unchanged.

Hmm, wait — could it be that the earlier builds were INCORRECTLY successful because lake used the old `BaoFour` oleans via stale trace info? When I renamed, hashes changed (content). Lake rebuilt. Success. 

You know what — rather than spinning theories, look at the actual current content at those lines. Maybe my mental model of "which line is my helper" is off because the file had Windows line endings or the Edit tool produced different results... Let me just READ the current HTaylor5:1606-1630 and TM5SWAR:1420-1440, 2385-2400.

Actually here's a much simpler theory!!! `decide +kernel` and `Nat` kernel computation: the selfTest theorems do enormous `decide` computations. "kernel deep recursion detected" at 1620 — near my helper?? My helper's `simp` at nil case... deep recursion in kernel at line 1620 col 6 — could be `by simp` being elaborated... no, kernel recursion happens in `decide`-style checking or `rfl` kernel checks.

Hmm hold on, maybe the truth is simpler: the earlier "successful" builds never typechecked these modules because LAKE FAILED to schedule them?? No...

Enough theorizing — READ the files.

</details>

奇怪——这些报错都在我没改过的代码里，但前两次构建明明通过了。先看当前这两个位置的代码。

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && sed -n '1606,1625p' Protect4…`)
<!-- call_id: tool_uq43c3CX4Ya7xOZgWpuA4MYY -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && sed -n '1606,1625p' Protect4/HTaylor5.lean && echo '=====' && sed -n '1420,1440p' Protect4/TM5SWAR.lean"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && sed -n '1606,1625p' Protect4…`)</summary>

<!-- call_id: tool_uq43c3CX4Ya7xOZgWpuA4MYY -->
private lemma sum_fin8_val (g : Fin 8 → Nat → ℝ) :
    (∑ d : Fin 8, g d d.val) =
      g 0 0 + g 1 1 + g 2 2 + g 3 3 + g 4 4 + g 5 5 + g 6 6 + g 7 7 := by
  rw [Fin.sum_univ_eight]; rfl

/-- Triangle inequality over a list: `|l.sum| ≤ (l.map abs).sum`. -/
private theorem abs_list_sum_le (l : List ℝ) : |l.sum| ≤ (l.map abs).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    calc |a + t.sum| ≤ |a| + |t.sum| := abs_add_le a t.sum
      _ ≤ |a| + (t.map abs).sum := add_le_add_left ih _
      _ = ((a :: t).map abs).sum := by simp

lemma Sound.evalBound {t : HTaylor5} {r_real : ℝ} {f : (Fin 5 → ℝ) → ℝ}
    (hs0 : Sound t r_real f) {x : Fin 5 → ℝ} (hx : ∀ i, |x i| ≤ r_real) :
    |f x - signedSlot t 0 0| ≤ (evalRad t : ℝ) / S_REAL := by
  rcases hs0 with ⟨a, hs⟩
  have hnx : normInf x ≤ r_real := normInf_le_iff.mpr hx
  have hm0 : monom 0 0 x = 1 := by
=====

/-- Base-`B` 4-digit reconstruction of any `r < B^4`. -/
private lemma base4_decomp {B r : Nat} (hB : 0 < B) (hr : r < B ^ 4) :
    r = (r / B ^ 3) * B ^ 3 + ((r / B ^ 2) % B) * B ^ 2 + ((r / B) % B) * B + r % B := by
  have hB2 : 0 < B ^ 2 := pow_pos hB 2
  have hB3 : 0 < B ^ 3 := pow_pos hB 3
  have h1 := Nat.div_add_mod r B
  have h2 := Nat.div_add_mod (r / B) B
  have h3 := Nat.div_add_mod (r / B ^ 2) B
  have hd2 : (r / B) / B = r / B ^ 2 := by rw [Nat.div_div_eq_div_mul]; congr 1; ring
  have hd3 : (r / B ^ 2) / B = r / B ^ 3 := by rw [Nat.div_div_eq_div_mul]
  rw [hd2] at h2
  rw [hd3] at h3
  have hpow2 : B ^ 2 = B * B := by ring
  have hpow3 : B ^ 3 = B * B * B := by ring
  nlinarith only [h1, h2, h3, hpow2, hpow3]

/-- Base-`B` 4-digit extraction for digits `< B`. -/
private lemma base4_digits {B e0 e1 e2 e3 : Nat}
    (h0 : e0 < B) (h1 : e1 < B) (h2 : e2 < B) (h3 : e3 < B) :
    let r := e0 * B ^ 3 + e1 * B ^ 2 + e2 * B + e3


</details>

<details><summary>Thinking</summary>

Now I see real issues:

1. **My helper** (HTaylor5:1617): `add_le_add_left ih _` — in this Mathlib version, `add_le_add_left : a ≤ b → ∀ c, a + c ≤ b + c`?? The error said the produced type was `|t.sum| + ?m ≤ (map abs t).sum + ?m` — so indeed in current Mathlib, `add_le_add_left h c : h.lhs + c ≤ h.rhs + c`?? Wait, that contradicts Mathlib convention... Actually Mathlib has BOTH:
   - `add_le_add_left : a ≤ b → ∀ c, c + a ≤ c + b` (in ordered add comm monoid)
   - Hmm, but the error shows otherwise. Wait, let me re-read: "has type `|t.sum| + ?m.87 ≤ (List.map abs t).sum + ?m.87`". So `add_le_add_left ih _` elaborated with ih : |t.sum| ≤ (map abs t).sum gives `|t.sum| + c ≤ (map abs t).sum + c`. So in THIS Mathlib (v4.36.0), the signature is `add_le_add_left : a ≤ b → ∀ (c : α), a + c ≤ b + c`?? That must mean it's the `CovariantClass` version or a newer refactor. Whatever the cause — the fix: use the correct lemma. For `c + a ≤ c + b` there is `add_le_add_right : a ≤ b → ∀ c, c + a ≤ c + b`? Conventionally `add_le_add_right : a ≤ b → ∀ c, a + c ≤ b + c`... ugh. In Mathlib: `add_le_add_left : a ≤ b → ∀ c, c + a ≤ c + b` and `add_le_add_right : a ≤ b → ∀ c, a + c ≤ b + c`. If the error shows `add_le_add_left ih c : |t.sum| + c ≤ ... + c`, then names were swapped/renamed in this version. Safest fix: avoid the named lemma: `by simp only []; exact add_le_add_left ih _`→ replace with `by have := ih; positivity...`. Simplest robust: 
   `_ ≤ |a| + (t.map abs).sum := by have := ih; linarith` — overkill. Or `add_le_add_right`... risky to guess. Use: `exact add_le_add_left ih _` → `exact add_le_add_right ih _`? One of them is right. Even more robust: `by simpa using congrArg (|a| + ·) ih`? no. Cleanest: 
   ```
   _ ≤ |a| + (t.map abs).sum := by
     have := ih
    -- goal c + X ≤ c + Y
     exact add_le_add_left' ...
   ```
   Just try `add_le_add_right ih _` and if it fails `add_le_add_left`. I can test quickly with a tiny lake env? Faster: write both variants and build. Actually cleanest no-guess: 
   `|a| + |t.sum| ≤ |a| + (t.map abs).sum` := `by gcongr; exact ih` — gcongr on `c + X ≤ c + Y` reduces to X ≤ Y then exact ih. `gcongr` is in Mathlib. 

2. **"kernel deep recursion detected" at HTaylor5:1620:6** — line 1620 is the `by simp` step? 1618 calc start... line 1620 = `_ = ((a :: t).map abs).sum := by simp`. Hmm col 6 "kernel deep recursion" — weird for a small simp. Wait, maybe line 1620 is something else now. 1613: /-- Triangle...; 1614: private theorem abs_list_sum_le...; 1615: induction; 1616: | nil => simp; 1617: | cons a t ih =>; 1618: calc |a + t.sum| ...; 1619: _ ≤ ... := add_le_add_left ih _; 1620: _ = ((a :: t).map abs).sum := by simp. Col 6 of 1620 = the `by simp`?? "kernel deep recursion" during elaboration of simp? Unusual but possible via some simp lemma's kernel typecheck with default maxRecDepth... Actually more likely: the error is a CASCADE — since 1619 failed, 1620's calc entry has a bad type, and the reported "kernel deep recursion" is secondary noise. Fix 1619 and it may vanish.

But THE BIG MYSTERY remains: how did build fhl1x1iz pass with this same code?! 

OH WAIT. I finally get it!! Look at the TM5SWAR errors: `base4_decomp` line 1430 `hd3 : (r / B ^ 2) / B = r / B ^ 3 := by rw [Nat.div_div_eq_div_mul]` — "unsolved goals ⊢ r / (B ^ 2 * B) = r / B ^ 3". This proof is incomplete pre-existing code! And TM5SWAR was supposedly built successfully twice... 

UNLESS: TM5SWAR.lean was NEVER successfully compiled because the earlier builds used STALE OLEAN FILES. Here's the mechanism: olean trace. When I did the rename via `sed -i`, all files changed → all rebuilt → succeeded. Hmm, but that build said 18322 jobs success...

Wait, actually, let me question the assumption that gbx8r07j's "Build completed successfully (18322 jobs)" included TM5SWAR/HTaylor5 elaboration success. "18322 jobs" with all those ticks — the tail only showed the last few lines. If it said "Build completed successfully", then yes, everything passed including these modules.

So: gbx8r07j (rename) PASSED with TM5SWAR intact. fhl1x1iz (my HTaylor5 edits) PASSED again. i1khys97 (deletions) FAILED in HTaylor5 (my helper — unchanged since fhl1x1iz?!) and TM5SWAR (untouched since... the rename sed).

This is logically impossible UNLESS the file contents changed between fhl1x1iz and i1khys97, or lake's view changed. File contents: I did NOT edit HTaylor5/TM5SWAR in between. Lake's view: I deleted 33 files — irrelevant to these two modules' hashes...

...UNLESS the successful builds were not actually typechecking these modules! Lake "Build completed successfully" — could it have SKIPPED these modules as "up to date" erroneously? Lake hashes inputs. Hmm.

Hmm wait, actually — did fhl1x1iz really rebuild HTaylor5? Let me reconsider: my Edit tool calls modified HTaylor5.lean. Then I ran lake build in background. It said 18320 jobs (2 fewer = Basic.lean + its olean? each module = several jobs). 18322 → 18320: removing Basic removes its module jobs. If HTaylor5 were rebuilt, fine, still counted.

OK here's another thought: maybe the errors ARE deterministic but were introduced by my sed rename breaking something subtle?? `baoFour` → `protect4`... in TM5SWAR, is there an identifier containing "BaoFour" as SUBSTRING of a longer name that after sed collides or changed meaning? No — errors like `r / (B ^ 2 * B) = r / B ^ 3` unsolved have nothing to do with names. `rw [Nat.div_div_eq_div_mul]` then congr 1; ring was the ORIGINAL code?? Wait no — original line: `have hd2 : (r / B) / B = r / B ^ 2 := by rw [Nat.div_div_eq_div_mul]; congr 1; ring` — that's hd2 (line 1429) which is FINE. hd3 at 1430: `by rw [Nat.div_div_eq_div_mul]` leaves goal `r / (B ^ 2 * B) = r / B ^ 3` — needs `congr 1; ring` too! This looks like PRE-EXISTING incomplete code... but then how did it ever compile?!

Hmm hm hm. Is it possible that the repository as committed has TM5SWAR.lean with these issues but the olean files in .lake were built from DIFFERENT (earlier, working) source, and lake's trace checking is based on... Lake stores a trace hash per module computed from file content hash + deps. If content matches → reuse. Content of TM5SWAR changed (sed rename) → hash changed → rebuild → and it FAILED?? But gbx8r07j said success!!

Let me look at gbx8r07j's log again: it showed "✔ [18320/18322] Built Protect4" and "Build completed successfully (18322 jobs)" — the visible ticks were for TightFrameComplement etc. I only saw tail -40. If TM5SWAR/HTaylor5 had failed, "Build completed successfully" would NOT print. So they passed. Deterministically, with the same Mathlib, same toolchain. `rw [Nat.div_div_eq_div_mul]` on `(r / B ^ 2) / B = r / B ^ 3`... produces `r / (B ^ 2 * B) = r / B ^ 3` and then the `by` block ENDS — unsolved goal — ERROR. Unless `rw` closes via rfl?? After rw, goal `r / (B^2 * B) = r / B^3`; rw tries rfl: is `B^2 * B` defeq to `B^3`? `B^3` unfolds to `B * B^2`? `pow` def: `B^3 = B * B^2 = B * (B * B^1) = B * (B * (B * B^0)) = B * (B * (B * 1))`. And `B^2 * B = (B * (B * 1)) * B`. NOT defeq (different association), so rfl fails... unless `Nat.pow` computes? B is a variable — no.

So `hd3` as written CANNOT compile. Therefore TM5SWAR.lean as it exists now cannot have compiled in gbx8r07j. CONTRADICTION with "Build completed successfully".

...unless what compiled was a DIFFERENT file content! Did my sed mangle something? Original file — wait, I never saw TM5SWAR's git HEAD content. Let me check git: TM5SWAR.lean is UNTRACKED (?? in git status). It was untracked from the start. Is it possible there are non-printing characters or the file I see now differs from what was built? My sed -i rewrote all files. sed preserves lines otherwise.

Hmm, hold on — maybe the answer is STUPIDLY simple: **the earlier builds were still running when I read "success"?** No, they completed.

Let me look at this from a totally different angle: maybe gbx8r07j succeeded because those modules WERE already successfully built BEFORE this session (the user's own earlier `lake build`), and lake did NOT rebuild them because... my sed DID change content. Hmm, but wait — did my sed actually run on these files BEFORE gbx8r07j started? Order: mv + sed (one Bash call), then gbx8r07j lake build. Yes, sed first.

OK, radical idea: check whether these two files have WINDOWS line endings or something that makes Lake's hash computation... no.

Actually, you know what? Let me test the simplest hypothesis: these modules fail NOW deterministically; maybe they failed in gbx8r07j too but lake still printed "Build completed successfully" because... `lake build` exit code? The task's output.log ended with "Build completed successfully (18322 jobs)". That string prints only on full success.

Hmm, wait — 18322 vs 18320... Let me count: did gbx8r07j maybe NOT rebuild HTaylor5/TM5SWAR because their olean hashes were VALID? The hash covers file content. sed changed content. REBUILD. It must have. And succeeded...

Let me just verify empirically what's happening: build ONLY TM5SWAR now and see if it fails deterministically; also `git stash`-free approach — check if there's a backup of original file content somewhere... The untracked files' original content is lost (sed in-place, no backup). BUT — the olean files from the successful builds contain the OLD compiled module! `.lake/build/lib/lean/Protect4/TM5SWAR.olean` built at 10:18-ish. Actually more useful: check the trace files.

Honestly, the most productive path: stop archaeologizing; the code as it exists NOW has real errors (pre-existing latent bugs in untracked WIP files, possibly the user's editor had unsaved buffer states or the files were mid-edit when earlier built — actually THAT's plausible!! The user might have been editing TM5SWAR/HTaylor5 in an editor with unsaved changes when the earlier builds ran... no wait, builds read from disk).

Whatever the cause: current state must compile. Fix the errors:

1. HTaylor5:1619 `add_le_add_left ih _` type mismatch → use `gcongr`-free robust fix.
2. HTaylor5:1620 kernel deep recursion → likely cascade; fix 1619 first.
3. TM5SWAR:1430 hd3 → add `; congr 1; ring` (mirror hd2). 
4. TM5SWAR:2392 `Nat.ble_eq` mismatch with `BIAS.ble` — need to see context.
5. TM5SWAR:2496 rw failure — see context.
6. TM5SWAR:2595 unsolved goals case neg — see context.

But wait — if TM5SWAR really never compiled with this content, there may be MANY more errors beyond these (the build stops at first errors per file? Lean reports all errors in a file usually). The log showed errors at 1430, 2392, 2496, 2595 — maybe more beyond head -120 cut. Also TM5Kernel passed this time? The failure list mentioned only HTaylor5 and TM5SWAR.

Hmm wait, actually now I doubt my doubt: could `lake build` earlier have succeeded with these exact errors because the user had set `weak` options?... No.

New theory that actually explains everything: **The earlier successful builds reused oleans via trace hash match because my sed didn't change those files' hashes?!** sed -i rewrites every file regardless. Hash changed. REBUILT. PASSED. IMPOSSIBLE if code has errors... 

...unless the code did NOT have errors then, and the files were modified AFTER gbx8r07j/fhl1x1iz but BEFORE i1khys97. Between fhl1x1iz and i1khys97 I ran: python deletion script, grep commands, Write Protect4.lean, rm LocalOctahedron.md, wc. NONE touched TM5SWAR/HTaylor5. 

UNLESS... THE USER edited the files in their editor between builds!! The user was active (they sent messages). If the user had TM5SWAR.lean open in an editor with unsaved changes... builds read disk. If the user SAVED changes between fhl1x1iz and i1khys97 — plausible! The user may have tweaked code in their editor during our conversation. Check mtimes!

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && ls -l --time-style='+%H:%M:%…`)
<!-- call_id: tool_GSqYrxd8TWVlCCmKSrsPHYrx -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && ls -l --time-style='+%H:%M:%S' Protect4/HTaylor5.lean Protect4/TM5SWAR.lean Protect4/TM5Kernel.lean Protect4/ConjectureAssembly.lean; date '+%H:%M:%S'; stat -c '%y %n' .lake/build/lib/lean/Protect4/HTaylor5.olean .lake/build/lib/lean/Protect4/TM5SWAR.olean 2>/dev/null"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && ls -l --time-style='+%H:%M:%…`)</summary>

<!-- call_id: tool_GSqYrxd8TWVlCCmKSrsPHYrx -->
-rw-r--r-- 1 ame ame  13380 10:15:22 Protect4/ConjectureAssembly.lean
-rw-r--r-- 1 ame ame 379190 10:21:29 Protect4/HTaylor5.lean
-rw-r--r-- 1 ame ame 422833 10:15:22 Protect4/TM5Kernel.lean
-rw-r--r-- 1 ame ame 300454 10:15:22 Protect4/TM5SWAR.lean
10:37:08
Command failed with exit code: 1.

</details>

<details><summary>Thinking</summary>

Timestamps:
- HTaylor5.lean: 10:21:29 — that's MY edit time (helper insertion + tower replacement). 
- TM5SWAR.lean: 10:15:22 — that's the sed rename time (mv/sed batch ran ~10:14-10:15).
- TM5Kernel.lean, ConjectureAssembly.lean: 10:15:22 (sed time).

So TM5SWAR was last written at 10:15:22 by MY sed. It has NOT been touched since. Yet it "built successfully" twice and now fails. HTaylor5 was written 10:21:29 by me, built successfully at ~10:26 (fhl1x1iz), now fails at my helper line.

So the SAME bytes compiled fine before and fail now. This means the difference is NOT file content — it's the ENVIRONMENT: the current `lake build` runs (i1khys97 and iehd5c2r) fail where gbx8r07j/fhl1x1iz succeeded. What changed environmentally? 

- Lean toolchain: same.
- Mathlib: same.
- .lake/packages: same.
- LAKEFILE: same since rename.
- Deleted modules: TM5SWAR imports TM5Kernel + FiveDimChart + LocalMinorant — all still exist.
- HTaylor5 imports Mathlib only.

Hmm, what about **memory/CPU pressure**? `decide +kernel` self-tests: "kernel deep recursion detected, use set_option maxRecDepth" — THAT is a resource-ish error but deterministic normally.

Wait wait. Actually — maybe the earlier builds did NOT actually rebuild these two modules! Lake's up-to-date check uses a "trace" stored in `.lake/build/ir/Protect4/*.trace` or in the olean's hash. If the hash matches, skip. My sed changed the files at 10:15:22. gbx8r07j started ~10:15:30 and built for ~5 min (10:20ish end). fhl1x1iz ~10:24-10:26 (126s). HTaylor5 edited 10:21:29, fhl1x1iz started 10:24 → rebuilt HTaylor5 → succeeded.

So fhl1x1iz DID compile current HTaylor5 successfully — including my helper with `add_le_add_left ih _` — and now i1khys97/iehd5c2r fail on it. Same bytes, same toolchain, same mathlib. IMPOSSIBLE unless state outside the file differs...

**Olean cache poisoning?** No — failures are deterministic type errors.

Hmm, actually, hold on: is it possible that i1khys97's build ran while I was DELETING files, and lake's build graph/plan included modules whose imports vanished mid-build, causing weird failures? i1khys97 started AFTER the deletion script finished (sequential &&). 

What about iehd5c2r — pure `lake build`, no concurrent changes, still fails. So current state deterministically fails.

And fhl1x1iz deterministically succeeded with identical HTaylor5 bytes?... Let me verify the premise: did fhl1x1iz actually recompile HTaylor5? Its duration was 126s. HTaylor5 alone takes ~60s+ (kernel self-test). Plausible. But is there any chance lake SKIPPED it due to hash coincidence? Content hash after my edit ≠ hash at gbx8r07j's run (edited between). So it rebuilt. And succeeded.

Ugh. Unless... **my Edit-tool changes at 10:21:29 were NOT what I think**. Timeline check: Edit calls happened right before fhl1x1iz. The mtime 10:21:29 matches. But WAIT — maybe I made a LATER edit? No.

Actually — you know what, let me question fhl1x1iz's success differently. Maybe lake built HTaylor5 SUCCESSFULLY because `add_le_add_left ih _` was FINE THEN, and the errors NOW are because... the elaboration result of `add_le_add_left` depends on... instance caches in Mathlib oleans? No, deterministic.

OK here's yet another angle: maybe the difference is `Protect4` ROOT module — in fhl1x1iz, root imported everything (including old chain). Mathlib/whatever options? Root has no options. Modules compile independently.

Honestly, debugging the metaphysics is less valuable than fixing. But the fixes for TM5SWAR worry me: `hd3` unsolved `r / (B^2 * B) = r / B^3` — this is INCOMPLETE SOURCE CODE in an untracked WIP file. The "successful builds" were almost certainly building something else... 

FINAL THEORY that actually fits all facts: **Lake did not rebuild HTaylor5/TM5SWAR in gbx8r07j/fhl1x1iz because it couldn't see the content change — because of the `sed -i` mtime trick?** Lake (via Lean) hashes file CONTENT, not mtime... Lake's trace for lean modules: it uses the input file's hash? Lake uses "traces" = hashes of file contents AND dependency traces. If content changed, trace differs, rebuild happens.

Hmm, but actually WAIT: does Lake hash the .lean SOURCE, or the resulting OLEAN? For input tracing it hashes sources. Source changed → rebuild → fail. Contradiction stands.

Let me just EMPIRICALLY test: run `lake build Protect4.TM5SWAR` right now and see it fail; then check whether `lake clean` + rebuild changes anything. Actually more diagnostic: `.lake/build/ir/Protect4/TM5SWAR.c` — Lean compiles to C? For `decide +kernel` there'd be heavy C. The existence of a .c/.o file proves it compiled at some point. But whether THAT compile was from current source...

Whatever — pragmatic decision: the current source has errors; fix them one by one until the build passes. That's the only path forward regardless of history. But: if these files "passed" before, maybe the user's disk had different content that got clobbered... by MY sed?! sed s/BaoFour/Protect4/g — could the ORIGINAL TM5SWAR have contained, say, `hd3 ... := by rw [Nat.div_div_eq_div_mul]` followed by more tactics on the SAME line that my sed... no, sed doesn't drop text.

Hmm, one more: ORIGINAL files might have had `BaoFour` inside these proofs?? Irrelevant to tactic errors.

Actually actually actually. WAIT. I just realized: maybe gbx8r07j and fhl1x1iz NEVER BUILT TM5SWAR because they CRASHED or the user-interrupted first turn... no, they printed success.

Let me look at Lake's trace data for TM5SWAR to see when it was actually last built:
- `.lake/build/lib/lean/Protect4/TM5SWAR.olean` mtime — the stat command failed (file missing?). The error output shows ls results then "Command failed" — stat failed because... olean MISSING! `stat` errored (exit 1) — the olean files don't exist! Because the recent failing builds DELETED them? No — failed builds don't delete oleans... unless lake removes stale outputs. If TM5SWAR.olean never existed → it was NEVER built successfully in this session!!! 

Check: ls .lake/build/lib/lean/Protect4/ | grep -i taylor. Earlier at 25-modules checkpoint I saw oleans for AntipodalScore, AreaPolynomial, Basic, CenterAlgebra, CenterBound — alphabetically early modules. HTaylor5/TM5SWAR are LATE alphabetically... Lake builds in dependency order, not alphabetical. HTaylor5 (Mathlib-only dep) could build early. Let me check what oleans exist NOW and their mtimes. If TM5SWAR.olean exists with mtime ~10:20, it WAS built then... and somehow now fails? An olean built from source X, source X unchanged, rebuild now fails — impossible. If TM5SWAR.olean does NOT exist or has old mtime from BEFORE the rename (i.e., BaoFour-era... but path is Protect4/TM5SWAR.olean — rename changed module name → new olean path → must rebuild)... 

AH WAIT. THAT'S IT!!! The `mv BaoFour Protect4` moved the SOURCE dir. The BUILD dir `.lake/build/lib/lean/BaoFour/` still has old oleans under old module names. New module names `Protect4.X` → olean paths `.lake/build/lib/lean/Protect4/X.olean` → ALL modules rebuild from scratch (which is why gbx8r07j took 18322 jobs and ~5 min — full rebuild). Fine.

So: did gbx8r07j build TM5SWAR.olean? If yes, current failures are impossible. Let me check file existence and mtimes directly.

</details>

#### Tool Call: Bash (`cd /home/ame/文档/ChatGPT/math && ls -l --time-style='+%H:%M:%…`)
<!-- call_id: tool_Qnz36xXTzrmyRfb4qFcPpfLm -->
```json
{
  "command": "cd /home/ame/文档/ChatGPT/math && ls -l --time-style='+%H:%M:%S' .lake/build/lib/lean/Protect4/ 2>/dev/null | grep -E 'HTaylor5|TM5|ConjectureAssembly|Sphericity'; echo '--- ir trace:'; ls -l --time-style='+%H:%M:%S' .lake/build/ir/Protect4/ 2>/dev/null | grep -E 'HTaylor5|TM5'"
}
```

<details><summary>Tool Result: Bash (`cd /home/ame/文档/ChatGPT/math && ls -l --time-style='+%H:%M:%…`)</summary>

<!-- call_id: tool_Qnz36xXTzrmyRfb4qFcPpfLm -->
-rw-rw-r-- 1 ame ame     34933 10:25:10 ConjectureAssembly.ilean
-rw-rw-r-- 1 ame ame        16 10:25:10 ConjectureAssembly.ilean.hash
-rw-rw-r-- 1 ame ame   1128080 10:25:10 ConjectureAssembly.olean
-rw-rw-r-- 1 ame ame        16 10:25:10 ConjectureAssembly.olean.hash
-rw-rw-r-- 1 ame ame      3232 10:25:10 ConjectureAssembly.trace
-rw-rw-r-- 1 ame ame      9717 10:17:56 Sphericity.ilean
-rw-rw-r-- 1 ame ame        16 10:17:57 Sphericity.ilean.hash
-rw-rw-r-- 1 ame ame    123704 10:17:56 Sphericity.olean
-rw-rw-r-- 1 ame ame        16 10:17:57 Sphericity.olean.hash
-rw-rw-r-- 1 ame ame      2723 10:17:57 Sphericity.trace
-rw-rw-r-- 1 ame ame   1450193 10:25:39 TM5Kernel.ilean
-rw-rw-r-- 1 ame ame        16 10:25:40 TM5Kernel.ilean.hash
-rw-rw-r-- 1 ame ame  81922064 10:25:38 TM5Kernel.olean
-rw-rw-r-- 1 ame ame        16 10:25:40 TM5Kernel.olean.hash
-rw-rw-r-- 1 ame ame      2880 10:25:40 TM5Kernel.trace
--- ir trace:
-rw-rw-r-- 1 ame ame  6344791 10:31:00 HTaylor5.setup.json
-rw-rw-r-- 1 ame ame 20766171 10:25:39 TM5Kernel.c
-rw-rw-r-- 1 ame ame       16 10:25:40 TM5Kernel.c.hash
-rw-rw-r-- 1 ame ame  6345815 10:25:16 TM5Kernel.setup.json
-rw-rw-r-- 1 ame ame  6345922 10:31:00 TM5SWAR.setup.json


</details>

<details><summary>Thinking</summary>

Revealing!

- `TM5Kernel.olean` built at **10:25:38-40** (during fhl1x1iz, ~10:24-10:26). So TM5Kernel compiled successfully at 10:25.
- **NO `HTaylor5.olean` at all** in `.lake/build/lib/lean/Protect4/`! No HTaylor5.ilean either. And NO TM5SWAR.olean either (only setup.json in ir/, mtime 10:31 = the recent failing build).
- ConjectureAssembly built 10:25:10 (fhl1x1iz run).

So during gbx8r07j (10:15-10:20) and fhl1x1iz (10:24-10:26): TM5Kernel built fine, but **HTaylor5 and TM5SWAR were never successfully built** — no oleans exist! Yet both builds printed "Build completed successfully"!!! 

How can lake print success when two modules fail?? OH — I bet these two modules are NOT in the default build target's dependency graph! The default target is `Protect4` (the root lib). Root `Protect4.lean` (at that time) imported... wait, at fhl1x1iz time the root still had all 59 imports? Root imports list: I rewrote root only AFTER fhl1x1iz (in the deletion step). The ORIGINAL root (renamed) imported 59 modules including... let me check: did original root import HTaylor5/TM5SWAR/TM5Kernel? From the first read: imports listed Basic, ProofCore, MatrixCore, Matching, GlobalIdentity, CenterAlgebra, CenterReduction, Octahedron, Sphericity, GlobalBound, CenterGeometry, AntipodalScore, CenterTheorem, Relabeling, ShapeDeficit, MatchingCounterexample... 16 lines shown of ~59. Did it include HTaylor5/TM5Kernel/TM5SWAR? Those 8 new files were UNTRACKED; if the user's root didn't import them, then `lake build` (default target = Protect4 lib root) would NOT build HTaylor5/TM5SWAR at all!!! 

`lake build` with `defaultTargets = ["Protect4"]` builds the `Protect4` lean_lib — which means the ROOT module `Protect4` and its transitive imports ONLY. HTaylor5 (imports only Mathlib, imported by nothing in the root chain) → NOT BUILT. TM5SWAR (imported by nothing) → NOT BUILT. That's why no oleans, and why "18322 jobs success" — those jobs included only reachable modules!

The 18322 vs 18320: the difference of 2 = Basic module removal? Basic was in root imports → its removal removed 2 jobs. Consistent.

And HTaylor5.setup.json at ir/ mtime 10:31 = from the failing builds i1khys97/iehd5c2r — wait, why did THOSE builds try to build HTaylor5?? Because... hmm! i1khys97 ran plain `lake build` too, with my new root that imports HTaylor5 and TM5SWAR! THAT's the difference: my rewritten root Protect4.lean now imports them. So the failing builds are the FIRST to actually compile these files. The "mystery" is solved: **HTaylor5 and TM5SWAR (untracked WIP files) had never been compiled before** — they contain latent errors (the user had been developing them outside the default build, or with `lake build Protect4.HTaylor5` attempts I never saw).

Wait but HTaylor5's error is at MY helper line 1619 `add_le_add_left ih _`. My helper is NEW code from me. The type mismatch is real and mine to fix — regardless of history. Good: Mathlib v4.36.0's `add_le_add_left : a ≤ b → ∀ c, c + a ≤ c + b`?? The error message says produced `|t.sum| + ?m ≤ (map abs t).sum + ?m`. Hmm — that means in this Mathlib, `add_le_add_left (h : a ≤ b) (c) : a + c ≤ b + c`. OK so in v4.36.0 the arg order flipped/renamed (there was a refactor where `add_le_add_left` now means "add on the left of each side"... whatever). Fix: use `add_le_add_right`? By symmetry in the refactor, `add_le_add_right : a ≤ b → ∀ c, c + a ≤ c + b`. Rather than guess, write it robustly:

```
_ ≤ |a| + (t.map abs).sum := by
  have h := ih
  exact add_le_add_left' ...
```
no. Just: `by simpa using (add_le_add_right ih |a|)`? Guessing again. Bulletproof: 
```
_ ≤ |a| + (t.map abs).sum := by
  exact add_le_add (le_refl |a|) ih
```
`add_le_add : a ≤ b → c ≤ d → a + c ≤ b + d`. That definitely exists with that signature (it's the core lemma). 

And 1620's "kernel deep recursion" — `by simp` for `|a| + (t.map abs).sum = ((a :: t).map abs).sum`. simp should close via map_cons/sum_cons and add_zero... "deep recursion" is odd. Maybe cascade from 1619's failure (calc step type broken → subsequent steps elaborated in broken state). Fix 1619 and likely 1620 disappears. If not, replace `by simp` with `by rw [List.map_cons, List.sum_cons]` (LHS: |a| + (t.map abs).sum → |a| + (map abs t).sum; RHS: (|a| :: map abs t).sum → |a| + (map abs t).sum; then rfl — rw closes by rfl). Even safer: `by simp` → if deep recursion persists use explicit rewrite.

Now TM5SWAR's pre-existing errors (untouched by me, latent in the user's WIP):
1. Line 1430 `hd3 : (r / B ^ 2) / B = r / B ^ 3 := by rw [Nat.div_div_eq_div_mul]` → leaves `r / (B^2 * B) = r / B^3`. Fix: `by rw [Nat.div_div_eq_div_mul]; congr 1; ring` (mirror hd2's fix pattern).
2. Line 2392: `Nat.ble_eq` mismatch with `BIAS.ble`. Need context.
3. Line 2496: rw failure on `?m / ↑SCALE ≤ ?m / ↑SCALE` pattern. Need context.
4. Line 2595: unsolved goals `case neg`. Need context.
5. Possibly more beyond the 120-line cut. Get full error list for TM5SWAR: rerun build and capture all 'error:' lines for TM5SWAR.

Also, note TM5Kernel DID build fine at 10:25 (its olean exists, 81MB!) — so TM5Kernel is OK. TM5SWAR has errors. Also earlier failing build listed HTaylor5 & TM5SWAR — consistent.

Wait, also check: does anything else (Matching? AntipodalScore?) — no, only these two failed.

Also HTaylor5 might have MORE errors beyond 1617/1620 — the log showed those two then longLine warnings. Possibly the tower replacement site (h9/simpa) is fine or not — errors would have been reported; only 1617 and 1620 appeared. 

Plan:
1. Fix HTaylor5 helper (add_le_add (le_refl _) ih; explicit rw for the eq step).
2. Get all TM5SWAR errors (rerun build, grep 'error:' full file list).
3. Fix each TM5SWAR error minimally.
4. Rebuild loop until green.

Let me fix HTaylor5 first, then run lake build to enumerate TM5SWAR errors fully.

</details>

#### Tool Call: Edit (`/home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean`)
<!-- call_id: tool_A7QeiowFRPoWhQn3hqrqro3j -->
```json
{
  "new_string": "    calc |a + t.sum| ≤ |a| + |t.sum| := abs_add_le a t.sum\n      _ ≤ |a| + (t.map abs).sum := add_le_add (le_refl |a|) ih\n      _ = ((a :: t).map abs).sum := by simp",
  "old_string": "    calc |a + t.sum| ≤ |a| + |t.sum| := abs_add_le a t.sum\n      _ ≤ |a| + (t.map abs).sum := add_le_add_left ih _\n      _ = ((a :: t).map abs).sum := by simp",
  "path": "/home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean"
}
```

<details><summary>Tool Result: Edit (`/home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean`)</summary>

<!-- call_id: tool_A7QeiowFRPoWhQn3hqrqro3j -->
Replaced 1 occurrence in /home/ame/文档/ChatGPT/math/Protect4/HTaylor5.lean

</details>
