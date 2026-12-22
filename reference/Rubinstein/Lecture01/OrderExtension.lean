/-
Lecture 1 — Order extension of an acyclic asymmetric relation.

Ariel Rubinstein, *Lecture Notes in Microeconomic Theory: The Economic Agent*
(2025 revised edition).

This file is about a **general binary relation** `≻ : X → X → Prop`
(asymmetric and acyclic), **not** about the `WeakPreference`/`Preferences`
structures of the earlier files — so it lives in its own concept file (CLAUDE.md
§2.3). The novel notions it needs (a cycle of a relation, acyclicity, one relation
extending another, a complete ordering) are Mathlib-absent in the book's exact
shape and are rendered here as first-class definitions (CLAUDE.md §2.2).

Import narrowly (CLAUDE.md §3.4): add the specific `Mathlib.*` modules each item
needs — never a bare `import Mathlib`.
-/

import Rubinstein.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.List.Chain
import Mathlib.Order.Extension.Linear

namespace Rubinstein.Lecture01

variable {X : Type*}

/-!
## Cycles and acyclicity of a binary relation (Problem 4, printed p. 11)

Problem 4 defines a **cycle** of the relation `≻` inline:

> *"there is … a finite sequence of elements `x₁, x₂, …, x_K`, where `K > 2`, such
> that `x₁ ≻ x₂ ≻ … ≻ x_K ≻ x₁`."*

We render this literally. A candidate cycle of length `K` is a sequence
`x : Fin K → X` (reading `x ⟨0,_⟩ = x₁`, …, `x ⟨K-1,_⟩ = x_K`); it *is* a cycle
when each element is `≻` its **cyclic successor**, i.e. `x ⟨i,_⟩ ≻ x ⟨i+1 mod K,_⟩`
for every index `i`. The `mod K` wrap makes the successor of the last element
`x_K` be the first element `x₁`, so the single clause
`∀ i, x i ≻ x (i+1 mod K)` encodes both the forward links `x₁ ≻ x₂ ≻ … ≻ x_K` and
the closing link `x_K ≻ x₁` — exactly the book's chain.

The bound is the book's **`K > 2`** verbatim (cycles have length at least 3): a
`2`-cycle `x₁ ≻ x₂ ≻ x₁` is excluded from the definition, matching the book's
strict `> 2` (it is anyway impossible under asymmetry, but we transcribe the bound
literally rather than generalizing it to "no cycle of any length ≥ 2").
-/

/-- The length-`K` sequence `x : Fin K → X` is a **cycle** of `r`: every element is
`r`-above its cyclic successor, `r (x i) (x (i+1 mod K))` for all `i`. The `mod K`
wrap sends the successor of the last element back to the first, so this single
clause encodes the book's chain `x₁ ≻ x₂ ≻ … ≻ x_K ≻ x₁` (Problem 4, printed
p. 11). -/
def RelCycle (r : X → X → Prop) (K : ℕ) (x : Fin K → X) : Prop :=
  ∀ i : Fin K, r (x i) (x ⟨(i + 1) % K, Nat.mod_lt _ i.pos⟩)

/-- `r` **has a cycle** (Problem 4, printed p. 11): there is a length-`K` sequence,
with `K > 2`, that is a `RelCycle` of `r`. The bound `2 < K` is the book's `K > 2`
verbatim (cycles of length ≥ 3). -/
def HasCycle (r : X → X → Prop) : Prop :=
  ∃ (K : ℕ) (x : Fin K → X), 2 < K ∧ RelCycle r K x

/-- `r` is **acyclic** (Problem 4, printed p. 11): it has no cycle in the book's
sense (no `x₁ ≻ … ≻ x_K ≻ x₁` with `K > 2`). -/
def IsAcyclic (r : X → X → Prop) : Prop :=
  ¬ HasCycle r

/-!
## Extension of a relation, and the target notion "complete ordering" (Problem 4)

Problem 4 asks to show `≻` "can be **extended** to a complete ordering." Neither
"extended" nor "complete ordering" is defined in Lecture 1 for a strict relation,
so we fix their standard readings (as resolved at the faithfulness checkpoint;
extractor inference notes 1–2):

* **`≻'` extends `≻`** — `≻'` contains `≻` as a subrelation:
  `∀ x y, x ≻ y → x ≻' y`. (Standard order-theory meaning of an *extension*; the
  problem gives no other.)
* **`≻'` is a complete ordering** — the book's own parenthetical gloss: *"a
  complete, asymmetric, and transitive binary relation."* For the strict relation
  `≻'`, "complete" is read as in Definition 2's completeness, on **distinct**
  pairs: `∀ x y, x ≠ y → x ≻' y ∨ y ≻' x` (extractor inference note 1). Combined
  with asymmetry this makes `≻'` a strict total (linear) order.

`IsCompleteOrdering` bundles exactly the book's three named conditions, in the
book's shape — completeness on **distinct** pairs (as `WeakPreference`'s
`complete` field does, `L01-D2`), asymmetry, transitivity. We deliberately do
**not** reuse a Mathlib strict-order typeclass (`IsStrictTotalOrder`,
`Std.Trichotomous`), whose *trichotomy* clause `x ≺ y ∨ x = y ∨ y ≺ x` is a
different shape over *all* pairs (it folds in an equality disjunct the book does
not phrase); equivalent in total effect under asymmetry, but not the same three
conditions (CLAUDE.md §6.1, faithfulness over convenience). See ledger `PS1-P4`.
-/

/-- `r'` **extends** `r` (Problem 4, printed p. 11): `r'` contains `r` as a
subrelation, `∀ x y, r x y → r' x y`. The standard order-theory meaning of an
extension (Lecture 1 gives no other). -/
def RelExtends (r r' : X → X → Prop) : Prop :=
  ∀ x y : X, r x y → r' x y

/-- `r` is a **complete ordering** (Problem 4, printed p. 11): the book's gloss "a
complete, asymmetric, and transitive binary relation," bundled as the conjunction
of its three named conditions.

* `complete` — completeness **on distinct pairs**: `∀ x y, x ≠ y → r x y ∨ r y x`
  (the strict-relation reading of Definition 2's completeness; extractor inference
  note 1);
* `asymm` — asymmetry: `∀ x y, r x y → ¬ r y x`;
* `trans` — transitivity: `∀ x y z, r x y → r y z → r x z`.

Kept in the book's three-condition shape rather than a Mathlib strict-order
typeclass (see the section docstring and ledger `PS1-P4`). -/
structure IsCompleteOrdering (r : X → X → Prop) : Prop where
  /-- **Completeness on distinct pairs**: any two distinct elements are compared. -/
  complete : ∀ x y : X, x ≠ y → r x y ∨ r y x
  /-- **Asymmetry**: `r x y` rules out `r y x`. -/
  asymm : ∀ x y : X, r x y → ¬ r y x
  /-- **Transitivity**: `r x y` and `r y z` give `r x z`. -/
  trans : ∀ x y z : X, r x y → r y z → r x z

/-!
## Auxiliary lemmas for the extension theorem

The classical route (finite Szpilrajn): pass through the reflexive-transitive
closure `Relation.ReflTransGen r`, which is automatically a preorder; show it is
antisymmetric using acyclicity; extend it to a linear order with Mathlib's
`extend_partialOrder`; then strip the diagonal back to a strict complete ordering.

The one genuinely hand-written step is turning a transitive-closure *loop*
(`Relation.TransGen r a a`) into a `RelCycle` of length `> 2` — the bridge between
Mathlib's `TransGen` and the book's own cycle notion. The lemmas below are internal
helpers (not book results); they are not registered in `book-reference.md`
(CLAUDE.md §2.8).
-/

/-- (Internal helper, not a book result.) A closed `r`-chain `a :: l` whose last
element is again `a` and which has **more than three** vertices (so, after dropping
the duplicated final `a`, more than two distinct cycle vertices) yields a
`RelCycle`, hence `HasCycle r`. Reading the vertices `(a :: l).dropLast` cyclically
reproduces every chain edge together with the closing edge back to `a`. -/
theorem hasCycle_of_isChain_loop {r : X → X → Prop} {a : X} {l : List X}
    (hchain : List.IsChain r (a :: l)) (hlast : (a :: l).getLast (by simp) = a)
    (hlen : 3 < (a :: l).length) : HasCycle r := by
  -- Cycle length `K = l.length`; the cycle vertices are `(a :: l)[0], …, (a :: l)[K-1]`
  -- (i.e. `a :: l` with its duplicated final `a` dropped), read cyclically.
  have hlenl : 2 < l.length := by simp only [List.length_cons] at hlen; omega
  have hpos : 0 < l.length := by omega
  -- Every index `j < l.length` is a valid index into `a :: l` (length `l.length + 1`).
  have hcast : ∀ j : ℕ, j < l.length → j < (a :: l).length := by
    intro j hj; simp only [List.length_cons]; omega
  refine ⟨l.length, fun i => (a :: l)[(i : ℕ)]'(hcast _ i.isLt), ?_, ?_⟩
  · -- `2 < K`
    exact hlenl
  · -- `RelCycle`: for each `i`, `r (vertex i) (vertex (i+1 mod K))`.
    intro i
    have hi : (i : ℕ) < l.length := i.isLt
    by_cases hcase : (i : ℕ) + 1 < l.length
    · -- Interior edge: `(i + 1) % K = i + 1`, a direct chain edge of `a :: l`.
      have hmod : ((i : ℕ) + 1) % l.length = (i : ℕ) + 1 := Nat.mod_eq_of_lt hcase
      simp only [hmod]
      exact hchain.getElem i (by simp only [List.length_cons]; omega)
    · -- Closing edge: `i` is the last index, `(i + 1) % K = 0`, wrapping back to `a`.
      have hilast : (i : ℕ) + 1 = l.length := by omega
      have hmod : ((i : ℕ) + 1) % l.length = 0 := by rw [hilast]; exact Nat.mod_self _
      simp only [hmod]
      -- Left vertex: `(a :: l)[i] = (a :: l)[l.length - 1]`; right vertex: `(a :: l)[0] = a`.
      -- The closing chain edge is `r (a :: l)[l.length - 1] (a :: l)[l.length]`,
      -- and `(a :: l)[l.length] = getLast (a :: l) = a = (a :: l)[0]`.
      have hilast' : (i : ℕ) = l.length - 1 := by omega
      have hsucc : l.length - 1 + 1 = l.length := Nat.sub_add_cancel hpos
      have hedge : r ((a :: l)[l.length - 1]'(by simp only [List.length_cons]; omega))
          ((a :: l)[l.length]'(by simp only [List.length_cons]; omega)) := by
        have := hchain.getElem (l.length - 1) (by simp only [List.length_cons]; omega)
        simp only [hsucc] at this
        exact this
      have hlast' : (a :: l)[l.length]'(by simp only [List.length_cons]; omega) = a := by
        have hg : (a :: l).getLast (by simp) = (a :: l)[(a :: l).length - 1] :=
          List.getLast_eq_getElem _
        rw [hlast] at hg
        simp only [List.length_cons, Nat.add_sub_cancel] at hg
        exact hg.symm
      rw [hlast'] at hedge
      -- Rewrite the goal's indices to match `hedge`.
      have hzero : (a :: l)[(0 : ℕ)]'(hcast 0 hpos) = a := rfl
      rw [hzero]
      have hcongr : (a :: l)[(i : ℕ)]'(hcast _ hi)
          = (a :: l)[l.length - 1]'(by simp only [List.length_cons]; omega) := by
        congr 1
      rw [hcongr]
      exact hedge

/-- (Internal helper, not a book result.) Under asymmetry, `r` has no
`Relation.TransGen r`-loop: `Relation.TransGen r a a` is impossible for an acyclic
asymmetric `r`. A loop of length `1` (`r a a`) or `2` (`r a b`, `r b a`) is ruled
out by asymmetry; any longer loop is a `RelCycle` of length `> 2`, contradicting
acyclicity. -/
theorem not_transGen_self {r : X → X → Prop}
    (hasymm : ∀ x y : X, r x y → ¬ r y x) (hacyc : IsAcyclic r) (a : X) :
    ¬ Relation.TransGen r a a := by
  -- Irreflexivity is a consequence of asymmetry.
  have hirrefl : ∀ x : X, ¬ r x x := fun x hx => hasymm x x hx hx
  intro hloop
  apply hacyc
  -- Decompose the loop `TransGen r a a` into a first step `r a b` and a return
  -- walk `ReflTransGen r b a`; from the latter get an `r`-chain `b :: l'` ending at `a`.
  obtain ⟨b, hab, hba⟩ := Relation.TransGen.head'_iff.mp hloop
  obtain ⟨l', hchainbl, hlastbl⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen hba
  -- Prepend `a` to get a closed chain `a :: b :: l'` (head `a`, last `a`).
  have hchain : List.IsChain r (a :: b :: l') := List.IsChain.cons_cons hab hchainbl
  have hlast : (a :: b :: l').getLast (by simp) = a := by
    rw [List.getLast_cons (by simp)]; exact hlastbl
  -- Under asymmetry the closed chain has length `≥ 4`: rule out the short cases.
  -- `l' = []` ⇒ chain `[a, b]` with last `b = a` ⇒ `r a a`, impossible.
  -- `l' = [c]` ⇒ chain `[a, b, c]` with last `c = a` ⇒ `r a b ∧ r b a`, impossible.
  have hlen : 3 < (a :: b :: l').length := by
    rcases l' with _ | ⟨c, l''⟩
    · -- `l' = []`: `getLast [a, b] = b = a`, so `hab : r a a`, contradicting irreflexivity.
      simp only [List.getLast_singleton] at hlastbl
      exact absurd (hlastbl ▸ hab) (hirrefl a)
    · rcases l'' with _ | ⟨d, l'''⟩
      · -- `l' = [c]`: chain `[a, b, c]`, `getLast = c = a`; the chain gives `r b c = r b a`,
        -- and `hab : r a b`, contradicting asymmetry.
        simp only [List.getLast_singleton, List.getLast_cons_cons] at hlastbl
        -- `hchainbl : IsChain r [b, c]` gives `r b c`; with `c = a` this is `r b a`.
        have hbc : r b c := hchainbl.getElem 0 (by simp)
        rw [hlastbl] at hbc
        exact absurd hbc (hasymm a b hab)
      · -- `l' = c :: d :: l'''`: chain length `= l'.length + 2 = l'''.length + 4 ≥ 4`.
        simp only [List.length_cons]; omega
  exact hasCycle_of_isChain_loop hchain hlast hlen

/-- (Internal helper, not a book result.) If `r` has no `Relation.TransGen`-loop
(`¬ TransGen r a a` for every `a`), then `r` is acyclic in the book's sense: a
`RelCycle` of length `K > 2` would, walked all the way around, yield a
`TransGen r (x 0) (x 0)` loop. This is the converse bridge to `not_transGen_self`
and lets acyclicity be checked through Mathlib's `TransGen`. -/
theorem isAcyclic_of_no_transGen_self {r : X → X → Prop}
    (h : ∀ a : X, ¬ Relation.TransGen r a a) : IsAcyclic r := by
  intro ⟨K, x, hK, hcyc⟩
  have hKpos : 0 < K := by omega
  -- Walk the cycle: for `1 ≤ m ≤ K`, `TransGen r (x 0) (x (m mod K))`.
  have walk : ∀ m : ℕ, 1 ≤ m → m ≤ K →
      Relation.TransGen r (x ⟨0, hKpos⟩) (x ⟨m % K, Nat.mod_lt _ hKpos⟩) := by
    intro m hm1 hmK
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · -- `m = 1`: the single cycle edge out of index `0`.
        subst hk0
        have := hcyc ⟨0, hKpos⟩
        simpa using Relation.TransGen.single this
      · -- `m = k+1`, `k ≥ 1`: extend the walk to `k` by the edge from index `k mod K`.
        have hprev := ih hkpos (by omega)
        have hedge := hcyc ⟨k % K, Nat.mod_lt _ hKpos⟩
        have hmod : (k % K + 1) % K = (k + 1) % K := by
          conv_rhs => rw [← Nat.mod_add_mod]
        rw [show (⟨(k % K + 1) % K, Nat.mod_lt _ hKpos⟩ : Fin K)
            = ⟨(k + 1) % K, Nat.mod_lt _ hKpos⟩ from by simp [hmod]] at hedge
        exact hprev.tail hedge
  -- At `m = K`: `K mod K = 0`, so the walk closes into a `TransGen r (x 0) (x 0)` loop.
  have hloop := walk K hKpos (le_refl K)
  rw [show (⟨K % K, Nat.mod_lt _ hKpos⟩ : Fin K) = ⟨0, hKpos⟩ from by simp [Nat.mod_self]] at hloop
  exact h _ hloop

/-- (Internal helper, not a book result.) An **asymmetric and transitive** relation
is acyclic: transitivity collapses `TransGen r a a` to `r a a`
(`Relation.transGen_eq_self`), which asymmetry forbids. -/
theorem isAcyclic_of_asymm_trans {r : X → X → Prop}
    (hasymm : ∀ x y : X, r x y → ¬ r y x)
    (htrans : ∀ x y z : X, r x y → r y z → r x z) :
    IsAcyclic r := by
  haveI : IsTrans X r := ⟨htrans⟩
  apply isAcyclic_of_no_transGen_self
  intro a hloop
  rw [Relation.transGen_eq_self] at hloop
  exact hasymm a a hloop hloop

/-!
## The general (arbitrary-set) order-extension theorem

Problem 4 (`exists_completeOrdering_extension`, in
`book/lean/Rubinstein/Lecture01/Problems/OrderExtension.lean`) is stated for a **finite** set,
matching the book's Problem Set 1. The book's second rationalizability Proposition
(Lecture 3, pp. 28–29) invokes the **general** form — *"a well-known proposition in Set
Theory (which you proved for finite sets in Problem 4 of Problem Set 1)"* — the
arbitrary-set order-extension theorem. The lemma below supplies exactly that general
form. It is **not** a book item (it is a general order-theory result reused across
lectures, an internal reusable), so it is *not* registered in `book-reference.md`
(CLAUDE.md §2.8).
-/

/-- (Internal reusable, not a book result.) The **general (arbitrary-set)
order-extension theorem**: every asymmetric, acyclic binary relation on **any** type
`X` extends to a complete ordering. This is the `[Finite]`-free form of
`exists_completeOrdering_extension`; the book's second
rationalizability Proposition (Lecture 3, pp. 28–29)
invokes exactly this general form. Reused across lectures, so it is not registered in
`book-reference.md` (CLAUDE.md §2.8). -/
theorem exists_completeOrdering_extension_general
    (r : X → X → Prop)
    (hasymm : ∀ x y : X, r x y → ¬ r y x)
    (hacyc : IsAcyclic r) :
    ∃ r' : X → X → Prop, RelExtends r r' ∧ IsCompleteOrdering r' := by
  -- Step 1. `ReflTransGen r` is a partial order (antisymmetry from acyclicity).
  haveI hpo : IsPartialOrder X (Relation.ReflTransGen r) :=
    { antisymm := by
        intro x y hxy hyx
        by_contra hne
        have hxy' : Relation.TransGen r x y :=
          (Relation.reflTransGen_iff_eq_or_transGen.mp hxy).resolve_left
            (fun h => hne h.symm)
        have hyx' : Relation.TransGen r y x :=
          (Relation.reflTransGen_iff_eq_or_transGen.mp hyx).resolve_left
            (fun h => hne h)
        exact not_transGen_self hasymm hacyc x (hxy'.trans hyx') }
  -- Step 2. Extend `ReflTransGen r` to a linear order `s` (Mathlib's Szpilrajn theorem).
  obtain ⟨s, hs_lin, hs_le⟩ := extend_partialOrder (Relation.ReflTransGen r)
  haveI : IsLinearOrder X s := hs_lin
  have hs_sub : ∀ x y : X, Relation.ReflTransGen r x y → s x y := fun x y h => hs_le x y h
  -- Step 3. Strip the diagonal: `r' x y := s x y ∧ x ≠ y` is a complete ordering
  -- (strict total order) extending `r`.
  refine ⟨fun x y => s x y ∧ x ≠ y, ?_, ?_⟩
  · intro x y hrxy
    refine ⟨hs_sub x y (Relation.ReflTransGen.single hrxy), ?_⟩
    rintro rfl
    exact hasymm x x hrxy hrxy
  · refine ⟨?_, ?_, ?_⟩
    · intro x y hxy
      rcases total_of s x y with h | h
      · exact Or.inl ⟨h, hxy⟩
      · exact Or.inr ⟨h, fun h' => hxy h'.symm⟩
    · rintro x y ⟨hsxy, hne⟩ ⟨hsyx, _⟩
      exact hne (Std.Antisymm.antisymm _ _ hsxy hsyx)
    · rintro x y z ⟨hsxy, hxy⟩ ⟨hsyz, hyz⟩
      have hsxz : s x z := IsTrans.trans x y z hsxy hsyz
      refine ⟨hsxz, ?_⟩
      rintro rfl
      exact hxy (Std.Antisymm.antisymm _ _ hsxy hsyz)

end Rubinstein.Lecture01
