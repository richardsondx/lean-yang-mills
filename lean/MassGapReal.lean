/-
  MassGapReal.lean
  Run: stage2-mass-gap-real-2026-11-28-01
  Date: Nov 29, 2026
  Lean: 4.23.0, core Lean only, no Mathlib, no placeholder proofs.

  What this file does:
  - It starts from RealMassGap.lean (U1, 219 lines) and keeps
    everything that file proves: the toy gap, the scalar witness,
    theoryHasGap, the Clay statement as a definition, and the WPC
    statement shape as a definition.
  - It adds only general spectral-gap lemmas that genuinely hold in
    core Lean, each proved, none assumed (section 6):
    a smaller positive gap constant also works; a gap for a disjoint
    sum of state spaces, with gap the minimum of the two gaps; a gap
    transfers to a dominated energy function whose zero set matches;
    a gap pulls back along any reindexing map; and a gap isolates
    the zero-energy states.
  - It proves a gap in a finite two-state toy model.
  - It proves a free massive scalar field has a gap.
  - It proves any theory that meets the Clay statement has a gap.

  What this file does NOT do:
  - It does not prove the Yang-Mills mass gap.
  - It does not build a 4d interacting theory.
  - It does not supply the Wightman or Osterwalder-Schrader axioms.
  - Those axiom lists need Mathlib analysis and do not exist here.
  - The `wightman`, `os`, and `wilsonLimit` fields are abstract Props.
  - They name what must be proved, they do not prove it.
  - No witness for the Clay statement exists in this file.
  - The Clay problem stays open.
  - It does NOT import the Mathlib-based track files (the gauge
    Connection.lean, the phi4 FiniteGap.lean, the PPhi2 files).
    They need Mathlib and cannot compile under plain lean.
    Their theorems are NOT copied here as if proved here; they are
    listed as outside this floor in GAP-v01.md.

  Weakening, stated plainly:
  - Energies and the gap constant are natural numbers.
  - Core Lean has no order on `ℝ` and no order on `ℚ` without imports.
  - The real-valued spectrum needs Mathlib.
  - The gap logic here is exact, the energy scale is not.
-/

namespace MassGapReal

/-! ## 1. The spectral gap, over natural-number energies -/

/-- A spectral gap for an energy function `E` over natural energies.
    Some `Δ > 0` exists, and every energy is zero or at least `Δ`. -/
def HasSpectralGap {S : Type} (E : S → Nat) : Prop :=
  ∃ Δ : Nat, 0 < Δ ∧ ∀ s, E s = 0 ∨ Δ ≤ E s

/-- No energy sits strictly between 0 and the gap. -/
theorem noMiddle {S : Type} {E : S → Nat} {Δ : Nat}
    (hΔ : ∀ s, E s = 0 ∨ Δ ≤ E s) (s : S) :
    ¬ (0 < E s ∧ E s < Δ) := by
  intro h
  cases hΔ s with
  | inl hz => exact (Nat.ne_of_gt h.1) hz
  | inr hd => exact (Nat.not_lt_of_ge hd) h.2

/-! ## 2. The two-state toy model -/

/-- Toy energies: two states, vacuum at 0, one excited state at `m`. -/
def toyEnergy (m : Nat) : Bool → Nat
  | false => 0
  | true => m

/-- The toy model has a gap of `m`. -/
theorem toyHasGap (m : Nat) (hm : 0 < m) :
    HasSpectralGap (toyEnergy m) := by
  refine ⟨m, hm, ?_⟩
  intro s
  cases s with
  | false => exact Or.inl rfl
  | true => exact Or.inr (Nat.le_refl m)

/-- Only the vacuum state has energy zero in the toy model. -/
theorem toyUniqueVacuum (m : Nat) (hm : 0 < m) (s : Bool) :
    toyEnergy m s = 0 ↔ s = false := by
  cases s <;> simp [toyEnergy, Nat.ne_of_gt hm]

/-- The gap isolates the vacuum: any state below the gap is the vacuum. -/
theorem toyGapIsolatesVacuum (m : Nat) (s : Bool)
    (h : toyEnergy m s < m) :
    s = false := by
  cases s with
  | false => rfl
  | true => exact absurd h (Nat.lt_irrefl m)

/-- The toy gap is a gap of the predicate only.
    It says nothing about Yang-Mills. -/
theorem toyGapIsPredicateOnly (m : Nat) (hm : 0 < m) :
    HasSpectralGap (toyEnergy m) :=
  toyHasGap m hm

/-! ## 3. The free scalar witness: a gap with no gauge content -/

/-- A free massive scalar field: one particle of mass `m`, nothing else.
    Its energy function is the toy energy function.
    It has a gap, and it carries no gauge group, no Wilson lattice,
    and no Wightman axioms. -/
def scalarEnergy (m : Nat) : Bool → Nat :=
  toyEnergy m

/-- The free massive scalar field has a spectral gap.
    This is the falsifier for the claim that a gap is the Clay problem.
    A gap alone does not make a Yang-Mills theory. -/
theorem scalarHasGap (m : Nat) (hm : 0 < m) :
    HasSpectralGap (scalarEnergy m) :=
  toyHasGap m hm

/-- The scalar field gap, spelled out: every scalar energy is zero or
    at least `m`. The statement needs no gauge group to hold. -/
theorem scalarGapNeedsNoGauge (m : Nat) (s : Bool) :
    scalarEnergy m s = 0 ∨ m ≤ scalarEnergy m s := by
  cases s with
  | false => exact Or.inl rfl
  | true => exact Or.inr (Nat.le_refl m)

/-! ## 4. The Clay statement, as a definition -/

/-- Minimal gauge group data.
    Core Lean has no group library, so simplicity is an abstract
    hypothesis carried as a Prop, not a checked fact.
    A real formalization must replace this with a group in Mathlib. -/
structure GaugeGroup where
  carrier : Type
  simple : Prop

/-- A quantum Yang-Mills theory, stated.
    The `wightman`, `os`, and `wilsonLimit` fields are abstract Props.
    They name the axiom systems and the lattice construction that must
    be supplied. They do not supply them.
    The gap field is the spectral gap: every non-vacuum state has
    energy at least `Δ`. -/
structure QuantumYangMillsTheory where
  group : GaugeGroup
  hilbert : Type
  vacuum : hilbert
  energy : hilbert → Nat
  vacuumEnergy : energy vacuum = 0
  /-- The theory satisfies the Wightman axioms. Abstract Prop here. -/
  wightman : Prop
  /-- The Euclidean theory satisfies the Osterwalder-Schrader axioms. Abstract Prop here. -/
  os : Prop
  /-- The theory is built as a scaling limit of Wilson lattice gauge theory. Abstract Prop here. -/
  wilsonLimit : Prop
  nontrivial : ∃ ψ : hilbert, ψ ≠ vacuum
  gap : ∃ Δ : Nat, 0 < Δ ∧ ∀ ψ : hilbert, ψ ≠ vacuum → Δ ≤ energy ψ

/-- The Clay Yang-Mills existence and mass gap problem, as a Prop.
    For any compact simple gauge group, a non-trivial quantum
    Yang-Mills theory exists on `ℝ⁴` and has a mass gap `Δ > 0`.
    Existence includes the Wightman axioms, the OS axioms, and the
    Wilson lattice construction. This is a definition, not a theorem.
    No proof exists in this file, and none is claimed. -/
def ClayYangMillsMassGap : Prop :=
  ∀ G : GaugeGroup, G.simple →
    ∃ T : QuantumYangMillsTheory, T.group = G ∧ T.wightman ∧ T.os ∧ T.wilsonLimit

/-- Any theory that meets the Clay statement has a spectral gap.
    The gap is a consequence of the statement, not the whole statement. -/
theorem theoryHasGap (T : QuantumYangMillsTheory) :
    HasSpectralGap T.energy := by
  obtain ⟨Δ, hΔ, hgap⟩ := T.gap
  refine ⟨Δ, hΔ, ?_⟩
  intro ψ
  by_cases h : ψ = T.vacuum
  · exact Or.inl (by rw [h]; exact T.vacuumEnergy)
  · exact Or.inr (hgap ψ h)

/-- The Clay statement implies a positive gap constant exists for each
    compact simple gauge group. This is a projection, not a proof. -/
theorem clayImpliesGapConstant
    (h : ClayYangMillsMassGap) (G : GaugeGroup) (hG : G.simple) :
    ∃ Δ : Nat, 0 < Δ := by
  obtain ⟨T, _, _, _, _⟩ := h G hG
  obtain ⟨Δ, hΔ, _⟩ := T.gap
  exact ⟨Δ, hΔ⟩

/-- The Clay statement implies the theory is non-trivial.
    A theory with only the vacuum cannot meet the statement. -/
theorem clayImpliesNontrivial
    (h : ClayYangMillsMassGap) (G : GaugeGroup) (hG : G.simple) :
    ∃ T : QuantumYangMillsTheory, T.group = G ∧
      (∃ ψ : T.hilbert, ψ ≠ T.vacuum) := by
  obtain ⟨T, hT, _, _, _⟩ := h G hG
  exact ⟨T, hT, T.nontrivial⟩

/-! ## 5. The WPC statement shape, as a definition -/

/-- The WPC statement shape, from the lefttosolve agent brief.
    `OMA.S_wpc_yang_mills_existence_and_mass_gap.main`:
    for every simple gauge group, there is a Wilson family with
    regularity, a strictly monotone order, a hierarchy with curvature
    field content, a translation stress tensor, and a positive finite
    mass gap in that same theory. Each component is an abstract Prop
    here, because the Wilson family and hierarchy APIs do not exist
    in core Lean. This records the shape, it does not implement it. -/
structure WPCShape (G : GaugeGroup) where
  /-- A Wilson family for the gauge group, with regularity. -/
  wilsonFamily : Prop
  /-- A strictly monotone order on the hierarchy. -/
  orderMono : Prop
  /-- A hierarchy with curvature field content. -/
  hierarchyCurvature : Prop
  /-- A translation stress tensor. -/
  stressTensor : Prop
  /-- A positive finite mass gap in that same theory. -/
  positiveGap : Prop

/-- The WPC mass gap statement, as a Prop over the shape above.
    It narrows Clay by requiring the Wilson route explicitly.
    It blocks the scalar witness in form: the scalar field has no
    Wilson family, no hierarchy, and no stress tensor to fill these
    fields with true Props. The fields are abstract here, so the
    blocking is structural, not proved. -/
def WPCYangMillsMassGap : Prop :=
  ∀ G : GaugeGroup, G.simple → Nonempty (WPCShape G)

/-- The WPC shape is at least as demanding in form as the Clay
    statement's gauge-content requirement: it names the Wilson family
    and the hierarchy that the Clay statement leaves implicit.
    This is a remark about the shape, recorded as a definition-level
    fact, not a theorem linking the two Props. -/
def wpcNarrowsClay : Prop :=
  WPCYangMillsMassGap → ClayYangMillsMassGap

/-! ## 6. General spectral-gap lemmas (new in this file)

    These are the maximal honest extension in core Lean: general
    lemmas about the gap predicate itself, proved for arbitrary
    energy functions over natural numbers. None of them constructs
    a Yang-Mills theory, none supplies an axiom system, and none
    proves the mass gap. -/

/-- A gap at a named constant `Δ`: `Δ > 0` and every energy is
    zero or at least `Δ`. This is the witness-unpacked form of
    `HasSpectralGap`. -/
def HasGapAt {S : Type} (E : S → Nat) (Δ : Nat) : Prop :=
  0 < Δ ∧ ∀ s, E s = 0 ∨ Δ ≤ E s

/-- `HasSpectralGap` is exactly the existence of a `HasGapAt` witness. -/
theorem hasSpectralGap_iff {S : Type} (E : S → Nat) :
    HasSpectralGap E ↔ ∃ Δ, HasGapAt E Δ :=
  Iff.rfl

/-- (1) A smaller positive gap constant also works: if `E` has a gap
    at `Δ`, it has a gap at any `0 < Δ' ≤ Δ`. -/
theorem gapWeakenAt {S : Type} {E : S → Nat} {Δ Δ' : Nat}
    (_hΔ : 0 < Δ) (h : ∀ s, E s = 0 ∨ Δ ≤ E s)
    (hpos : 0 < Δ') (hle : Δ' ≤ Δ) :
    HasGapAt E Δ' := by
  refine ⟨hpos, ?_⟩
  intro s
  cases h s with
  | inl hz => exact Or.inl hz
  | inr hd => exact Or.inr (Nat.le_trans hle hd)

/-- The same weakening, from the existential form. -/
theorem gapWeaken {S : Type} {E : S → Nat} (h : HasSpectralGap E)
    {Δ' : Nat} (hpos : 0 < Δ')
    (hle : ∀ Δ : Nat, 0 < Δ → (∀ s, E s = 0 ∨ Δ ≤ E s) → Δ' ≤ Δ) :
    HasSpectralGap E := by
  obtain ⟨Δ, hΔ, hh⟩ := h
  exact ⟨Δ', hpos, (gapWeakenAt hΔ hh hpos (hle Δ hΔ hh)).2⟩

/-- In particular, any gap can be weakened to a gap of `1`. -/
theorem gapAtOne {S : Type} {E : S → Nat} {Δ : Nat}
    (h : HasGapAt E Δ) : HasGapAt E 1 :=
  gapWeakenAt h.1 h.2 Nat.one_pos h.1

/-- A gap isolates the zero-energy states in general: any state with
    energy below the gap has energy zero. -/
theorem gapIsolatesZero {S : Type} {E : S → Nat} {Δ : Nat}
    (h : ∀ s, E s = 0 ∨ Δ ≤ E s) (s : S) (hlt : E s < Δ) :
    E s = 0 := by
  cases h s with
  | inl hz => exact hz
  | inr hd => exact absurd hlt (Nat.not_lt_of_ge hd)

/-- The energy function on a disjoint sum of state spaces. -/
def sumEnergy {S T : Type} (E : S → Nat) (F : T → Nat) :
    S ⊕ T → Nat
  | Sum.inl s => E s
  | Sum.inr t => F t

/-- (2) A gap for a disjoint sum: if `E` has a gap at `ΔE` and `F`
    has a gap at `ΔF`, the sum has a gap at `Nat.min ΔE ΔF`. -/
theorem sumHasGap {S T : Type} {E : S → Nat} {F : T → Nat}
    {ΔE ΔF : Nat} (hE : HasGapAt E ΔE) (hF : HasGapAt F ΔF) :
    HasGapAt (sumEnergy E F) (Nat.min ΔE ΔF) := by
  obtain ⟨hΔE, hE⟩ := hE
  obtain ⟨hΔF, hF⟩ := hF
  refine ⟨?_, ?_⟩
  · by_cases hle : ΔE ≤ ΔF
    · have hEq : Nat.min ΔE ΔF = ΔE := Nat.min_eq_left hle
      rw [hEq]
      exact hΔE
    · have hlt : ΔF < ΔE := Nat.lt_of_not_ge hle
      have hEq : Nat.min ΔE ΔF = ΔF := Nat.min_eq_right (Nat.le_of_lt hlt)
      rw [hEq]
      exact hΔF
  · intro x
    cases x with
    | inl s =>
      cases hE s with
      | inl hz => exact Or.inl hz
      | inr hd => exact Or.inr (Nat.le_trans (Nat.min_le_left ΔE ΔF) hd)
    | inr t =>
      cases hF t with
      | inl hz => exact Or.inl hz
      | inr hd => exact Or.inr (Nat.le_trans (Nat.min_le_right ΔE ΔF) hd)

/-- The same disjoint-sum gap, from the existential form. -/
theorem sumHasSpectralGap {S T : Type} {E : S → Nat} {F : T → Nat}
    (hE : HasSpectralGap E) (hF : HasSpectralGap F) :
    HasSpectralGap (sumEnergy E F) := by
  obtain ⟨ΔE, hΔE, hhE⟩ := hE
  obtain ⟨ΔF, hΔF, hhF⟩ := hF
  exact ⟨Nat.min ΔE ΔF, sumHasGap ⟨hΔE, hhE⟩ ⟨hΔF, hhF⟩⟩

/-- (3) A gap transfers to a dominated energy function, in exactly
    this sense: every energy of `F` is at least the matching energy
    of `E` (`E s ≤ F s` for all `s`), and `F` vanishes whenever `E`
    does (`E s = 0 → F s = 0`). The second condition is essential:
    pointwise `E s ≤ F s` alone does not suffice, since `E s = 0`
    with `0 < F s < Δ` would break the gap for `F`. -/
theorem gapOfDominated {S : Type} {E F : S → Nat} {Δ : Nat}
    (hΔ : 0 < Δ) (h : ∀ s, E s = 0 ∨ Δ ≤ E s)
    (hle : ∀ s, E s ≤ F s) (hzero : ∀ s, E s = 0 → F s = 0) :
    HasGapAt F Δ := by
  refine ⟨hΔ, ?_⟩
  intro s
  by_cases hz : F s = 0
  · exact Or.inl hz
  · have hEne : E s ≠ 0 := by
      intro he
      exact hz (hzero s he)
    cases h s with
    | inl hzE => exact absurd hzE hEne
    | inr hd => exact Or.inr (Nat.le_trans hd (hle s))

/-- A gap pulls back along any reindexing map: if `E` has a gap,
    so does `E ∘ f`. -/
theorem gapPullback {S T : Type} {E : S → Nat} (f : T → S)
    (h : HasSpectralGap E) : HasSpectralGap (E ∘ f) := by
  obtain ⟨Δ, hΔ, hh⟩ := h
  exact ⟨Δ, hΔ, fun t => hh (f t)⟩

end MassGapReal
