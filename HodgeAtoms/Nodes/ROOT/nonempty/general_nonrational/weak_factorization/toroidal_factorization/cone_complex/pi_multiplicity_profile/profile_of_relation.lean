module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.hull_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.omitted_face_multiplicity
import TauCeti.Geometry.Convex.Cone.Face.Simplicial

/-!
# The π-multiplicity profile of a simplicial cone from its relation

Let `g` be a finite independent family in `E × ℝ` whose projections are positive multiples of
primitive lattice vectors `n k` with a nontrivial relation `∑ rₖ nₖ = 0`. The maximal π-independent
faces of the cone spanned by `g` are the faces omitting one `g j` with `r_j ≠ 0`. So the profile
is read off from the π-multiplicities of these faces: `h` is their maximum, `r` the number of `j`
reaching it, and `k` the number of nonzero coefficients.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N E ι : Type*} [AddCommGroup N] [AddCommGroup E] [Module ℝ E] [Fintype ι]
  {i : N →+ E} {n : ι → N} {g : ι → E × ℝ} {β r : ι → ℝ}

/-- The face omitting a generator with nonzero coefficient is π-independent. -/
theorem not_isPiDependent_omit_of_relation (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) {j : ι} (hj : r j ≠ 0) :
    ¬ IsPiDependent (PointedCone.hull ℝ (g '' {k | k ≠ j})) := by
  classical
  rw [Set.image_eq_range]
  refine not_isPiDependent_hull_range (g := fun k : {k // k ≠ j} => g k) ?_
  have h := (linearIndependent_omit_of_relation hg hβ hgn hr hj).units_smul
    fun k => Units.mk0 (β k)⁻¹ (inv_ne_zero (hβ k).ne')
  convert h using 1
  funext k
  have hk : (g k).1 = (β k)⁻¹ • i (n k) := by rw [hgn k, inv_smul_smul₀ (hβ k).ne']
  exact hk

/-- Every π-independent face omits a generator with nonzero coefficient. -/
theorem exists_le_omit_of_not_isPiDependent (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0)
    {F : PointedCone ℝ (E × ℝ)} (hF : F.IsFaceOf (PointedCone.hull ℝ (Set.range g)))
    (hFi : ¬ IsPiDependent F) :
    ∃ j, r j ≠ 0 ∧ g j ∉ F ∧ F ≤ PointedCone.hull ℝ (g '' {k | k ≠ j}) := by
  have hFeq : F = PointedCone.hull ℝ (g '' {j | g j ∈ F}) :=
    PointedCone.Face.eq_hull_image ⟨F, hF⟩ rfl
  obtain ⟨j, hj, hjF⟩ : ∃ j, r j ≠ 0 ∧ g j ∉ F := by
    by_contra hcon
    push Not at hcon
    refine hFi ?_
    rw [hFeq]
    exact isPiDependent_omit_of_relation hg hβ hgn hr hr0 fun k hk => hcon k hk
  have hsub : {k | g k ∈ F} ⊆ {k | k ≠ j} := fun l (hl : g l ∈ F) (hlj : l = j) => hjF (hlj ▸ hl)
  exact ⟨j, hj, hjF, hFeq.le.trans (Submodule.span_mono (Set.image_mono hsub))⟩

omit [Fintype ι] in
/-- Faces omitting different generators are not contained in one another. -/
theorem eq_of_hull_omit_le (hg : LinearIndependent ℝ g) {j l : ι}
    (h : PointedCone.hull ℝ (g '' {k | k ≠ j}) ≤ PointedCone.hull ℝ (g '' {k | k ≠ l})) :
    j = l := by
  by_contra hjl
  have hmem : g l ∈ PointedCone.hull ℝ (g '' {k | k ≠ j}) :=
    PointedCone.subset_hull ⟨l, Ne.symm hjl, rfl⟩
  exact (PointedCone.apply_mem_hull_image_iff hg).1 (h hmem) rfl

/-- The maximal π-independent faces are the faces omitting one generator with nonzero
coefficient. -/
theorem maximal_not_isPiDependent_iff_omit (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0)
    {F : PointedCone ℝ (E × ℝ)} :
    Maximal (fun γ => γ.IsFaceOf (PointedCone.hull ℝ (Set.range g)) ∧ ¬ IsPiDependent γ) F ↔
      ∃ j, r j ≠ 0 ∧ F = PointedCone.hull ℝ (g '' {k | k ≠ j}) := by
  constructor
  · intro hF
    obtain ⟨j, hj, -, hle⟩ :=
      exists_le_omit_of_not_isPiDependent hg hβ hgn hr hr0 hF.1.1 hF.1.2
    exact ⟨j, hj, le_antisymm hle (hF.2 ⟨PointedCone.isFaceOf_hull_image hg rfl _,
      not_isPiDependent_omit_of_relation hg hβ hgn hr hj⟩ hle)⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨⟨PointedCone.isFaceOf_hull_image hg rfl _,
      not_isPiDependent_omit_of_relation hg hβ hgn hr hj⟩, fun G hG hle => ?_⟩
    obtain ⟨l, -, -, hGl⟩ := exists_le_omit_of_not_isPiDependent hg hβ hgn hr hr0 hG.1 hG.2
    have hjl := eq_of_hull_omit_le hg (hle.trans hGl)
    subst hjl
    exact hGl

/-- A π-independent face has at most the π-multiplicity of a face omitting one generator that
contains it. -/
theorem piMultiplicity_le_omit (hi : IsIntegralLattice i) (hg : LinearIndependent ℝ g)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) {j : ι} (hj : r j ≠ 0)
    {F : PointedCone ℝ (E × ℝ)} (hF : F.IsFaceOf (PointedCone.hull ℝ (Set.range g)))
    (hjF : g j ∉ F) :
    piMultiplicity i F ≤ piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) := by
  classical
  have hFeq : F = PointedCone.hull ℝ (g '' {j | g j ∈ F}) :=
    PointedCone.Face.eq_hull_image ⟨F, hF⟩ rfl
  let s : Finset {k // k ≠ j} := Finset.univ.filter fun k => g k ∈ F
  have hFs : F = PointedCone.hull ℝ (Set.range fun k : s => g k.1.1) := by
    refine hFeq.trans (congrArg _ ?_)
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨⟨k, fun h => hjF (h ▸ hk)⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k.1.1, (Finset.mem_filter.1 k.2).2, rfl⟩
  have hli := linearIndependent_omit_of_relation hg hβ hgn hr hj
  have hFm : piMultiplicity i F =
      coneMultiplicity i (PointedCone.hull ℝ (Set.range fun k : s => i (n k.1.1))) := by
    rw [hFs]
    exact piMultiplicity_hull_range (n := fun k : s => n k.1.1)
      (hli.comp (fun k : s => k.1) Subtype.val_injective) (β := fun k : s => β k.1.1)
      (fun k => hβ k.1.1) fun k => hgn k.1.1
  rw [hFm, piMultiplicity_omit_eq_coneMultiplicity hg hβ hgn hr hj]
  exact coneMultiplicity_hull_range_subset_le (n := fun k : {k // k ≠ j} => n k) hi
    (fun k => hn k) hli s

/-- The largest π-multiplicity of a π-independent face is the largest π-multiplicity of a face
omitting one generator. -/
theorem piMultiplicity_omit_le_piTopMultiplicity_and_exists_eq (hi : IsIntegralLattice i)
    (hg : LinearIndependent ℝ g) (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0) :
    (∀ j, piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) ≤
        piTopMultiplicity i (PointedCone.hull ℝ (Set.range g))) ∧
      ∃ j, r j ≠ 0 ∧ piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) =
        piTopMultiplicity i (PointedCone.hull ℝ (Set.range g)) := by
  set A : Set ℕ := piMultiplicity i ''
    {γ | γ.IsFaceOf (PointedCone.hull ℝ (Set.range g)) ∧ ¬ IsPiDependent γ} with hA
  have hbound : ∀ m ∈ A, ∃ j, r j ≠ 0 ∧
      m ≤ piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) := by
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨j, hj, hjF, -⟩ := exists_le_omit_of_not_isPiDependent hg hβ hgn hr hr0 hF.1 hF.2
    exact ⟨j, hj, piMultiplicity_le_omit hi hg hn hβ hgn hr hj hF.1 hjF⟩
  have hbdd : BddAbove A := by
    refine ⟨Finset.univ.sup fun j => piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})),
      fun m hm => ?_⟩
    obtain ⟨j, -, hle⟩ := hbound m hm
    exact hle.trans (Finset.le_sup
      (f := fun j => piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j}))) (Finset.mem_univ j))
  have hmem : ∀ j, r j ≠ 0 → piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) ∈ A :=
    fun j hj => ⟨_, ⟨PointedCone.isFaceOf_hull_image hg rfl _,
      not_isPiDependent_omit_of_relation hg hβ hgn hr hj⟩, rfl⟩
  have hle : ∀ j, piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) ≤ sSup A := by
    intro j
    by_cases hj : r j = 0
    · rw [piMultiplicity_of_isPiDependent (isPiDependent_omit_of_relation hg hβ hgn hr hr0
        (S := {k | k ≠ j}) fun k hk (hkj : k = j) => hk (by rw [hkj, hj]))]
      exact Nat.zero_le _
    · exact le_csSup hbdd (hmem j hj)
  rw [piTopMultiplicity_def, ← hA]
  refine ⟨hle, ?_⟩
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hr0
  obtain ⟨j, hj, hjle⟩ := hbound _ (Nat.sSup_mem ⟨_, hmem p hp⟩ hbdd)
  exact ⟨j, hj, le_antisymm (hle j) hjle⟩

/-- The number of maximal π-independent faces of largest π-multiplicity is the number of
generators whose omission gives a face of largest π-multiplicity. -/
@[blueprint "pi_top_count_of_relation"]
theorem piTopCount_hull_range (hi : IsIntegralLattice i) (hg : LinearIndependent ℝ g)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0) :
    piTopCount i (PointedCone.hull ℝ (Set.range g)) =
      {j | piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) =
        piTopMultiplicity i (PointedCone.hull ℝ (Set.range g))}.ncard := by
  obtain ⟨C, hC, hCr⟩ := exists_piMultiplicity_omit_eq hi hg hn hβ hgn hr hr0
  obtain ⟨-, p, hp, hptop⟩ :=
    piMultiplicity_omit_le_piTopMultiplicity_and_exists_eq hi hg hn hβ hgn hr hr0
  have hne : ∀ j, piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) =
      piTopMultiplicity i (PointedCone.hull ℝ (Set.range g)) → r j ≠ 0 := by
    intro j hj h0
    have h1 := hCr j
    rw [hj, ← hptop, hCr p, h0, abs_zero, mul_zero] at h1
    exact (mul_pos hC (abs_pos.2 hp)).ne' h1
  have hinj : Function.Injective fun j => PointedCone.hull ℝ (g '' {k | k ≠ j}) :=
    fun j l h => eq_of_hull_omit_le hg (le_of_eq h)
  rw [piTopCount_def, ← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext F
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  rw [maximal_not_isPiDependent_iff_omit hg hβ hgn hr hr0]
  constructor
  · rintro ⟨⟨j, -, rfl⟩, h⟩
    exact ⟨j, h, rfl⟩
  · rintro ⟨j, h, rfl⟩
    exact ⟨⟨j, hne j h, rfl⟩, h⟩

/-- The circuit is spanned by the generators with nonzero coefficient. -/
theorem piCircuit_hull_range (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0)
    (hs : (PointedCone.hull ℝ (Set.range g)).IsSimplicial)
    (hd : IsPiDependent (PointedCone.hull ℝ (Set.range g))) :
    piCircuit (PointedCone.hull ℝ (Set.range g)) hs hd =
      PointedCone.hull ℝ (g '' {k | r k ≠ 0}) := by
  refine (eq_piCircuit hs hd ⟨⟨PointedCone.isFaceOf_hull_image hg rfl _,
    isPiDependent_omit_of_relation hg hβ hgn hr hr0 fun k hk => hk⟩, fun G hG _ => ?_⟩).symm
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, hk, rfl⟩
  by_contra hkG
  have hkG' : g k ∉ G := hkG
  have hGeq : G = PointedCone.hull ℝ (g '' {j | g j ∈ G}) :=
    PointedCone.Face.eq_hull_image ⟨G, hG.1⟩ rfl
  have hsub : {l | g l ∈ G} ⊆ {l | l ≠ k} := fun l (hl : g l ∈ G) (hlk : l = k) =>
    hkG' (hlk ▸ hl)
  have hle : G ≤ PointedCone.hull ℝ (g '' {l | l ≠ k}) :=
    hGeq.le.trans (Submodule.span_mono (Set.image_mono hsub))
  refine not_isPiDependent_omit_of_relation hg hβ hgn hr hk ?_
  have hGd := hG.2
  rw [isPiDependent_iff_mem_span] at hGd ⊢
  exact Submodule.span_mono (R := ℝ) hle hGd

/-- The circuit has dimension the number of nonzero coefficients. -/
theorem finrank_piCircuit_hull_range (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0)
    (hs : (PointedCone.hull ℝ (Set.range g)).IsSimplicial)
    (hd : IsPiDependent (PointedCone.hull ℝ (Set.range g))) :
    Module.finrank ℝ (Submodule.span ℝ
      (piCircuit (PointedCone.hull ℝ (Set.range g)) hs hd : Set (E × ℝ))) =
        {k | r k ≠ 0}.ncard := by
  classical
  have hspan : Submodule.span ℝ
      ((PointedCone.hull ℝ (g '' {k | r k ≠ 0}) : PointedCone ℝ (E × ℝ)) : Set (E × ℝ)) =
      Submodule.span ℝ (Set.range fun k : {k // r k ≠ 0} => g k) := by
    have himg : g '' {k | r k ≠ 0} = Set.range fun k : {k // r k ≠ 0} => g k :=
      Set.image_eq_range _ _
    rw [himg]
    exact le_antisymm (Submodule.span_le.2 fun _ hy => PointedCone.hull_le_span ℝ _ hy)
      (Submodule.span_mono PointedCone.subset_hull)
  have hli : LinearIndependent ℝ fun k : {k // r k ≠ 0} => g k :=
    hg.comp (fun k : {k // r k ≠ 0} => k.1) Subtype.val_injective
  rw [piCircuit_hull_range hg hβ hgn hr hr0 hs hd, hspan, finrank_span_eq_card hli,
    ← Nat.card_eq_fintype_card]
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)

/-- Equal cones have equal profiles. -/
theorem conePiProfile_congr {η η' : PointedCone ℝ (E × ℝ)} (h : η = η') (hs : η.IsSimplicial)
    (hs' : η'.IsSimplicial) : conePiProfile i η hs = conePiProfile i η' hs' := by
  subst h
  rfl

/-- A π-dependent simplicial cone with smaller largest π-multiplicity has smaller profile. -/
theorem conePiProfile_lt_of_piTopMultiplicity_lt {η η' : PointedCone ℝ (E × ℝ)}
    (hs : η.IsSimplicial) (hs' : η'.IsSimplicial) (hd : IsPiDependent η) (hd' : IsPiDependent η')
    (h : piTopMultiplicity i η' < piTopMultiplicity i η) :
    conePiProfile i η' hs' < conePiProfile i η hs := by
  rw [conePiProfile_of_isPiDependent hs hd, conePiProfile_of_isPiDependent hs' hd']
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

/-- Comparison of profiles with the same largest π-multiplicity, reached at least twice in the
larger profile. -/
theorem conePiProfile_lt_of_piTopMultiplicity_eq {η η' : PointedCone ℝ (E × ℝ)}
    (hs : η.IsSimplicial) (hs' : η'.IsSimplicial) (hd : IsPiDependent η) (hd' : IsPiDependent η')
    (h : piTopMultiplicity i η' = piTopMultiplicity i η) (hr : 2 ≤ piTopCount i η)
    (hk : 0 < Module.finrank ℝ (Submodule.span ℝ (piCircuit η hs hd : Set (E × ℝ))))
    (hlt : piTopCount i η' ≤ 1 ∨
      Module.finrank ℝ (Submodule.span ℝ (piCircuit η' hs' hd' : Set (E × ℝ))) <
        Module.finrank ℝ (Submodule.span ℝ (piCircuit η hs hd : Set (E × ℝ))) ∨
      Module.finrank ℝ (Submodule.span ℝ (piCircuit η' hs' hd' : Set (E × ℝ))) =
        Module.finrank ℝ (Submodule.span ℝ (piCircuit η hs hd : Set (E × ℝ))) ∧
        piTopCount i η' < piTopCount i η) :
    conePiProfile i η' hs' < conePiProfile i η hs := by
  rw [conePiProfile_of_isPiDependent hs hd, conePiProfile_of_isPiDependent hs' hd']
  have h1 : ¬ piTopCount i η ≤ 1 := by omega
  refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h, ?_⟩)
  generalize Module.finrank ℝ (Submodule.span ℝ (piCircuit η' hs' hd' : Set (E × ℝ))) = k' at *
  generalize Module.finrank ℝ (Submodule.span ℝ (piCircuit η hs hd : Set (E × ℝ))) = k at *
  generalize piTopCount i η' = c' at *
  generalize piTopCount i η = c at *
  simp only [ite_eq_right h1, one_ne_zero, ite_false, hk.ne']
  by_cases hc' : c' ≤ 1
  · simp only [ite_eq_left hc', ite_true]
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl Nat.zero_lt_one)
  simp only [ite_eq_right hc', one_ne_zero, ite_false]
  refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, ?_⟩)
  rcases hlt with hlt | hlt | ⟨hkk, hlt⟩
  · exact absurd hlt hc'
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hlt)
  · refine Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hkk, ?_⟩)
    simpa only [hkk, ite_eq_right hk.ne'] using hlt

/-- Two π-dependent simplicial cones with the same largest π-multiplicity, reached equally often,
and circuits of the same dimension have the same profile. -/
theorem conePiProfile_eq_of_piTopMultiplicity_eq {η η' : PointedCone ℝ (E × ℝ)}
    (hs : η.IsSimplicial) (hs' : η'.IsSimplicial) (hd : IsPiDependent η) (hd' : IsPiDependent η')
    (h : piTopMultiplicity i η' = piTopMultiplicity i η)
    (hk : Module.finrank ℝ (Submodule.span ℝ (piCircuit η' hs' hd' : Set (E × ℝ))) =
      Module.finrank ℝ (Submodule.span ℝ (piCircuit η hs hd : Set (E × ℝ))))
    (hr : piTopCount i η' = piTopCount i η) :
    conePiProfile i η' hs' = conePiProfile i η hs := by
  rw [conePiProfile_of_isPiDependent hs hd, conePiProfile_of_isPiDependent hs' hd', h, hk, hr]

/-- A profile with largest π-multiplicity reached once is at most every profile with the same
largest π-multiplicity. -/
theorem conePiProfile_le_of_piTopCount_le_one {η η' : PointedCone ℝ (E × ℝ)}
    (hs : η.IsSimplicial) (hs' : η'.IsSimplicial) (hd : IsPiDependent η) (hd' : IsPiDependent η')
    (h : piTopMultiplicity i η' = piTopMultiplicity i η) (hr : piTopCount i η' ≤ 1) :
    conePiProfile i η' hs' ≤ conePiProfile i η hs := by
  rw [conePiProfile_of_isPiDependent hs hd, conePiProfile_of_isPiDependent hs' hd']
  refine Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨h, ?_⟩)
  simp only [ite_eq_left hr, ite_true]
  refine Prod.Lex.toLex_le_toLex.2 ((Nat.eq_zero_or_pos _).symm.imp id fun h0 => ⟨h0.symm, ?_⟩)
  exact Prod.Lex.toLex_le_toLex.2 ((Nat.eq_zero_or_pos _).symm.imp id
    fun h0 => ⟨h0.symm, Nat.zero_le _⟩)

end HodgeAtoms
