module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.energy_apply.api
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.curve_derivation_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupCoefficientRings equivariantCurveLattice
attribute [local irreducible] Scheme.IdealSheafData.blowUp

/-- Every curve class in the equivariant curve lattice of the blowup has third equivariant
coordinate `0` and first component in the effective numerical curve monoid of `Y`. -/
theorem blowupTargetCurve_third_zero_and_fst_effective
    (Y : SmoothProjectiveComplexVariety)
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry Y.over I) :
    let QW := (equivariantCurveLattice (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1
    ∀ q : QW, q.1.2 2 = 0 ∧ q.1.1 ∈ effectiveNumericalCurveClasses Y.structureMap := by
  intro QW q
  let XP1 : Over Base := Y.over ⊗ Pline
  have hpr1 : IsProper (fst Y.over Pline).left := by
    change IsProper (pullback.fst Y.over.hom (ProjectiveSpace.toBase (Fin 2) Base))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst Y.over Pline)]
    infer_instance
  have hphiHat : IsProper DeformationCenter[Y.over,I].blowUpπ := by
    let _ := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := DeformationCenter[Y.over,I].blowUpπ ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let lat := equivariantCurveLattice (K := ℂ) ℂ Y.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g
  have hcoord := equivariantCurveLattice_coordinates (K := ℂ) ℂ Y.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g
  have hmem : q.1 ∈ (effectiveNumericalCurveClasses w).map lat.1.2.1 := by
    rw [← hcoord.2]
    exact q.2
  obtain ⟨δ, hδ, hq⟩ := hmem
  rw [← hq, hcoord.1]
  rw [coordinatesAndCurveMonomials_apply (K := ℂ) ℂ Y.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g δ]
  refine ⟨rfl, ?_⟩
  exact SourceMapInjective.properPushforward_mem_effective (fst Y.over Pline).left
    (Over.w (fst Y.over Pline))
    (SourceMapInjective.properPushforward_mem_effective DeformationCenter[Y.over,I].blowUpπ rfl hδ)

set_option warn.classDefReducibility false in
/-- The curve monoid of the blowup target completion has finite antidiagonals. -/
noncomputable def blowupTargetCurve_hasAntidiagonal
    (Y : SmoothProjectiveComplexVariety)
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry Y.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[Y.over,I].blowUp)
    (db : {a : ℕ // 0 < a} → ℕ) :
    Finset.HasAntidiagonal
      (blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω db).1 := by
  have mkAntidiag : ∀ {G : Type} [AddCommGroup G] (M : AddSubmonoid G)
      (wt : M →+ ℝ),
      (∀ a : M, a ≠ 0 → 0 < wt a) →
      (∀ B : ℝ, {a : M | wt a < B}.Finite) →
      Finset.HasAntidiagonal M := by
    intro G _ M wt hpos hfin
    have hnonneg : ∀ a : M, 0 ≤ wt a := fun a =>
      if h : a = 0 then by rw [h, map_zero] else (hpos a h).le
    have hS : ∀ q : M, {p : M × M | p.1 + p.2 = q}.Finite := by
      intro q
      refine Set.Finite.of_injOn (f := Prod.fst) (t := {a : M | wt a < wt q + 1}) ?_ ?_
        (hfin (wt q + 1))
      · intro p hp
        change wt p.1 < wt q + 1
        have hsum : wt p.1 + wt p.2 = wt q := by
          rw [← map_add]
          exact congrArg wt hp
        linarith [hnonneg p.2]
      · intro p₁ hp₁ p₂ hp₂ hfst
        apply Prod.ext hfst
        apply Subtype.ext
        have h1 : (p₁.1 : G) + (p₁.2 : G) = (q : G) := congrArg Subtype.val hp₁
        have h2 : (p₂.1 : G) + (p₂.2 : G) = (q : G) := congrArg Subtype.val hp₂
        rw [hfst] at h1
        exact add_left_cancel (h1.trans h2.symm)
    exact {
      antidiagonal := fun q => (hS q).toFinset
      mem_antidiagonal := fun {q p} => (hS q).mem_toFinset
    }
  have hb := blowupTargetCompletion_weight_bounds (K := ℂ) ℂ Y.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db
  exact mkAntidiag _ _ hb.1 hb.2

/-- Effective classes of `Y` with bounded ample energy embed into a weight-bounded subset of
the blowup target completion curve monoid. -/
theorem effectiveY_weight_bdd_of_energy_lt
    (Y : SmoothProjectiveComplexVariety)
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry Y.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[Y.over,I].blowUp)
    (db : {a : ℕ // 0 < a} → ℕ)
    (AY : InvertibleSheaf Y.scheme) (hAY : IsAmple Y.scheme AY) (E : ℝ) :
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energyY := energyOnEffectiveNumericalClasses Y.structureMap AY
    let emb : MY →+ ((oneCycleGroup Y.over.left ⧸
      (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) × (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
    ∃ C : ℝ, ∀ (β : MY) (c : tc.1), c.1 = emb β → energyY β < E → tc.2.2.1 c ≤ C := by
  have mkBdd : ∀ {Amb : Type} [AddCommMonoid Amb] (Q : AddSubmonoid Amb) (wt : Q → ℝ)
      {MY : Type} (emb : MY → Amb) (energy : MY → ℝ)
      (_ : {β : MY | energy β < E}.Finite),
      ∃ C : ℝ, ∀ (β : MY) (c : Q), c.1 = emb β → energy β < E → wt c ≤ C := by
    intro Amb _ Q wt MY emb energy hSE
    have hTE : {c : Q | ∃ β : MY, energy β < E ∧ c.1 = emb β}.Finite := by
      refine ((hSE.image emb).preimage Subtype.val_injective.injOn).subset ?_
      rintro c ⟨β, hβ, hc⟩
      exact ⟨β, hβ, hc.symm⟩
    let F : Finset Q := hTE.toFinset
    by_cases hne : F.Nonempty
    · refine ⟨F.sup' hne wt, fun β c hc hE => ?_⟩
      exact Finset.le_sup' wt (hTE.mem_toFinset.mpr ⟨β, hE, hc⟩)
    · refine ⟨0, fun β c hc hE => ?_⟩
      exfalso
      exact hne ⟨c, hTE.mem_toFinset.mpr ⟨β, hE, hc⟩⟩
  intro tc MY energyY emb
  let ωY : AmpleRealDivisorClass Y.scheme :=
    { count := 1
      count_pos := Nat.one_pos
      lineBundle := fun _ => AY
      lineBundle_ample := fun _ => hAY
      coefficient := fun _ => 1
      coefficient_pos := fun _ => zero_lt_one }
  have henergy : ∀ β : MY, energyY β = ampleCurveEnergy Y.structureMap ωY β.1 := by
    intro β
    change energyOnEffectiveNumericalClasses Y.structureMap AY β = _
    rw [energyOnEffectiveNumericalClasses_apply,
      ← NumericalDivisorClass.curvePairing_mk Y.structureMap AY,
      NumericalDivisorClass.curvePairing_mk_eq_ampleCurveEnergy]
  have hSE : {β : MY | energyY β < E}.Finite := by
    have h := (ampleCurveEnergy_pos_and_finite Y.structureMap ωY).2 E
    simpa only [henergy] using h
  exact mkBdd tc.1 tc.2.2.1 emb energyY hSE

/-- Every effective numerical curve class on `Y` has only finitely many decompositions into a
sum of two effective numerical curve classes. -/
theorem effectiveY_antidiagonal_finite
    (Y : SmoothProjectiveComplexVariety)
    (AY : InvertibleSheaf Y.scheme) (hAY : IsAmple Y.scheme AY)
    (β : ↥(effectiveNumericalCurveClasses Y.structureMap)) :
    {p : ↥(effectiveNumericalCurveClasses Y.structureMap) ×
      ↥(effectiveNumericalCurveClasses Y.structureMap) | p.1 + p.2 = β}.Finite := by
  have mkFin : ∀ {G : Type} [AddCommGroup G] (M : AddSubmonoid G) (e : G →+ ℝ),
      (∀ a : M, a ≠ 0 → 0 < e a.1) →
      (∀ B : ℝ, {a : M | e a.1 < B}.Finite) →
      ∀ b : M, {p : M × M | p.1 + p.2 = b}.Finite := by
    intro G _ M e hpos hfin b
    have hnonneg : ∀ a : M, 0 ≤ e a.1 := fun a =>
      if h : a = 0 then by rw [h]; simp else (hpos a h).le
    refine Set.Finite.of_injOn (f := Prod.fst) (t := {a : M | e a.1 < e b.1 + 1}) ?_ ?_
      (hfin (e b.1 + 1))
    · intro p hp
      change e p.1.1 < e b.1 + 1
      have hsum : e p.1.1 + e p.2.1 = e b.1 := by
        rw [← map_add]
        exact congrArg (fun x : M => e x.1) hp
      linarith [hnonneg p.2]
    · intro p₁ hp₁ p₂ hp₂ hfst
      apply Prod.ext hfst
      apply Subtype.ext
      have h1 : (p₁.1 : G) + (p₁.2 : G) = (b : G) := congrArg Subtype.val hp₁
      have h2 : (p₂.1 : G) + (p₂.2 : G) = (b : G) := congrArg Subtype.val hp₂
      rw [hfst] at h1
      exact add_left_cancel (h1.trans h2.symm)
  let ωY : AmpleRealDivisorClass Y.scheme :=
    { count := 1
      count_pos := Nat.one_pos
      lineBundle := fun _ => AY
      lineBundle_ample := fun _ => hAY
      coefficient := fun _ => 1
      coefficient_pos := fun _ => zero_lt_one }
  have hω := ampleCurveEnergy_pos_and_finite Y.structureMap ωY
  exact mkFin (effectiveNumericalCurveClasses Y.structureMap)
    (ampleCurveEnergy Y.structureMap ωY) hω.1 hω.2 β

/-- On a presented Laurent cone-and-bulk algebra, if a curve derivation `curveDerivation χ 0`
kills an element `x` and the `(c, mb)` cone-bulk coefficient of `x` is nonzero, then
`χ c = 0`. -/
theorem coneBulkCoefficient_chi_eq_zero_of_derivation_eq_zero
    {degA : ℤ} (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (db : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt db)
    {A : AlgCat.{0} ℂ} {τ : TopologicalSpace A} {z a : A} {Q : C → A}
    {b : {k : ℕ // 0 < k} → A}
    (ops : @LaurentConeBulkOperators A _ _ τ C _ db z a Q b)
    (hc : LaurentConeBulkCoordinatesOn degA laur C degC wt db data A τ z a Q b)
    (hEq : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt db data)
    (χ : C →+ ℂ) (x : A) (c : C)
    (mb : ({k : {n : ℕ // 0 < n} // Even (db k)} →₀ ℕ) ×
      Finset {k : {n : ℕ // 0 < n} // Odd (db k)})
    (hDx : ops.curveDerivation χ 0 x = 0)
    (hne :
      letI : CommRing laur.1 := laur.2.1
      letI : Algebra ℂ laur.1 := laur.2.2.1
      coneBulkCoefficient data c mb ((eqToIso hEq).toAlgEquiv x) ≠ 0) :
    χ c = 0 := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  have hcoeff := coneBulkCoefficient_of_coordinateDerivation degA hdegA laur C degC wt db data
    A τ z a Q b hc χ (ops.curveDerivation χ 0)
    (ops.curveDerivation_continuous χ 0) (ops.curveDerivation_mul χ 0)
    (ops.curveDerivation_z χ 0)
    ((ops.curveDerivation_a χ 0).trans (zero_smul ℂ a))
    (ops.curveDerivation_Q χ 0) (ops.curveDerivation_b χ 0)
    hEq c mb x
  rw [hDx, map_zero, map_zero] at hcoeff
  exact (smul_eq_zero.mp hcoeff.symm).resolve_right hne

/-- Under the completion identification of a presented Laurent cone-and-bulk algebra, the
presented generator `z` equals the canonical `z`-element of the completion and is central
in the algebra. -/
theorem presented_z_eq_canonical_and_central
    {degA : ℤ} (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (db : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt db)
    {A : AlgCat.{0} ℂ} {τ : TopologicalSpace A} {z a : A} {Q : C → A}
    {b : {k : ℕ // 0 < k} → A}
    (hc : LaurentConeBulkCoordinatesOn degA laur C degC wt db data A τ z a Q b)
    (hEq : A = @coneBulkCompletedAlgebra ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt db data) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let z_can : coneBulkCompletedAlgebra data :=
      degreewiseCompletionCanonicalMap data.quotData
        (((laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X)) ⊗ₜ[ℂ]
          (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)
    (eqToIso hEq).toAlgEquiv z = z_can ∧ ∀ x : A, z * x = x * z := by
  let : CommRing laur.1 := laur.2.1
  let : Algebra ℂ laur.1 := laur.2.2.1
  have hsz : laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X) ∈ laur.2.2.2.1 2 := by
    let p := laur.presentation
    let Zpoly : LaurentPolynomial (Polynomial ℂ) := LaurentPolynomial.C Polynomial.X
    have hzDeg : ∀ k j, (Zpoly.coeff k).coeff j ≠ 0 →
        (j : ℤ) * 2 + k * degA = 2 := by
      intro k j h
      by_cases hk : k = 0
      · subst k
        have hj : j = 1 := by
          by_contra hj
          simp [Zpoly, Polynomial.coeff_X, Ne.symm hj] at h
        simp [hj]
      · simp [Zpoly, hk] at h
    change p.polynomialMap Zpoly ∈ laur.grading 2
    rw [p.polynomialMap_eq 2 ⟨Zpoly, hzDeg⟩]
    exact Subtype.property _
  obtain ⟨hA, hτ, hz', -, -, -⟩ := hc
  subst hA
  have hz_eq : z = (laurentConeBulkGenerators degA laur C degC wt db data).1 := eq_of_heq hz'
  have hz_can : z = degreewiseCompletionCanonicalMap data.quotData
      (((laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X)) ⊗ₜ[ℂ]
        (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1) :=
    hz_eq.trans (laurentConeBulkGenerators_z_a degA laur C degC wt db data).1
  refine ⟨hz_can, fun x => ?_⟩
  rw [hz_can]
  apply sub_eq_zero.mp
  apply coneBulkCoefficient_separation data
  intro q mb
  let s_z : laur.2.2.2.1 2 := ⟨laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X), hsz⟩
  rw [map_sub,
    coneBulkCoefficient_homogeneous_scalar_mul data q mb 2 s_z x,
    coneBulkCoefficient_mul_scalar data q mb 2 s_z x,
    mul_comm, sub_self]

end

end HodgeAtoms
