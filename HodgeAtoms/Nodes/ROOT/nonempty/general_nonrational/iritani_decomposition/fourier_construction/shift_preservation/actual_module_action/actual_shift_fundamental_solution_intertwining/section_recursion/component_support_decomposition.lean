module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.lambda_translate_degree
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.borelLoopPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support_decomposition.coeff_algebraMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support_decomposition.trivial_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support_decomposition.clearing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support_decomposition.support_component

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


include r hr hcodim in
/-- After multiplication by a power of the equivariant parameter every class of the master space is
a sum of classes supported on the three fixed components; the parts of a homogeneous class are
homogeneous. -/
@[blueprint "HodgeAtoms.masterComponentSupport_decomposition"]
theorem masterComponentSupport_decomposition :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ N : ℕ, ∀ (m : ℕ) (a : BorelCohomologyRing F[X, I] ℂ), (∀ q, q ≠ m → a q = 0) →
      ∃ x : Fin 3 → BorelCohomologyRing F[X, I] ℂ,
        (∀ j, x j ∈ masterComponentSupport X I g j ∧ ∀ q, q ≠ m + 2 * N → x j q = 0) ∧
        borelLambda F[X, I] ℂ ^ N * a = ∑ j, x j := by
  classical
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  -- The three idempotents in the localized ring, lifting the unit vectors of the product.
  set E := masterBorelRestrictionEquiv X.over I r hr hcodim g with hEdef
  set unitVec : Fin 3 → LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
      LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ ×
        LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ :=
    ![((1, 0, 0) : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
        LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ),
      (0, 1, 0), (0, 0, 1)] with hunitdef
  set e : Fin 3 → LocalizedBorelLoopCohomology F[X, I] ℂ :=
    fun j => E.symm (unitVec j) with hedef
  have he_apply : ∀ j, masterBorelRestrictionHom X.over I g (e j) = unitVec j := by
    intro j
    have h1 : E (e j) = unitVec j := AlgEquiv.apply_symm_apply E (unitVec j)
    rw [← h1]
    exact (masterBorelRestrictionEquiv_apply X.over I r hr hcodim g (e j)).symm
  have htrivX : ∀ (t : ℂˣ) (y : ComplexPoint X.over), t • y = y := fun t y => rfl
  have htrivZ : ∀ (t : ℂˣ) (y : ComplexPoint Zc[X.over, I]), t • y = y := fun t y => rfl
  have htrivBl : ∀ (t : ℂˣ) (y : ComplexPoint Blc[X.over, I]), t • y = y := fun t y => rfl
  -- The three component pullbacks.
  letI : ModObj (Grp.X T) (masterBlowup X.over I) := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    complexPoint_continuousSMul (masterBlowup X.over I)
  set ρX := localizedBorelPullback (R := ℂ) (Point.continuousMap g.infinityComponent)
    (masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl)
      (iF := g.infinityComponent) (by simp)) with hρXdef
  set ρZ := localizedBorelPullback (R := ℂ) (Point.continuousMap g.centerComponent)
    (masterFixedInclusion_equivariant g Limits.coprod.inr (iF := g.centerComponent) (by simp)) with hρZdef
  set ρBl := localizedBorelPullback (R := ℂ) (Point.continuousMap g.special)
    (masterFixedInclusion_equivariant g (Limits.coprod.inr ≫ Limits.coprod.inl)
      (iF := g.special) (by simp)) with hρBldef
  have happ : ∀ v : LocalizedBorelLoopCohomology F[X, I] ℂ,
      masterBorelRestrictionHom X.over I g v = (ρX v, ρZ v, ρBl v) := by
    intro v
    exact masterBorelRestrictionHom_apply X.over I g v
  have hρeX : ∀ j, j ≠ 0 → ρX (e j) = 0 := by
    intro j hj
    have h := congrArg Prod.fst (he_apply j)
    rw [happ] at h
    fin_cases j
    · exact (hj rfl).elim
    · simpa [hunitdef] using h
    · simpa [hunitdef] using h
  have hρeZ : ∀ j, j ≠ 1 → ρZ (e j) = 0 := by
    intro j hj
    have h := congrArg (fun w => w.2.1) (he_apply j)
    rw [happ] at h
    fin_cases j
    · simpa [hunitdef] using h
    · exact (hj rfl).elim
    · simpa [hunitdef] using h
  have hρeBl : ∀ j, j ≠ 2 → ρBl (e j) = 0 := by
    intro j hj
    have h := congrArg (fun w => w.2.2) (he_apply j)
    rw [happ] at h
    fin_cases j
    · simpa [hunitdef] using h
    · simpa [hunitdef] using h
    · exact (hj rfl).elim
  have hω : Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.AmpleRealDivisorClass (W[X, I]).scheme :=
    cast (by
      congr 1
      rw [← masterBlowup_left]
      simp only [masterEquivariantTarget]) (masterBlowup_exists_ample X.over I).2.some
  have he_deg : ∀ j, e j ∈ localizedBorelLoopDegree F[X, I] ℂ 0 := by
    intro j
    fin_cases j
    · show E.symm ((1, 0, 0) : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
        LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ) ∈
        localizedBorelLoopDegree F[X, I] ℂ 0
      exact masterBorelRestrictionEquiv_symm_mem_degree X I r hr hcodim g hω (fun _ => 0) 0 1 0 0
        (SetLike.one_mem_graded _) (Submodule.zero_mem _) (Submodule.zero_mem _)
    · show E.symm ((0, 1, 0) : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
        LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ) ∈
        localizedBorelLoopDegree F[X, I] ℂ 0
      exact masterBorelRestrictionEquiv_symm_mem_degree X I r hr hcodim g hω (fun _ => 0) 0 0 1 0
        (Submodule.zero_mem _) (SetLike.one_mem_graded _) (Submodule.zero_mem _)
    · show E.symm ((0, 0, 1) : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
        LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ) ∈
        localizedBorelLoopDegree F[X, I] ℂ 0
      exact masterBorelRestrictionEquiv_symm_mem_degree X I r hr hcodim g hω (fun _ => 0) 0 0 0 1
        (Submodule.zero_mem _) (Submodule.zero_mem _) (SetLike.one_mem_graded _)
  have hsum_e : e 0 + e 1 + e 2 = 1 := by
    have h1 : ((1, 0, 0) : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
        LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ) +
        (0, 1, 0) + (0, 0, 1) =
        (1 : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ ×
            LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ) := by
      ext <;> simp
    have he0 : e 0 = E.symm ((1, 0, 0) : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
        LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ) := rfl
    have he1 : e 1 = E.symm ((0, 1, 0) : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
        LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ) := rfl
    have he2 : e 2 = E.symm ((0, 0, 1) : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ ×
        LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ ×
          LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ) := rfl
    apply (masterBorelRestrictionHom_bijective X.over I r hr hcodim g).injective
    calc (masterBorelRestrictionHom X.over I g) (e 0 + e 1 + e 2)
        = (masterBorelRestrictionHom X.over I g) (e 0 + e 1) +
            (masterBorelRestrictionHom X.over I g) (e 2) := map_add _ _ _
      _ = ((masterBorelRestrictionHom X.over I g) (e 0) +
            (masterBorelRestrictionHom X.over I g) (e 1)) +
            (masterBorelRestrictionHom X.over I g) (e 2) :=
          congrArg (· + (masterBorelRestrictionHom X.over I g) (e 2)) (map_add _ _ _)
      _ = (unitVec 0 + unitVec 1) + unitVec 2 :=
          congrArg₂ (· + ·) (congrArg₂ (· + ·) (he_apply 0) (he_apply 1)) (he_apply 2)
      _ = (masterBorelRestrictionHom X.over I g) 1 := h1.trans (map_one _).symm
  have hclear : ∀ j, ∃ (Sj : MvPolynomial Bool ℂ) (Dj : ℕ) (pj : BorelLoopCohomologyRing F[X, I] ℂ),
      Sj ∈ Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} ∧
      Sj.IsHomogeneous Dj ∧ pj ∈ borelLoopGrading F[X, I] (2 * Dj) ∧
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sj) • (e j) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] pj :=
    fun j => exists_clearing_of_mem_localizedBorelLoopDegree_zero (he_deg j)
  choose S' D' p'0 hS' hh' hp'0 he' using hclear
  set Sden : MvPolynomial Bool ℂ := S' 0 * S' 1 * S' 2 with hSdef
  set D : ℕ := D' 0 + D' 1 + D' 2 with hDdef
  have hS_mem : Sden ∈ Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} :=
    mul_mem (mul_mem (hS' 0) (hS' 1)) (hS' 2)
  have hS_ne : Sden ≠ 0 := (denominators_spec hS_mem).1
  have hhS : Sden.IsHomogeneous D := ((hh' 0).mul (hh' 1)).mul (hh' 2)
  have hsmul_tmul : ∀ (a : HomogeneousParameterLocalization ℂ)
      (x : HomogeneousParameterLocalization ℂ) (p : BorelLoopCohomologyRing F[X, I] ℂ),
      a • (x ⊗ₜ[MvPolynomial Bool ℂ] p) = (a * x) ⊗ₜ[MvPolynomial Bool ℂ] p := by
    intro a x p
    rw [TensorProduct.smul_tmul', smul_eq_mul]
  have key : ∀ (s : MvPolynomial Bool ℂ) (p : BorelLoopCohomologyRing F[X, I] ℂ),
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s) •
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F[X, I] ℂ) s * p) := by
    intro s p
    calc (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s) •
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p)
        = ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s) *
            (1 : HomogeneousParameterLocalization ℂ)) ⊗ₜ[MvPolynomial Bool ℂ] p :=
          hsmul_tmul _ _ _
      _ = (s • (1 : HomogeneousParameterLocalization ℂ)) ⊗ₜ[MvPolynomial Bool ℂ] p := by
          rw [mul_one, Algebra.algebraMap_eq_smul_one]
      _ = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (s • p) :=
          TensorProduct.smul_tmul s 1 p
      _ = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F[X, I] ℂ) s * p) := by
          rw [Algebra.smul_def]
  have hcommA : ∀ (a b : HomogeneousParameterLocalization ℂ)
      (z : LocalizedBorelLoopCohomology F[X, I] ℂ), a • b • z = b • a • z := by
    intro a b z
    rw [← mul_smul, ← mul_smul, mul_comm]
  set p0' : BorelLoopCohomologyRing F[X, I] ℂ :=
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F[X, I] ℂ) (S' 1 * S' 2) * p'0 0 with hp0'def
  set p1' : BorelLoopCohomologyRing F[X, I] ℂ :=
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F[X, I] ℂ) (S' 0 * S' 2) * p'0 1 with hp1'def
  set p2' : BorelLoopCohomologyRing F[X, I] ℂ :=
    algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F[X, I] ℂ) Sden - p0' - p1' with hp2'def
  set p' : Fin 3 → BorelLoopCohomologyRing F[X, I] ℂ := ![p0', p1', p2'] with hp'def
  have hp0'mem : p0' ∈ borelLoopGrading F[X, I] (2 * D) := by
    rw [hp0'def]
    have h := SetLike.mul_mem_graded
      (borelLoopAlgebraMap_mem_borelLoopGrading F[X, I] (S' 1 * S' 2) (D' 1 + D' 2)
        ((hh' 1).mul (hh' 2))) (hp'0 0)
    have heq : 2 * D = 2 * (D' 1 + D' 2) + 2 * D' 0 := by rw [hDdef]; ring
    rwa [heq]
  have hp1'mem : p1' ∈ borelLoopGrading F[X, I] (2 * D) := by
    rw [hp1'def]
    have h := SetLike.mul_mem_graded
      (borelLoopAlgebraMap_mem_borelLoopGrading F[X, I] (S' 0 * S' 2) (D' 0 + D' 2)
        ((hh' 0).mul (hh' 2))) (hp'0 1)
    have heq : 2 * D = 2 * (D' 0 + D' 2) + 2 * D' 1 := by rw [hDdef]; ring
    rwa [heq]
  have hp2'mem : p2' ∈ borelLoopGrading F[X, I] (2 * D) := by
    rw [hp2'def]
    exact sub_mem (sub_mem (borelLoopAlgebraMap_mem_borelLoopGrading F[X, I] Sden D hhS) hp0'mem) hp1'mem
  have hp'mem : ∀ j, p' j ∈ borelLoopGrading F[X, I] (2 * D) := by
    intro j
    fin_cases j
    · exact hp0'mem
    · exact hp1'mem
    · exact hp2'mem
  have he0' : (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) • (e 0) =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p0' := by
    have hSeq : Sden = S' 0 * (S' 1 * S' 2) := by rw [hSdef, mul_assoc]
    calc (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) • (e 0)
        = (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (S' 1 * S' 2)) •
            ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (S' 0)) • (e 0)) := by
          rw [hSeq, map_mul, mul_smul, hcommA]
      _ = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p0' := by
          rw [he' 0, key, ← hp0'def]
  have he1' : (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) • (e 1) =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p1' := by
    have hSeq : Sden = S' 1 * (S' 0 * S' 2) := by rw [hSdef]; ring
    calc (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) • (e 1)
        = (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (S' 0 * S' 2)) •
            ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (S' 1)) • (e 1)) := by
          rw [hSeq, map_mul, mul_smul, hcommA]
      _ = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p1' := by
          rw [he' 1, key, ← hp1'def]
  have he'mem : ∀ j, (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) • (e j) =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] (p' j) := by
    intro j
    fin_cases j
    · exact he0'
    · exact he1'
    · show (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) • (e 2) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p2'
      have he2eq : e 2 = 1 - e 0 - e 1 := by
        rw [← hsum_e]; abel
      calc (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) • (e 2)
          = (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) •
              (1 - e 0 - e 1) := by rw [he2eq]
        _ = (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) • (1 : LocalizedBorelLoopCohomology F[X, I] ℂ) -
              (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) • (e 0) -
              (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) Sden) • (e 1) := by
            rw [smul_sub, smul_sub]
        _ = (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p2' := by
            rw [he0', he1', hp2'def, TensorProduct.tmul_sub, TensorProduct.tmul_sub,
              Algebra.TensorProduct.one_def, key, mul_one]
  have hsum_p : p0' + p1' + p2' =
      algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F[X, I] ℂ) Sden := by
    rw [hp2'def]; abel
  have hsuppS : Sden.support.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hS_ne
    rw [show Sden = ∑ m ∈ Sden.support, MvPolynomial.monomial m (Sden.coeff m) from MvPolynomial.as_sum Sden, hne]
    simp
  obtain ⟨m0, hm0⟩ := hsuppS
  set t := m0 false with htdef
  set k := m0 true with hkdef
  have htot_aux : ∀ m ∈ Sden.support, m false + m true = D := by
    intro m hm
    have h := hhS (MvPolynomial.mem_support_iff.mp hm)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h
    rw [← h, Finsupp.sum_fintype m (fun i c => c) (fun i => rfl), Fintype.sum_bool, add_comm]
  have htk : t + k = D := htot_aux m0 hm0
  have hc_ne : Sden.coeff m0 ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
  have hcoeffS : (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F[X, I] ℂ) Sden).coeff t =
      (Sden.coeff m0) • (borelLambda F[X, I] ℂ) ^ k := by
    rw [coeff_borelLoopAlgebraMap]
    have hfilter : Sden.support.filter (fun m => m false = t) = {m0} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      constructor
      · exact Finset.mem_filter.mpr ⟨hm0, rfl⟩
      · intro m hm
        rw [Finset.mem_filter] at hm
        obtain ⟨hm_supp, hm_false⟩ := hm
        apply Finsupp.ext
        intro b
        cases b with
        | false => exact hm_false
        | true =>
          have h1 := htot_aux m hm_supp
          omega
    rw [hfilter, Finset.sum_singleton]
  refine ⟨k, ?_⟩
  intro d a ha
  set xfun : Fin 3 → BorelCohomologyRing F[X, I] ℂ :=
    fun j => (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) * (((p' j).coeff t) * a) with hxdef
  have hsuppX : ∀ j, j ≠ 0 → ρX ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
      Polynomial.C (((p' j).coeff t) * a)) = 0 := fun j hj =>
    localizedBorelPullback_C_coeff_eq_zero_of_tmul (Point.continuousMap g.infinityComponent)
      (masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl)
        (iF := g.infinityComponent) (by simp)) htrivX Sden (e j) (p' j) (he'mem j) a (hρeX j hj) t
  have hsuppZ : ∀ j, j ≠ 1 → ρZ ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
      Polynomial.C (((p' j).coeff t) * a)) = 0 := fun j hj =>
    localizedBorelPullback_C_coeff_eq_zero_of_tmul (Point.continuousMap g.centerComponent)
      (masterFixedInclusion_equivariant g Limits.coprod.inr
        (iF := g.centerComponent) (by simp)) htrivZ Sden (e j) (p' j) (he'mem j) a (hρeZ j hj) t
  have hsuppBl : ∀ j, j ≠ 2 → ρBl ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
      Polynomial.C (((p' j).coeff t) * a)) = 0 := fun j hj =>
    localizedBorelPullback_C_coeff_eq_zero_of_tmul (Point.continuousMap g.special)
      (masterFixedInclusion_equivariant g (Limits.coprod.inr ≫ Limits.coprod.inl)
        (iF := g.special) (by simp)) htrivBl Sden (e j) (p' j) (he'mem j) a (hρeBl j hj) t
  refine ⟨xfun, ?_, ?_⟩
  · intro j
    refine ⟨?_, ?_⟩
    · rw [mem_masterComponentSupport X I g j (xfun j)]
      refine ⟨fun hj0 => ?_, fun hj1 => ?_, fun hj2 => ?_⟩
      · exact (congrArg Prod.fst (happ _)).trans (by
          calc ρX ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                Polynomial.C (xfun j))
              = ρX (((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                  Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹)) *
                ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                  Polynomial.C (((p' j).coeff t) * a))) := by
                exact congrArg ρX (by
                show (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                    Polynomial.C ((algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) *
                      (((p' j).coeff t) * a)) =
                  ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                    Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹)) *
                  ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                    Polynomial.C (((p' j).coeff t) * a))
                rw [map_mul Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) (((p' j).coeff t) * a), Algebra.TensorProduct.tmul_mul_tmul, mul_one])

            _ = 0 := (map_mul ρX _ _).trans ((congrArg (fun z => ρX ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹)) * z) (hsuppX j hj0)).trans (mul_zero _)))
      · exact (congrArg (fun w => w.2.1) (happ _)).trans (by
          calc ρZ ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                Polynomial.C (xfun j))
              = ρZ (((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                  Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹)) *
                ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                  Polynomial.C (((p' j).coeff t) * a))) := by
                exact congrArg ρZ (by
                show (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                    Polynomial.C ((algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) *
                      (((p' j).coeff t) * a)) =
                  ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                    Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹)) *
                  ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                    Polynomial.C (((p' j).coeff t) * a))
                rw [map_mul Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) (((p' j).coeff t) * a), Algebra.TensorProduct.tmul_mul_tmul, mul_one])

            _ = 0 := (map_mul ρZ _ _).trans ((congrArg (fun z => ρZ ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹)) * z) (hsuppZ j hj1)).trans (mul_zero _)))
      · exact (congrArg (fun w => w.2.2) (happ _)).trans (by
          calc ρBl ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                Polynomial.C (xfun j))
              = ρBl (((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                  Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹)) *
                ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                  Polynomial.C (((p' j).coeff t) * a))) := by
                exact congrArg ρBl (by
                show (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                    Polynomial.C ((algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) *
                      (((p' j).coeff t) * a)) =
                  ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                    Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹)) *
                  ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
                    Polynomial.C (((p' j).coeff t) * a))
                rw [map_mul Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) (((p' j).coeff t) * a), Algebra.TensorProduct.tmul_mul_tmul, mul_one])

            _ = 0 := (map_mul ρBl _ _).trans ((congrArg (fun z => ρBl ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹)) * z) (hsuppBl j hj2)).trans (mul_zero _)))
    · intro q hq
      show ((algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) *
        (((p' j).coeff t) * a)) q = 0
      have hcoeffpure : ∀ s, s ≠ 2 * k → ((p' j).coeff t) s = 0 := by
        intro s hs
        have hmem := (mem_borelLoopGrading_iff F[X, I] (2 * D) (p' j)).mp (hp'mem j)
        apply hmem t s
        omega
      have hprod1 := borelCohomologyRing_homogeneous_mul ((p' j).coeff t) a hcoeffpure ha
      have honeB : ∀ s, s ≠ 0 → ((1 : BorelCohomologyRing F[X, I] ℂ) s) = 0 := by
        intro s hs
        rw [DirectSum.one_def, DirectSum.of_eq_of_ne _ _ _ hs]
      have hw : ∀ s, s ≠ 0 → (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) s = 0 := by
        intro s hs
        rw [Algebra.algebraMap_eq_smul_one, DirectSum.smul_apply, honeB s hs, smul_zero]
      exact borelCohomologyRing_homogeneous_mul _ _ hw hprod1 q (by omega)
  · have hcoeffsum : (p0'.coeff t) + (p1'.coeff t) + (p2'.coeff t) =
        (Sden.coeff m0) • (borelLambda F[X, I] ℂ) ^ k := by
      have h := congrArg (fun q : BorelLoopCohomologyRing F[X, I] ℂ => q.coeff t) hsum_p
      rw [Polynomial.coeff_add, Polynomial.coeff_add, hcoeffS] at h
      exact h
    calc (borelLambda F[X, I] ℂ) ^ k * a
        = (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) *
            ((((p0'.coeff t) + (p1'.coeff t) + (p2'.coeff t)) * a)) := by
          rw [hcoeffsum, Algebra.smul_def, ← mul_assoc, ← mul_assoc, ← map_mul,
            inv_mul_cancel₀ hc_ne, map_one, one_mul]
      _ = ∑ j, xfun j := by
          rw [Fin.sum_univ_three]
          show (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) *
              ((((p0'.coeff t) + (p1'.coeff t) + (p2'.coeff t)) * a)) =
            (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) * (((p0'.coeff t) * a)) +
              (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) * (((p1'.coeff t) * a)) +
              (algebraMap ℂ (BorelCohomologyRing F[X, I] ℂ) (Sden.coeff m0)⁻¹) * (((p2'.coeff t) * a))
          rw [add_mul, add_mul, mul_add, mul_add]

end HodgeAtoms
