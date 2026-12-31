module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.bundle_point
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1.api
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import Hironaka.Algebra.Proj.BaseChange

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.ComplexProjectiveSpace
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The projective line over `ℂ` is the projective bundle of `ℂ²`, compatibly with the structure
maps, and the point with homogeneous coordinates `v` is the point of the linear map with values
`v`. -/
theorem exists_projectiveLine_bundleIso :
    ∃ e : ProjectiveSpace (Fin 2) S ≅ affineProjectiveBundle ℂ (Fin 2 → ℂ),
      e.hom ≫ affineProjectiveBundle.π ℂ (Fin 2 → ℂ) = ProjectiveSpace.toBase (Fin 2) S ∧
      ∀ (v : Fin 2 → ℂ) (hv : v ≠ 0) (l : (Fin 2 → ℂ) →ₗ[ℂ] ℂ),
        (∀ k, l (Pi.single k 1) = v k) → ∀ (s : Fin 2 → ℂ) (hs : l s ≠ 0),
          vectorToProjectiveSpace (n := 1) v hv ≫ e.hom = bundlePoint l s hs := by
  let b := Pi.basisFun ℂ (Fin 2)
  let E := SymmetricAlgebra.equivMvPolynomial b
  let f : SymmetricAlgebra.grading ℂ (Fin 2 → ℂ) →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 2) ℂ :=
    ⟨E.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℂ _ b _ _).2 h⟩
  let g : MvPolynomial.homogeneousSubmodule (Fin 2) ℂ →+*ᵍ
      SymmetricAlgebra.grading ℂ (Fin 2 → ℂ) :=
    ⟨E.symm.toRingEquiv.toRingHom, fun h =>
      (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff ℂ _ b _ _).1
        (by simpa [E, ← MvPolynomial.mem_homogeneousSubmodule] using h)⟩
  let j : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≅
      affineProjectiveBundle ℂ (Fin 2 → ℂ) :=
    Proj.mapIso f g E.apply_symm_apply E.symm_apply_apply
  have hjhom : j.hom = Proj.map f
      (HomogeneousIdeal.irrelevant_le_map_of_surjective f fun y => ⟨E.symm y, E.apply_symm_apply y⟩) :=
    Proj.mapIso_hom _ _ _ _
  let c : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) ≅ ProjectiveSpace (Fin 2) S :=
    standardProjectiveComparison 1
  have hc : c.hom ≫ ProjectiveSpace.toBase (Fin 2) S = Proj.projToSpec (Fin 2) ℂ := by
    have h : c.inv ≫ Proj.projToSpec (Fin 2) ℂ = ProjectiveSpace.toBase (Fin 2) S := by
      rw [← standardProjectiveO1_hom_eq_projToSpec 1]
      exact standardProjectiveComparison_inv_toBase 1
    exact ((Iso.inv_comp_eq _).mp h).symm
  have hcsnd : c.hom ≫ pullback.snd (terminal.from S)
        (terminal.from (Proj (UniversalGrading 1))) =
      @Proj.projMap (Fin 2) (ULift.{0, 0} ℤ) _ ℂ _
        (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) :=
    standardProjectiveComparison_hom_snd 1
  have hj : j.hom ≫ affineProjectiveBundle.π ℂ (Fin 2 → ℂ) = Proj.projToSpec (Fin 2) ℂ := by
    rw [hjhom]
    change Proj.map f _ ≫ Proj.toSpecZero _ ≫ Spec.map _ = Proj.toSpecZero _ ≫ Spec.map _
    rw [Proj.map_toSpecZero_assoc f, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext (E.commutes r))
  have hπ : (c.symm ≪≫ j).hom ≫ affineProjectiveBundle.π ℂ (Fin 2 → ℂ) =
      ProjectiveSpace.toBase (Fin 2) S := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hj, Iso.inv_comp_eq, hc]
  refine ⟨c.symm ≪≫ j, hπ, fun v hv l hl s hs => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
  have hlk : l (Pi.single k 1) ≠ 0 := by rwa [hl]
  rw [bundlePoint_eq l hs hlk]
  suffices h : vectorToProjectiveSpace (n := 1) v hv =
      bundlePoint l (Pi.single k 1) hlk ≫ (c.symm ≪≫ j).inv by
    rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hX : (SymmetricAlgebra.lift l).toRingHom
      (SymmetricAlgebra.ι ℂ _ (Pi.single k 1)) ≠ 0 := by
    rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, SymmetricAlgebra.lift_ι_apply]
  have hEF : ∀ a, MvPolynomial.eval v a = (SymmetricAlgebra.lift l).toRingHom (g a) := by
    have h : (SymmetricAlgebra.lift l).comp E.symm.toAlgHom = MvPolynomial.aeval v := by
      refine MvPolynomial.algHom_ext fun i => ?_
      simp [E, b, hl]
    intro a
    exact (DFunLike.congr_fun h a).symm
  have hg : g (MvPolynomial.X k) = SymmetricAlgebra.ι ℂ _ (Pi.single k 1) := by
    change E.symm (MvPolynomial.X k) = _
    rw [SymmetricAlgebra.equivMvPolynomial_symm_X, Pi.basisFun_apply]
  have hk' : MvPolynomial.eval v (MvPolynomial.X k) ≠ 0 := by rwa [MvPolynomial.eval_X]
  have hjinv : j.inv = Proj.map g
      (HomogeneousIdeal.irrelevant_le_map_of_surjective g fun y => ⟨E y, E.symm_apply_apply y⟩) :=
    Proj.mapIso_inv _ _ _ _
  have hpg : bundlePoint l (Pi.single k 1) hlk ≫ j.inv =
      projPoint (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.eval v)
        (MvPolynomial.isHomogeneous_X ℂ k) one_pos hk' := by
    rw [bundlePoint_def l _ hlk hX, hjinv]
    exact projPoint_comp_map (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
      (SymmetricAlgebra.grading ℂ (Fin 2 → ℂ)) g _ _ _ hEF
      (MvPolynomial.isHomogeneous_X ℂ k) one_pos hk' hg (SymmetricAlgebra.ι_mem_grading_one _) hX
  refine pullback.hom_ext ?_ ?_
  · change vectorToProjectiveSpace (n := 1) v hv ≫ ProjectiveSpace.toBase (Fin 2) S =
      (bundlePoint l (Pi.single k 1) hlk ≫ (c.symm ≪≫ j).inv) ≫
        ProjectiveSpace.toBase (Fin 2) S
    rw [vectorToProjectiveSpace_toBase, ← hπ, Category.assoc, Iso.inv_hom_id_assoc,
      bundlePoint_π, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  · refine (vectorToProjectiveSpace_toProj (n := 1) v hv).trans ?_
    rw [chartIntegralProj_eq_chartIntegralProjAt (n := 1) v hv k hk]
    have hinv : (c.symm ≪≫ j).inv = j.inv ≫ c.hom := by rw [Iso.trans_inv, Iso.symm_inv]
    rw [hinv, ← Category.assoc, hpg]
    refine Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (projPoint (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.eval v)
        (MvPolynomial.isHomogeneous_X ℂ k) one_pos hk' ≫ ·) hcsnd).trans ?_))
    let φ : ULift.{0, 0} ℤ →+* ℂ := (Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom
    let := φ.toAlgebra
    have halg : ∀ a, coordinateEvaluationHom (n := 1) v a =
        MvPolynomial.eval v (MvPolynomial.map φ a) := by
      have h : coordinateEvaluationHom (n := 1) v =
          (MvPolynomial.eval v).comp (MvPolynomial.map φ) := by
        refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
        · have h0 := RingHom.congr_fun (RingHom.ext_int
            (((coordinateEvaluationHom (n := 1) v).comp MvPolynomial.C).comp
              ULift.ringEquiv.symm.toRingHom)
            ((((MvPolynomial.eval v).comp (MvPolynomial.map φ)).comp MvPolynomial.C).comp
              ULift.ringEquiv.symm.toRingHom)) r.down
          exact h0
        · rw [coordinateEvaluationHom_X, RingHom.comp_apply, MvPolynomial.map_X,
            MvPolynomial.eval_X]
      exact fun a => RingHom.congr_fun h a
    have hXk : coordinateEvaluationHom (n := 1) v (MvPolynomial.X k) ≠ 0 := by
      rwa [coordinateEvaluationHom_X]
    have hXm : (MvPolynomial.X k : MvPolynomial (Fin 2) (ULift.{0, 0} ℤ)) ∈
        UniversalGrading 1 1 := MvPolynomial.isHomogeneous_X _ _
    have haway : awayEval (UniversalGrading 1) (coordinateEvaluationHom (n := 1) v)
        (MvPolynomial.X k) hXk = awayCoordinateEvaluation (n := 1) v k hk := by
      refine RingHom.ext fun z => ?_
      obtain ⟨d, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective (UniversalGrading 1)
        hXm z
      have h2 := awayCoordinateEvaluation_mk (n := 1) v k hk d a (by simpa using ha)
      refine (awayEval_mk (UniversalGrading 1) (coordinateEvaluationHom (n := 1) v) hXk hXm d a
        ha).trans (Eq.trans ?_ h2.symm)
      rw [coordinateEvaluationHom_X, div_eq_mul_inv, inv_pow]
    have h1 : chartIntegralProjAt (n := 1) v k hk =
        projPoint (UniversalGrading 1) (coordinateEvaluationHom (n := 1) v) hXm one_pos hXk := by
      refine Eq.trans ?_ (projPoint_def (UniversalGrading 1)
        (coordinateEvaluationHom (n := 1) v) hXm one_pos hXk).symm
      rw [haway]
      rfl
    have hmapX : Proj.gradedMap (σ := Fin 2) (ULift.{0, 0} ℤ) ℂ (MvPolynomial.X k) =
        MvPolynomial.X k := Proj.gradedMap_X (ULift.{0, 0} ℤ) ℂ k
    refine Eq.trans ?_ h1.symm
    exact projPoint_comp_map (UniversalGrading 1)
      (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (Proj.gradedMap (ULift.{0, 0} ℤ) ℂ)
      (Proj.irrelevant_le_map_gradedMap (Fin 2) (ULift.{0, 0} ℤ) ℂ)
      (MvPolynomial.eval v) (coordinateEvaluationHom (n := 1) v) halg
      hXm one_pos hXk hmapX (MvPolynomial.isHomogeneous_X ℂ k) hk'

/-- The scaling action on the complex points of the projective line multiplies the second
homogeneous coordinate. -/
theorem projectiveLineChartAction_smul_vector (t : ℂˣ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hv' : (![v 0, t * v 1] : Fin 2 → ℂ) ≠ 0) :
    letI : ModObj (Grp.X Ttor) Pline := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X Ttor) (ComplexPoint Pline) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Pline) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    t • vectorToComplexPoint (n := 1) v hv =
      vectorToComplexPoint (n := 1) (![v 0, t * v 1] : Fin 2 → ℂ) hv' := by
  refine projectiveLineChartAction_vector (fun t => ?_) t v hv hv'
  change lift (ClosedPointAction.pointsEquiv.symm t : 𝟙_ (Over S) ⟶ Grp.X Ttor)
      (scalingActionEndpoint (B := S) (1 : Fin 2)) ≫
    (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul =
      scalingActionEndpoint (B := S) (1 : Fin 2)
  rw [projectiveLineChartAction_smul]
  have h := congrArg (fun k =>
    lift (ClosedPointAction.pointsEquiv.symm t : 𝟙_ (Over S) ⟶ Grp.X Ttor) (𝟙 _) ≫ k)
    (scalingActionEndpoint_fixed (k := ℂ) (index := Fin 1) 1)
  simpa using h

end HodgeAtoms
