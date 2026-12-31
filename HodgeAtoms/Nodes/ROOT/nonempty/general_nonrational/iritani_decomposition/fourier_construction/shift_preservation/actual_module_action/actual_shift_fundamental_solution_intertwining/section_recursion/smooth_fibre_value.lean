module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_curves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.smooth_fibre_value_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.smooth_fibre_value_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_smooth_fibre
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.point_polynomial
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.normal_regular
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.stage_restriction_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_curve_zero
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
/-- The square of the equivariant parameter. -/
local notation "lam2(" W ")" => Polynomial.aeval
  (borelLambda (ComplexPoint (SmoothProjectiveComplexVariety.over W)) ℂ) (Polynomial.X ^ 2 : Polynomial ℂ)
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

/-- An equivariant smooth morphism to a curve, a fixed point of the curve and the fibre over it.
If curve classes of the fibre inject
into those of the total space, invariants of the total space in classes of the fibre, with one insertion multiplied by the pullback
of the class of the fixed point, are invariants of the fibre. -/
@[blueprint "HodgeAtoms.borelValue_smooth_fibre"]
theorem borelValue_smooth_fibre (E F C : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X E.over] [MulAction ℂˣ (ComplexPoint E.over)]
    [ContinuousSMul ℂˣ (ComplexPoint E.over)]
    [ModObj (T₁).X F.over] [MulAction ℂˣ (ComplexPoint F.over)]
    [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    [ModObj (T₁).X C.over] [MulAction ℂˣ (ComplexPoint C.over)]
    [ContinuousSMul ℂˣ (ComplexPoint C.over)]
    (hE : IsRankOneTorusAction E) (hF : IsRankOneTorusAction F) (hC : IsRankOneTorusAction C)
    (dim : TopologicalSpace.dim C.over.left = 1)
    (f : E.over ⟶ C.over) [Smooth f.left] (j : F.over ⟶ E.over) [IsClosedImmersion j.left]
    (o : ComplexPoint C.over) (cart : IsPullback j.left F.structureMap f.left o.left)
    (hloc : IsEtaleLocallyProduct f.left C.structureMap)
    (fc : C(ComplexPoint E.over, ComplexPoint C.over)) (hfc : ∀ x, fc x = Point.map f x)
    (hf : ∀ (t : ℂˣ) x, fc (t • x) = t • fc x)
    (jc : C(ComplexPoint F.over, ComplexPoint E.over)) (hjc : ∀ y, jc y = Point.map j y)
    (hj : ∀ (t : ℂˣ) y, jc (t • y) = t • jc y)
    (ho : ∀ (t : ℂˣ) (x : PUnit), ContinuousMap.const PUnit o (t • x) =
      t • ContinuousMap.const PUnit o x)
    (η : BorelCohomologyRing (ComplexPoint C.over) ℂ)
    (hη : ∀ (y : BorelCohomologyRing (ComplexPoint C.over) ℂ) (q : Polynomial ℂ),
      borelCohomologyRingPullback (ContinuousMap.const PUnit o) ho y =
        Polynomial.aeval (borelLambda PUnit ℂ) q →
      IsGeometricBorelDescendantValue C 3 0 ![η, y, 1] (fun _ => 0) q)
    (hinj : Function.Injective (numericalInclusionPushforward j.left (Over.w j)))
    (n : ℕ) (d : effectiveNumericalCurveClasses F.structureMap)
    (a : BorelCohomologyRing (ComplexPoint E.over) ℂ)
    (x : Fin n → BorelCohomologyRing (ComplexPoint E.over) ℂ) (p : Polynomial ℂ)
    (hp : IsGeometricBorelDescendantValue E (n + 1)
      (numericalInclusionPushforward j.left (Over.w j) d)
      (Fin.cons (borelCohomologyRingPullback fc hf η * a) x) (fun _ => 0) p) :
    IsGeometricBorelDescendantValue F (n + 1) d
      (Fin.cons (borelCohomologyRingPullback jc hj a)
        (fun i => borelCohomologyRingPullback jc hj (x i))) (fun _ => 0) p := by
  classical
  let := pointVarietyModObj
  let := pointVarietyAction
  have : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
  have hpts := pointVariety_complexPoint_subsingleton
  have hpiso := pointVariety_isIso_structureMap
  have hP : IsRankOneTorusAction pointVariety := fun _ _ => Subsingleton.elim _ _
  obtain ⟨p', hp'⟩ := exists_geometricBorelDescendantValue F hF n d
    (Fin.cons (borelCohomologyRingPullback jc hj a)
      (fun i => borelCohomologyRingPullback jc hj (x i))) 0
  have hp' : IsGeometricBorelDescendantValue F (n + 1) d
      (Fin.cons (borelCohomologyRingPullback jc hj a)
        (fun i => borelCohomologyRingPullback jc hj (x i))) (fun _ => 0) p' := by
    simpa only [ite_self] using hp'
  suffices h : p = p' by
    rw [h]
    exact hp'
  ext r
  let s := r + 2
  have hs : 2 ≤ s := by omega
  obtain ⟨b, hbB⟩ := standardBorelBase_nonempty s
  obtain ⟨VE⟩ := StandardBorelStage.nonempty b hbB E hE
  obtain ⟨VF⟩ := StandardBorelStage.nonempty b hbB F hF
  obtain ⟨VC⟩ := StandardBorelStage.nonempty b hbB C hC
  obtain ⟨VP⟩ := StandardBorelStage.nonempty b hbB pointVariety hP
  obtain ⟨c, hc, corr⟩ := StandardBorelStage.correlator_eq_coeff hs b
  let w : ComplexPoint (standardBorelPair s).torsorObject.E :=
    b.coordinates.symm ⟨fun _ => (1 : ℂ), fun h => one_ne_zero (congrFun h ⟨0, Nat.succ_pos s⟩)⟩
  have := VE.fibre_isClosedImmersion w
  have := VF.fibre_isClosedImmersion w
  have := VC.fibre_isClosedImmersion w
  have := VP.fibre_isClosedImmersion w
  let oM : pointVariety.over ⟶ C.over := Over.homMk (pointVariety.structureMap ≫ o.left)
    ((Category.assoc _ _ _).trans ((congrArg (pointVariety.structureMap ≫ ·) (Over.w o)).trans
      (Category.comp_id _)))
  let tF : F.over ⟶ pointVariety.over := Over.homMk (F.structureMap ≫ inv pointVariety.structureMap)
    ((Category.assoc _ _ _).trans ((congrArg (F.structureMap ≫ ·) (IsIso.inv_hom_id _)).trans
      (Category.comp_id _)))
  have sq' : IsPullback j.left (F.structureMap ≫ inv pointVariety.structureMap) f.left
      (pointVariety.structureMap ≫ o.left) :=
    cart.of_iso (Iso.refl _) (Iso.refl _) (asIso pointVariety.structureMap).symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  have sq : IsPullback j tF f oM := IsPullback.of_map (Over.forget S) (by
    ext : 1
    exact sq'.w) sq'
  let oc : C(ComplexPoint pointVariety.over, ComplexPoint C.over) := ContinuousMap.const _ o
  let tc : C(ComplexPoint F.over, ComplexPoint pointVariety.over) :=
    ContinuousMap.const _ pointVarietyPoint
  have hoc : ∀ z, oc z = Point.map oM z := by
    intro z
    apply Over.OverMorphism.ext
    exact (Category.id_comp o.left).symm.trans
      ((congrArg (· ≫ o.left) (Over.w z).symm).trans (Category.assoc _ _ _))
  have htc : ∀ z, tc z = Point.map tF z := fun _ => Subsingleton.elim _ _
  have hoT : ∀ (t : ℂˣ) z, oc (t • z) = t • oc z := fun t _ => ho t PUnit.unit
  have hpt : Subsingleton pointVariety.scheme := by
    rw [pointVariety_scheme]
    exact inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have hoM : IsClosedImmersion oM.left :=
    have := isClosedImmersion_of_comp_eq_id C.structureMap o.left (Over.w o)
    inferInstanceAs (IsClosedImmersion (pointVariety.structureMap ≫ o.left))
  obtain ⟨Gf, fw, fb, fp, fs, -⟩ := StandardBorelStage.exists_map hE hC VE VC f fc hfc hf
  obtain ⟨Gj, jw, jb, jp, -, js⟩ := StandardBorelStage.exists_map hF hE VF VE j jc hjc hj
  obtain ⟨Go, ow, ob, op, -, os⟩ := StandardBorelStage.exists_map hP hC VP VC oM oc hoc hoT
  obtain ⟨Gt, tw, tb, -, -, -⟩ := StandardBorelStage.exists_map hF hP VF VP tF tc htc
    (fun _ _ => rfl)
  have := fs inferInstance
  have := js inferInstance
  have := os hoM
  let ηs := ordinaryCohomologyPullback ℂ VC.points.toContinuousMap
    (borelStageRestriction (ComplexPoint C.over) s η)
  have hηs : ∀ y : OrdinaryCohomologyRing (ComplexPoint VC.variety.over) ℂ,
      complexDescendantCorrelator VC.variety 3 (fun _ => 0) 0 ![ηs, y, 1] =
        complexDescendantCorrelator VP.variety 3 (fun _ => 0) 0
          ![ordinaryCohomologyPullback ℂ (complexAnalytification.map Go).hom y, 1, 1] :=
    StandardBorelStage.point_divisor_value hs hC hP VC VP w pointVariety_value o ho η hη hoT Go op
  have hjl : borelCohomologyRingPullback jc hj lam2(E) = lam2(F) := by
    change borelCohomologyRingPullback jc hj (Polynomial.aeval _ _) = Polynomial.aeval _ _
    rw [← Polynomial.aeval_algHom_apply, borelCohomologyRingPullback_lambda]
  have hE1 : IsGeometricBorelDescendantValue E (n + 1)
      (numericalInclusionPushforward j.left (Over.w j) d)
      (Fin.cons (borelCohomologyRingPullback fc hf η * (lam2(E) * a)) x) (fun _ => 0)
      (Polynomial.X ^ 2 * p) := by
    have e : borelCohomologyRingPullback fc hf η * (lam2(E) * a) =
        lam2(E) * (borelCohomologyRingPullback fc hf η * a) :=
      ((borelLambda_aeval_commute (ComplexPoint E.over) (Polynomial.X ^ 2) _).left_comm a).symm
    rw [e]
    exact geometricBorelDescendantValue_cons_lambda_sq E n _ _ _ _ hp
  have hF1 : IsGeometricBorelDescendantValue F (n + 1) d
      (Fin.cons (borelCohomologyRingPullback jc hj (lam2(E) * a))
        (fun i => borelCohomologyRingPullback jc hj (x i))) (fun _ => 0)
      (Polynomial.X ^ 2 * p') := by
    rw [map_mul, hjl]
    exact geometricBorelDescendantValue_cons_lambda_sq F n _ _ _ _ hp'
  have hE2 := corr E hE VE w n _ _ _ hE1
  have hF2 := corr F hF VF w n _ _ _ hF1
  have cE : (Polynomial.X ^ 2 * p).coeff s = p.coeff r := Polynomial.coeff_X_pow_mul p 2 r
  have cF : (Polynomial.X ^ 2 * p').coeff s = p'.coeff r := Polynomial.coeff_X_pow_mul p' 2 r
  have key := StandardBorelStage.correlator_smooth_fibre hE hF pointVariety_dim dim VE VF VC VP w
    f j tF oM sq hloc fc hf jc hj Gf fw fb fp Gj jw jb jp Gt tw tb Go ow ob η hηs hinj n d
    (lam2(E) * a) x
  exact mul_left_cancel₀ hc (((congrArg (c * ·) cE).symm.trans hE2.symm).trans
    (key.trans (hF2.trans (congrArg (c * ·) cF))))

end HodgeAtoms
