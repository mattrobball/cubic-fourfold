module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.etale_product
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_curves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.smooth_fibre_value_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.ordinary_smooth_fibre
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.point_polynomial
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.stage_restriction_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_curve_zero
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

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
/-- The restriction of an equivariant class to a finite algebraic model. -/
local notation "st(" V "," W "," s "," y ")" => ordinaryCohomologyPullback ℂ
  (Homeomorph.toContinuousMap (StandardBorelStage.points V))
  (borelStageRestriction (ComplexPoint (SmoothProjectiveComplexVariety.over W)) s y)


/-- An invariant of the total space in the pushforward of a class of a closed subvariety of the
preimage of a smooth divisor which lies over a point is an invariant of the preimage. -/
theorem complexCorrelator_smooth_fibre_pushforward (V V' Q D F E R : SmoothProjectiveComplexVariety)
    [Subsingleton R.scheme]
    (f : V.over ⟶ Q.over) [Smooth f.left] (j' : V'.over ⟶ V.over) [IsClosedImmersion j'.left]
    (g : V'.over ⟶ D.over) (i : D.over ⟶ Q.over) [IsClosedImmersion i.left]
    (cart : IsPullback j' g f i)
    (dim : TopologicalSpace.dim Q.over.left = TopologicalSpace.dim D.over.left + 1)
    (hloc : IsEtaleLocallyProduct f.left Q.structureMap)
    (η : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ)
    (hη : ∀ y : OrdinaryCohomologyRing (ComplexPoint Q.over) ℂ,
      complexDescendantCorrelator Q 3 (fun _ => 0) 0 ![η, y, 1] =
        complexDescendantCorrelator D 3 (fun _ => 0) 0
          ![ordinaryCohomologyPullback ℂ (complexAnalytification.map i).hom y, 1, 1])
    (u : F.over ⟶ V'.over) [IsClosedImmersion u.left] (v : E.over ⟶ V.over)
    [IsClosedImmersion v.left] (j : F.over ⟶ E.over) [IsClosedImmersion j.left]
    (sq : u ≫ j' = j ≫ v) (t : F.over ⟶ R.over) (z : R.over ⟶ D.over) (tw : u ≫ g = t ≫ z)
    (n : ℕ) (d : effectiveNumericalCurveClasses F.structureMap)
    (huniq : ∀ δ, numericalInclusionPushforward (Z := V') (Y := V) j'.left (Over.w j') δ =
      numericalInclusionPushforward (Z := V') (Y := V) j'.left (Over.w j')
        (numericalInclusionPushforward (Z := F) (Y := V') u.left (Over.w u) d) →
      δ = numericalInclusionPushforward (Z := F) (Y := V') u.left (Over.w u) d)
    (a : OrdinaryCohomologyRing (ComplexPoint V.over) ℂ)
    (x : Fin n → OrdinaryCohomologyRing (ComplexPoint V.over) ℂ)
    (y : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint V.over) ℂ)
    (y' : Fin (n + 1) → OrdinaryCohomologyRing (ComplexPoint V'.over) ℂ)
    (hy₀ : y 0 = HMul.hMul (α := OrdinaryCohomologyRing (ComplexPoint V.over) ℂ)
      (ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom η) a)
    (hy : ∀ k : Fin n, y k.succ = x k)
    (hy₀' : y' 0 = ordinaryCohomologyPullback ℂ (complexAnalytification.map j').hom a)
    (hy' : ∀ k : Fin n, y' k.succ =
      ordinaryCohomologyPullback ℂ (complexAnalytification.map j').hom (x k)) :
    complexDescendantCorrelator V (n + 1) (fun _ => 0)
        (numericalInclusionPushforward (Z := E) (Y := V) v.left (Over.w v)
          (numericalInclusionPushforward (Z := F) (Y := E) j.left (Over.w j) d)) y =
      complexDescendantCorrelator V' (n + 1) (fun _ => 0)
        (numericalInclusionPushforward (Z := F) (Y := V') u.left (Over.w u) d) y' := by
  have : IsProper g.left := smoothProjective_isProper V' D g
  have : IsProper t.left := smoothProjective_isProper F R t
  have : IsProper z.left := smoothProjective_isProper R D z
  have key := complexCorrelator_smooth_fibre V V' Q D f j' g i cart dim hloc η hη n
    (numericalInclusionPushforward (Z := F) (Y := V') u.left (Over.w u) d)
    (properNumericalCurvePushforward_through_point u g t z tw d) huniq a x
  have hcl := numericalInclusionPushforward_square j v u j' sq.symm d
  rw [hcl]
  refine Eq.trans (congrArg _ ?_) (key.trans (congrArg _ ?_))
  · funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · exact hy₀
    · exact hy k
  · funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · exact hy₀'.symm
    · exact (hy' k).symm

/-- An equivariant smooth morphism to a curve and the fibre over a point, on finite models: the
invariants of the finite model of the total space, with one insertion multiplied by the pullback of
the class of the point, are the invariants of the finite model of the fibre. -/
theorem StandardBorelStage.correlator_smooth_fibre {s : ℕ} {b : StandardBorelBase s}
    {E F C D : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X E.over] [MulAction ℂˣ (ComplexPoint E.over)]
    [ContinuousSMul ℂˣ (ComplexPoint E.over)]
    [ModObj (T₁).X F.over] [MulAction ℂˣ (ComplexPoint F.over)]
    [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    [ModObj (T₁).X C.over] [MulAction ℂˣ (ComplexPoint C.over)]
    [ContinuousSMul ℂˣ (ComplexPoint C.over)]
    [ModObj (T₁).X D.over] [MulAction ℂˣ (ComplexPoint D.over)]
    [ContinuousSMul ℂˣ (ComplexPoint D.over)]
    (hE : IsRankOneTorusAction E) (hF : IsRankOneTorusAction F)
    (hdD : TopologicalSpace.dim D.over.left = 0) (hdC : TopologicalSpace.dim C.over.left = 1)
    [Subsingleton D.scheme]
    (VE : StandardBorelStage b E) (VF : StandardBorelStage b F)
    (VC : StandardBorelStage b C) (VD : StandardBorelStage b D)
    (w : ComplexPoint (standardBorelPair s).torsorObject.E)
    [IsClosedImmersion (VE.fibre w).left] [IsClosedImmersion (VF.fibre w).left]
    [IsClosedImmersion (VD.fibre w).left]
    (f : E.over ⟶ C.over) (j : F.over ⟶ E.over) [IsClosedImmersion j.left]
    (t : F.over ⟶ D.over) (o : D.over ⟶ C.over) (sq : IsPullback j t f o)
    (hloc : IsEtaleLocallyProduct f.left C.structureMap)
    (fc : C(ComplexPoint E.over, ComplexPoint C.over)) (hf : ∀ (t : ℂˣ) x, fc (t • x) = t • fc x)
    (jc : C(ComplexPoint F.over, ComplexPoint E.over)) (hj : ∀ (t : ℂˣ) y, jc (t • y) = t • jc y)
    (Gf : VE.variety.over ⟶ VC.variety.over) [Smooth Gf.left]
    (fw : ∀ w, VE.fibre w ≫ Gf = f ≫ VC.fibre w) (fb : Gf.left ≫ VC.bundle.hom = VE.bundle.hom)
    (fp : ∀ z, VC.points (Point.map Gf z) = (borelApproximationMap fc hf s).hom (VE.points z))
    (Gj : VF.variety.over ⟶ VE.variety.over) [IsClosedImmersion Gj.left]
    (jw : ∀ w, VF.fibre w ≫ Gj = j ≫ VE.fibre w) (jb : Gj.left ≫ VE.bundle.hom = VF.bundle.hom)
    (jp : ∀ z, VE.points (Point.map Gj z) = (borelApproximationMap jc hj s).hom (VF.points z))
    (Gt : VF.variety.over ⟶ VD.variety.over)
    (tw : ∀ w, VF.fibre w ≫ Gt = t ≫ VD.fibre w) (tb : Gt.left ≫ VD.bundle.hom = VF.bundle.hom)
    (Go : VD.variety.over ⟶ VC.variety.over) [IsClosedImmersion Go.left]
    (ow : ∀ w, VD.fibre w ≫ Go = o ≫ VC.fibre w) (ob : Go.left ≫ VC.bundle.hom = VD.bundle.hom)
    (η : BorelCohomologyRing (ComplexPoint C.over) ℂ)
    (hη : ∀ y : OrdinaryCohomologyRing (ComplexPoint VC.variety.over) ℂ,
      complexDescendantCorrelator VC.variety 3 (fun _ => 0) 0 ![st(VC, C, s, η), y, 1] =
        complexDescendantCorrelator VD.variety 3 (fun _ => 0) 0
          ![ordinaryCohomologyPullback ℂ (complexAnalytification.map Go).hom y, 1, 1])
    (hinj : Function.Injective (numericalInclusionPushforward j.left (Over.w j)))
    (n : ℕ) (d : effectiveNumericalCurveClasses F.structureMap)
    (a : BorelCohomologyRing (ComplexPoint E.over) ℂ)
    (x : Fin n → BorelCohomologyRing (ComplexPoint E.over) ℂ) :
    complexDescendantCorrelator VE.variety (n + 1) (fun _ => 0)
        (numericalInclusionPushforward (Z := E) (Y := VE.variety) (VE.fibre w).left (Over.w (VE.fibre w))
          (numericalInclusionPushforward (Z := F) (Y := E) j.left (Over.w j) d))
        (fun i => st(VE, E, s, (Fin.cons (borelCohomologyRingPullback fc hf η * a) x :
          Fin (n + 1) → BorelCohomologyRing (ComplexPoint E.over) ℂ) i)) =
      complexDescendantCorrelator VF.variety (n + 1) (fun _ => 0)
        (numericalInclusionPushforward (Z := F) (Y := VF.variety) (VF.fibre w).left (Over.w (VF.fibre w)) d)
        (fun i => st(VF, F, s, (Fin.cons (borelCohomologyRingPullback jc hj a)
          (fun i => borelCohomologyRingPullback jc hj (x i)) :
          Fin (n + 1) → BorelCohomologyRing (ComplexPoint F.over) ℂ) i)) := by
  classical
  have SQ : IsPullback Gj Gt Gf Go := StandardBorelStage.isPullback VF VE VD VC j t f o sq
    Gj Gt Gf Go jw tw fw ow jb tb fb ob
  have hVC : SmoothOfRelativeDimension (s + 1) VC.variety.over.hom := by
    have h := VC.smooth
    rw [hdC, add_comm] at h
    exact h
  have hVD : SmoothOfRelativeDimension s VD.variety.over.hom := by
    have h := VD.smooth
    rw [hdD, zero_add] at h
    exact h
  have hloc' := StandardBorelStage.isEtaleLocallyProduct VE VC f hloc Gf fw fb
  exact complexCorrelator_smooth_fibre_pushforward VE.variety VF.variety VC.variety VD.variety
    F E D Gf Gj Gt Go SQ (smoothProjective_dim_step VC.variety VD.variety s hVC hVD) hloc'
    st(VC, C, s, η) hη (VF.fibre w) (VE.fibre w) j (jw w) t (VD.fibre w) (tw w) n d
    (fun δ h => StandardBorelStage.pushforward_unique hF hE VF VE j hinj Gj jw jb w d δ h)
    st(VE, E, s, a) (fun i => st(VE, E, s, x i)) _ _
    ((StandardBorelStage.restriction_mul VE _ a).trans
      (congrArg (fun z : OrdinaryCohomologyRing (ComplexPoint VE.variety.over) ℂ =>
        HMul.hMul (α := OrdinaryCohomologyRing (ComplexPoint VE.variety.over) ℂ)
          (β := OrdinaryCohomologyRing (ComplexPoint VE.variety.over) ℂ) z st(VE, E, s, a)) (StandardBorelStage.restriction_map VE VC fc hf Gf fp η)))
    (fun _ => rfl) (StandardBorelStage.restriction_map VF VE jc hj Gj jp a)
    (fun k => StandardBorelStage.restriction_map VF VE jc hj Gj jp (x k))

end HodgeAtoms
