module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_reverse_square
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_witness_projection.api
import all HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
import all HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api


public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry Limits MarkedCurveSections TorsorCoconeDescent
local notation "S" => Spec (CommRingCat.of ℂ)
theorem contact_curve_projection
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over)) :
    letI := degreeStableMapProperty_isClosed X n β
    let A := degreeStableMapCoherentAction X T hT n β
    let B := A.restrictGroup (yonedaGrp.map (𝟙 T))
    let C := prestableCurveStack n S
    ∀ (hC : (∀ u : (Over S)ᵒᵖ, IsGroupoid (C.obj ⟨u⟩)) ∧ C.IsStack (Scheme.fppfTopology.over S)),
    let Z : FppfSliceStack S := ⟨C,hC⟩
    letI : ∀ u, IsGroupoid (C.obj u) := fun u => hC.1 u.as
    let U := contact_reverse_functor C ⋙ coGrothendieckPrecomp (Over.forget S) (markedCurveStack n)
    let c := stableMapLabelledCurveForgettingWitness X T hT n β
    let α := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map (𝟙 T))
      (A := A) (A' := trivialCoherentAction (yonedaGrp.obj T) C) c
    let K := Pseudofunctor.Grothendieck.map α ⋙ coconeForgetLabels (𝟙 T) Z
    let J := (yonedaGrp.obj T).singleObjSection.toFunctor
    ∀ {V W : Over S}
      (z : (degreeStableMapProperty X n β).fullsubcategory.obj ⟨op V⟩)
      (w : (degreeStableMapProperty X n β).fullsubcategory.obj ⟨op W⟩)
      (f : (⟨J.obj (op V), z⟩ : B.action.Grothendieck) ⟶ ⟨J.obj (op W), w⟩),
      HEq ((contact_spaces n).map (U.map (K.map f).op))
        (yoneda.map (f.fiber.hom.iso.inv.hom.curve.hom ≫
          pullback.fst z.obj.of.obj.curve.toBase f.base.base.unop.left)) := by
  intro A B C hC Z U c α K J V W z w f
  let a := f.base.base.unop
  haveI : IsIso (K.map f).fiber := @IsGroupoid.all_isIso _ _ (hC.1 (op W)) _ _ _
  apply heq_of_eq
  change (familyHom (n := n) (T := W.left) (inv (K.map f).fiber)).left.hom ≫
    pullback.fst (yoneda.map z.obj.of.obj.curve.toBase) (yoneda.map a.left) = _
  let H := Grothendieck.map
    (Functor.whiskerRight (yonedaGrp.map (𝟙 T)) (forget₂ GrpCat MonCat ⋙ MonCat.toCat))
  have e := @contact_witness_projection X T hT _ n β
    (H.obj (J.obj (op V))) (H.obj (J.obj (op W))) z w (H.map f.base) f.fiber
    (show IsIso (K.map f).fiber from inferInstance)
  refine (congrArg (· ≫ pullback.fst (yoneda.map z.obj.of.obj.curve.toBase)
      (yoneda.map a.left)) (eq_of_heq e)).trans ?_
  change (yoneda.map f.fiber.hom.iso.inv.hom.curve.hom ≫
    (PreservesPullback.iso yoneda z.obj.of.obj.curve.toBase a.left).hom) ≫ _ = _
  rw [Category.assoc, PreservesPullback.iso_hom_fst, yoneda.map_comp]

end HodgeAtoms.Stack
