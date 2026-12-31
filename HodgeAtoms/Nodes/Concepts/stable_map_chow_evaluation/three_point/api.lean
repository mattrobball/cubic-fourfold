module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation
import all HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation
import all HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.degree_zero_three_point_equiv.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem stableMapChowEvaluation_degreeZero_threePoint_app_isEquivalence
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T) (i : Fin 3)
    (c : LocallyDiscrete (Grothendieck
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))) ⋙
        forget₂ GrpCat MonCat ⋙ MonCat.toCat))) :
    ((stableMapChowEvaluation Y T hT 3 0 ρ i).app c).toFunctor.IsEquivalence := by
  let S := Spec (CommRingCat.of ℂ)
  let _ := degreeStableMapProperty_isClosed Y 3 0
  let A := degreeStableMapCoherentAction Y T hT 3 0
  let ev := (stableMapLabelledEvaluation Y T hT 3 0 i).choose
  let J := (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor
  let U : Over S := c.as.base.unop
  let u : LocallyDiscrete (Over S)ᵒᵖ := ⟨op U⟩
  let e := congrArg (fun P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1} => P.obj u)
    A.restrict.symm
  have castEquiv {B D : Cat.{0, 1}} (h : B = D) : (eqToHom h).toFunctor.IsEquivalence := by
    subst h
    exact (inferInstance : (𝟭 B).IsEquivalence)
  have post {C : Type 1} [Bicategory.{0, 0} C] {P Q R : C ⥤ᵖ Cat.{0, 1}} (f : P ⟶ Q)
      (h : Q = R) (x : C) (hf : (f.app x).toFunctor.IsEquivalence) :
      ((f ≫ eqToHom h).app x).toFunctor.IsEquivalence := by
    subst h
    exact hf
  have := castEquiv e
  have : ((eqToHom e).toFunctor ⋙ (ev.app (J.obj u)).toFunctor).IsEquivalence :=
    degreeZero_threePoint_evaluation_isEquivalence Y U i _
      ((stableMapLabelledEvaluation Y T hT 3 0 i).choose_spec.1 U)
  have he : (ev.app (J.obj u)).toFunctor.IsEquivalence :=
    Functor.isEquivalence_of_comp_left (eqToHom e).toFunctor (ev.app (J.obj u)).toFunctor
  have hall := post ev (stackActionQuotient_ofScheme T Y.over).choose_spec.choose_spec.2.1.symm
    (J.obj u) he
  exact hall

end HodgeAtoms.Stack
