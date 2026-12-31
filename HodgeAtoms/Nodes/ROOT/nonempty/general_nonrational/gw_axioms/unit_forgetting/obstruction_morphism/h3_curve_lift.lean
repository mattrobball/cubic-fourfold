module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api

public noncomputable section
open CategoryTheory Bicategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe v w v₁ u₁

/-- The canonical lift of the contraction to the old curve satisfies the
pasting condition for the two relative cotangent comparisons. -/
theorem forgettingCoherentCurveLift
    {D : Type u₁} [Category.{v₁} D]
    {M C Ct Q0 P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{v, max v w}}
    (d : M ⟶ C) (q0 : Q0 ⟶ C)
    {r0 : Ct ⟶ C} {R : Ct ⟶ Q0}
    {pP : P ⟶ M} {pC : P ⟶ Ct}
    (cellR : R ≫ q0 ≅ r0) (commP : pP ≫ d ≅ pC ≫ r0) :
    let pQ := TauCeti.Stack.twoFiberProduct.fst.{w,v} d q0
    let pQ0 := TauCeti.Stack.twoFiberProduct.snd.{w,v} d q0
    let commQ := twoFibreProductComm.{v,w} d q0
    let θ := commP ≪≫ (whiskerLeftIso pC cellR).symm ≪≫ (α_ pC R q0).symm
    let rho := twoFibreProductLift d q0 pP (pC ≫ R) θ
    let commM := twoFibreProductLift_fstIso d q0 pP (pC ≫ R) θ
    let commR := twoFibreProductLift_sndIso d q0 pP (pC ≫ R) θ
    whiskerRightIso commM.symm d ≪≫
      (((α_ rho pQ d) ≪≫ whiskerLeftIso rho commQ ≪≫
        (α_ rho pQ0 q0).symm ≪≫ whiskerRightIso commR q0 ≪≫
        (α_ pC R q0)) ≪≫ whiskerLeftIso pC cellR) = commP := by
  intro pQ pQ0 commQ θ rho commM commR
  have h : whiskerRightIso commM d ≪≫ θ =
      (α_ rho pQ d) ≪≫ whiskerLeftIso rho commQ ≪≫ (α_ rho pQ0 q0).symm ≪≫
        whiskerRightIso commR q0 := by
    apply Iso.ext
    exact twoFibreProductLift_comm d q0 pP (pC ≫ R) θ
  apply Iso.ext
  have hh := congrArg Iso.hom h
  simp only [Iso.trans_hom] at hh ⊢
  have hp := congrArg (fun t => t ≫ (α_ pC R q0).hom ≫ (whiskerLeftIso pC cellR).hom) hh
  simp only [Category.assoc] at hp ⊢
  rw [← hp]
  change (whiskerRightIso commM d).inv ≫ _ = _
  simp [θ]

end HodgeAtoms.Stack
