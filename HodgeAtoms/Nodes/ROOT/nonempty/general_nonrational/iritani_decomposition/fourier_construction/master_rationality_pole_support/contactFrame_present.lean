module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking

public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension HodgeAtoms.Stack

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

theorem contactFrame_present_total {C C' : Type*} [Category* C] [Category* C']
    {B : Type*} [Category* B] {P Q : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{1,1}}
    (α : P ⟶ Q) (F : C ⥤ C') (W : C ⥤ P.CoGrothendieck)
    (W' : C' ⥤ Q.CoGrothendieck)
    (e : F ⋙ W' ≅ W ⋙ Pseudofunctor.CoGrothendieck.map α) :
    ∃ i : F ⋙ (W' ⋙ Pseudofunctor.CoGrothendieck.forget Q) ≅
        W ⋙ Pseudofunctor.CoGrothendieck.forget P,
      ∀ w, i.hom.app w = (e.hom.app w).base := by
  let H := Pseudofunctor.CoGrothendieck.forget Q
  refine ⟨NatIso.ofComponents (fun w => H.mapIso (e.app w)) ?_, fun _ => rfl⟩
  intro x y k
  exact (H.map_comp _ _).symm.trans
    ((congrArg (fun m => H.map m) (e.hom.naturality k)).trans (H.map_comp _ _))

set_option cleanup.letToHave false in
/-- Forgetting the equivariant maps in a comparison of total presentations
gives a comparison of the torsor diagrams with the prescribed components. -/
theorem contactFrame_present {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    let F := Pseudofunctor.CoGrothendieck.map (stackActionQuotientMap G X Y A D f).left
    let P := stackActionQuotientSlicePresentation G X A
    let P' := stackActionQuotientSlicePresentation G Y D
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let W' := sliceExtensionTotalComparison P'.1 ⋙ P'.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let R' := W' ⋙ Pseudofunctor.CoGrothendieck.forget _
    ∀ e : F ⋙ W' ≅ W ⋙ stackActionQuotientTotalMap G f,
      ∃ i : F ⋙ R' ≅ R, ∀ w, i.hom.app w = (e.hom.app w).base := by
  intro F P P' W W' R R' e
  exact contactFrame_present_total
    ((𝟭 Cat.{1,1}).toPseudofunctor'.mapNatTrans
      (Functor.whiskerLeft (torsorTotalSpace G).op (coherentEquivariantMapsFunctorMap G f)))
    F W W' e

end HodgeAtoms
