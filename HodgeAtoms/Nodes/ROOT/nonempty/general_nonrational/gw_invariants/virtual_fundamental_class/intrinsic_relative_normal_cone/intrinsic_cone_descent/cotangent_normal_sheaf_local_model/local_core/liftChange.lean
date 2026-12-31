module
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal
open Pseudofunctor.CoGrothendieck
universe w z

set_option backward.isDefEq.respectTransparency false in
theorem strongTrans_of_comparison
    {F H : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{w, z}}
    (hH : ∀ U : Scheme.{0}ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    {D : Type*} [Category* D] (B : D ⥤ Scheme.{0})
    (Q : H.CoGrothendieck ⥤ D) [Q.IsEquivalence]
    (P : F.CoGrothendieck ⥤ D)
    (q : Q ⋙ B ≅ forget H) (p : P ⋙ B ≅ forget F) :
    ∃ g : F ⟶ H, ∃ e : P ≅ Pseudofunctor.CoGrothendieck.map g ⋙ Q,
      ∀ x, B.map (e.hom.app x) ≫ q.hom.app ((Pseudofunctor.CoGrothendieck.map g).obj x) =
        p.hom.app x := by
  let f := P ⋙ Q.inv
  let i : f ⋙ Q ≅ P := Functor.isoWhiskerLeft P Q.asEquivalence.counitIso
  let over : f ⋙ forget H ≅ forget F :=
    Functor.isoWhiskerLeft f q.symm ≪≫ Functor.isoWhiskerRight i B ≪≫ p
  obtain ⟨g,j,hj⟩ := strongTrans_of_fibredFunctor hH f over
  let m := Pseudofunctor.CoGrothendieck.map g
  refine ⟨g, i.symm ≪≫ Functor.isoWhiskerRight j.symm Q, fun x => ?_⟩
  have e : (forget H).map (j.inv.app x) = over.hom.app x := by
    rw [← cancel_epi ((forget H).map (j.hom.app x)), hj, ← Functor.map_comp,
      j.hom_inv_id_app]
    rfl
  change B.map (i.inv.app x ≫ Q.map (j.inv.app x)) ≫ q.hom.app (m.obj x) = _
  have n : B.map (Q.map (j.inv.app x)) ≫ q.hom.app (m.obj x) =
      q.hom.app (f.obj x) ≫ (forget H).map (j.inv.app x) := q.hom.naturality _
  rw [Functor.map_comp, Category.assoc, n, e]
  change B.map (i.inv.app x) ≫ q.hom.app (f.obj x) ≫
    q.inv.app (f.obj x) ≫ B.map (i.hom.app x) ≫ p.hom.app x = _
  rw [q.hom_inv_id_app_assoc, ← Category.assoc, ← B.map_comp, i.inv_hom_id_app,
    B.map_id, Category.id_comp]

end HodgeAtoms.Stack.CotangentLocal
