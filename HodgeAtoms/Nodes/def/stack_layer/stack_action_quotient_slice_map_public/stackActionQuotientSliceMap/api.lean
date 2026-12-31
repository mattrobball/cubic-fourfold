module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap

/-! # The slice map of action quotients on total categories -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Let `P` and `Q` be equivalences over a base `C` and `m` a functor over `C`. A functor `n`
isomorphic over `C` to `m` conjugated by `P` and `Q` satisfies `n ⋙ Q ≅ P ⋙ m`, by an isomorphism
lying over identities. -/
private theorem comparison_of_conjugate.{v₁, v₂, v₃, v₄, v₅, u₁, u₂, u₃, u₄, u₅}
    {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    {EA : Type u₃} [Category.{v₃} EA] {EB : Type u₄} [Category.{v₄} EB]
    {C : Type u₅} [Category.{v₅} C]
    (P : A ≌ EA) (Q : B ≌ EB) (pA : A ⥤ C) (pB : B ⥤ C) (qA : EA ⥤ C) (qB : EB ⥤ C)
    (hP : P.functor ⋙ qA = pA) (hQ : Q.functor ⋙ qB = pB) (m : EA ⥤ EB) (hm : m ⋙ qB = qA)
    (n : A ⥤ B) (hbase : ∀ x, pB.obj (n.obj x) = pA.obj x)
    (h : ∃ e : n ≅ (P.functor ⋙ m) ⋙ Q.inverse, ∀ x, pB.map (e.hom.app x) ≫
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (P.functor ⋙ m)
          (Functor.isoWhiskerLeft Q.inverse (eqToIso hQ.symm) ≪≫
            (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight Q.counitIso qB ≪≫
            Functor.leftUnitor qB) ≪≫
        eqToIso ((Functor.assoc _ _ _).trans
          ((congrArg (P.functor ⋙ ·) hm).trans hP))).hom.app x = eqToHom (hbase x)) :
    ∃ e' : n ⋙ Q.functor ≅ P.functor ⋙ m, ∀ x, ∃ h, qB.map (e'.hom.app x) = eqToHom h := by
  obtain ⟨e, he⟩ := h
  subst hP hQ hm
  refine ⟨Functor.isoWhiskerRight e Q.functor ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (P.functor ⋙ m) Q.counitIso ≪≫ Functor.rightUnitor _,
    fun x => ⟨hbase x, ?_⟩⟩
  have h1 := he x
  simp at h1 ⊢
  exact h1

/-- Through the slice presentations, the slice map is equivariant postcomposition on total
categories, by an isomorphism lying over the base. -/
theorem stackActionQuotientSliceMap_comparison {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (α : A.action ⟶ B.action) :
    ∃ e : Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A B α) ⋙
          (stackActionQuotientSlicePresentation G Y B).2.val.functor ≅
        (stackActionQuotientSlicePresentation G X A).2.val.functor ⋙
          stackActionQuotientTotalMap G α,
      ∀ x, ∃ h, (stackActionQuotientProjection G B).map (e.hom.app x) = eqToHom h :=
  comparison_of_conjugate (stackActionQuotientSlicePresentation G X A).2.val
    (stackActionQuotientSlicePresentation G Y B).2.val
    (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSlicePresentation G X A).1)
    (Pseudofunctor.CoGrothendieck.forget (stackActionQuotientSlicePresentation G Y B).1)
    (stackActionQuotientProjection G A) (stackActionQuotientProjection G B)
    (stackActionQuotientSlicePresentation G X A).2.property
    (stackActionQuotientSlicePresentation G Y B).2.property
    (stackActionQuotientTotalMap G α) (stackActionQuotientTotalMap_comp_projection G α)
    (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceMap G X Y A B α)) (fun _ => rfl)
    (Classical.choose_spec (strongTrans_of_fibredFunctor
      (stackActionQuotient_isStack G Y B (stackActionQuotientSlicePresentation G Y B).1
        (stackActionQuotientSlicePresentation G Y B).2.val
        (stackActionQuotientSlicePresentation G Y B).2.property).1 _ _))

end HodgeAtoms.Stack
