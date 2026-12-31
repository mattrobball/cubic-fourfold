module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.two_fiber_over_equiv
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Compare a Cartesian apex over a scheme with the canonical pullback after
replacing its second factor by a fibrewise equivalent stack. -/
theorem cartesianApex_changeSecondFactor {S : Scheme.{u}} {P A B C D : StackOver S}
    (p : StackOver.Hom P A) (q : StackInGroupoids.Hom P.X B.X)
    (f : StackOver.Hom A D) (g : StackOver.Hom B D) (h : StackOver.Hom C D)
    (sq : IsTwoCartesian p.left q f.left g.left)
    (e : StackOver.Hom C B) (he : e.left.IsFiberwiseEquiv)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := C.X.toSchPseudofunctor) (G := D.X.toSchPseudofunctor))
      (e.left.vcomp g.left) h.left) :
    ∃ k : StackOver.Hom P (StackOver.twoFibreProduct f h),
      (∀ x : Scheme.{u}ᵒᵖ, (k.left.app ⟨x⟩).toFunctor.IsEquivalence) ∧
      ∃ a : Pseudofunctor.StrongTrans.Modification
        (k.left.vcomp (StackOver.twoFibreProductFst f h).left) p.left, ∀ x, IsIso (a.app x) := by
  obtain ⟨cell, hl⟩ := sq.exists_lift_isEquivalence
  let t : P.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor := p.left
  let s := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left
  let r := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left h.left
  obtain ⟨k, hk, ⟨a⟩⟩ := overEquiv_trans (p := t) (q := s) (r := r)
    ⟨TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f.left g.left p.left q cell,
      fun x => hl x.as, ⟨TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u}
        f.left g.left p.left q cell⟩⟩
    (overEquiv_symm (twoFiber_rightLeg_overEquiv f.left h.left g.left e.left c
      (fun x => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he x.as.unop)))
  let K : StackOver.Hom P (StackOver.twoFibreProduct f h) :=
    Over.homMk k (by
      apply strongTrans_eq_of_pt
      intro T x
      have h₁ : A.str (((k ≫ r).app ⟨op T⟩).toFunctor.obj x) =
          A.str ((p.left.app ⟨op T⟩).toFunctor.obj x) :=
        hom_eq (yoneda.obj S)
          ((A.toBase.app ⟨op T⟩).toFunctor.map ((a.hom.as.app ⟨op T⟩).toNatTrans.app x))
      exact h₁.trans (p.str_app T x))
  exact ⟨K, fun x => hk ⟨x⟩, a.hom.as, fun x => ⟨a.inv.as.app x,
    congrArg (fun m => m.as.app x) a.hom_inv_id,
    congrArg (fun m => m.as.app x) a.inv_hom_id⟩⟩

end HodgeAtoms.Stack
