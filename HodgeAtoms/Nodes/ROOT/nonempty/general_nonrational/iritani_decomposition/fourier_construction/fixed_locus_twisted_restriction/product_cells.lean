module
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom.api
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.qrr_flow.grr.node_section
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_lift_of_fully_faithful.two_cell
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms
open Stack Bicategory

/-- A common model with two projections maps to the product. Compatibility
with this map can be verified separately on each projection. -/
theorem bigJFixed_product_cells {S : Scheme.{0}} {X Y P M : StackOver S}
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (w : StackOver.Hom M X) (v : StackOver.Hom M Y) :
    ∃ s : StackOver.Hom M P, ∀ {Q : StackOver S} (t : StackOver.Hom Q M) (π : StackOver.Hom Q P),
      Nonempty ((t.left ≫ w.left : Q.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅ π.left ≫ x.left) →
      Nonempty ((t.left ≫ v.left : Q.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅ π.left ≫ y.left) →
      Nonempty ((t.left ≫ s.left : Q.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor) ≅ π.left) := by
  obtain ⟨z, ⟨ex⟩, ⟨ey⟩⟩ := isTwoCartesian_lift_over_stack (V := M.X) xy w.left v.left
    (eqToIso ((StackOver.Hom.comm w).trans (StackOver.Hom.comm v).symm))
  have hz : z ≫ P.toBase = M.toBase := by
    rw [← StackOver.Hom.comm x, ← StackOver.Hom.comm w]
    exact hom_schemeStack_eq_of_iso (X := M.X) ((α_ z x.left X.toBase).symm ≪≫ whiskerRightIso ex _)
  let s : StackOver.Hom M P := Over.homMk (show StackInGroupoids.Hom M.X P.X from z) hz
  refine ⟨s, ?_⟩
  rintro Q t π ⟨hx⟩ ⟨hy⟩
  obtain ⟨e, he⟩ := xy.exists_lift_isEquivalence
  let L := TauCeti.Stack.twoFiberProduct.lift.{1, 0} X.toBase Y.toBase x.left y.left e
  let fx := TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} X.toBase Y.toBase x.left y.left e
  let fy := TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} X.toBase Y.toBase x.left y.left e
  let j : Q.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := t.left
  let a : Q.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor := t.left ≫ z
  let b : Q.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor := π.left
  have ax : a ≫ x.left ≅ b ≫ x.left := α_ j z x.left ≪≫ whiskerLeftIso j ex ≪≫ hx
  have ay : a ≫ y.left ≅ b ≫ y.left := α_ j z y.left ≪≫ whiskerLeftIso j ey ≪≫ hy
  have uniq {a b : Q.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
      (m n : a ⟶ b) : m = n := by
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro V
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext u
    exact hom_schemeFibre_eq _ _
  obtain ⟨i, _⟩ := exists_iso_of_postcomp_iso L
    (fun T => have : (L.app T).toFunctor.IsEquivalence := he T.as; Functor.FullyFaithful.ofFullyFaithful (L.app T).toFunctor) a b
    (TauCeti.Stack.twoFiberProduct.isoMk X.toBase Y.toBase
      (α_ a L _ ≪≫ whiskerLeftIso a fx ≪≫ ax ≪≫ whiskerLeftIso b fx.symm ≪≫ (α_ b L _).symm)
      (α_ a L _ ≪≫ whiskerLeftIso a fy ≪≫ ay ≪≫ whiskerLeftIso b fy.symm ≪≫ (α_ b L _).symm)
      (uniq _ _))
  exact ⟨i⟩

end HodgeAtoms
