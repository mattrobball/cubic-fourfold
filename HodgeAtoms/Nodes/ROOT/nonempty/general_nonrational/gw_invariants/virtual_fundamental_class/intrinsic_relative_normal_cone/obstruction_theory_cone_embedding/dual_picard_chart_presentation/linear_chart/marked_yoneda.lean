module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A point with a specified projection in a geometric pullback is
represented by a map of stacks with a comparison to that projection. -/
theorem chartMarkedYonedaLift {C W : Scheme.{0}} {E X : StackInGroupoids.{0}}
    (π : E.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (u : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (p : C ⟶ W) (r : E.toSchPseudofunctor.obj ⟨op C⟩)
    (ξ : (π.app ⟨op C⟩).toFunctor.obj r ≅ (u.app ⟨op C⟩).toFunctor.obj ⟨⟨p⟩⟩) :
    let Z := TauCeti.Stack.twoFiberProduct.{1, 0} π u
    let h : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor := schemeStackMap p
    ∃ (q : (schemeStack C).toSchPseudofunctor ⟶ E.toSchPseudofunctor) (η : q ≫ π ≅ h ≫ u),
      let b := TauCeti.Stack.twoFiberProduct.lift.{1, 0} π u q (schemeStackMap p) η
      Nonempty ((⟨r, ⟨⟨p⟩⟩, ξ⟩ : Z.obj ⟨op C⟩) ≅
        (b.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩) := by
  intro Z h
  let V : ((schemeStack C).toSchPseudofunctor ⟶ E.toSchPseudofunctor) ≌ E.toSchPseudofunctor.obj ⟨op C⟩ := Pseudofunctor.yonedaEquiv E.toSchPseudofunctor C
  let UX : ((schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≌
      X.toSchPseudofunctor.obj ⟨op C⟩ := Pseudofunctor.yonedaEquiv X.toSchPseudofunctor C
  let q : (schemeStack C).toSchPseudofunctor ⟶ E.toSchPseudofunctor := V.inverse.obj r
  let k := V.counitIso.app r
  let f := (π.app ⟨op C⟩).toFunctor
  let g := (u.app ⟨op C⟩).toFunctor
  let w : (C ⟶ W) → (schemeStack W).toSchPseudofunctor.obj ⟨op C⟩ := fun t => ⟨⟨t⟩⟩
  let l : w p ≅ w (𝟙 C ≫ p) := eqToIso (congrArg w (Category.id_comp p).symm)
  let e : UX.functor.obj (q ≫ π) ≅ UX.functor.obj (h ≫ u) := f.mapIso k ≪≫ ξ ≪≫ g.mapIso l
  let η := UX.functor.preimageIso e
  refine ⟨q, η, ⟨CategoricalPullback.mkIso k.symm l ?_⟩⟩
  change f.map k.inv ≫ UX.functor.map (UX.functor.preimage e.hom) = ξ.hom ≫ g.map l.hom
  rw [UX.functor.map_preimage]
  change f.map k.inv ≫ f.map k.hom ≫ ξ.hom ≫ g.map l.hom = _
  rw [← Category.assoc, ← f.map_comp, k.inv_hom_id, f.map_id]
  exact Category.id_comp _

end HodgeAtoms.Stack
