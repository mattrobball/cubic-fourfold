module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.locally_small_stack_model_chart_equivalence_transport.component_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.locally_small_stack_model_chart_equivalence_transport.component_ess_surj
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The chart equivalences are preserved by a base-compatible equivalence of the ambient stacks. -/
@[blueprint "locally_small_stack_model_chart_equivalence_transport"]
theorem locallySmallModel_chartEquivalenceTransport
    {X : StackInGroupoids.{u}} {I : Type u} (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (E : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1})
    (π : E ⟶ X.toSchPseudofunctor.comp catULift.{u + 1})
    (A : I → StackInGroupoids.{u})
    (a : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶ E)
    (b : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶
      (schemeStack (V i)).toSchPseudofunctor.comp catULift.{u + 1})
    (θ : ∀ i, a i ≫ π ≅ b i ≫ liftStrongTrans (v i))
    (hcart : ∀ (i : I) (S : Scheme.{u}),
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
        (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩)).obj
        ({ fst := ((a i).app ⟨op S⟩).toFunctor
           snd := ((b i).app ⟨op S⟩).toFunctor
           iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (θ i) ⟨op S⟩) } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
            (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩))).IsEquivalence)
    (E' : StackInGroupoids.{u}) (π' : StackInGroupoids.Hom E' X)
    (e : Bicategory.Equivalence (E'.toSchPseudofunctor.comp catULift.{u + 1}) E)
    (he : Nonempty (e.hom ≫ π ≅ liftStrongTrans π')) :
    ∀ i, Nonempty (Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i))
      (A i).toSchPseudofunctor) := by
  intro i
  obtain ⟨e0⟩ := he
  have roundtrip : ∀ {F G : SchPseudofunctor.{u}} (η : F ⟶ G),
      unliftStrongTrans (liftStrongTrans η : F.comp catULift.{u + 1} ⟶ G.comp catULift.{u + 1}) = η := by
    intro F G η
    set_option backward.isDefEq.respectTransparency false in
    cases η with
    | mk app naturality hnn hnid hnc =>
      delta unliftStrongTrans
      congr
      funext a b f
      apply Iso.ext
      apply Cat.Hom₂.ext
      ext x
      change ((unliftStrongTrans.{u + 1, u, u + 1, u, u, u + 1}
          (liftStrongTrans.{u + 1, u, u + 1, u, u, u + 1}
            (⟨app, naturality, hnn, hnid, hnc⟩ : F ⟶ G))).naturality f).hom.toNatTrans.app x
          = (naturality f).hom.toNatTrans.app x
      rw [unliftStrongTrans_naturality_hom_app]
      simp (config := { instances := true }) [liftStrongTrans, catULift, Pseudofunctor.comp,
        PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp, StrictPseudofunctor.mk'',
        ULiftHom.up, ULiftHom.down, ULiftHom.objUp, ULiftHom.objDown, ULiftHom.category,
        Cat.str, Cat.of, Functor.whiskerLeft, Functor.whiskerRight]
      exact Category.id_comp _
  let a' : (A i).toSchPseudofunctor ⟶ E'.toSchPseudofunctor := unliftStrongTrans (a i ≫ e.inv)
  let b' : (A i).toSchPseudofunctor ⟶ (schemeStack (V i)).toSchPseudofunctor := unliftStrongTrans (b i)
  let ψ : (a i ≫ e.inv) ≫ liftStrongTrans π' ≅ b i ≫ liftStrongTrans (v i) :=
    whiskerLeftIso (a i ≫ e.inv) e0.symm ≪≫
      α_ (a i) e.inv (e.hom ≫ π) ≪≫
      whiskerLeftIso (a i) (α_ e.inv e.hom π).symm ≪≫
      whiskerLeftIso (a i) (whiskerRightIso e.counit π) ≪≫
      whiskerLeftIso (a i) (λ_ π) ≪≫
      θ i
  let φ := unliftStrongTransIso ψ
  have e1 : unliftStrongTrans ((a i ≫ e.inv) ≫ liftStrongTrans π') = a' ≫ π' := by
    rw [unliftStrongTrans_vcomp, roundtrip]
  have e2 : unliftStrongTrans (b i ≫ liftStrongTrans (v i)) = b' ≫ v i := by
    rw [unliftStrongTrans_vcomp, roundtrip]
  let θ' : a' ≫ π' ≅ b' ≫ v i :=
    (eqToIso e1).symm ≪≫ φ ≪≫ eqToIso e2
  obtain ⟨c, e₁, e₂, hCoherence⟩ :=
    (twoFibreProduct_universal.{u, u + 1, u, u + 1}
      (C := Scheme.{u})
      (F := E'.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)
      (H := (schemeStack (V i)).toSchPseudofunctor)
      (f := π')
      (g := v i)
      (K := (A i).toSchPseudofunctor)).1 a' b' θ'
  have hFullyFaithful : ∀ J, (c.app J).toFunctor.FullyFaithful := by
    intro J
    obtain ⟨⟨S⟩⟩ := J
    exact Classical.choice (locallySmallModelChartEquivalenceTransportComponentFullyFaithful
      V v E π A a b θ hcart E' π' e e0 i S a' rfl b' rfl ψ rfl e1 e2 θ'
        (by simp only [θ', φ]) c e₁ e₂ hCoherence)
  have hEssSurj : ∀ J, (c.app J).toFunctor.EssSurj := by
    intro J
    obtain ⟨⟨S⟩⟩ := J
    exact locallySmallModelChartEquivalenceTransportComponentEssSurj
      V v E π A a b θ hcart E' π' e e0 i S a' rfl b' rfl ψ rfl e1 e2 θ'
      (by simp only [θ', φ]) c e₁ e₂ hCoherence
  have hEq : ∀ J, (c.app J).toFunctor.IsEquivalence := by
    intro J
    have : (c.app J).toFunctor.Full := (hFullyFaithful J).full
    have : (c.app J).toFunctor.Faithful := (hFullyFaithful J).faithful
    have : (c.app J).toFunctor.EssSurj := hEssSurj J
    exact {}
  have : ∀ J, (c.app J).toFunctor.IsEquivalence := hEq
  let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence c
  have : ∀ a, (eqv.inv.app a).toFunctor.IsEquivalence :=
    fun a => CategoryTheory.Bicategory.Equivalence.isEquivalence_inv_app eqv a
  exact ⟨Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence eqv.inv⟩

end HodgeAtoms.Stack
