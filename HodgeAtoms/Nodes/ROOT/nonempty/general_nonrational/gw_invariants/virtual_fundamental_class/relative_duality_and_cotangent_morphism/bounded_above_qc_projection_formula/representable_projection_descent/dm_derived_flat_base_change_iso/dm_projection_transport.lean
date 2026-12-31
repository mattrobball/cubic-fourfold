module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_chart_pullback_germ_square

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.instBicategory

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

/-- If `e : schemeStack T -> X` is a fiberwise equivalence of stacks and `f : X -> schemeStack S0`
and `k : schemeStack W -> schemeStack S0` are morphisms, then the induced comparison between the
2-fibre products `schemeStack T ×_{schemeStack S0} schemeStack W` and
`X ×_{schemeStack S0} schemeStack W` is again a fiberwise equivalence. -/
theorem projectionLift_isFiberwiseEquiv
    {X : StackInGroupoids.{u}} {T W S0 : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S0))
    (k : StackInGroupoids.Hom (schemeStack W) (schemeStack S0))
    (e : StackInGroupoids.Hom (schemeStack T) X)
    (he : ∀ a, (e.app a).toFunctor.IsEquivalence) :
    let p := e ≫ f
    let l := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p k
    let r := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p k
    let h := (α_ l e f) ≪≫ TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p k
    ∀ a, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f k (l ≫ e) r h).app a).toFunctor.IsEquivalence := by
  intro p l r h a
  rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
  let F := TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} f k (l ≫ e) r h a
  change F.IsEquivalence
  have hliftIso : ∀ z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p k).obj a,
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f k (l ≫ e) r h a z).hom = z.iso.hom := by
    intro z
    change (h.hom.as.app a).toNatTrans.app z = z.iso.hom
    have hsplit : (h.hom.as.app a).toNatTrans.app z =
        ((α_ l e f).hom.as.app a).toNatTrans.app z ≫
          ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p k).hom.as.app a).toNatTrans.app z := by
      dsimp only [h]
      rw [Iso.trans_hom]
      have hmod := Pseudofunctor.StrongTrans.homCategory_comp_as_app
        (α_ l e f).hom (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p k).hom a
      rw [hmod]
      have ht := CategoryTheory.Cat.Hom.toNatTrans_comp
        ((α_ l e f).hom.as.app a)
        ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p k).hom.as.app a)
      rw [ht]
      exact NatTrans.comp_app _ _ z
    have hassoc : ((α_ l e f).hom.as.app a).toNatTrans.app z = 𝟙 _ := by
      rw [etaleChartPullback_associator_hom_app]
      exact CategoryTheory.eqToHom_refl _ _
    have hiso : ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p k).hom.as.app a).toNatTrans.app z =
        z.iso.hom :=
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app.{u + 1, u} p k a z
    rw [hsplit, hassoc, hiso, Category.id_comp]
  refine { faithful := ?_, full := ?_, essSurj := ?_ }
  · refine ⟨fun {x y} φ ψ hφψ => ?_⟩
    have hfst_map : ∀ {x y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p k).obj a}
        (τ : x ⟶ y), (F.map τ).fst = (e.app a).toFunctor.map τ.fst := by
      intro x y τ
      rfl
    have hsnd_map : ∀ {x y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p k).obj a}
        (τ : x ⟶ y), (F.map τ).snd = τ.snd := by
      intro x y τ
      rfl
    have hφfst : (e.app a).toFunctor.map φ.fst = (e.app a).toFunctor.map ψ.fst := by
      rw [← hfst_map φ, ← hfst_map ψ]
      exact congrArg (fun τ => τ.fst) hφψ
    have hfst : φ.fst = ψ.fst := (he a).faithful.map_injective hφfst
    have hφsnd : φ.snd = ψ.snd := by
      rw [← hsnd_map φ, ← hsnd_map ψ]
      exact congrArg (fun τ => τ.snd) hφψ
    exact CategoricalPullback.Hom.ext hfst hφsnd
  · refine ⟨fun {x y} g => ?_⟩
    let g₁ : (e.app a).toFunctor.obj x.fst ⟶ (e.app a).toFunctor.obj y.fst := g.fst
    let g₂ : x.snd ⟶ y.snd := g.snd
    obtain ⟨φ₁, hφ₁⟩ := (he a).full.map_surjective g₁
    have hw : (p.app a).toFunctor.map φ₁ ≫ y.iso.hom =
        x.iso.hom ≫ (k.app a).toFunctor.map g₂ := by
      have hgw := g.w
      rw [show (F.obj x).iso.hom = x.iso.hom from hliftIso x,
          show (F.obj y).iso.hom = y.iso.hom from hliftIso y] at hgw
      have hp_map : (p.app a).toFunctor.map φ₁ =
          (f.app a).toFunctor.map ((e.app a).toFunctor.map φ₁) := rfl
      rw [hp_map, hφ₁]
      exact hgw
    let φ : x ⟶ y := ⟨φ₁, g₂, hw⟩
    refine ⟨φ, ?_⟩
    apply CategoricalPullback.Hom.ext
    · change (e.app a).toFunctor.map φ₁ = g₁
      exact hφ₁
    · rfl
  · refine ⟨fun y => ?_⟩
    letI : (e.app a).toFunctor.IsEquivalence := he a
    let x₁ := Functor.objPreimage (e.app a).toFunctor y.fst
    let eIso : (e.app a).toFunctor.obj x₁ ≅ y.fst :=
      Functor.objObjPreimageIso (e.app a).toFunctor y.fst
    let x₂ := y.snd
    let xIso : (p.app a).toFunctor.obj x₁ ≅ (k.app a).toFunctor.obj x₂ :=
      (f.app a).toFunctor.mapIso eIso ≪≫ y.iso
    let x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p k).obj a := ⟨x₁, x₂, xIso⟩
    refine ⟨x, ⟨?_⟩⟩
    refine CategoryTheory.Limits.CategoricalPullback.mkIso eIso (Iso.refl x₂) ?_
    have hlift_x := hliftIso x
    change (f.app a).toFunctor.map eIso.hom ≫ y.iso.hom =
      (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} f k (l ≫ e) r h a x).hom ≫
        (k.app a).toFunctor.map (𝟙 x₂)
    rw [hlift_x]
    change (f.app a).toFunctor.map eIso.hom ≫ y.iso.hom =
      ((f.app a).toFunctor.mapIso eIso ≪≫ y.iso).hom ≫ 𝟙 _
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.comp_id]

end HodgeAtoms.Stack
