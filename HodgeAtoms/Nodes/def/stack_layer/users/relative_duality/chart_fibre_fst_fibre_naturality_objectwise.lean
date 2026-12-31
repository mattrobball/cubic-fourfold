module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_fibre
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
  (U₁ U₂ : AlgebraicSpaceEtaleObject X P)
  (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂)) (T : Scheme.{u})
  (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace U₁.V).toSchPseudofunctor)

/-- The objectwise form of naturality of the fibre comparison. Here `b b' : Schemeᵒᵖ` and a map
`u : b ⟶ b'` in `Schemeᵒᵖ` is an underlying scheme map `b'.unop ⟶ b.unop`; the 2-fibre product
`TauCeti.Stack.twoFiberProduct.map (U₂.v) (t.vcomp U₁.v) u` is the functor it induces from the fibre over `b` to
the fibre over `b'`. For an object `x` in the fibre over `b` of the 2-fibre product of `v₂` and
`v₁ ∘ t`, restricting `x` along `u` and then applying the fibre comparison at `b'` is isomorphic to
applying the fibre comparison at `b` and then restricting along `u` in the base change of the chart
projection `W → V₁` along `t` (both objects lie in the fibre over `b'`). -/
@[blueprint "chart_fibre_fst_fibre_naturality_objectwise"]
theorem chartFibreFstFibreNatObj {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (x : CategoricalPullback (U₂.v.app ⟨b⟩).toFunctor ((t.vcomp U₁.v).app ⟨b⟩).toFunctor) :
    Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (U₂.v) (t.vcomp U₁.v) u ⋙
        chartFibreFstFibre U₁ U₂ hW T t b').obj x ≅
      (chartFibreFstFibre U₁ U₂ hW T t b ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (chartFibreFstSpaceHom U₁ U₂ hW) t u).obj x) := by
  let q' := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₂.v (t.vcomp U₁.v) u).obj x
  let w₀ : (chartFibrePresheaf U₁ U₂).obj b :=
    ⟨Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj x.snd)),
      Discrete.mk (pt U₂.V.obj x.fst), x.iso.symm⟩
  let wL : (chartFibrePresheaf U₁ U₂).obj b' :=
    ⟨Discrete.mk (pt U₁.V.obj ((t.app ⟨b'⟩).toFunctor.obj q'.snd)),
      Discrete.mk (pt U₂.V.obj q'.fst), q'.iso.symm⟩
  let p₀ : CategoricalPullback (U₁.v.app ⟨b⟩).toFunctor (U₂.v.app ⟨b⟩).toFunctor :=
    ⟨ULift.up w₀.fst, ULift.up w₀.snd, w₀.iso⟩
  let p' := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v u).obj p₀
  let wR : (chartFibrePresheaf U₁ U₂).obj b' := ⟨p'.fst.down, p'.snd.down, p'.iso⟩
  have hw : wL = wR := by
    have ht_eq : pt U₁.V.obj ((t.app ⟨b'⟩).toFunctor.obj q'.snd) = p'.fst.down.as :=
      hom_eq U₁.V.obj ((t.naturality u.toLoc).hom.toNatTrans.app x.snd)
    have hu₂_eq : pt U₂.V.obj q'.fst = p'.snd.down.as := rfl
    apply categoricalPullback_small_eq_of_hom (c := wL) (d := wR)
    refine ⟨⟨ht_eq⟩, ⟨hu₂_eq⟩, ?_⟩
    have hfst : (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b'⟩).toFunctor).map
          (⟨ht_eq⟩ : wL.fst ⟶ wR.fst) =
        (U₁.v.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) :=
      congrArg (U₁.v.app ⟨b'⟩).toFunctor.map Discrete.hom_eq
    have hsnd : (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b'⟩).toFunctor).map
          (⟨hu₂_eq⟩ : wL.snd ⟶ wR.snd) = 𝟙 _ :=
      (congrArg (U₂.v.app ⟨b'⟩).toFunctor.map Discrete.hom_eq).trans
        (CategoryTheory.Functor.map_id _ _)
    rw [hfst, hsnd]
    erw [Category.comp_id]
    change (U₁.v.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).hom.toNatTrans.app x.snd) ≫
        p'.iso.hom = q'.iso.inv
    have hp' : p'.iso.hom =
        (U₁.v.naturality u.toLoc).hom.toNatTrans.app p₀.fst ≫
          (X.map u.toLoc).toFunctor.map p₀.iso.hom ≫
            (U₂.v.naturality u.toLoc).inv.toNatTrans.app p₀.snd :=
      twoFibreProduct_map_obj_iso_hom.{u, u + 1} U₁.v U₂.v u p₀
    have hq' : q'.iso.hom =
        (U₂.v.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
          (X.map u.toLoc).toFunctor.map x.iso.hom ≫
            ((t.vcomp U₁.v).naturality u.toLoc).inv.toNatTrans.app x.snd :=
      twoFibreProduct_map_obj_iso_hom.{u, u + 1} U₂.v (t.vcomp U₁.v) u x
    have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (F := (schemeStack T).toSchPseudofunctor) (G := (ofAlgSpace U₁.V).toSchPseudofunctor)
      (H := X) t U₁.v u.toLoc x.snd
    rw [hp']
    refine (cancel_epi q'.iso.hom).mp ?_
    refine Eq.trans ?_ q'.iso.hom_inv_id.symm
    erw [hq']
    have hinv : ((t.vcomp U₁.v).naturality u.toLoc).inv.toNatTrans.app x.snd ≫
        ((t.vcomp U₁.v).naturality u.toLoc).hom.toNatTrans.app x.snd = 𝟙 _ :=
      congrArg (fun f => f.toNatTrans.app x.snd) ((t.vcomp U₁.v).naturality u.toLoc).inv_hom_id
    have hxinv : (X.map u.toLoc).toFunctor.map x.iso.hom ≫
        (X.map u.toLoc).toFunctor.map x.iso.inv = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    have hu₂inv : (U₂.v.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
        (U₂.v.naturality u.toLoc).inv.toNatTrans.app x.fst = 𝟙 _ :=
      congrArg (fun f => f.toNatTrans.app x.fst) (U₂.v.naturality u.toLoc).hom_inv_id
    have hcancel : ∀ {C : Type (u + 1)} [Category.{u} C] {a b c d e : C}
        (n₂ : a ⟶ b) (n₂' : b ⟶ a) (i : b ⟶ c) (i' : c ⟶ b)
        (m' : c ⟶ d) (m : d ⟶ c) (m₁ : d ⟶ e) (m₂ : e ⟶ c),
        m₁ ≫ m₂ = m → m' ≫ m = 𝟙 c → i ≫ i' = 𝟙 b → n₂ ≫ n₂' = 𝟙 a →
        (n₂ ≫ i ≫ m') ≫ m₁ ≫ m₂ ≫ i' ≫ n₂' = 𝟙 a := by
      intro C _ a b c d e n₂ n₂' i i' m' m m₁ m₂ hm hm' hi hn₂
      simp only [Category.assoc]
      rw [← Category.assoc m₁, hm, reassoc_of% hm', reassoc_of% hi, hn₂]
    exact hcancel _ _ _ _ _ _ _ _ hcomp.symm hinv hxinv hu₂inv
  refine ⟨CategoricalPullback.mkIso ?_ (Iso.refl _) Discrete.hom_eq⟩
  exact eqToIso (congrArg (fun w => ULift.up (Discrete.mk w)) hw)

end HodgeAtoms.Stack
