module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api

/-!
# The laws of the map of push-forwards induced by an isomorphism in `[B/A]`

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` and an isomorphism
`u : x ⟶ y` of objects of `[B/A]`, the induced morphism of push-forwards
`P_x ×^{φ₀} A' ⟶ P_y ×^{φ₀} A'`, `[p, ν] ↦ [u p, ν]` (`QuotientIso.pushforwardCarrierMap`), is
`A'`-equivariant, carries the map to `B'` of the push-forward of `y` to that of `x`, and is inverse
to the morphism induced by `u⁻¹`.

This restates, on TauCeti's torsors, the project's old `pushforward_map_laws` (whose push-forward
was the project's own presheaf of anti-equivariant maps `P → A'`, and the induced map `s ↦ s ∘ u⁻¹`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- For a chain map `(φ₀, φ₁)` from `d` to `d'` and an isomorphism `u : x ⟶ y` in `[B/A]`, the
induced morphism of push-forwards along `φ₀` is `A'`-equivariant, compatible with the maps to
`B'`, and composing it with the morphism induced by `u⁻¹` gives the identity in either order. -/
@[blueprint "def.stack_layer.users.normal_cone.pushforward_map_laws"]
theorem QuotientIso.pushforward_map_laws {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    {x y : QuotientObject J A B d} (f : x ⟶ y) :
    (∀ (X : C) (a : A'.obj.obj (op X))
        (q : (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.obj (op X)),
      (f.pushforwardCarrierMap φ₀).hom.hom.app (op X)
          (abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd a) • q) =
        abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd a) •
          (f.pushforwardCarrierMap φ₀).hom.hom.app (op X) q) ∧
    (∀ (X : C) (q : (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.obj (op X)),
      y.pushforwardToB φ₀ φ₁ comm X ((f.pushforwardCarrierMap φ₀).hom.hom.app (op X) q) =
        x.pushforwardToB φ₀ φ₁ comm X q) ∧
    f.pushforwardCarrierMap φ₀ ≫ (Groupoid.inv f).pushforwardCarrierMap φ₀ = 𝟙 _ ∧
    (Groupoid.inv f).pushforwardCarrierMap φ₀ ≫ f.pushforwardCarrierMap φ₀ = 𝟙 _ := by
  let φ := (abelianSheafToGrpSheaf J).map φ₀
  -- the induced morphism sends `[p, 0]` to `[u p, 0]`
  have key : ∀ {z z' : QuotientObject J A B d} (u : z ⟶ z') (Y : Cᵒᵖ)
      (p : z.torsor.sheaf.obj.obj Y),
      (u.pushforwardCarrierMap φ₀).hom.hom.app Y ((z.torsor.toMap φ).hom.app Y p) =
        (z'.torsor.toMap φ).hom.app Y (u.toIso.hom.hom.hom.app Y p) :=
    fun {z z'} u Y p => congrArg (fun k => k.hom.app Y p)
      (Sheaf.Torsor.toMap_mapLift _ _ : z.torsor.toMap φ ≫ (u.pushforwardCarrierMap φ₀).hom = _)
  have h3 : f.pushforwardCarrierMap φ₀ ≫ (Groupoid.inv f).pushforwardCarrierMap φ₀ = 𝟙 _ := by
    apply Sheaf.Torsor.map_hom_ext
    ext X p
    change ((Groupoid.inv f).pushforwardCarrierMap φ₀).hom.hom.app X
      ((f.pushforwardCarrierMap φ₀).hom.hom.app X ((x.torsor.toMap φ).hom.app X p)) =
        (x.torsor.toMap φ).hom.app X p
    rw [key, key]
    congr 1
    exact congrArg (fun k : x.torsor ⟶ x.torsor => k.hom.hom.app X p) f.toIso.hom_inv_id
  have h4 : (Groupoid.inv f).pushforwardCarrierMap φ₀ ≫ f.pushforwardCarrierMap φ₀ = 𝟙 _ := by
    apply Sheaf.Torsor.map_hom_ext
    ext X p
    change (f.pushforwardCarrierMap φ₀).hom.hom.app X
      (((Groupoid.inv f).pushforwardCarrierMap φ₀).hom.hom.app X
        ((y.torsor.toMap φ).hom.app X p)) = (y.torsor.toMap φ).hom.app X p
    rw [key, key]
    congr 1
    exact congrArg (fun k : y.torsor ⟶ y.torsor => k.hom.hom.app X p) f.toIso.inv_hom_id
  refine ⟨fun X a q => (f.pushforwardCarrierMap φ₀).map_smul (op X) _ q, fun X q => ?_, h3, h4⟩
  symm
  simp only [QuotientObject.pushforwardToB_def]
  apply (Classical.choose_spec (y.exists_unique_pushforward_toB φ₀ φ₁ comm X _)).2
  intro Y g p ν hq
  let F := f.pushforwardCarrierMap φ₀
  let p₀ : x.torsor.sheaf.obj.obj (op Y) := (Groupoid.inv f).toIso.hom.hom.hom.app (op Y) p
  have hinj : Function.Injective (F.hom.hom.app (op Y)) := by
    intro r r' hr
    have h := congrArg (((Groupoid.inv f).pushforwardCarrierMap φ₀).hom.hom.app (op Y)) hr
    have h3' := fun r => congrArg (fun k => k.hom.hom.app (op Y) r) h3
    exact (h3' r).symm.trans (h.trans (h3' r'))
  have hp₀ : f.toIso.hom.hom.hom.app (op Y) p₀ = p :=
    congrArg (fun k : y.torsor ⟶ y.torsor => k.hom.hom.app (op Y) p) f.toIso.inv_hom_id
  have hq' : (x.torsor.map φ).sheaf.obj.map g.op q =
      abelianSheafToGrpSheafObjEquiv A' (op Y) (Multiplicative.ofAdd ν) •
        (x.torsor.toMap φ).hom.app (op Y) p₀ := by
    apply hinj
    rw [F.map_smul, key, hp₀, ← hq]
    exact NatTrans.naturality_apply F.hom.hom g.op q
  have hp : B'.obj.map g.op (Classical.choose (x.exists_unique_pushforward_toB φ₀ φ₁ comm X q)) =
      φ₁.hom.app (op Y) (x.toB Y p₀) + d'.hom.app (op Y) ν :=
    (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm X q)).1 g p₀ ν hq'
  rw [hp, (Groupoid.inv f).compatible]

end HodgeAtoms.Stack
