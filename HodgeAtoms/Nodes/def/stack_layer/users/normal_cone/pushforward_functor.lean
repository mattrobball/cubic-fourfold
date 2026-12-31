module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_map_laws

/-!
# The functor `h(φ) : [B/A] ⥤ [B'/A']` of a chain map

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` of sheaves of abelian groups, the
functor `h(φ)` between the groupoids of objects of `[B/A]` and `[B'/A']` sends `(P, f)` to its
push-forward `(P ×^{φ₀} A', f')` (`QuotientObject.pushforwardObj`) and an isomorphism `u` to the
isomorphism of push-forwards `[p, ν] ↦ [u p, ν]` (`QuotientIso.pushforwardCarrierMap`).

This restates, on TauCeti's torsors, the project's old `pushforward_functor` (whose push-forward
was the project's own presheaf of anti-equivariant maps `P → A'`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The functor `h(φ) : [B/A] ⥤ [B'/A']` of a chain map `φ = (φ₀, φ₁)` from `d` to `d'`: an object
`(P, f)` goes to its push-forward `(P ×^{φ₀} A', f')`, an isomorphism `u` to `[p, ν] ↦ [u p, ν]`. -/
@[blueprint "def.stack_layer.users.normal_cone.pushforward_functor"]
noncomputable def QuotientObject.pushforward {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') :
    QuotientObject J A B d ⥤ QuotientObject J A' B' d' where
  obj := QuotientObject.pushforwardObj φ₀ φ₁ comm
  map f :=
    { toIso :=
        { hom := f.pushforwardCarrierMap φ₀
          inv := (Groupoid.inv f).pushforwardCarrierMap φ₀
          hom_inv_id := (f.pushforward_map_laws φ₀ φ₁ comm).2.2.1
          inv_hom_id := (f.pushforward_map_laws φ₀ φ₁ comm).2.2.2 }
      compatible := (f.pushforward_map_laws φ₀ φ₁ comm).2.1 }
  map_id x := by
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.map_hom_ext
    refine (Sheaf.Torsor.toMap_mapLift _ _).trans ?_
    ext X p
    rfl
  map_comp {x y z} f g := by
    have key : ∀ {a b : QuotientObject J A B d} (u : a ⟶ b) (Y : Cᵒᵖ)
        (p : a.torsor.sheaf.obj.obj Y),
        (u.pushforwardCarrierMap φ₀).hom.hom.app Y
            ((a.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app Y p) =
          (b.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app Y
            (u.toIso.hom.hom.hom.app Y p) :=
      fun {a b} u Y p => congrArg (fun k => k.hom.app Y p)
        (Sheaf.Torsor.toMap_mapLift _ _ :
          a.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
            (u.pushforwardCarrierMap φ₀).hom = _)
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.map_hom_ext
    ext X p
    change ((f ≫ g).pushforwardCarrierMap φ₀).hom.hom.app X ((x.torsor.toMap _).hom.app X p) =
      (g.pushforwardCarrierMap φ₀).hom.hom.app X
        ((f.pushforwardCarrierMap φ₀).hom.hom.app X ((x.torsor.toMap _).hom.app X p))
    rw [key, key, key]
    rfl

end HodgeAtoms.Stack
