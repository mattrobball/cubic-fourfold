module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_inverse_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_map_laws

/-!
# The natural isomorphism `θ_k : h(φ) ≅ h(ψ)` of a homotopy

For chain maps `φ = (φ₀, φ₁)` and `ψ = (ψ₀, ψ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` and a homotopy
`k : B ⟶ A'` (`d ≫ k = ψ₀ - φ₀`, `k ≫ d' = ψ₁ - φ₁`), the functors `h(φ)` and `h(ψ)` of
`QuotientObject.pushforward` are naturally isomorphic: the component at `x = (P, f)` is the
homotopy map `P ×^{φ₀} A' ⟶ P ×^{ψ₀} A'`, `[p, ν] ↦ [p, ν - k(f p)]`
(`QuotientObject.homotopyCarrierMap`), with inverse the homotopy map of `-k`.

This restates, on TauCeti's torsors, the project's old `homotopy_isomorphism` (whose push-forward
was the project's own presheaf of anti-equivariant maps `P → A'`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- The natural isomorphism `θ_k : h(φ) ≅ h(ψ)` attached to a homotopy `k` from `φ` to `ψ`: at
`x = (P, f)` it is `[p, ν] ↦ [p, ν - k(f p)]`, with inverse `[p, ν] ↦ [p, ν + k(f p)]`. -/
@[blueprint "def.stack_layer.users.normal_cone.homotopy_isomorphism"]
noncomputable def QuotientObject.homotopyIso {d : A ⟶ B} {d' : A' ⟶ B'}
    {φ₀ ψ₀ : A ⟶ A'} {φ₁ ψ₁ : B ⟶ B'} (comm : d ≫ φ₁ = φ₀ ≫ d')
    (comm' : d ≫ ψ₁ = ψ₀ ≫ d') (k : B ⟶ A') (hk₀ : d ≫ k = ψ₀ - φ₀)
    (hk₁ : k ≫ d' = ψ₁ - φ₁) :
    QuotientObject.pushforward φ₀ φ₁ comm ≅ QuotientObject.pushforward ψ₀ ψ₁ comm' := by
  have hn₀ : d ≫ (-k) = φ₀ - ψ₀ := by rw [Preadditive.comp_neg, hk₀, neg_sub]
  refine NatIso.ofComponents (fun x => ?_) ?_
  · let f : x.pushforwardObj φ₀ φ₁ comm ⟶ x.pushforwardObj ψ₀ ψ₁ comm' :=
      { toIso :=
          { hom := x.homotopyCarrierMap k hk₀
            inv := x.homotopyCarrierMap (-k) hn₀
            hom_inv_id := (x.homotopy_inverse_laws k hk₀).1
            inv_hom_id := (x.homotopy_inverse_laws k hk₀).2 }
        compatible := (x.homotopy_map_laws comm comm' k hk₀ hk₁).2 }
    exact
      { hom := f
        inv := Groupoid.inv f
        hom_inv_id := Groupoid.comp_inv f
        inv_hom_id := Groupoid.inv_comp f }
  · intro x y f
    have keyP : ∀ {χ₀ : A ⟶ A'} {a b : QuotientObject J A B d} (u : a ⟶ b) (Y : Cᵒᵖ)
        (p : a.torsor.sheaf.obj.obj Y),
        (u.pushforwardCarrierMap χ₀).hom.hom.app Y
            ((a.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀)).hom.app Y p) =
          (b.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀)).hom.app Y
            (u.toIso.hom.hom.hom.app Y p) :=
      fun {χ₀ a b} u Y p => congrArg (fun k => k.hom.app Y p)
        (Sheaf.Torsor.toMap_mapLift _ _ :
          a.torsor.toMap ((abelianSheafToGrpSheaf J).map χ₀) ≫
            (u.pushforwardCarrierMap χ₀).hom = _)
    have keyH : ∀ (a : QuotientObject J A B d) (Y : Cᵒᵖ) (p : a.torsor.sheaf.obj.obj Y),
        (a.homotopyCarrierMap k hk₀).hom.hom.app Y
            ((a.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app Y p) =
          abelianSheafToGrpSheafObjEquiv A' Y
              (Multiplicative.ofAdd (-k.hom.app Y (a.toB Y.unop p))) •
            (a.torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app Y p :=
      fun a Y p => congrArg (fun g => g.hom.app Y p)
        (Sheaf.Torsor.toMap_mapLift _ _ :
          a.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀) ≫
            (a.homotopyCarrierMap k hk₀).hom = _)
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.map_hom_ext
    ext X p
    change (y.homotopyCarrierMap k hk₀).hom.hom.app X
        ((f.pushforwardCarrierMap φ₀).hom.hom.app X ((x.torsor.toMap _).hom.app X p)) =
      (f.pushforwardCarrierMap ψ₀).hom.hom.app X
        ((x.homotopyCarrierMap k hk₀).hom.hom.app X ((x.torsor.toMap _).hom.app X p))
    rw [keyP, keyH, keyH, Sheaf.Torsor.Hom.map_smul, keyP, f.compatible]

end HodgeAtoms.Stack
