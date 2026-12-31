module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_carrier_map

/-!
# The homotopy maps for `k` and `-k` are inverse

Let `d : A ⟶ B` be a morphism of sheaves of abelian groups, `φ₀, ψ₀ : A ⟶ A'` and `k : B ⟶ A'`
with `d ≫ k = ψ₀ - φ₀`, and `x = (P, f)` an object of `[B/A]`. The homotopy map
`P ×^{φ₀} A' ⟶ P ×^{ψ₀} A'`, `[p, ν] ↦ [p, ν - k(f p)]`, and the homotopy map for `-k` (for which
`d ≫ (-k) = φ₀ - ψ₀`), `[p, ν] ↦ [p, ν + k(f p)]`, compose to the identity in both orders.

This restates, on TauCeti's torsors, the project's old `homotopy_inverse_laws` (where the
push-forward was the project's own presheaf of anti-equivariant maps `s : P → A'`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' : Sheaf J AddCommGrpCat.{w}}

/-- The homotopy maps for `k` and for `-k` between the push-forwards of `x` along `φ₀` and `ψ₀`
are mutually inverse morphisms of `A'`-torsors. -/
@[blueprint "def.stack_layer.users.normal_cone.homotopy_inverse_laws"]
theorem QuotientObject.homotopy_inverse_laws {d : A ⟶ B} {φ₀ ψ₀ : A ⟶ A'}
    (k : B ⟶ A') (hk₀ : d ≫ k = ψ₀ - φ₀) (x : QuotientObject J A B d) :
    x.homotopyCarrierMap k hk₀ ≫
        x.homotopyCarrierMap (-k) (by rw [Preadditive.comp_neg, hk₀, neg_sub]) = 𝟙 _ ∧
    x.homotopyCarrierMap (-k) (by rw [Preadditive.comp_neg, hk₀, neg_sub]) ≫
        x.homotopyCarrierMap k hk₀ = 𝟙 _ := by
  -- the homotopy map sends `[p, 0]` to `(-k'(f p)) • [p, 0]`
  have key : ∀ (k' : B ⟶ A') {φ ψ : A ⟶ A'} (h : d ≫ k' = ψ - φ) (X : Cᵒᵖ)
      (p : x.torsor.sheaf.obj.obj X),
      (x.homotopyCarrierMap k' h).hom.hom.app X
          ((x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ)).hom.app X p) =
        abelianSheafToGrpSheafObjEquiv A' X (Multiplicative.ofAdd (-k'.hom.app X (x.toB X.unop p))) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map ψ)).hom.app X p :=
    fun k' φ ψ h X p => congrArg (fun f => f.hom.app X p)
      (Sheaf.Torsor.toMap_mapLift _ _ :
        x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ) ≫ (x.homotopyCarrierMap k' h).hom = _)
  have hneg : ∀ (X : Cᵒᵖ) (b : B.obj.obj X), (-k).hom.app X b = -k.hom.app X b := by
    intro X b
    rfl
  constructor
  · apply Sheaf.Torsor.map_hom_ext
    ext X p
    change (x.homotopyCarrierMap (-k) _).hom.hom.app X
      ((x.homotopyCarrierMap k hk₀).hom.hom.app X ((x.torsor.toMap _).hom.app X p)) =
        (x.torsor.toMap _).hom.app X p
    rw [key, Sheaf.Torsor.Hom.map_smul, key, smul_smul, ← map_mul, ← ofAdd_add, hneg, neg_neg,
      neg_add_cancel, ofAdd_zero, map_one, one_smul]
  · apply Sheaf.Torsor.map_hom_ext
    ext X p
    change (x.homotopyCarrierMap k hk₀).hom.hom.app X
      ((x.homotopyCarrierMap (-k) _).hom.hom.app X ((x.torsor.toMap _).hom.app X p)) =
        (x.torsor.toMap _).hom.app X p
    rw [key, Sheaf.Torsor.Hom.map_smul, key, smul_smul, ← map_mul, ← ofAdd_add, hneg, neg_neg,
      add_neg_cancel, ofAdd_zero, map_one, one_smul]

end HodgeAtoms.Stack
