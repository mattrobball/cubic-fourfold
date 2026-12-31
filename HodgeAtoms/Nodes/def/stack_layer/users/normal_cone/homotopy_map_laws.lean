module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_carrier_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api

/-!
# The laws of the homotopy map between push-forwards

Let `φ = (φ₀, φ₁)` and `ψ = (ψ₀, ψ₁)` be chain maps from `d : A ⟶ B` to `d' : A' ⟶ B'` and
`k : B ⟶ A'` a homotopy between them: `d ≫ k = ψ₀ - φ₀` and `k ≫ d' = ψ₁ - φ₁`. For an object
`x = (P, f)` of `[B/A]`, the homotopy map `P ×^{φ₀} A' ⟶ P ×^{ψ₀} A'`, `[p, ν] ↦ [p, ν - k(f p)]`,
is `A'`-equivariant and carries the map to `B'` of the `ψ`-push-forward to that of the
`φ`-push-forward.

This restates, on TauCeti's torsors, the project's old `homotopy_map_laws` (where the push-forward
was the project's own presheaf of anti-equivariant maps `s : P → A'`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- For a homotopy `k` between chain maps `φ` and `ψ` from `d` to `d'` and an object `x` of
`[B/A]`, the homotopy map between the push-forwards of `x` along `φ₀` and `ψ₀` is
`A'`-equivariant and compatible with their maps to `B'`. -/
@[blueprint "def.stack_layer.users.normal_cone.homotopy_map_laws"]
theorem QuotientObject.homotopy_map_laws {d : A ⟶ B} {d' : A' ⟶ B'}
    {φ₀ ψ₀ : A ⟶ A'} {φ₁ ψ₁ : B ⟶ B'} (comm : d ≫ φ₁ = φ₀ ≫ d')
    (comm' : d ≫ ψ₁ = ψ₀ ≫ d') (k : B ⟶ A') (hk₀ : d ≫ k = ψ₀ - φ₀)
    (hk₁ : k ≫ d' = ψ₁ - φ₁) (x : QuotientObject J A B d) :
    (∀ (X : C) (a : A'.obj.obj (op X))
        (q : (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.obj (op X)),
      (x.homotopyCarrierMap k hk₀).hom.hom.app (op X)
          (abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd a) • q) =
        abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd a) •
          (x.homotopyCarrierMap k hk₀).hom.hom.app (op X) q) ∧
    (∀ (X : C) (q : (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.obj (op X)),
      x.pushforwardToB ψ₀ ψ₁ comm' X ((x.homotopyCarrierMap k hk₀).hom.hom.app (op X) q) =
        x.pushforwardToB φ₀ φ₁ comm X q) := by
  let h := x.homotopyCarrierMap k hk₀
  let tφ := x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)
  let tψ := x.torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)
  let Mφ := x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)
  let Mψ := x.torsor.map ((abelianSheafToGrpSheaf J).map ψ₀)
  let e : ∀ Y : C, Multiplicative (A'.obj.obj (op Y)) ≃* _ := fun Y =>
    abelianSheafToGrpSheafObjEquiv A' (op Y)
  -- the homotopy map sends `[p, 0]` to `(-k(f p)) • [p, 0]`
  have key : ∀ (Y : C) (p : x.torsor.sheaf.obj.obj (op Y)),
      h.hom.hom.app (op Y) (tφ.hom.app (op Y) p) =
        e Y (Multiplicative.ofAdd (-k.hom.app (op Y) (x.toB Y p))) • tψ.hom.app (op Y) p :=
    fun Y p => congrArg (fun f => f.hom.app (op Y) p)
      (Sheaf.Torsor.toMap_mapLift _ _ : tφ ≫ h.hom = _)
  refine ⟨fun X a q => h.map_smul (op X) _ q, fun X q => ?_⟩
  symm
  simp only [QuotientObject.pushforwardToB_def]
  apply (Classical.choose_spec (x.exists_unique_pushforward_toB ψ₀ ψ₁ comm' X _)).2
  intro Y g p ν hq
  obtain ⟨μ', hμ'⟩ := MulAction.exists_smul_eq
    (((abelianSheafToGrpSheaf J).obj A').obj.obj (op Y)) (tφ.hom.app (op Y) p)
    (Mφ.sheaf.obj.map g.op q)
  obtain ⟨μ, rfl⟩ := (e Y).surjective μ'
  have hp : B'.obj.map g.op (Classical.choose (x.exists_unique_pushforward_toB φ₀ φ₁ comm X q)) =
      φ₁.hom.app (op Y) (x.toB Y p) + d'.hom.app (op Y) μ.toAdd :=
    (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm X q)).1 g p μ.toAdd
      (by rw [ofAdd_toAdd]; exact hμ'.symm)
  -- apply the homotopy map to `q|_Y = μ • [p, 0]`
  have h1 : h.hom.hom.app (op Y) (Mφ.sheaf.obj.map g.op q) =
      Mψ.sheaf.obj.map g.op (h.hom.hom.app (op X) q) :=
    NatTrans.naturality_apply h.hom.hom g.op q
  rw [← hμ', h.map_smul, key, hq, smul_smul, ← map_mul] at h1
  have h2 := (e Y).injective (Mψ.smul_left_injective (tψ.hom.app (op Y) p) h1)
  have hν : ν = μ.toAdd + -k.hom.app (op Y) (x.toB Y p) := by
    have := congrArg Multiplicative.toAdd h2
    rw [toAdd_mul] at this
    exact this.symm
  have hk := ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op Y)) hk₁) (x.toB Y p)
  change d'.hom.app _ (k.hom.app _ (x.toB Y p)) =
    ψ₁.hom.app _ (x.toB Y p) - φ₁.hom.app _ (x.toB Y p) at hk
  rw [hp, hν, (d'.hom.app _).hom.map_add, (d'.hom.app _).hom.map_neg, hk]
  abel

end HodgeAtoms.Stack
