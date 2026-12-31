module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api

/-!
# The laws of the map to `B'` on the push-forward of an object of `[B/A]`

For a chain map `φ = (φ₀, φ₁)` from `d : A ⟶ B` to `d' : A' ⟶ B'` and an object `x = (P, f)` of
`[B/A]`, the map `f' : P ×^{φ₀} A' → B'` of `QuotientObject.pushforwardToB` (characterized by
`f'(ν • [p, 0]) = φ₁(f p) + d' ν`) commutes with restriction and satisfies
`f'(a • q) = d'(a) + f'(q)`. So the push-forward `(P ×^{φ₀} A', f')` is an object of `[B'/A']`.

This restates, on TauCeti's torsors, the project's old `pushforward_object_laws` (whose
push-forward was the project's own presheaf of anti-equivariant maps `P → A'`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' B' : Sheaf J AddCommGrpCat.{w}}

/-- For a chain map `(φ₀, φ₁)` from `d` to `d'` and an object `x` of `[B/A]`, the map to `B'` of
the push-forward of `x` along `φ₀` commutes with restriction and is equivariant:
`f'(a • q) = d' a + f' q`. -/
@[blueprint "def.stack_layer.users.normal_cone.pushforward_object_laws"]
theorem QuotientObject.pushforward_object_laws {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d') (x : QuotientObject J A B d) :
    (∀ {X Y : C} (f : X ⟶ Y)
        (q : (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.obj (op Y)),
      B'.obj.map f.op (x.pushforwardToB φ₀ φ₁ comm Y q) =
        x.pushforwardToB φ₀ φ₁ comm X
          ((x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.map f.op q)) ∧
    (∀ (X : C) (a : A'.obj.obj (op X))
        (q : (x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)).sheaf.obj.obj (op X)),
      x.pushforwardToB φ₀ φ₁ comm X
          (abelianSheafToGrpSheafObjEquiv A' (op X) (Multiplicative.ofAdd a) • q) =
        d'.hom.app (op X) a + x.pushforwardToB φ₀ φ₁ comm X q) := by
  let M := x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀)
  constructor
  · intro X Y f q
    simp only [QuotientObject.pushforwardToB_def]
    apply (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm X _)).2
    intro Z g p ν hq
    have hc : B'.obj.map g.op (B'.obj.map f.op (Classical.choose (x.exists_unique_pushforward_toB φ₀ φ₁ comm Y q))) =
        B'.obj.map (g ≫ f).op (Classical.choose (x.exists_unique_pushforward_toB φ₀ φ₁ comm Y q)) := by
      change (B'.obj.map f.op ≫ B'.obj.map g.op) _ = _
      rw [← B'.obj.map_comp, ← op_comp]
    have hq' : M.sheaf.obj.map (g ≫ f).op q =
        abelianSheafToGrpSheafObjEquiv A' (op Z) (Multiplicative.ofAdd ν) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op Z) p := by
      rw [op_comp, Functor.map_comp, types_comp_apply]
      exact hq
    exact hc.trans ((Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm Y q)).1
      (g ≫ f) p ν hq')
  · intro X a q
    symm
    simp only [QuotientObject.pushforwardToB_def]
    apply (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm X _)).2
    intro Y g p ν hq
    let a' : A'.obj.obj (op Y) := A'.obj.map g.op a
    have hq' : M.sheaf.obj.map g.op q =
        abelianSheafToGrpSheafObjEquiv A' (op Y) (Multiplicative.ofAdd (-a' + ν)) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀)).hom.app (op Y) p := by
      rw [ofAdd_add, map_mul, mul_smul, ofAdd_neg, map_inv, eq_inv_smul_iff, ← hq, M.map_smul,
        abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
      rfl
    have hp : B'.obj.map g.op (Classical.choose (x.exists_unique_pushforward_toB φ₀ φ₁ comm X q)) =
        φ₁.hom.app (op Y) (x.toB Y p) + d'.hom.app (op Y) (-a' + ν) :=
      (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀ φ₁ comm X q)).1 g p (-a' + ν) hq'
    have hd := ConcreteCategory.congr_hom (d'.hom.naturality g.op) a
    change d'.hom.app _ a' = B'.obj.map g.op (d'.hom.app _ a) at hd
    change B'.obj.map g.op (d'.hom.app _ a + Classical.choose (x.exists_unique_pushforward_toB φ₀ φ₁ comm X q)) = _
    rw [(B'.obj.map _).hom.map_add, ← hd, hp, (d'.hom.app _).hom.map_add,
      (d'.hom.app _).hom.map_neg]
    abel

end HodgeAtoms.Stack
