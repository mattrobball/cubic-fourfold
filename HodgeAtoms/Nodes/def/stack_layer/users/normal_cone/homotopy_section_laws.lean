module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Map

/-!
# The laws of the homotopy map between push-forwards

Let `d : A ⟶ B` be a morphism of sheaves of abelian groups, `φ₀, ψ₀ : A ⟶ A'` and `k : B ⟶ A'`
with `d ≫ k = ψ₀ - φ₀`, and `(P, f)` an object of `[B/A]`. On the push-forward `P ×^A A'` along
`ψ₀` (TauCeti's contracted product `Sheaf.Torsor.map`, with `p ↦ [p, 0]` given by
`Sheaf.Torsor.toMap`), the map `u(p) = (-k(f p)) • [p, 0]` commutes with restriction and is
`φ₀`-equivariant: `u(a • p) = φ₀(a) • u(p)`. These are exactly the conditions under which
`Sheaf.Torsor.mapLift` turns `u` into the morphism of `A'`-torsors `P ×^{φ₀} A' ⟶ P ×^{ψ₀} A'`,
`[p, ν] ↦ [p, ν - k(f p)]`.

This restates, on TauCeti's torsors, the project's old `homotopy_section_laws` (where the
push-forward was the project's own presheaf of anti-equivariant maps `s : P → A'`, and the laws
said that `s - k ∘ f` is again such a map, for `ψ₀`).
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' : Sheaf J AddCommGrpCat.{w}}

/-- For a homotopy `k : B ⟶ A'` with `d ≫ k = ψ₀ - φ₀` and an object `(P, f)` of `[B/A]`, the
map `u(p) = (-k(f p)) • [p, 0]` from `P` to the push-forward `P ×^A A'` along `ψ₀` commutes with
restriction and satisfies `u(g • p) = φ₀(g) • u(p)`. -/
@[blueprint "def.stack_layer.users.normal_cone.homotopy_section_laws"]
theorem QuotientObject.homotopy_section_laws {d : A ⟶ B} {φ₀ ψ₀ : A ⟶ A'}
    (k : B ⟶ A') (hk₀ : d ≫ k = ψ₀ - φ₀) (x : QuotientObject J A B d) :
    (∀ {X Y : C} (g : Y ⟶ X) (p : x.torsor.sheaf.obj.obj (op X)),
      (x.torsor.map ((abelianSheafToGrpSheaf J).map ψ₀)).sheaf.obj.map g.op
          (abelianSheafToGrpSheafObjEquiv A' (op X)
              (Multiplicative.ofAdd (-k.hom.app (op X) (x.toB X p))) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op X) p) =
        abelianSheafToGrpSheafObjEquiv A' (op Y)
            (Multiplicative.ofAdd (-k.hom.app (op Y) (x.toB Y (x.torsor.sheaf.obj.map g.op p)))) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op Y)
            (x.torsor.sheaf.obj.map g.op p)) ∧
    (∀ (X : C) (g : ((abelianSheafToGrpSheaf J).obj A).obj.obj (op X))
        (p : x.torsor.sheaf.obj.obj (op X)),
      abelianSheafToGrpSheafObjEquiv A' (op X)
            (Multiplicative.ofAdd (-k.hom.app (op X) (x.toB X (g • p)))) •
          (x.torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op X) (g • p) =
        ((abelianSheafToGrpSheaf J).map φ₀).hom.app (op X) g •
          (abelianSheafToGrpSheafObjEquiv A' (op X)
              (Multiplicative.ofAdd (-k.hom.app (op X) (x.toB X p))) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app (op X) p)) := by
  let M := x.torsor.map ((abelianSheafToGrpSheaf J).map ψ₀)
  let t := x.torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)
  refine ⟨fun {X Y} g p => ?_, fun X g p => ?_⟩
  · rw [M.map_smul, abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    have hk := ConcreteCategory.congr_hom (k.hom.naturality g.op) (x.toB X p)
    change k.hom.app _ (B.obj.map g.op (x.toB X p)) = A'.obj.map g.op (k.hom.app _ (x.toB X p))
      at hk
    have hn : (A'.obj.map g.op) (-k.hom.app (op X) (x.toB X p)) =
        -k.hom.app (op Y) (x.toB Y (x.torsor.sheaf.obj.map g.op p)) := by
      rw [map_neg, ← hk, x.toB_natural]
    simp only [toAdd_ofAdd]
    rw [hn]
    congr 1
    exact (NatTrans.naturality_apply t.hom g.op p).symm
  · obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv A (op X)).surjective g
    have heq := x.equivariant X a.toAdd p
    simp only [ofAdd_toAdd] at heq
    have hk := ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app (op X)) hk₀) a.toAdd
    change k.hom.app _ (d.hom.app _ a.toAdd) = ψ₀.hom.app _ a.toAdd - φ₀.hom.app _ a.toAdd at hk
    rw [heq, Sheaf.Torsor.toMap_smul,
      abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
      abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv,
      smul_smul, smul_smul, ← (abelianSheafToGrpSheafObjEquiv A' (op X)).map_mul,
      ← (abelianSheafToGrpSheafObjEquiv A' (op X)).map_mul, ← ofAdd_add, ← ofAdd_add,
      (k.hom.app (op X)).hom.map_add, hk]
    congr 3
    abel

end HodgeAtoms.Stack
