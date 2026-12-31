module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_section_laws

/-!
# The homotopy map between push-forwards

Let `d : A ⟶ B` be a morphism of sheaves of abelian groups, `φ₀, ψ₀ : A ⟶ A'` and `k : B ⟶ A'`
with `d ≫ k = ψ₀ - φ₀`, and `x = (P, f)` an object of `[B/A]`. The homotopy map is the morphism of
`A'`-torsors `P ×^{φ₀} A' ⟶ P ×^{ψ₀} A'` between the push-forwards (TauCeti's contracted products
`Sheaf.Torsor.map`), `[p, ν] ↦ [p, ν - k(f p)]`: it is `Sheaf.Torsor.mapLift` of the
`φ₀`-equivariant map `p ↦ (-k(f p)) • [p, 0]` of `homotopy_section_laws`.

This restates, on TauCeti's torsors, the project's old `homotopy_carrier_map` (where the
push-forward was the project's own presheaf of anti-equivariant maps `s : P → A'`, and the map was
`s ↦ s - k ∘ f`).
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' : Sheaf J AddCommGrpCat.{w}}

/-- For a homotopy `k : B ⟶ A'` with `d ≫ k = ψ₀ - φ₀` and an object `x = (P, f)` of `[B/A]`, the
morphism of `A'`-torsors `P ×^{φ₀} A' ⟶ P ×^{ψ₀} A'`, `[p, ν] ↦ [p, ν - k(f p)]`. -/
@[blueprint "def.stack_layer.users.normal_cone.homotopy_carrier_map"]
def QuotientObject.homotopyCarrierMap {d : A ⟶ B} {φ₀ ψ₀ : A ⟶ A'}
    (k : B ⟶ A') (hk₀ : d ≫ k = ψ₀ - φ₀) (x : QuotientObject J A B d) :
    x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀) ⟶
      x.torsor.map ((abelianSheafToGrpSheaf J).map ψ₀) :=
  Sheaf.Torsor.mapLift
    (ObjectProperty.homMk
      { app := fun X => TypeCat.ofHom (fun p =>
          abelianSheafToGrpSheafObjEquiv A' X
              (Multiplicative.ofAdd (-k.hom.app X (x.toB X.unop p))) •
            (x.torsor.toMap ((abelianSheafToGrpSheaf J).map ψ₀)).hom.app X p)
        naturality := by
          intro X Y g
          ext p
          exact ((x.homotopy_section_laws k hk₀).1 g.unop p).symm })
    (fun X g p => (x.homotopy_section_laws k hk₀).2 X.unop g p)

end HodgeAtoms.Stack
