module

public meta import HodgeAtoms.Blueprint.Attr

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso

/-!
# The map of push-forwards induced by an isomorphism in `[B/A]`

For a morphism `φ₀ : A ⟶ A'` of sheaves of abelian groups and an isomorphism `f : (P, f_P) ⟶
(Q, f_Q)` of objects of `[B/A]`, the push-forwards `P ×^A A'` and `Q ×^A A'` (TauCeti's
contracted product `Sheaf.Torsor.map`) are related by the morphism of `A'`-torsors
`[p, ν] ↦ [f p, ν]`, obtained from the `φ₀`-equivariant map `p ↦ [f p, 0]` by
`Sheaf.Torsor.mapLift`.

This restates, on TauCeti's torsors, the project's old `pushforward_carrier_map` (whose
push-forward was the project's own presheaf of anti-equivariant maps `P → A'`).
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  {A B A' : Sheaf J AddCommGrpCat.{w}}

/-- An isomorphism `f : x ⟶ y` of objects of `[B/A]` induces, for `φ₀ : A ⟶ A'`, the morphism of
`A'`-torsors `P_x ×^A A' ⟶ P_y ×^A A'` between the push-forwards, `[p, ν] ↦ [f p, ν]`. -/
@[blueprint "def.stack_layer.users.normal_cone.pushforward_carrier_map"]
def QuotientIso.pushforwardCarrierMap {d : A ⟶ B} {x y : QuotientObject J A B d}
    (φ₀ : A ⟶ A') (f : x ⟶ y) :
    x.torsor.map ((abelianSheafToGrpSheaf J).map φ₀) ⟶
      y.torsor.map ((abelianSheafToGrpSheaf J).map φ₀) :=
  Sheaf.Torsor.mapLift (f.toIso.hom.hom ≫ y.torsor.toMap ((abelianSheafToGrpSheaf J).map φ₀))
    (fun U g p => by
      change (y.torsor.toMap _).hom.app U (f.toIso.hom.hom.hom.app U (g • p)) =
        _ • (y.torsor.toMap _).hom.app U (f.toIso.hom.hom.hom.app U p)
      rw [f.toIso.hom.map_smul, Sheaf.Torsor.toMap_smul])

end HodgeAtoms.Stack
