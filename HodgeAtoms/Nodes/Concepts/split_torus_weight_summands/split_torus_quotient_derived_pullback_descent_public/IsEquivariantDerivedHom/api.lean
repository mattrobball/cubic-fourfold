module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

universe u

/-- Unfolding characterization of `IsEquivariantDerivedHom`: a morphism `f : K₁ ⟶ K₂` is
equivariant for two action-groupoid descent structures iff `Lp^* f` intertwines the descent
isomorphisms with `La^* f`. -/
theorem isEquivariantDerivedHom_iff {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    [hDX : HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    {hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (groupSchemeActionProduct G ⟨X, toBase⟩).X)}
    {hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase)}
    {hDerivedTriple : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (tripDom (S := S) (G := G) toBase))}
    {K₁ K₂ : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (desc₁ : EquivariantActionGroupoidDescent S G hX action K₁ hProd hDerivedProd
      hTriple hDerivedTriple)
    (desc₂ : EquivariantActionGroupoidDescent S G hX action K₂ hProd hDerivedProd
      hTriple hDerivedTriple)
    (f : K₁ ⟶ K₂) :
    IsEquivariantDerivedHom hX action desc₁ desc₂ f ↔
      (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd hDX hDerivedProd).map f ≫
          desc₂.descentIso.hom =
        desc₁.descentIso.hom ≫
          (@dmStackDerivedPullback X (groupSchemeActionProduct G ⟨X, toBase⟩).X
            action.smul hX hProd hDX hDerivedProd).map f := by
  rfl

end HodgeAtoms
