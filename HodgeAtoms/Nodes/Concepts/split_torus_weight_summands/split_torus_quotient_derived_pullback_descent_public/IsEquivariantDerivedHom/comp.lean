module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

universe u

/-- The composite of two equivariant morphisms is equivariant. -/
theorem isEquivariantDerivedHom_comp {S : Scheme.{u}} {G : Over S} [GrpObj G]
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
    {K₁ K₂ K₃ : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    {desc₁ : EquivariantActionGroupoidDescent S G hX action K₁ hProd hDerivedProd
      hTriple hDerivedTriple}
    {desc₂ : EquivariantActionGroupoidDescent S G hX action K₂ hProd hDerivedProd
      hTriple hDerivedTriple}
    {desc₃ : EquivariantActionGroupoidDescent S G hX action K₃ hProd hDerivedProd
      hTriple hDerivedTriple}
    {f : K₁ ⟶ K₂} {g : K₂ ⟶ K₃} (hf : IsEquivariantDerivedHom hX action desc₁ desc₂ f)
    (hg : IsEquivariantDerivedHom hX action desc₂ desc₃ g) :
    IsEquivariantDerivedHom hX action desc₁ desc₃ (f ≫ g) := by
  rw [isEquivariantDerivedHom_iff] at hf hg ⊢
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, hg, ← Category.assoc, hf, Category.assoc]

end HodgeAtoms
