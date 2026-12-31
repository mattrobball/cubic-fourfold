module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_coefficient

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_coefficient

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {S : Scheme.{0}}
local notation "X" => (schemeStack S)

/-- Expand the coefficient in terms of the actual two pullback triangles. -/
theorem bigJFixed_target_coefficient_iff {T U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hT : IsDeligneMumford T) (hU : IsDeligneMumford U)
    (p a : StackInGroupoids.Hom T X) (i : StackInGroupoids.Hom U T)
    {F G : StackInGroupoids.Hom U X} (u : Cell(U,X;i.vcomp p,F)) (v : Cell(U,X;i.vcomp a,G))
    (K : D[X]) (α : (dmStackDerivedPullback a hX hT).obj K ⟶ (dmStackDerivedPullback p hX hT).obj K)
    (χ : (dmStackDerivedPullback G hX hU).obj K ⟶ (dmStackDerivedPullback F hX hU).obj K) :
    bigJFixed_target_coefficient hX hT hU p a i u v K α χ ↔
    χ = (dmEtaleDerivedTriangleComparison a i G v hT hX hU).inv.app K ≫
      (dmStackDerivedPullback i hT hU).map α ≫
      (dmEtaleDerivedTriangleComparison p i F u hT hX hU).hom.app K := Iff.rfl
end HodgeAtoms.Stack
