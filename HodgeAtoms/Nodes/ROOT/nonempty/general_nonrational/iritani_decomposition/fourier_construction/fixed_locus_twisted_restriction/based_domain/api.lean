module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_domain
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_domain

public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X


local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- Unpack the transitivity data realizing a prescribed domain boundary. -/
theorem bigJFixed_based_domain_iff {Q : StackOver S₀} (hQ : IsDeligneMumford Q.X)
    (hS : IsAlgebraicStack (schemeStack S₀)) (H : RelativeDmCotangentPresentation Q.toBase)
    {B : StackOver S₀} (hB : IsAlgebraicStack B.X) (p : St Q.X ⟶ St B.X)
    {P : D[Q.X]} (m : P ⟶ (H.cotangentObject hQ hS)⟦(1 : ℤ)⟧) :
    bigJFixed_based_domain (Q := Q) (B := B) hQ hS H hB p m ↔
  ∃ (q : St Q.X ⟶ St B.X) (_ : q ≅ p)
    (L : RelativeDmCotangentPresentation q) (F : RelativeDmCotangentPresentation (q ≫ B.toBase))
    (T : StackCotangentTransitivityForComposite q B.toBase hQ hB hS L F)
    (j : P ≅ T.pullback⟦(1 : ℤ)⟧) (d : 𝟙 _ ≫ (q ≫ B.toBase) ≅ Q.toBase ≫ 𝟙 _),
    F.base = schemeStackSmoothAtlas S₀ ∧
    m = j.hom ≫ T.middle ≫ (bigJFixed_loop_map hQ hS hS (𝟙 _) d F H)⟦(1 : ℤ)⟧' := Iff.rfl
end HodgeAtoms.Stack
