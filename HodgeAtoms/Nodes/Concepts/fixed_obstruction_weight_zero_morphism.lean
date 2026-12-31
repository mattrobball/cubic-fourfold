module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_truncated_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightProjectorSplitting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Restrict a cotangent-form obstruction morphism to the zero-character
summand and compose with the relative cotangent morphism of the square. -/
@[blueprint "fixed_obstruction_weight_zero_morphism"]
def fixedObstructionWeightZeroMorphism {X F S B : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {hF : IsDeligneMumford F}
    {hS : IsAlgebraicStack S} {hB : IsAlgebraicStack B}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom F B}
    (i : StackInGroupoids.Hom F X) (b : StackInGroupoids.Hom B S)
    (cell : (i ≫ f : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ g ≫ b)
    (A : RelativeDmCotangentPresentation f) (C : RelativeDmCotangentPresentation g)
    {K : DerivedCategory (DifferentialStackModules X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (A.cotangentObject hX hS))
    {r : ℕ} {projector : TauCeti.SplitTorus.characterGroup (Fin r) →
      ((dmStackDerivedPullback i hX hF).obj K ⟶ (dmStackDerivedPullback i hX hF).obj K)}
    (W : SplitTorusWeightProjectorSplitting r hF ((dmStackDerivedPullback i hX hF).obj K)
      projector) :
    W.summand 1 ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (C.cotangentObject hF hB) := by
  let pull := dmStackDerivedPullback i hX hF
  let L := A.cotangentObject hX hS
  let trunc := (DerivedCategory.TStructure.t (C := DifferentialStackModules F)).truncGE (-1)
  let cmp := trunc.map (pull.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L))
  letI : IsIso cmp := dmDerivedPullbackTruncatedProjection i hX hF L (-1)
  let cot := (RelativeDmCotangentDescent hX hF hS hB f g i b cell A C).val
  exact (W.split 1).i ≫ pull.map φ ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫
    inv cmp ≫ trunc.map cot

end HodgeAtoms
