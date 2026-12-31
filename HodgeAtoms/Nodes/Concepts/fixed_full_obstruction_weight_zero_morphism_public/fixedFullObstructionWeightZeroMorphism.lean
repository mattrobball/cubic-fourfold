module

public meta import HodgeAtoms.Blueprint.Attr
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

variable {X F S B : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {hF : IsDeligneMumford F}
    {hS : IsAlgebraicStack S} {hB : IsAlgebraicStack B}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom F B}
    (i : StackInGroupoids.Hom F X) (b : StackInGroupoids.Hom B S)
    (cell : (i ≫ f : F.toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ g ≫ b)
    (A : RelativeDmCotangentPresentation f) (C : RelativeDmCotangentPresentation g)
    {K : DerivedCategory (DifferentialStackModules X)}
    (φ : K ⟶ A.cotangentObject hX hS)
    {r : ℕ} {projector : TauCeti.SplitTorus.characterGroup (Fin r) →
      ((dmStackDerivedPullback i hX hF).obj K ⟶ (dmStackDerivedPullback i hX hF).obj K)}
    (W : SplitTorusWeightProjectorSplitting r hF ((dmStackDerivedPullback i hX hF).obj K)
      projector)

/-- The zero-weight restriction when the given obstruction morphism takes
values in the full cotangent complex. -/
@[blueprint "fixed_full_obstruction_weight_zero_morphism"]
def fixedFullObstructionWeightZeroMorphism : W.summand 1 ⟶ C.cotangentObject hF hB :=
  (W.split 1).i ≫ (dmStackDerivedPullback i hX hF).map φ ≫
    (RelativeDmCotangentDescent hX hF hS hB f g i b cell A C).val


end HodgeAtoms
