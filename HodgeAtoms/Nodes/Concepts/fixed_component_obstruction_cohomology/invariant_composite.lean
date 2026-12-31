module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Composing two equivariant arrows with trivial linearization on the final
object gives a map invariant under the source automorphism. -/
theorem invariant_composite_of_trivial_linearization
    {F Y : StackInGroupoids.{u}} (hF : IsDeligneMumford F) (hY : IsDeligneMumford Y)
    (a p : StackInGroupoids.Hom Y F) (ha : a = p)
    {K L M : DerivedCategory (DifferentialStackModules F)}
    (φ : K ⟶ L) (δ : L ⟶ M)
    (s : (dmStackDerivedPullback p hF hY).obj K ≅ (dmStackDerivedPullback a hF hY).obj K)
    (o : (dmStackDerivedPullback p hF hY).obj L ≅ (dmStackDerivedPullback a hF hY).obj L)
    (v : (dmStackDerivedPullback p hF hY).obj M ≅ (dmStackDerivedPullback a hF hY).obj M)
    (hφ : (dmStackDerivedPullback p hF hY).map φ ≫ o.hom =
      s.hom ≫ (dmStackDerivedPullback a hF hY).map φ)
    (hδ : o.hom ≫ (dmStackDerivedPullback a hF hY).map δ =
      (dmStackDerivedPullback p hF hY).map δ ≫ v.hom)
    (hv : v ≪≫ dmStackDerivedPullbackEqualityAppIso a p ha hF hY M = Iso.refl _) :
    (s ≪≫ dmStackDerivedPullbackEqualityAppIso a p ha hF hY K).hom ≫
      (dmStackDerivedPullback p hF hY).map (φ ≫ δ) =
      (dmStackDerivedPullback p hF hY).map (φ ≫ δ) := by
  have h := congrArg Iso.hom hv
  rw [Iso.trans_hom, Iso.refl_hom] at h
  rw [Iso.trans_hom, Category.assoc, ← dmStackDerivedPullbackEqualityAppIso_naturality,
    Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, ← hφ,
    Category.assoc _ o.hom, hδ]
  simp only [Category.assoc, h, Category.comp_id]

end HodgeAtoms
