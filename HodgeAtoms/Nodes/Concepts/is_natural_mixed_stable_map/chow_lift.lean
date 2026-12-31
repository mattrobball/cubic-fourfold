module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.chow_degree_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Detect triviality on Chow by lifting along one flat map and preserving a
second. For a rescaling by g on X, the intended lift to the torus times X
rescales the torus coordinate by the inverse of g, preserving the action map. -/
theorem rationalChowFlatPullback_eq_self_of_lift
    {K : Type u} [Field K] {W X : StackOver (Spec (CommRingCat.of K))}
    (hW : IsSeparatedDMFiniteType W) (hX : IsSeparatedDMFiniteType X)
    (p a : StackOver.Hom W X) (r : ℕ)
    (hp : IsFlatMorphismDMStacks p.left) (dp : IsPureRelativeDimensionDMStacks p.left r)
    (ha : IsFlatMorphismDMStacks a.left) (da : IsPureRelativeDimensionDMStacks a.left r)
    (f : StackOver.Hom X X) (hf : IsFlatMorphismDMStacks f.left)
    (df : IsPureRelativeDimensionDMStacks f.left 0)
    (e : StackOver.Hom W W) (he : e.left.IsFiberwiseEquiv)
    (ep : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := W.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (e.left.vcomp p.left) (p.left.vcomp f.left))
    (ea : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := W.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (e.left.vcomp a.left) a.left)
    (k : ℤ) (inj : Function.Injective (rationalChowFlatPullback hW hX p hp r dp k))
    (surj : Function.Surjective (rationalChowFlatPullback hW hX a ha r da k))
    (z : rationalChowGroup X.X k) :
    rationalChowReindex (Int.add_zero k) (rationalChowFlatPullback hX hX f hf 0 df k z) = z := by
  obtain ⟨proper, -, -⟩ := equiv_isProper_flat_pureDimensionZero hW hW e he
  let pf : StackOver.Hom W X :=
    Over.homMk (p.left ≫ f.left) (by rw [Category.assoc, Over.w f, Over.w p])
  obtain ⟨hpf, dpf, comp⟩ := rationalChowFlatPullback_comp hW hX hX p f hp hf r 0 dp df k
  have d : IsPureRelativeDimensionDMStacks pf.left r := Nat.zero_add r ▸
    (show IsPureRelativeDimensionDMStacks pf.left (0 + r) from dpf)
  have eq : rationalChowFlatPullback hW hX p hp r dp k z =
      rationalChowFlatPullback hW hX pf hpf r d k z := by
    obtain ⟨x, hx⟩ := surj (rationalChowFlatPullback hW hX pf hpf r d k z)
    refine (rationalChowFlatPullback_eq_pushforward_of_equiv hW hW hX e he proper
      p pf ⟨ep⟩ hp hpf r dp d k z).trans ?_
    rw [← hx]
    exact (rationalChowFlatPullback_eq_pushforward_of_equiv hW hW hX e he proper
      a a ⟨ea⟩ ha ha r da da k x).symm
  apply inj
  rw [eq, rationalChowFlatPullback_reindex]
  show rationalChowReindex _ ((rationalChowFlatPullback hW hX p hp r dp (k + ((0:ℕ):ℤ))) _) = _
  rw [← comp z, rationalChowReindex_trans]
  exact rationalChowFlatPullback_dimension_transport hW hX pf hpf (Nat.zero_add r) dpf d k z

end HodgeAtoms.Stack
