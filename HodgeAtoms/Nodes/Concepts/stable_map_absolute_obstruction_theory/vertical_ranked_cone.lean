module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_scheme_rank
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_stabilize_ranks
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.rank_partition
import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank

public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_mixed_ranks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
public section

namespace HodgeAtoms.Stack
open CategoryTheory Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- The stabilized mixed relative theory carries a Behrend-Fantechi cone
witness whose alternating rank is the source alternating rank minus the
base dimension, compatibly with the obstruction morphism after change of
cotangent presentation. -/
theorem verticalRankedCone
    {M : StackOver (Spec (CommRingCat.of ℂ))} {B : Scheme.{0}} {d : ℤ}
    (b : B ⟶ Spec (CommRingCat.of ℂ)) [Smooth b]
    (hsm : SmoothAlgebraicStackOfDimension ⟨schemeStack B, schemeStackMap b⟩ d)
    (g : StackInGroupoids.Hom M.X (schemeStack B))
    (hM : IsSeparatedDMFiniteType M) (hB : IsDeligneMumford (schemeStack B))
    (hS : IsDeligneMumford (schemeStack (Spec (CommRingCat.of ℂ))))
    {C : StackInGroupoids.{0}} {hC : IsAlgebraicStack C}
    {D : StackOver (Spec (CommRingCat.of ℂ))} {c : ℤ} (hD : SmoothAlgebraicStackOfDimension D c)
    {p : StackInGroupoids.Hom M.X C} (q : StackOver.Hom M D)
    (E : RelativePerfectObstructionTheory p hM.1 hC)
    (F : RelativePerfectObstructionTheory (X := M.X) (Y := D.X) q.left hM.1 hD.1)
    {r₁ r₀ : ℕ} (hr : E.HasRanks r₁ r₀)
    (K : DerivedCategory (DifferentialStackModules M.X))
    (iK : K ≅ (dmStackDerivedPullback g hB hM.1).obj
      (dmEtaleCotangentComplex (schemeStackMap b) hB hS))
    (a : K ⟶ DerivedCategory.Q.obj E.resolution)
    (u : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj F.resolution)
    (w : DerivedCategory.Q.obj F.resolution ⟶ K⟦(1 : ℤ)⟧)
    (ht : Triangle.mk a u w ∈ distTriang _) :
    ∃ (F' : RelativePerfectObstructionTheory (X := M.X) (Y := D.X) q.left hM.1 hD.1) (s₁ s₀ : ℕ)
      (e : DerivedCategory.Q.obj F'.resolution ≅ DerivedCategory.Q.obj F.resolution)
      (W : BehrendFantechiConeWitness hM hD q F' s₁ s₀),
      (s₀ : ℤ) - s₁ = (r₀ : ℤ) - r₁ - d ∧
      e.hom ≫ F.morphism = F'.morphism ≫
        (dmCotangentIdentitySquareIso hM.1 hD.1 q.left F'.presentation F.presentation).hom := by
  obtain ⟨F', s₁, s₀, e, marked, hranks, hdim, hmarked⟩ :=
    verticalMixedRanks b hsm g hM hB hS E F hr K iK a u w ht
  obtain ⟨W⟩ := relativeBehrendFantechiConePresentation hM hD q F'
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hM hD q F' hranks)
  refine ⟨F', s₁, s₀, e, W, hdim, ?_⟩
  have key : ∀ (P Q : RelativeDmCotangentPresentation q.left) (h : P = Q),
      eqToHom (congrArg (fun P : RelativeDmCotangentPresentation q.left =>
        P.cotangentObject hM.1 hD.1) h) =
        (dmCotangentIdentitySquareIso hM.1 hD.1 q.left P Q).hom := by
    intro P Q h
    cases h
    rw [dmCotangentIdentitySquareIso_self]
    simp
  rw [← hmarked, key F'.presentation F.presentation marked]

end HodgeAtoms.Stack
