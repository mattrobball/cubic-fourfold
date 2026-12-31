module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_cover_compose_finite_surjective_morphism
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_normal_cover_of_normal_source
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Composing a finite surjective scheme cover with a finite surjective scheme morphism
and selecting the dominating integral component gives a cover with integral normal source. -/
@[blueprint "finite_surjective_cover_compose_finite_morphism"]
theorem finiteSurjectiveCover_compose_finiteMorphism
    {K : Type u} [Field K]
    (S : StackOver (Spec (CommRingCat.of K)))
    (SWhole : IntegralSubstack.IntegralClosedSubstack S)
    (hWhole : SWhole.W.objects.prop = ⊤)
    (Z : Over (Spec (CommRingCat.of K)))
    (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) S)
    (hCover : IsFiniteSurjectiveSchemeCoverDMStack S Z p)
    (N : Over (Spec (CommRingCat.of K)))
    (ν : N.left ⟶ Z.left)
    (hNorm : IsNormalScheme N.left)
    (hSepN : IsSeparated N.hom)
    (hLFTN : LocallyOfFiniteType N.hom)
    (hQCN : QuasiCompact N.hom)
    (hFin : IsFinite ν)
    (hSurj : Function.Surjective (fun x : N.left => ν x))
    (hCompat : N.hom = ν ≫ Z.hom) :
    ∃ (Z' : Over (Spec (CommRingCat.of K)))
      (p' : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z'.hom))) S),
      IsIntegral Z'.left ∧
      IsNormalScheme Z'.left ∧
      IsFiniteSurjectiveSchemeCoverDMStack S Z' p' := by
  classical
  let q : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom)))
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) :=
    StackOver.Hom.mk'
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ν))
      (by
        intro T x
        change (x.down.as ≫ ν) ≫ Z.hom = x.down.as ≫ N.hom
        rw [hCompat]
        exact Category.assoc _ _ _)
  let pN : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) S :=
    Over.homMk (q.left ≫ p.left) (by simp only [Category.assoc, Over.w])
  have hCoverN : IsFiniteSurjectiveSchemeCoverDMStack S N pN := by
    simpa [pN, q] using
      finiteCover_composeFiniteSurjectiveMorphism S Z p hCover N ν hSepN hLFTN hQCN hFin hSurj hCompat
  have hNoeth : IsNoetherian N.left := by
    have := hLFTN
    have := hQCN
    have : IsLocallyNoetherian N.left := LocallyOfFiniteType.isLocallyNoetherian N.hom
    have : CompactSpace N.left := QuasiCompact.compactSpace_of_compactSpace N.hom
    exact {}
  let : TopologicalSpace (dmFiniteTypeProperStacks.points SWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology SWhole.W.toStack
  let : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
    dmFiniteTypeProperStacks.pointsTopology S.X
  let : IrreducibleSpace (dmFiniteTypeProperStacks.points SWhole.W.toStack) :=
    SWhole.irreducible
  have hS : IrreducibleSpace (dmFiniteTypeProperStacks.points S.X) :=
    Function.Surjective.irreducibleSpace SWhole.W.pointsMap_embedding.continuous
      (SWhole.W.pointsMap_surjective_of_objects_top hWhole)
  exact finiteNormalCoverOfNormalSource S hS N pN hCoverN hNorm hNoeth

end HodgeAtoms.Stack
