module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_descent_low_degree
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.low_tower

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_total.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.first_low.api

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Sheaf Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Pull the Cartesian comparison through the first arrow of transitivity. -/
theorem bigJFixed_tower_first
    {W X A C D : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hX : IsDeligneMumford X)
    (hA : IsAlgebraicStack A) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {p : St X ⟶ St A} {u : St D ⟶ St A} {c : St C ⟶ St X} {h : St C ⟶ St D}
    {η : c ≫ p ≅ h ≫ u}
    (hc : IsTwoCartesianWithCell p u c h η) (g : St W ⟶ St C)
    (P : RelativeDmCotangentPresentation p)
    (G : RelativeDmCotangentPresentation g) (L : RelativeDmCotangentPresentation (g ≫ h))
    (T : StackCotangentTransitivityForComposite g h hW hC hD G L)
    (hv : _)
    (H : RelativeDmCotangentPresentationMap P
      (RelativeDmCotangentPresentation.mk (f := h) L.base G.base
        T.chartComparison.baseMap T.chartComparison.baseComm hv) c u η) :
    let e := (α_ g c p) ≪≫ Bicategory.whiskerLeftIso g η ≪≫ (α_ g h u).symm
    let α := (RelativeDmCotangentDescent hX hW hA hD p (g ≫ h) (g ≫ c) u e P L).val
    ∃ i : (dmStackDerivedPullback (g ≫ c) hX hW).obj (P.cotangentObject hX hA) ⟶ T.pullback, i ≫ T.first = α ∧
      IsIso ((homologyFunctor _ 0).map i) ∧ Epi ((homologyFunctor _ (-1)).map i) := by
  refine bigJFixed_first_low hW hC hD G L T
    (U := (dmStackDerivedPullback (g ≫ c) hX hW).obj (P.cotangentObject hX hA))
    (RelativeDmCotangentDescent hX hW hA hD p (g ≫ h) (g ≫ c) u
      ((α_ g c p) ≪≫ Bicategory.whiskerLeftIso g η ≪≫ (α_ g h u).symm) P L).val ?_
  have htotal := bigJFixed_middle_total hW hX hA hC hD hc g P G L T hv H
  dsimp only [CategoryStruct.comp, Bicategory.toCategoryStruct, Bicategory.homCategory,
    Pseudofunctor.StrongTrans.instBicategory, Pseudofunctor.StrongTrans.categoryStruct] at htotal ⊢
  exact htotal

end HodgeAtoms
