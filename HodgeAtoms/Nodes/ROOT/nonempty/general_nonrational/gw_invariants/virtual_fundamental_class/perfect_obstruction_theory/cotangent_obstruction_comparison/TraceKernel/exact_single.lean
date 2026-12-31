module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.singlePullbackComparison_homology_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat

public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- If pullback of modules along a morphism of ringed topoi preserves finite limits and finite
colimits, then for every degree `i` the comparison from the total left derived pullback of a
module placed in degree `i` to its ordinary pullback placed in degree `i` is an isomorphism. -/
theorem singlePullbackComparison_exact_degree
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (φ : Sheaf.RingedToposMorphism R S)
    [PreservesFiniteLimits (Sheaf.modulePullback R S φ)]
    [PreservesFiniteColimits (Sheaf.modulePullback R S φ)]
    (i : ℤ) (M : SheafOfModules.{w} (ringCatSheaf R)) :
    IsIso (ringedToposSinglePullbackComparison φ i M) := by
  rw [DerivedCategory.isIso_iff]
  intro n
  by_cases hn : n = i
  · subst hn
    exact singlePullbackComparison_homology_isIso φ n M
  have hadd : (Sheaf.modulePullback R S φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  have hsource : IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((Sheaf.ringedToposTotalLeftPullback R S φ).obj
        ((DerivedCategory.singleFunctor _ i).obj M))) := by
    obtain ⟨e, -⟩ := (Sheaf.ringedToposTotalLeftPullback_structures R S φ).2.2.choose_spec
      ((CochainComplex.singleFunctor _ i).obj M) n
    have hz : IsZero (((CochainComplex.singleFunctor
        (SheafOfModules.{w} (ringCatSheaf R)) i).obj M).homology n) :=
      ShortComplex.isZero_homology_of_isZero_X₂ _
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) i M n hn)
    exact (((Sheaf.modulePullback R S φ).map_isZero hz).of_iso e).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso
        ((Sheaf.ringedToposTotalLeftPullback R S φ).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ i).app M)))
  have htarget : IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((DerivedCategory.singleFunctor _ i).obj ((Sheaf.modulePullback R S φ).obj M))) :=
    (ShortComplex.isZero_homology_of_isZero_X₂ _
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) i
        ((Sheaf.modulePullback R S φ).obj M) n hn)).of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ i).app ((Sheaf.modulePullback R S φ).obj M)) ≪≫
        (DerivedCategory.homologyFunctorFactors _ n).app _)
  exact ⟨0, hsource.eq_of_src _ _, htarget.eq_of_src _ _⟩

end HodgeAtoms.Stack
