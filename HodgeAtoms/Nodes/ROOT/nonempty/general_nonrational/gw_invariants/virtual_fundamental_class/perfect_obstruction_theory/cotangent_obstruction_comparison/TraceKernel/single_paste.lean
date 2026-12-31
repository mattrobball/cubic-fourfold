module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp.api

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

set_option backward.isDefEq.respectTransparency false in
/-- Comparing a single complex through a factorisation recovers the direct
comparison after transporting along the ordinary pullback isomorphisms. -/
theorem traceKernel_single_paste
    {C D B : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    (p : RingedToposMorphism R T) (σ : RingedToposMorphism.Iso p (f.comp g))
    (n : ℤ) (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let e := (modulePullbackTwoIso σ).app M ≪≫ (modulePullbackCompIso f g).app M
    (ringedToposPastedPullbackComp f g p σ).inv.app ((DerivedCategory.singleFunctor _ n).obj M) ≫
      (ringedToposTotalLeftPullback S T g).map (ringedToposSinglePullbackComparison f n M) ≫
      ringedToposSinglePullbackComparison g n ((modulePullback R S f).obj M) ≫
      (DerivedCategory.singleFunctor _ n).map e.inv =
    ringedToposSinglePullbackComparison p n M := by
  intro e
  letI := (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  letI := (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  letI := (modulePullback_preserves_kflat_and_quasi_iso S T g).choose
  letI := (modulePullback_preserves_kflat_and_quasi_iso S T g).choose_spec.2
  letI := (modulePullback_preserves_kflat_and_quasi_iso R T (f.comp g)).choose
  letI := (modulePullback_preserves_kflat_and_quasi_iso R T (f.comp g)).choose_spec.2
  letI := (modulePullback_preserves_kflat_and_quasi_iso R T p).choose
  letI := (modulePullback_preserves_kflat_and_quasi_iso R T p).choose_spec.2
  rw [ringedToposPastedPullbackComp_inv, NatTrans.comp_app, Category.assoc,
    ← ringedToposSinglePullbackComparison_comp f g n M e.inv,
    ringedToposSinglePullbackComparison_two σ]
  rw [← Category.assoc, ← Iso.app_hom, ← Iso.app_hom, ← Iso.trans_hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end HodgeAtoms.Stack
