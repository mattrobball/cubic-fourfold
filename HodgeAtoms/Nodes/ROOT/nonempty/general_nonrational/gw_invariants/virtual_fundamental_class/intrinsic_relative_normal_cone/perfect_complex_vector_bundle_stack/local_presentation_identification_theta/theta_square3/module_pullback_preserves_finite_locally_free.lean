module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_has_finite_local_bases
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullbackPreservesFiniteLocalGenerators

public noncomputable section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

universe w

namespace HodgeAtoms

/-- Module pullback along a morphism of ringed topoi preserves finite local freeness of
sheaves of modules, in the universe of the sites. -/
theorem modulePullback_preserves_isFiniteLocallyFree
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T)
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf T)
      ((Sheaf.modulePullback R T v).obj M) := by
  haveI : ∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w} :=
    fun X => inferInstance
  haveI : ∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w} :=
    fun X => inferInstance
  haveI : ∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w} :=
    fun X => inferInstance
  haveI : ∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w} :=
    fun X => inferInstance
  haveI : HasSheafify J AddCommGrpCat.{w} := inferInstance
  haveI : HasSheafify K AddCommGrpCat.{w} := inferInstance
  haveI : HasSheafify J (Type w) := inferInstance
  haveI : HasSheafify K (Type w) := inferInstance
  haveI : ∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w} :=
    fun X => inferInstance
  haveI : ∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{w} :=
    fun X => inferInstance
  obtain ⟨q, hq, hqf⟩ := HodgeAtoms.exists_finite_local_bases R M hM
  haveI : q.IsLocallyFreeData := hq
  haveI : q.IsFiniteType := hqf
  obtain ⟨q', hq', hfin'⟩ :=
    HodgeAtoms.Stack.modulePullbackPreservesFiniteLocalGenerators R T v q hq
      (fun i => (SheafOfModules.LocalGeneratorsData.IsFiniteType.isFiniteType
        (p := q) i).finite)
  haveI : q'.IsLocallyFreeData := hq'
  haveI : q'.IsFiniteType := ⟨fun i => ⟨hfin' i⟩⟩
  exact ⟨q'.isLocallyFree, q'.isFinitePresentation⟩

end HodgeAtoms
