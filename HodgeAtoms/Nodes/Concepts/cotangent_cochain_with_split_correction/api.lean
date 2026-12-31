module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_cochain_with_split_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import all HodgeAtoms.Nodes.Concepts.cotangent_cochain_with_split_correction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.trace_property_shift
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds

public noncomputable section

open CategoryTheory PresheafOfModulesOfCommRing Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- If a cochain complex `K` is isomorphic in `D(R)` to a finite locally free sheaf in degree `0`
and `M` is a finite locally free `R`-module sheaf, then the derived pullback along any ringed-topos
morphism `φ : (D, K, S) ⟶ (C, J, R)` of `mappingCocone (f : K ⟶ single 0 M)` lies in `D^{≥ 0}`. -/
theorem ringedToposTotalLeftPullback_mappingCocone_isGE_zero
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {Ktop : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Ktop AddCommGrpCat.{w}] [Ktop.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf Ktop CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {K : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ}
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    (f : K ⟶ (CochainComplex.singleFunctor _ 0).obj M)
    (hK : ∃ Ω : SheafOfModules.{w} (ringCatSheaf R),
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) Ω ∧
      Nonempty (DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor _ 0).obj Ω))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
    ((Sheaf.ringedToposTotalLeftPullback R S φ).obj
      (DerivedCategory.Q.obj (CochainComplex.mappingCocone f))).IsGE 0 := by
  let L := Sheaf.ringedToposTotalLeftPullback R S φ
  obtain ⟨⟨hComm, hTri⟩, -, -⟩ := Sheaf.ringedToposTotalLeftPullback_structures R S φ
  let _ : L.CommShift ℤ := hComm
  have : L.IsTriangulated := hTri
  have hT : L.mapTriangle.obj
      (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle f)) ∈
      distTriang _ :=
    L.map_distinguished _ (DerivedCategory.mappingCocone_triangle_distinguished f)
  have hSingleGE : ∀ (N : SheafOfModules.{w} (ringCatSheaf R)),
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) N →
      (L.obj ((DerivedCategory.singleFunctor _ 0).obj N)).IsGE 0 := by
    intro N hN
    have : IsIso (ringedToposSinglePullbackComparison φ 0 N) :=
      singlePullbackIsIsoOfFiniteLocallyFree R S φ N hN
    exact DerivedCategory.TStructure.t.isGE_of_iso
      (asIso (ringedToposSinglePullbackComparison φ 0 N)).symm 0
  obtain ⟨Ω, hΩ, ⟨eK⟩⟩ := hK
  have := hSingleGE Ω hΩ
  have h2 : (L.obj (DerivedCategory.Q.obj K)).IsGE 0 :=
    DerivedCategory.TStructure.t.isGE_of_iso (L.mapIso eK.symm) 0
  have := hSingleGE M hM
  have h3_0 : (L.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj M))).IsGE 0 :=
    DerivedCategory.TStructure.t.isGE_of_iso
      (L.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M)) 0
  have := h3_0
  have h3 : (L.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj M))).IsGE
      ((0 : ℤ) - 1) :=
    DerivedCategory.TStructure.t.isGE_of_ge _ ((0 : ℤ) - 1) 0 (by omega)
  exact DerivedCategory.TStructure.t.isGE₁
    (L.mapTriangle.obj
      (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle f)))
    hT 0 h2 h3

/-- Derived pullback of `cotangentCochainWithSplitCorrection` lies in `D^{≥ 0}` whenever the
degree-zero augmentation of `cotangentCochainComplexOfSheafMap a` is a quasi-isomorphism onto a
finite locally free differential sheaf and the split-correction sheaf `M` is finite locally free. -/
theorem cotangentCochainWithSplitCorrection_pullback_isGE_zero
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {Ktop : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Ktop AddCommGrpCat.{w}] [Ktop.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B R : Sheaf J CommRingCat.{w}} {S : Sheaf Ktop CommRingCat.{w}}
    (a : A ⟶ B) (i j : B ⟶ R) (r : R ⟶ B)
    (hi : i ≫ r = 𝟙 B) (hj : j ≫ r = 𝟙 B) (ha : a ≫ i = a ≫ j)
    (φ : Sheaf.RingedToposMorphism B S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (hAug : IsIso (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique a).choose))
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf B) (sheafDifferentialPair a).1)
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf B)
      ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
        (PresheafCotangent.augmentedModule
          (Over.mk (Under.homMk r.hom (congrArg (fun k : B ⟶ B => k.hom) hi) :
            Under.mk i.hom ⟶ Under.mk (𝟙 B.obj)))))) :
    ((Sheaf.ringedToposTotalLeftPullback B S φ).obj
      (DerivedCategory.Q.obj (cotangentCochainWithSplitCorrection a i j r hi hj ha))).IsGE 0 := by
  unfold cotangentCochainWithSplitCorrection
  dsimp only
  have := hAug
  refine ringedToposTotalLeftPullback_mappingCocone_isGE_zero B S φ _ ?_ hM
  refine ⟨(sheafDifferentialPair a).1, hΩ,
    ⟨asIso (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique a).choose) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (sheafDifferentialPair a).1).symm⟩⟩

/-- If a cochain complex `K` is isomorphic in `D(R)` to a flat sheaf in degree `0` and `M` is a
flat `R`-module sheaf, then the derived pullback along any ringed-topos morphism
`φ : (D, K, S) ⟶ (C, J, R)` of `mappingCocone (f : K ⟶ single 0 M)` lies in `D^{≥ 0}`. -/
theorem ringedToposTotalLeftPullback_mappingCocone_isGE_zero_of_flat
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {Ktop : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Ktop AddCommGrpCat.{w}] [Ktop.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf Ktop CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {K : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ}
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    (f : K ⟶ (CochainComplex.singleFunctor _ 0).obj M)
    (hK : ∃ Ω : SheafOfModules.{w} (ringCatSheaf R),
      _root_.Flat.{w} R Ω ∧
      Nonempty (DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor _ 0).obj Ω))
    (hM : _root_.Flat.{w} R M) :
    ((Sheaf.ringedToposTotalLeftPullback R S φ).obj
      (DerivedCategory.Q.obj (CochainComplex.mappingCocone f))).IsGE 0 := by
  let L := Sheaf.ringedToposTotalLeftPullback R S φ
  obtain ⟨⟨hComm, hTri⟩, -, -⟩ := Sheaf.ringedToposTotalLeftPullback_structures R S φ
  let _ : L.CommShift ℤ := hComm
  have : L.IsTriangulated := hTri
  have hT : L.mapTriangle.obj
      (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle f)) ∈
      distTriang _ :=
    L.map_distinguished _ (DerivedCategory.mappingCocone_triangle_distinguished f)
  have hSingleGE : ∀ (N : SheafOfModules.{w} (ringCatSheaf R)),
      _root_.Flat.{w} R N →
      (L.obj ((DerivedCategory.singleFunctor _ 0).obj N)).IsGE 0 := by
    intro N hN
    have : IsIso (ringedToposSinglePullbackComparison φ 0 N) :=
      singlePullbackIsIsoOfFlat R S φ N hN 0
    exact DerivedCategory.TStructure.t.isGE_of_iso
      (asIso (ringedToposSinglePullbackComparison φ 0 N)).symm 0
  obtain ⟨Ω, hΩ, ⟨eK⟩⟩ := hK
  have := hSingleGE Ω hΩ
  have h2 : (L.obj (DerivedCategory.Q.obj K)).IsGE 0 :=
    DerivedCategory.TStructure.t.isGE_of_iso (L.mapIso eK.symm) 0
  have := hSingleGE M hM
  have h3_0 : (L.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj M))).IsGE 0 :=
    DerivedCategory.TStructure.t.isGE_of_iso
      (L.mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M)) 0
  have := h3_0
  have h3 : (L.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor _ 0).obj M))).IsGE
      ((0 : ℤ) - 1) :=
    DerivedCategory.TStructure.t.isGE_of_ge _ ((0 : ℤ) - 1) 0 (by omega)
  exact DerivedCategory.TStructure.t.isGE₁
    (L.mapTriangle.obj
      (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle f)))
    hT 0 h2 h3

/-- Derived pullback of `cotangentCochainWithSplitCorrection` lies in `D^{≥ 0}` whenever the
degree-zero augmentation of `cotangentCochainComplexOfSheafMap a` is a quasi-isomorphism onto a
flat differential sheaf and the split-correction sheaf `M` is flat. -/
theorem cotangentCochainWithSplitCorrection_pullback_isGE_zero_of_flat
    {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {Ktop : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [Ktop.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify Ktop AddCommGrpCat.{w}] [Ktop.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B R : Sheaf J CommRingCat.{w}} {S : Sheaf Ktop CommRingCat.{w}}
    (a : A ⟶ B) (i j : B ⟶ R) (r : R ⟶ B)
    (hi : i ≫ r = 𝟙 B) (hj : j ≫ r = 𝟙 B) (ha : a ≫ i = a ≫ j)
    (φ : Sheaf.RingedToposMorphism B S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (hAug : IsIso (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique a).choose))
    (hΩ : _root_.Flat.{w} B (sheafDifferentialPair a).1)
    (hM : _root_.Flat.{w} B
      ((PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
        (PresheafCotangent.augmentedModule
          (Over.mk (Under.homMk r.hom (congrArg (fun k : B ⟶ B => k.hom) hi) :
            Under.mk i.hom ⟶ Under.mk (𝟙 B.obj)))))) :
    ((Sheaf.ringedToposTotalLeftPullback B S φ).obj
      (DerivedCategory.Q.obj (cotangentCochainWithSplitCorrection a i j r hi hj ha))).IsGE 0 := by
  unfold cotangentCochainWithSplitCorrection
  dsimp only
  have := hAug
  refine ringedToposTotalLeftPullback_mappingCocone_isGE_zero_of_flat B S φ _ ?_ hM
  refine ⟨(sheafDifferentialPair a).1, hΩ,
    ⟨asIso (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique a).choose) ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (sheafDifferentialPair a).1).symm⟩⟩

end HodgeAtoms.Stack
