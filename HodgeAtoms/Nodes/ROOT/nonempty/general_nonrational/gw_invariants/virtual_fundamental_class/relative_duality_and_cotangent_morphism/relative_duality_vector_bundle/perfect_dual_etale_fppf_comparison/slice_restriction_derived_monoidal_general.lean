module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_restriction_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_kflat_public.modulePullback_preserves_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_quasi_isomorphisms_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal
public import StacksFrontier.Homology.MapHomologicalComplexMonoidal
public import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedMonoidalStructure
public import StacksFrontier.CategoryTheory.Sites.Modules.SliceRestrictionColimits
public import StacksFrontier.Homology.DerivedCategory.ZeroDifferentialCoproduct
import Mathlib.Algebra.Homology.Localization

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace HodgeAtoms

attribute [local instance] derived_monoidal_structure flatCochainLocalization

universe u w w'

/-- Restriction of sheaves of modules to a slice preserves flatness of modules and
flatness and K-flatness of cochain complexes, via its identification with module
pullback along the slice projection ringed morphism. -/
theorem sliceRestriction_preserves_flatKFlat
    {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} (V : D)
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u}) :
    let F : SheafOfModules.{u} (ringCatSheaf T) ⥤
          SheafOfModules.{u} (ringCatSheaf (T.over V)) :=
        SheafOfModules.overFunctor (ringCatSheaf T) V
    letI : F.Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    (∀ M : SheafOfModules.{u} (ringCatSheaf T),
      Flat T M → Flat (T.over V) (F.obj M)) ∧
    ∀ P : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ,
      (∀ n, Flat T (P.X n)) → P.IsKFlat →
      CochainComplex.IsKFlat
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := by
  intro F
  letI : F.Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
  haveI : (SheafOfModules.overFunctor (ringCatSheaf T) V).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
  let hex := HodgeAtoms.Stack.sliceProjectionRingedMorphism T V
  let r := Classical.choose hex
  let hex1 := Classical.choose_spec hex
  let hex2 := Classical.choose_spec hex1
  let hiso := (Classical.choose_spec hex2).2.2
  let isoPull : Sheaf.modulePullback T (T.over V) r ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V :=
    Classical.choice hiso
  refine ⟨fun M hM => ?_, fun P hPflat hPk => ?_⟩
  · let α : ringCatSheaf ((Sheaf.ringedInverseImage r.geometric).obj T) ⟶
        ((𝟭 (Over V)).sheafPushforwardContinuous RingCat.{u} (K.over V) (K.over V)).obj
          (ringCatSheaf (T.over V)) :=
      (sheafCompose (K.over V) (forget₂ CommRingCat RingCat.{u})).map r.structureMap ≫
        (Functor.sheafPushforwardContinuousId RingCat.{u} (K.over V)).inv.app
          (ringCatSheaf (T.over V))
    haveI : (PresheafOfModules.pushforward.{u} (F := 𝟭 (Over V)) α.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 (Over V)) α.hom)
    haveI : (SheafOfModules.pushforward.{u} (F := 𝟭 (Over V)) (J := K.over V)
        (K := K.over V) α).IsRightAdjoint :=
      (SheafOfModules.PullbackConstruction.adjunction.{u} (F := 𝟭 (Over V)) (J := K.over V)
        (K := K.over V) α).isRightAdjoint
    have h1 := (CategoryTheory.Sheaf.modulePullback_preserves_flat T (T.over V) r).1 M hM
    exact CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms.of_iso
      (P := CategoryTheory.exactFunctor (SheafOfModules.{u} (ringCatSheaf (T.over V)))
        (SheafOfModules.{u} (ringCatSheaf (T.over V))))
      ((MonoidalCategory.curriedTensor
        (SheafOfModules.{u} (ringCatSheaf (T.over V)))).mapIso (isoPull.app M)) h1
  · let α : ringCatSheaf ((Sheaf.ringedInverseImage r.geometric).obj T) ⟶
        ((𝟭 (Over V)).sheafPushforwardContinuous RingCat.{u} (K.over V) (K.over V)).obj
          (ringCatSheaf (T.over V)) :=
      (sheafCompose (K.over V) (forget₂ CommRingCat RingCat.{u})).map r.structureMap ≫
        (Functor.sheafPushforwardContinuousId RingCat.{u} (K.over V)).inv.app
          (ringCatSheaf (T.over V))
    haveI : (PresheafOfModules.pushforward.{u} (F := 𝟭 (Over V)) α.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 (Over V)) α.hom)
    haveI : (SheafOfModules.pushforward.{u} (F := 𝟭 (Over V)) (J := K.over V)
        (K := K.over V) α).IsRightAdjoint :=
      (SheafOfModules.PullbackConstruction.adjunction.{u} (F := 𝟭 (Over V)) (J := K.over V)
        (K := K.over V) α).isRightAdjoint
    haveI : (Sheaf.modulePullback T (T.over V) r).Additive := by
      have hInv : (Sheaf.moduleInverseImage r.geometric T).Additive :=
        preservesFiniteColimits_le_additiveFunctor _ _ _
          (CategoryTheory.Sheaf.moduleInverseImage_exact r.geometric T).2
      have hPull : (SheafOfModules.pullback (F := 𝟭 (Over V)) (J := K.over V)
          (K := K.over V) α).Additive :=
        preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
      have hInv := hInv
      have hPull := hPull
      change ((Sheaf.moduleInverseImage r.geometric T) ⋙
        SheafOfModules.pullback (F := 𝟭 (Over V)) (J := K.over V) (K := K.over V)
          α).Additive
      infer_instance
    haveI h1 : CochainComplex.IsKFlat
        (((Sheaf.modulePullback T (T.over V) r).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) :=
      CategoryTheory.Sheaf.modulePullback_preserves_kflat T (T.over V) r P hPflat hPk
    exact CochainComplex.isKFlat_of_iso ((NatIso.mapHomologicalComplex isoPull
      (ComplexShape.up ℤ)).app P)

/-- The canonical strong monoidal structure on derived restriction to a slice, packaged with
the fact that the comparison isomorphism `e` used to build it is monoidal for suitable strong
monoidal structures on the two flat K-flat localization functors. -/
private noncomputable def sliceRestrictionDerivedMonoidalCanonicalData
    {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} (V : D)
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf T))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (T.over V)))] :
    let A := SheafOfModules.{u} (ringCatSheaf T)
    let B := SheafOfModules.{u} (ringCatSheaf (T.over V))
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    let i3 : HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf T).over V)) :=
      inferInstanceAs (HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (T.over V))))
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
      derived_monoidal_structure (T.over V)
    let i5 := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    let i6 := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    let hpres := sliceRestriction_preserves_flatKFlat V T
    let F : SheafOfModules.{u} (ringCatSheaf T) ⥤
          SheafOfModules.{u} (ringCatSheaf (T.over V)) :=
        SheafOfModules.overFunctor (ringCatSheaf T) V
    let i7 : Limits.PreservesFiniteLimits F :=
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    let i8 : Limits.PreservesFiniteColimits F :=
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    let i9 : F.Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    let i10 : Limits.PreservesColimitsOfSize.{u, u} F :=
      Stacks.SheafOfModules.preservesColimits_overFunctor_of_small (ringCatSheaf T) V
    let i11 : ∀ n : ℤ, Limits.PreservesColimitsOfShape
        (Discrete ↑((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n})) F :=
      fun n => Stacks.CategoryTheory.Limits.preservesColimitsOfShape_discrete_shrink F _
    let i12 : F.Monoidal := SheafOfModules.overFunctorMonoidal T V
    let PA : ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf T))
        (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat T (X.as.X n)
    let qA : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ ⥤
        HomotopyCategory (SheafOfModules.{u} (ringCatSheaf T)) (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient _ _
    let PcA := PA.inverseImage qA
    let qpA : PcA.FullSubcategory ⥤ PA.FullSubcategory :=
      PA.lift (PcA.ι ⋙ qA) (fun X => X.property)
    let LhA := PA.ι ⋙ DerivedCategory.Qh
    let LA := qpA ⋙ LhA
    let WA := (HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf T))
      (ComplexShape.up ℤ)).inverseImage PcA.ι
    let PB : ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf (T.over V)))
        (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat (T.over V) (X.as.X n)
    let qB : CochainComplex (SheafOfModules.{u} (ringCatSheaf (T.over V))) ℤ ⥤
        HomotopyCategory (SheafOfModules.{u} (ringCatSheaf (T.over V))) (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient _ _
    let PcB := PB.inverseImage qB
    let qpB : PcB.FullSubcategory ⥤ PB.FullSubcategory :=
      PB.lift (PcB.ι ⋙ qB) (fun X => X.property)
    let LhB := PB.ι ⋙ DerivedCategory.Qh
    let LB := qpB ⋙ LhB
    let WB := (HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf (T.over V)))
      (ComplexShape.up ℤ)).inverseImage PcB.ι
    let i13 : PcA.IsMonoidal := private_decl% (flat_kflat_monoidal_closure T)
    let i14 : PcB.IsMonoidal := private_decl% (flat_kflat_monoidal_closure (T.over V))
    let i15 : WA.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal T)
    let i16 : WB.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal (T.over V))
    let Fpc : PcA.FullSubcategory ⥤ PcB.FullSubcategory :=
      PcB.lift (PcA.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
        (fun X => ⟨hpres.2 X.obj X.property.2 X.property.1,
          fun n => hpres.1 _ (X.property.2 n)⟩)
    let i17 : PcA.ι.Monoidal := PcA.monoidalι
    let i18 : (F.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal := inferInstance
    let i19 : Fpc.Monoidal := Stacks.CategoryTheory.ObjectProperty.liftMonoidal PcB _ _
    let e : LA ⋙ F.mapDerivedCategory ≅ Fpc ⋙ LB :=
      (Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft PcA.ι (DerivedCategory.quotientCompQhIso _))
          F.mapDerivedCategory) ≪≫
        (Functor.isoWhiskerLeft PcA.ι F.mapDerivedCategoryFactors) ≪≫
        (Functor.isoWhiskerLeft (PcA.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
          (DerivedCategory.quotientCompQhIso _)).symm
    { m : (SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory.Monoidal //
      letI := m
      letI : LA.Monoidal := SchemeFlatCochain.localizationMonoidal T
      letI : LB.Monoidal := SchemeFlatCochain.localizationMonoidal (T.over V)
      e.hom.IsMonoidal } := by
  intro A B i3 i5 i6 hpres F i7 i8 i9 i10 i11 i12 PA qA PcA qpA LhA LA WA PB qB PcB qpB
    LhB LB WB i13 i14 i15 i16 Fpc i17 i18 i19 e
  let _ : LA.Monoidal := SchemeFlatCochain.localizationMonoidal T
  let _ : LB.Monoidal := SchemeFlatCochain.localizationMonoidal (T.over V)
  let _ : (Fpc ⋙ LB).Monoidal := inferInstance
  let _ : Localization.Lifting LA WA (Fpc ⋙ LB) F.mapDerivedCategory := ⟨e⟩
  refine ⟨Localization.Monoidal.functorMonoidalOfComp LA WA F.mapDerivedCategory (Fpc ⋙ LB), ?_⟩
  exact Localization.Monoidal.lifting_isMonoidal LA WA F.mapDerivedCategory (Fpc ⋙ LB)

/-- The canonical strong monoidal structure on the derived restriction functor to a
slice, at any choice of the two derived-category models: the termwise strong monoidal
restriction of sheaves of modules descended along the flat K-flat cochain localization. -/
noncomputable def sliceRestrictionDerivedMonoidalCanonical
    {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} (V : D)
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf T))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (T.over V)))] :
    let A := SheafOfModules.{u} (ringCatSheaf T)
    let B := SheafOfModules.{u} (ringCatSheaf (T.over V))
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI : HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf T).over V)) :=
      inferInstanceAs (HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (T.over V))))
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
      derived_monoidal_structure (T.over V)
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    ((SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory.Monoidal) := by
  exact (sliceRestrictionDerivedMonoidalCanonicalData V T).1

/-- The canonical comparison from the flat K-flat localization followed by derived
restriction to termwise restriction followed by localization, as used in
`sliceRestrictionDerivedMonoidalCanonical`, is monoidal for the canonical strong monoidal
structure on derived restriction, for suitable strong monoidal structures on the two fixed
localization functors (the ones used in the canonical construction). -/
theorem sliceRestrictionDerivedComparison_isMonoidal
    {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} (V : D)
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf T))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (T.over V)))] :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI : HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf T).over V)) :=
      inferInstanceAs (HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (T.over V))))
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
      derived_monoidal_structure (T.over V)
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    letI : (SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory.Monoidal :=
      sliceRestrictionDerivedMonoidalCanonical V T
    let hpres := sliceRestriction_preserves_flatKFlat V T
    let F : SheafOfModules.{u} (ringCatSheaf T) ⥤
          SheafOfModules.{u} (ringCatSheaf (T.over V)) :=
        SheafOfModules.overFunctor (ringCatSheaf T) V
    letI : Limits.PreservesFiniteLimits F :=
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    letI : Limits.PreservesFiniteColimits F :=
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    letI : F.Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    letI : Limits.PreservesColimitsOfSize.{u, u} F :=
      Stacks.SheafOfModules.preservesColimits_overFunctor_of_small (ringCatSheaf T) V
    letI : ∀ n : ℤ, Limits.PreservesColimitsOfShape
        (Discrete ↑((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n})) F :=
      fun n => Stacks.CategoryTheory.Limits.preservesColimitsOfShape_discrete_shrink F _
    letI : F.Monoidal := SheafOfModules.overFunctorMonoidal T V
    let PA : ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf T))
        (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat T (X.as.X n)
    let qA : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ ⥤
        HomotopyCategory (SheafOfModules.{u} (ringCatSheaf T)) (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient _ _
    let PcA := PA.inverseImage qA
    let qpA : PcA.FullSubcategory ⥤ PA.FullSubcategory :=
      PA.lift (PcA.ι ⋙ qA) (fun X => X.property)
    let LhA := PA.ι ⋙ DerivedCategory.Qh
    let LA := qpA ⋙ LhA
    let WA := (HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf T))
      (ComplexShape.up ℤ)).inverseImage PcA.ι
    let PB : ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf (T.over V)))
        (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat (T.over V) (X.as.X n)
    let qB : CochainComplex (SheafOfModules.{u} (ringCatSheaf (T.over V))) ℤ ⥤
        HomotopyCategory (SheafOfModules.{u} (ringCatSheaf (T.over V))) (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient _ _
    let PcB := PB.inverseImage qB
    let qpB : PcB.FullSubcategory ⥤ PB.FullSubcategory :=
      PB.lift (PcB.ι ⋙ qB) (fun X => X.property)
    let LhB := PB.ι ⋙ DerivedCategory.Qh
    let LB := qpB ⋙ LhB
    let WB := (HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf (T.over V)))
      (ComplexShape.up ℤ)).inverseImage PcB.ι
    letI : PcA.IsMonoidal := private_decl% (flat_kflat_monoidal_closure T)
    letI : PcB.IsMonoidal := private_decl% (flat_kflat_monoidal_closure (T.over V))
    letI : WA.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal T)
    letI : WB.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal (T.over V))
    let Fpc : PcA.FullSubcategory ⥤ PcB.FullSubcategory :=
      PcB.lift (PcA.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
        (fun X => ⟨hpres.2 X.obj X.property.2 X.property.1,
          fun n => hpres.1 _ (X.property.2 n)⟩)
    letI : PcA.ι.Monoidal := PcA.monoidalι
    letI : (F.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal := inferInstance
    letI : Fpc.Monoidal := Stacks.CategoryTheory.ObjectProperty.liftMonoidal PcB _ _
    let e : LA ⋙ F.mapDerivedCategory ≅ Fpc ⋙ LB :=
      (Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft PcA.ι (DerivedCategory.quotientCompQhIso _))
          F.mapDerivedCategory) ≪≫
        (Functor.isoWhiskerLeft PcA.ι F.mapDerivedCategoryFactors) ≪≫
        (Functor.isoWhiskerLeft (PcA.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
          (DerivedCategory.quotientCompQhIso _)).symm
    ∃ (mA : LA.Monoidal) (mB : LB.Monoidal),
      letI := mA
      letI := mB
      e.hom.IsMonoidal := by
  exact ⟨SchemeFlatCochain.localizationMonoidal T,
    SchemeFlatCochain.localizationMonoidal (T.over V),
    (sliceRestrictionDerivedMonoidalCanonicalData V T).2⟩

/-- The canonical restriction comparison is monoidal for the fixed localization structures. -/
theorem sliceRestrictionDerivedComparison_fixed_isMonoidal
    {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} (V : D)
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf T))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (T.over V)))] :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI : HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf T).over V)) :=
      inferInstanceAs (HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (T.over V))))
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
      derived_monoidal_structure (T.over V)
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    letI : (SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory.Monoidal :=
      sliceRestrictionDerivedMonoidalCanonical V T
    let hpres := sliceRestriction_preserves_flatKFlat V T
    let F : SheafOfModules.{u} (ringCatSheaf T) ⥤
          SheafOfModules.{u} (ringCatSheaf (T.over V)) :=
        SheafOfModules.overFunctor (ringCatSheaf T) V
    letI : Limits.PreservesFiniteLimits F :=
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    letI : Limits.PreservesFiniteColimits F :=
      (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    letI : F.Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _
        (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    letI : Limits.PreservesColimitsOfSize.{u, u} F :=
      Stacks.SheafOfModules.preservesColimits_overFunctor_of_small (ringCatSheaf T) V
    letI : ∀ n : ℤ, Limits.PreservesColimitsOfShape
        (Discrete ↑((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n})) F :=
      fun n => Stacks.CategoryTheory.Limits.preservesColimitsOfShape_discrete_shrink F _
    letI : F.Monoidal := SheafOfModules.overFunctorMonoidal T V
    let PA : ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf T))
        (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat T (X.as.X n)
    let qA : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ ⥤
        HomotopyCategory (SheafOfModules.{u} (ringCatSheaf T)) (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient _ _
    let PcA := PA.inverseImage qA
    let qpA : PcA.FullSubcategory ⥤ PA.FullSubcategory :=
      PA.lift (PcA.ι ⋙ qA) (fun X => X.property)
    let LhA := PA.ι ⋙ DerivedCategory.Qh
    let LA := qpA ⋙ LhA
    let WA := (HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf T))
      (ComplexShape.up ℤ)).inverseImage PcA.ι
    let PB : ObjectProperty (HomotopyCategory (SheafOfModules.{u} (ringCatSheaf (T.over V)))
        (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat (T.over V) (X.as.X n)
    let qB : CochainComplex (SheafOfModules.{u} (ringCatSheaf (T.over V))) ℤ ⥤
        HomotopyCategory (SheafOfModules.{u} (ringCatSheaf (T.over V))) (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient _ _
    let PcB := PB.inverseImage qB
    let qpB : PcB.FullSubcategory ⥤ PB.FullSubcategory :=
      PB.lift (PcB.ι ⋙ qB) (fun X => X.property)
    let LhB := PB.ι ⋙ DerivedCategory.Qh
    let LB := qpB ⋙ LhB
    let WB := (HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf (T.over V)))
      (ComplexShape.up ℤ)).inverseImage PcB.ι
    letI : PcA.IsMonoidal := private_decl% (flat_kflat_monoidal_closure T)
    letI : PcB.IsMonoidal := private_decl% (flat_kflat_monoidal_closure (T.over V))
    letI : WA.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal T)
    letI : WB.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal (T.over V))
    let Fpc : PcA.FullSubcategory ⥤ PcB.FullSubcategory :=
      PcB.lift (PcA.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
        (fun X => ⟨hpres.2 X.obj X.property.2 X.property.1,
          fun n => hpres.1 _ (X.property.2 n)⟩)
    letI : PcA.ι.Monoidal := PcA.monoidalι
    letI : (F.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal := inferInstance
    letI : Fpc.Monoidal := Stacks.CategoryTheory.ObjectProperty.liftMonoidal PcB _ _
    let e : LA ⋙ F.mapDerivedCategory ≅ Fpc ⋙ LB :=
      (Functor.isoWhiskerRight
          (Functor.isoWhiskerLeft PcA.ι (DerivedCategory.quotientCompQhIso _))
          F.mapDerivedCategory) ≪≫
        (Functor.isoWhiskerLeft PcA.ι F.mapDerivedCategoryFactors) ≪≫
        (Functor.isoWhiskerLeft (PcA.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
          (DerivedCategory.quotientCompQhIso _)).symm
    letI : LA.Monoidal := SchemeFlatCochain.localizationMonoidal T
    letI : LB.Monoidal := SchemeFlatCochain.localizationMonoidal (T.over V)
    e.hom.IsMonoidal := by
  exact (sliceRestrictionDerivedMonoidalCanonicalData V T).2

/-- The derived restriction functor to a slice carries a strong monoidal structure for the
derived tensor structures, at any choice of the two derived-category models. -/
@[blueprint "slice_restriction_derived_monoidal_general"]
theorem sliceRestrictionDerivedMonoidalGeneral
    {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} (V : D)
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf T))]
    [HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (T.over V)))] :
    let A := SheafOfModules.{u} (ringCatSheaf T)
    let B := SheafOfModules.{u} (ringCatSheaf (T.over V))
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI : HasDerivedCategory.{w'} (SheafOfModules.{u} ((ringCatSheaf T).over V)) :=
      inferInstanceAs (HasDerivedCategory.{w'} (SheafOfModules.{u} (ringCatSheaf (T.over V))))
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
      derived_monoidal_structure (T.over V)
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    Nonempty ((SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory.Monoidal) := by
  exact ⟨sliceRestrictionDerivedMonoidalCanonical V T⟩
end HodgeAtoms
