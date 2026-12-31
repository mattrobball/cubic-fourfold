module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_kflat_public.modulePullback_preserves_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.flat_cochain_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_quasi_isomorphisms_monoidal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal
import StacksFrontier.Homology.MapHomologicalComplexMonoidal
import StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedMonoidalStructure
import StacksFrontier.CategoryTheory.Sites.Modules.SliceRestrictionColimits
import StacksFrontier.Homology.DerivedCategory.ZeroDifferentialCoproduct
import Mathlib.Algebra.Homology.Localization
public section

open CategoryTheory MonoidalCategory MonoidalClosed HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace HodgeAtoms

universe u

attribute [local instance] derived_monoidal_structure flatCochainLocalization

/-- Auxiliary form of `derivedSliceRestriction_monoidal`: the strong monoidal
structure on the derived slice restriction functor, built by descending the
monoidal restriction of flat-term K-flat complexes along the flat cochain
localization. -/
@[instance_reducible]
noncomputable def derivedSliceRestrictionMonoidalAux
    {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} (V : D)
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (T.over V)))] :
    Nonempty (@Functor.Monoidal _ _ (derived_monoidal_structure T) _ _
      (derived_monoidal_structure (T.over V))
      (@Functor.mapDerivedCategory _ _ _ _ _ _ _ _
        (SheafOfModules.overFunctor (ringCatSheaf T) V)
        (preservesFiniteColimits_le_additiveFunctor _ _ _
          (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2)
        (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
        (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2)) :=
  let hex := HodgeAtoms.Stack.sliceProjectionRingedMorphism T V
  let r := Classical.choose hex
  let hex1 := Classical.choose_spec hex
  let hex2 := Classical.choose_spec hex1
  let hiso := (Classical.choose_spec hex2).2.2
  let isoPull : Sheaf.modulePullback T (T.over V) r ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V :=
    Classical.choice hiso
  let F : SheafOfModules.{u} (ringCatSheaf T) ⥤
          SheafOfModules.{u} (ringCatSheaf (T.over V)) :=
        SheafOfModules.overFunctor (ringCatSheaf T) V
      let _ : Limits.PreservesFiniteLimits F :=
        (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
      let _ : Limits.PreservesFiniteColimits F :=
        (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
      let _ : F.Additive :=
        preservesFiniteColimits_le_additiveFunctor _ _ _
          (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
      let _ : Limits.PreservesColimitsOfSize.{u, u} F :=
        Stacks.SheafOfModules.preservesColimits_overFunctor_of_small (ringCatSheaf T) V
      let _ : ∀ n : ℤ, Limits.PreservesColimitsOfShape
          (Discrete ↑((ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⁻¹' {n})) F :=
        fun n => Stacks.CategoryTheory.Limits.preservesColimitsOfShape_discrete_shrink F _
      let _ : F.Monoidal := SheafOfModules.overFunctorMonoidal T V
      let hflat : ∀ M : SheafOfModules.{u} (ringCatSheaf T),
          Flat T M → Flat (T.over V) (F.obj M) := by
        intro M hM
        let α : ringCatSheaf ((Sheaf.ringedInverseImage r.geometric).obj T) ⟶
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
      let hkflat : ∀ P : CochainComplex (SheafOfModules.{u} (ringCatSheaf T)) ℤ,
          (∀ n, Flat T (P.X n)) → P.IsKFlat →
          CochainComplex.IsKFlat ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P) := by
        intro P hPflat hPk
        let α : ringCatSheaf ((Sheaf.ringedInverseImage r.geometric).obj T) ⟶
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
      let _ : PcA.IsMonoidal := private_decl% (flat_kflat_monoidal_closure T)
      let _ : PcB.IsMonoidal := private_decl% (flat_kflat_monoidal_closure (T.over V))
      let _ : WA.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal T)
      let _ : WB.IsMonoidal := private_decl% (flat_kflat_quasi_isomorphisms_monoidal (T.over V))
      let _ : LA.Monoidal :=
        inferInstanceAs (Localization.Monoidal.toMonoidalCategory LA WA (Iso.refl _)).Monoidal
      let _ : LB.Monoidal :=
        inferInstanceAs (Localization.Monoidal.toMonoidalCategory LB WB (Iso.refl _)).Monoidal
      let _ : PcA.ι.Monoidal := PcA.monoidalι
      let _ : (F.mapHomologicalComplex (ComplexShape.up ℤ)).Monoidal := inferInstance
      let Fpc : PcA.FullSubcategory ⥤ PcB.FullSubcategory :=
        PcB.lift (PcA.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
          (fun X => ⟨hkflat X.obj X.property.2 X.property.1,
            fun n => hflat _ (X.property.2 n)⟩)
      let _ : Fpc.Monoidal := Stacks.CategoryTheory.ObjectProperty.liftMonoidal PcB _ _
      let _ : (Fpc ⋙ LB).Monoidal := inferInstance
      let _ : Localization.Lifting LA WA (Fpc ⋙ LB) F.mapDerivedCategory :=
        ⟨(Functor.isoWhiskerRight
            (Functor.isoWhiskerLeft PcA.ι (DerivedCategory.quotientCompQhIso _))
            F.mapDerivedCategory) ≪≫
          (Functor.isoWhiskerLeft PcA.ι F.mapDerivedCategoryFactors) ≪≫
          (Functor.isoWhiskerLeft (PcA.ι ⋙ F.mapHomologicalComplex (ComplexShape.up ℤ))
            (DerivedCategory.quotientCompQhIso _)).symm⟩
      ⟨Localization.Monoidal.functorMonoidalOfComp LA WA F.mapDerivedCategory (Fpc ⋙ LB)⟩

/-- The derived restriction functor to a slice carries a strong monoidal structure
for the derived tensor structures. -/
@[blueprint "derived_slice_restriction_monoidal"]
theorem derivedSliceRestriction_monoidal
    {D : Type u} [SmallCategory D]
    {K : GrothendieckTopology D} (V : D)
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{u}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (T.over V)))] :
    let A := SheafOfModules.{u} (ringCatSheaf T)
    let B := SheafOfModules.{u} (ringCatSheaf (T.over V))
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := derived_symmetric_monoidal_tensor T
    letI := derived_symmetric_monoidal_tensor (T.over V)
    letI : HasDerivedCategory.{u} (SheafOfModules.{u} ((ringCatSheaf T).over V)) :=
      inferInstanceAs (HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (T.over V))))
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
      derived_monoidal_structure (T.over V)
    letI : SymmetricCategory (DerivedCategory (SheafOfModules.{u} ((ringCatSheaf T).over V))) :=
      derived_symmetric_monoidal_tensor (T.over V)
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.1
    letI := (HodgeAtoms.Stack.sliceModuleRestriction_exact (ringCatSheaf T) V).1.2
    Nonempty ((SheafOfModules.overFunctor (ringCatSheaf T) V).mapDerivedCategory.Monoidal) :=
  derivedSliceRestrictionMonoidalAux V T

end HodgeAtoms
