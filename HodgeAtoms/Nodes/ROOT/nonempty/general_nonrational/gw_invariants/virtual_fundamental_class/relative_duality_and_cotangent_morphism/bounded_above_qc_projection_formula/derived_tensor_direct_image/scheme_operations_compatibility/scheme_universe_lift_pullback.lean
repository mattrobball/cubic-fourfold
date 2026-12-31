module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedPullback
import StacksFrontier.AlgebraicGeometry.Perfect.PseudoCoherentComplex.RestrictHomology
import StacksFrontier.AlgebraicGeometry.Topologies.CartesianFlatAffineSite
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentCartesian
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocalTypesUnderSpecialCocontinuous
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoefficientChange
import StacksFrontier.CategoryTheory.Sites.Modules.UniverseLiftCartesian
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.AffineOpensSite
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.KFlatResolvingDatum
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.CartesianRestriction
import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_coefficient_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_unit_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.stacks_kflat_of_isKFlat
import StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.KFlatComplexesDefinition
import StacksFrontier.Homology.KFlat.BifunctorTransportEquivalence
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.zariski_lifted_qc_of_cartesian_affine_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.flat_k_resolution_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.direct_image.api

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The module equivalence to the lifted scheme preserves and reflects
quasi-coherence. -/
theorem isQuasicoherent_schemeULiftModuleEquiv_iff (X : Scheme.{u})
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) M ↔
      SheafOfModules.isQuasicoherent (schemeULift X).ringCatSheaf
        ((schemeULiftModuleEquiv X).functor.obj M) := by
  haveI : ∀ U : AsSmall.{u + 1} X.Opens,
      ((AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X)).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun U => Stacks.AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{u + 1} _
  haveI : ∀ U : AsSmall.{u + 1} X.Opens,
      HasWeakSheafify ((AsSmall.equiv.inverse.inducedTopology
        (Opens.grothendieckTopology ↥X)).over U) AddCommGrpCat.{u + 1} :=
    fun U => (Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{u + 1}
      _).isRightAdjoint
  haveI : ∀ U : AsSmall.{u + 1} X.Opens,
      HasSheafify ((AsSmall.equiv.inverse.inducedTopology
        (Opens.grothendieckTopology ↥X)).over U) AddCommGrpCat.{u + 1} :=
    fun U => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ W : (schemeULift X).Opens,
      ((Opens.grothendieckTopology ↥(schemeULift X)).over W).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun W => Stacks.AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{u + 1} _
  haveI : ∀ W : (schemeULift X).Opens,
      HasWeakSheafify ((Opens.grothendieckTopology ↥(schemeULift X)).over W) AddCommGrpCat.{u + 1} :=
    fun W => (Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{u + 1}
      _).isRightAdjoint
  haveI : ∀ W : (schemeULift X).Opens,
      HasSheafify ((Opens.grothendieckTopology ↥(schemeULift X)).over W) AddCommGrpCat.{u + 1} :=
    fun W => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  exact (Stacks.SheafOfModules.isQuasicoherent_iff_isQuasicoherentOnSite M).trans
    ((schemeULiftModuleEquiv_isQuasicoherentOnSite_iff X M).trans
      (Stacks.SheafOfModules.isQuasicoherent_iff_isQuasicoherentOnSite
        ((schemeULiftModuleEquiv X).functor.obj M)).symm)

/-- The module equivalence to the lifted scheme commutes with homology. -/
theorem homology_schemeULiftModuleEquiv (X : Scheme.{u})
    (P : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) ℤ) (j : ℤ) :
    Nonempty ((((schemeULiftModuleEquiv X).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).homology j ≅
      (schemeULiftModuleEquiv X).functor.obj (P.homology j)) := by
  haveI : CategoryTheory.Limits.PreservesFiniteLimits (schemeULiftModuleEquiv X).functor :=
    inferInstance
  haveI : CategoryTheory.Limits.PreservesFiniteColimits (schemeULiftModuleEquiv X).functor :=
    inferInstance
  haveI : (schemeULiftModuleEquiv X).functor.Additive :=
    CategoryTheory.Functor.additive_of_preserves_binary_products _
  exact ⟨Stacks.AlgebraicGeometry.PerfectCohomology.mapHomologyIso _ _ _⟩

attribute [local instance] Stacks.hasSheafCompose_forget₂_commRingCat

/-- In a square of adjunctions whose vertical maps are equivalences, an isomorphism
of the right adjoints induces an isomorphism of the left adjoints. -/
private def leftAdjointIsoOfEquivalenceSquare
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (eG : A ≌ C) (eH : B ≌ D)
    (θ : eH.functor ⋙ R₂ ≅ R₁ ⋙ eG.functor) :
    L₁ ⋙ eH.functor ≅ eG.functor ⋙ L₂ :=
  have e012 : eH.inverse ⋙ R₁ ≅ R₂ ⋙ eG.inverse :=
    calc eH.inverse ⋙ R₁
        ≅ (eH.inverse ⋙ R₁) ⋙ 𝟭 _ := (Functor.rightUnitor _).symm
      _ ≅ (eH.inverse ⋙ R₁) ⋙ (eG.functor ⋙ eG.inverse) :=
          Functor.isoWhiskerLeft _ eG.unitIso
      _ ≅ ((eH.inverse ⋙ R₁) ⋙ eG.functor) ⋙ eG.inverse :=
          (Functor.associator _ _ _).symm
      _ ≅ (eH.inverse ⋙ (R₁ ⋙ eG.functor)) ⋙ eG.inverse :=
          Functor.isoWhiskerRight (Functor.associator _ _ _) _
      _ ≅ (eH.inverse ⋙ (eH.functor ⋙ R₂)) ⋙ eG.inverse :=
          Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ θ.symm) _
      _ ≅ ((eH.inverse ⋙ eH.functor) ⋙ R₂) ⋙ eG.inverse :=
          Functor.isoWhiskerRight (Functor.associator _ _ _).symm _
      _ ≅ (𝟭 _ ⋙ R₂) ⋙ eG.inverse :=
          Functor.isoWhiskerRight (Functor.isoWhiskerRight eH.counitIso R₂) _
      _ ≅ R₂ ⋙ eG.inverse := Functor.isoWhiskerRight (Functor.leftUnitor R₂) _
  CategoryTheory.Adjunction.leftAdjointCompIso adj₁ eH.toAdjunction
    (eG.toAdjunction.comp adj₂) e012

/-- Pullback along the lifted Zariski morphism corresponds, under the module
equivalences to lifted schemes, to pullback along the lifted scheme morphism. -/
theorem schemeULiftModuleEquiv_mapHomologicalComplex_pullback {X S : Scheme.{u}} (f : X ⟶ S)
    (P : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ) :
    letI : (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose;
    Nonempty ((((schemeULiftModuleEquiv X).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (((modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
            (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P)) ≅
      (((Stacks.RingedSpaceModuleAdjunction.modulePullback
          (schemeULiftMap f).toLRSHom.toShHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P))) := by
  letI : (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
  haveI hpres1 : ((modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
      (schemeULiftModuleEquiv X).functor).PreservesZeroMorphisms := by
    refine ⟨?_⟩
    intro X Y
    simp only [Functor.comp_map, Functor.map_zero]
  haveI : (Stacks.RingedSpaceModuleAdjunction.modulePullback
      (schemeULiftMap f).toLRSHom.toShHom).Additive :=
    Stacks.RingedSpaceModuleAdjunction.modulePullback_additive _
  haveI hpres2 : ((schemeULiftModuleEquiv S).functor ⋙
      Stacks.RingedSpaceModuleAdjunction.modulePullback
        (schemeULiftMap f).toLRSHom.toShHom).PreservesZeroMorphisms := by
    refine ⟨?_⟩
    intro X Y
    show (Stacks.RingedSpaceModuleAdjunction.modulePullback
        (schemeULiftMap f).toLRSHom.toShHom).map
        ((schemeULiftModuleEquiv S).functor.map (0 : X ⟶ Y)) = 0
    rw [Functor.map_zero]
    haveI hpresS : (Stacks.RingedSpaceModuleAdjunction.modulePullback
        (schemeULiftMap f).toLRSHom.toShHom).PreservesZeroMorphisms :=
      CategoryTheory.Functor.preservesZeroMorphisms_of_additive
        (Stacks.RingedSpaceModuleAdjunction.modulePullback
          (schemeULiftMap f).toLRSHom.toShHom)
    exact hpresS.map_zero _ _
  have e := leftAdjointIsoOfEquivalenceSquare
    (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f))
    (Stacks.RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
      (schemeULiftMap f).toLRSHom.toShHom)
    (schemeULiftModuleEquiv S) (schemeULiftModuleEquiv X)
    (schemeULiftModuleEquiv_comp_modulePushforward_iso f)
  exact ⟨(@NatIso.mapHomologicalComplex _ _ _ _ _ _ _ _ _ hpres1 hpres2 e
    (ComplexShape.up ℤ)).app P⟩

/-- A K-flat complex with flat terms on the lifted Zariski site maps to a
K-flat complex on the lifted scheme. -/
theorem kFlatComplex_schemeULiftModuleEquiv {S : Scheme.{u}}
    [MonoidalPreadditive (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))]
    [∀ (K L : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ),
      HomologicalComplex.HasTensor K L]
    (P : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ)
    (hK : P.IsKFlat)
    (hFlat : ∀ n, Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (P.X n)) :
    Stacks.Cohomology.KFlatDerivedPullback.KFlatComplex (schemeULift S).toRingedSpace
      (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) := by
  haveI : CategoryTheory.EssentiallySmall.{u + 1} (AsSmall.{u + 1} S.Opens) :=
    CategoryTheory.EssentiallySmall.mk' CategoryTheory.Equivalence.refl
  haveI hsh : HasSheafify
      ((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse.inducedTopology
        (Opens.grothendieckTopology ↥S))
      AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall _
  have hsrc := (@Stacks.SheafOfModules.KFlat.kFlat_iff_kFlatBifunctor _ _ _
    (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 hsh (induced_wEqualsLocallyBijective_inst S)
    (Stacks.SheafOfModules.Tensor.sheafTensor_additive _)
    (fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive _ _)
    (fun K L => inferInstance) P).mp
    (HodgeAtoms.stacksIsKFlat_of_isKFlat _ P hK)
  obtain ⟨ε, hε₁, hε₂⟩ := schemeULiftModuleEquiv_sheafTensorComparison S
  exact @Stacks.CochainComplex.KFlatBifunctor.kFlat_map_of_equivalence _ _ _ _ _ _
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
    (Stacks.SheafOfModules.Tensor.sheafTensor_additive _)
    (fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive _ _)
    (fun K L => inferInstance)
    (Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
      (schemeULift S).sheaf)
    (Stacks.SheafOfModules.Tensor.sheafTensor_additive _)
    (fun M => Stacks.SheafOfModules.Tensor.sheafTensor_obj_additive _ _)
    (fun K L => inferInstance)
    (schemeULiftModuleEquiv S) (schemeULiftModuleEquiv_functor_additive S)
    (schemeULiftModuleEquiv_inverse_additive S) ε hε₁ hε₂ P hsrc

/-- Quasi-coherent cohomology is preserved by pullback along the lifted Zariski
morphism, by transport to the lifted schemes and Stacks Tag 08DW. -/
theorem zariskiPullbackHomology_isQuasicoherent {X S : Scheme.{u}} (f : X ⟶ S)
    [MonoidalPreadditive (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1))]
    [∀ (K L : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ),
      HomologicalComplex.HasTensor K L]
    (P : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ)
    (hK : P.IsKFlat)
    (hFlat : ∀ n, Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} S).1 (P.X n))
    (hQC : ∀ j, SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1) (P.homology j))
    (j : ℤ) :
    letI : (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
        (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose;
    SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
      ((((modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).homology j) := by
  letI : (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).choose
  obtain ⟨eHomX⟩ := homology_schemeULiftModuleEquiv X
    (((modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P) j
  obtain ⟨ePull⟩ := schemeULiftModuleEquiv_mapHomologicalComplex_pullback f P
  haveI : ∀ (K L : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)) ℤ),
      HomologicalComplex.HasTensor K L := fun K L => inferInstance
  have hKf : Stacks.Cohomology.KFlatDerivedPullback.KFlatComplex (schemeULift S).toRingedSpace
      (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) :=
    kFlatComplex_schemeULiftModuleEquiv P hK hFlat
  have hQCS : ∀ j : ℤ,
      ((((schemeULiftModuleEquiv S).functor.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).homology j).IsQuasicoherent := by
    intro j
    obtain ⟨eh⟩ := homology_schemeULiftModuleEquiv S P j
    have h1 : SheafOfModules.isQuasicoherent (schemeULift S).ringCatSheaf
        ((schemeULiftModuleEquiv S).functor.obj (P.homology j)) :=
      (isQuasicoherent_schemeULiftModuleEquiv_iff S (P.homology j)).mp (hQC j)
    haveI : ((schemeULiftModuleEquiv S).functor.obj (P.homology j)).IsQuasicoherent := h1
    exact (SheafOfModules.isQuasicoherent ((schemeULift S).ringCatSheaf)).prop_of_iso
      eh.symm (by exact h1)
  have hLib := Stacks.Duality.isQuasicoherent_homology_modulePullback_of_kFlat
    (schemeULiftMap f)
    (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P) hKf hQCS j
  haveI : ((((Stacks.RingedSpaceModuleAdjunction.modulePullback
      (schemeULiftMap f).toLRSHom.toShHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
      (((schemeULiftModuleEquiv S).functor.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P)).homology j).IsQuasicoherent := hLib
  show SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
      ((((modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P).homology j)
  apply (isQuasicoherent_schemeULiftModuleEquiv_iff X
    ((((modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P).homology j)).mpr
  exact (SheafOfModules.isQuasicoherent ((schemeULift X).ringCatSheaf)).prop_of_iso
    (((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) j).mapIso ePull).symm ≪≫ eHomX)
    (by exact hLib)

/-- The intersection of two affine opens contained in an affine open is affine. -/
private theorem affineOpens_inf_isAffineOpen {X : Scheme.{u}} {A B C : ↥X.affineOpens}
    (hA : (A : X.Opens) ≤ C) (hB : (B : X.Opens) ≤ C) :
    IsAffineOpen ((A : X.Opens) ⊓ B) := by
  let A' : (C : X.Opens).toScheme.Opens :=
    ⟨Subtype.val ⁻¹' (A : X.Opens).carrier,
      (A : X.Opens).isOpen.preimage continuous_subtype_val⟩
  let B' : (C : X.Opens).toScheme.Opens :=
    ⟨Subtype.val ⁻¹' (B : X.Opens).carrier,
      (B : X.Opens).isOpen.preimage continuous_subtype_val⟩
  have hA' : IsAffineOpen A' := by
    have hr : Set.range ⇑(A'.ι ≫ (C : X.Opens).ι) =
        Set.range ⇑(A : X.Opens).ι := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨⟨y.1.1, y.2⟩, by rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨⟨y.1, hA y.2⟩, y.2⟩, by rfl⟩
    haveI : IsAffine (A : X.Opens).toScheme := A.property
    exact IsAffine.of_isIso (IsOpenImmersion.isoOfRangeEq _ _ hr).hom
  have hB' : IsAffineOpen B' := by
    have hr : Set.range ⇑(B'.ι ≫ (C : X.Opens).ι) =
        Set.range ⇑(B : X.Opens).ι := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨⟨y.1.1, y.2⟩, by rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨⟨⟨y.1, hB y.2⟩, y.2⟩, by rfl⟩
    haveI : IsAffine (B : X.Opens).toScheme := B.property
    exact IsAffine.of_isIso (IsOpenImmersion.isoOfRangeEq _ _ hr).hom
  haveI : IsAffineHom (CategoryTheory.Limits.pullback.diagonal
      (CategoryTheory.Limits.terminal.from (C : X.Opens).toScheme)) :=
    inferInstance
  have hinf : IsAffineOpen (A' ⊓ B') := IsAffineOpen.inf hA' hB'
  have hr : Set.range ⇑((A' ⊓ B').ι ≫ (C : X.Opens).ι) =
      Set.range ⇑((A : X.Opens) ⊓ (B : X.Opens)).ι := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y.1.1, y.2.1, y.2.2⟩,
        by rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨⟨Subtype.mk y.1 (hA y.2.1), y.2.1, y.2.2⟩,
        by rfl⟩
  haveI : IsAffine (A' ⊓ B').toScheme := hinf
  exact IsAffine.of_isIso (IsOpenImmersion.isoOfRangeEq _ _ hr).inv

/-- The category of affine opens has pullbacks along every morphism. -/
private theorem affineOpensAsSmall_hasPullbacks_top (X : Scheme.{u}) :
    (⊤ : MorphismProperty (AsSmall.{u + 1} (↥X.affineOpens))).HasPullbacks := by
  classical
  let ea : (↥X.affineOpens) ≌ AsSmall.{u + 1} (↥X.affineOpens) := AsSmall.equiv
  refine ⟨fun {A B C} f g _ => ?_⟩
  let Ua : ↥X.affineOpens := ea.symm.functor.obj A
  let Ub : ↥X.affineOpens := ea.symm.functor.obj B
  let Uc : ↥X.affineOpens := ea.symm.functor.obj C
  have hle1 : (Ua : X.Opens) ≤ Uc :=
    leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
      (ea.symm.functor.map f))
  have hle2 : (Ub : X.Opens) ≤ Uc :=
    leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
      (ea.symm.functor.map g))
  have hmeet : IsAffineOpen ((Ua : X.Opens) ⊓ Ub) :=
    affineOpens_inf_isAffineOpen hle1 hle2
  let meet : ↥X.affineOpens :=
    ⟨(Ua : X.Opens) ⊓ Ub, hmeet⟩
  haveI : ∀ {P Q : AsSmall.{u + 1} (↥X.affineOpens)}, Subsingleton (P ⟶ Q) := by
    intro P Q
    constructor
    intro a b
    apply ea.symm.functor.map_injective
    exact Subsingleton.elim _ _
  refine ⟨⟨CategoryTheory.Limits.PullbackCone.mk
    (ea.functor.map (homOfLE (show (meet : X.Opens) ≤ (Ua : X.Opens) from inf_le_left)))
    (ea.functor.map (homOfLE (show (meet : X.Opens) ≤ (Ub : X.Opens) from inf_le_right)))
    (Subsingleton.elim _ _),
    { lift := fun c => ea.functor.map (homOfLE (show ((ea.symm.functor.obj c.pt : ↥X.affineOpens) : X.Opens) ≤ (meet : X.Opens) from
        le_inf
        (leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
          (ea.symm.functor.map (c.π.app CategoryTheory.Limits.WalkingCospan.left))))
        (leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
          (ea.symm.functor.map (c.π.app CategoryTheory.Limits.WalkingCospan.right))))))
      fac := fun c j => by cases j <;> exact Subsingleton.elim _ _
      uniq := fun c m _ => Subsingleton.elim _ _ }⟩⟩

/-- Membership in the topology induced from the Zariski topology on affine opens,
read through points of the scheme. -/
private theorem zariskiLifted_mem_affineOpens_induced {X : Scheme.{u}}
    {U₀ : AsSmall.{u + 1} (↥X.affineOpens)} {S : Sieve U₀} :
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let ea : (↥X.affineOpens) ≌ AsSmall.{u + 1} (↥X.affineOpens) := AsSmall.equiv
    let JLift := e.inverse.inducedTopology (Opens.grothendieckTopology X)
    let G : AsSmall.{u + 1} (↥X.affineOpens) ⥤ AsSmall.{u + 1} X.Opens :=
      ea.symm.functor ⋙ (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X) ⋙ e.functor
    S ∈ G.inducedTopology JLift U₀ ↔
      ∀ x : ↥X, x ∈ ((ea.symm.functor.obj U₀ : ↥X.affineOpens) : X.Opens).carrier →
        ∃ (A : ↥X.affineOpens)
          (hA : (A : X.Opens) ≤ ((ea.symm.functor.obj U₀ : ↥X.affineOpens) : X.Opens)),
          x ∈ (A : X.Opens).carrier ∧ S (ea.functor.map (homOfLE hA)) := by
  intro e ea JLift G
  haveI : ∀ {P Q : AsSmall.{u + 1} (↥X.affineOpens)}, Subsingleton (P ⟶ Q) := by
    intro P Q
    constructor
    intro a b
    apply ea.symm.functor.map_injective
    exact Subsingleton.elim _ _
  haveI : ∀ {P Q : AsSmall.{u + 1} X.Opens}, Subsingleton (P ⟶ Q) := by
    intro P Q
    constructor
    intro a b
    apply e.inverse.map_injective
    exact Subsingleton.elim _ _
  haveI : G.Full := by
    show ((AsSmall.equiv : (↥X.affineOpens) ≌
      AsSmall.{u + 1} (↥X.affineOpens)).symm.functor ⋙
        (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X) ⋙ e.functor).Full
    infer_instance
  haveI : G.Faithful := by
    show ((AsSmall.equiv : (↥X.affineOpens) ≌
      AsSmall.{u + 1} (↥X.affineOpens)).symm.functor ⋙
        (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X) ⋙ e.functor).Faithful
    infer_instance
  haveI : G.IsCoverDense JLift := by
    refine ⟨fun U => ?_⟩
    show Sieve.coverByImage G U ∈
      e.inverse.inducedTopology (Opens.grothendieckTopology X) U
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    refine (Opens.grothendieckTopology X).superset_covering ?_
      (Functor.is_cover_of_isCoverDense (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X)
        (Opens.grothendieckTopology X) (e.inverse.obj U))
    intro Y f hf
    obtain ⟨Z, t, g, hfac⟩ := hf
    rw [Sieve.mem_functorPushforward_inverse, ← hfac, Functor.map_comp, CategoryTheory.Category.assoc]
    exact (Sieve.coverByImage G U).downward_closed
      (Presieve.in_coverByImage G (Y := ea.functor.obj Z)
        (e.functor.map g ≫ e.counit.app U)) (e.functor.map t)
  have step1 : S ∈ G.inducedTopology JLift U₀ ↔ S.functorPushforward G ∈ JLift (G.obj U₀) :=
    Functor.mem_inducedTopology_iff_of_isCoverDense (G := G) (K := JLift) S
  have step2 : S.functorPushforward G ∈ JLift (G.obj U₀) ↔
      (S.functorPushforward G).functorPushforward e.inverse ∈
        Opens.grothendieckTopology X (e.inverse.obj (G.obj U₀)) := by
    show S.functorPushforward G ∈
        e.inverse.inducedTopology (Opens.grothendieckTopology X) (G.obj U₀) ↔ _
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense (G := e.inverse) (K := Opens.grothendieckTopology X)]
  rw [step1, step2]
  constructor
  · intro hT x hx
    obtain ⟨V, fVU, hmemV, hxV⟩ :=
      (Iff.mp (_root_.Opens.mem_grothendieckTopology ↥X) hT) x hx
    obtain ⟨Z1, g1, k1, hg1, rfl⟩ := hmemV
    obtain ⟨Z2, g2, k2, hg2, rfl⟩ := hg1
    obtain ⟨A, hAaff, hxA, hAV⟩ := exists_isAffineOpen_mem_and_subset hxV
    refine ⟨⟨A, hAaff⟩, le_trans hAV (leOfHom (k1 ≫ e.inverse.map (k2 ≫ G.map g2))), hxA, ?_⟩
    exact (Sieve.mem_functorPushforward_iff_of_full_of_faithful (F := G) S _).mp
      ⟨Z2, g2, e.functor.map (homOfLE (le_trans hAV (leOfHom (k1 ≫ e.inverse.map k2)))),
        hg2, Subsingleton.elim _ _⟩
  · intro hpoint
    refine (_root_.Opens.mem_grothendieckTopology ↥X).mpr ?_
    intro x hx
    obtain ⟨A, hA, hxA, hmemA⟩ := hpoint x hx
    refine ⟨(A : X.Opens), homOfLE hA, ?_, hxA⟩
    refine ⟨G.obj (ea.functor.obj A), G.map (ea.functor.map (homOfLE hA)),
      homOfLE (le_refl _), ?_, Subsingleton.elim _ _⟩
    exact ⟨ea.functor.obj A, ea.functor.map (homOfLE hA), 𝟙 _, hmemA, by simp⟩


/-- A quasi-coherent module on the lifted Zariski site is cartesian over
affine opens. -/
theorem zariskiLifted_isIso_restrictionBaseChange_of_isQuasicoherent {X : Scheme.{u}}
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) M)
    (V V' : X.Opens) (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V) :
    IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0}
      M.val ((AsSmall.equiv.functor.map (homOfLE hle)).op)) := by
  classical
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let ea : (↥X.affineOpens) ≌ AsSmall.{u + 1} (↥X.affineOpens) := AsSmall.equiv
  let JLift := e.inverse.inducedTopology (Opens.grothendieckTopology X)
  let G : AsSmall.{u + 1} (↥X.affineOpens) ⥤ AsSmall.{u + 1} X.Opens :=
    ea.symm.functor ⋙ (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X) ⋙ e.functor
  let Lf : AsSmall.{u + 1} (↥X.affineOpens) ⥤ Scheme.{u} :=
    { obj := fun U => ((ea.symm.functor.obj U : ↥X.affineOpens) : X.Opens).toScheme
      map := fun {U V} f => X.homOfLE
        (leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
          (ea.symm.functor.map f)))
      map_id := by
        intro U
        exact Scheme.homOfLE_rfl X _
      map_comp := by
        intro U V W f g
        exact (Scheme.homOfLE_homOfLE X _ _).symm }
  let J : GrothendieckTopology (AsSmall.{u + 1} (↥X.affineOpens)) :=
    G.inducedTopology JLift
  haveI : ∀ U : AsSmall.{u + 1} (↥X.affineOpens), IsAffine (Lf.obj U) :=
    fun U => (ea.symm.functor.obj U).property
  haveI := affineOpensAsSmall_hasPullbacks_top X
  have hmem : ∀ {U₀ : AsSmall.{u + 1} (↥X.affineOpens)} {S : Sieve U₀}, S ∈ J U₀ ↔
      ∀ x : ↥X, x ∈ ((ea.symm.functor.obj U₀ : ↥X.affineOpens) : X.Opens).carrier →
        ∃ (A : ↥X.affineOpens)
          (hA : (A : X.Opens) ≤ ((ea.symm.functor.obj U₀ : ↥X.affineOpens) : X.Opens)),
          x ∈ (A : X.Opens).carrier ∧ S (ea.functor.map (homOfLE hA)) :=
    fun {U₀ S} => zariskiLifted_mem_affineOpens_induced (U₀ := U₀) (S := S)
  haveI : ∀ {P Q : AsSmall.{u + 1} (↥X.affineOpens)}, Subsingleton (P ⟶ Q) := by
    intro P Q
    constructor
    intro a b
    apply ea.symm.functor.map_injective
    exact Subsingleton.elim _ _
  haveI : ∀ {P Q : AsSmall.{u + 1} X.Opens}, Subsingleton (P ⟶ Q) := by
    intro P Q
    constructor
    intro a b
    apply e.inverse.map_injective
    exact Subsingleton.elim _ _
  have hL : Stacks.FlatAffineSite.PreservesPullbacksAlong Lf ⊤ := by
    intro X₀ Y₀ Z₀ P₀ fst snd f g hPB _
    have hleX : ((ea.symm.functor.obj X₀ : ↥X.affineOpens) : X.Opens) ≤
        ((ea.symm.functor.obj Z₀ : ↥X.affineOpens) : X.Opens) :=
      leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
        (ea.symm.functor.map f))
    have hleY : ((ea.symm.functor.obj Y₀ : ↥X.affineOpens) : X.Opens) ≤
        ((ea.symm.functor.obj Z₀ : ↥X.affineOpens) : X.Opens) :=
      leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
        (ea.symm.functor.map g))
    have hEq : ((ea.symm.functor.obj P₀ : ↥X.affineOpens) : X.Opens) =
        ((ea.symm.functor.obj X₀ : ↥X.affineOpens) : X.Opens) ⊓
          ((ea.symm.functor.obj Y₀ : ↥X.affineOpens) : X.Opens) := by
      apply le_antisymm
      · exact le_inf
          (leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
            (ea.symm.functor.map fst)))
          (leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
            (ea.symm.functor.map snd)))
      · exact leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
          (ea.symm.functor.map (hPB.lift
            (ea.functor.map (homOfLE
              (show ((ea.symm.functor.obj X₀ : ↥X.affineOpens) : X.Opens) ⊓
                ((ea.symm.functor.obj Y₀ : ↥X.affineOpens) : X.Opens) ≤
                ((ea.symm.functor.obj X₀ : ↥X.affineOpens) : X.Opens) from inf_le_left) :
              (⟨((ea.symm.functor.obj X₀ : ↥X.affineOpens) : X.Opens) ⊓
                ((ea.symm.functor.obj Y₀ : ↥X.affineOpens) : X.Opens),
                affineOpens_inf_isAffineOpen hleX hleY⟩ : ↥X.affineOpens) ⟶
                ea.symm.functor.obj X₀))
            (ea.functor.map (homOfLE
              (show ((ea.symm.functor.obj X₀ : ↥X.affineOpens) : X.Opens) ⊓
                ((ea.symm.functor.obj Y₀ : ↥X.affineOpens) : X.Opens) ≤
                ((ea.symm.functor.obj Y₀ : ↥X.affineOpens) : X.Opens) from inf_le_right) :
              (⟨((ea.symm.functor.obj X₀ : ↥X.affineOpens) : X.Opens) ⊓
                ((ea.symm.functor.obj Y₀ : ↥X.affineOpens) : X.Opens),
                affineOpens_inf_isAffineOpen hleX hleY⟩ : ↥X.affineOpens) ⟶
                ea.symm.functor.obj Y₀))
            (Subsingleton.elim _ _))))
    have heqToHom : ∀ {U V : X.Opens} (h : U = V),
        eqToHom (congrArg Scheme.Opens.toScheme h) ≫ V.ι = U.ι := by
      intro U V h
      subst h
      simp
    have hPB' := AlgebraicGeometry.isPullback_opens_inf_le hleX hleY
    refine IsPullback.of_iso' hPB' (eqToIso (congrArg Scheme.Opens.toScheme hEq))
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom, CategoryTheory.Category.comp_id]
      apply (cancel_mono (((ea.symm.functor.obj X₀ : ↥X.affineOpens) : X.Opens).ι)).mp
      rw [CategoryTheory.Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
      exact heqToHom hEq
    · simp only [Iso.refl_hom, CategoryTheory.Category.comp_id]
      apply (cancel_mono (((ea.symm.functor.obj Y₀ : ↥X.affineOpens) : X.Opens).ι)).mp
      rw [CategoryTheory.Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
      exact heqToHom hEq
    · simp only [Iso.refl_hom, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]; rfl
    · simp only [Iso.refl_hom, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]; rfl
  have hJ : Stacks.FlatAffineSite.HasCoverRefinements.{u} Lf ⊤ J := by
    intro U₀ S hS
    let ι := Σ (A : ↥X.affineOpens),
      { hA : (A : X.Opens) ≤ ((ea.symm.functor.obj U₀ : ↥X.affineOpens) : X.Opens) //
        S (ea.functor.map (homOfLE hA)) }
    have hcover : ((ea.symm.functor.obj U₀ : ↥X.affineOpens) : X.Opens).carrier ⊆
        ⋃ A : ι, (A.1 : X.Opens).carrier := by
      intro x hx
      obtain ⟨A, hA, hxA, hmemA⟩ := (hmem.mp hS) x hx
      exact Set.mem_iUnion.mpr ⟨⟨A, hA, hmemA⟩, hxA⟩
    have hcompact : IsCompact
        ((ea.symm.functor.obj U₀ : ↥X.affineOpens) : X.Opens).carrier :=
      (ea.symm.functor.obj U₀).property.isCompact
    obtain ⟨t, ht⟩ := hcompact.elim_finite_subcover
      (fun A : ι => (A.1 : X.Opens).carrier) (fun A => (A.1 : X.Opens).isOpen) hcover
    refine ⟨↥t, fun k => ea.functor.obj k.val.1,
      fun k => ea.functor.map (homOfLE k.val.2.1), ⟨inferInstance, fun _ => trivial, ?_⟩,
      fun k => k.val.2.2⟩
    intro x
    obtain ⟨k, hkt, hk⟩ := Set.mem_iUnion₂.mp (ht x.2)
    refine ⟨⟨k, hkt⟩, ⟨x.1, hk⟩, ?_⟩
    apply Subtype.ext
    rw [Scheme.homOfLE_apply]
  have hcov : Stacks.FlatAffineSite.CoversAreCovering.{u} Lf ⊤ J := by
    intro U₀ I W g hg
    rw [hmem]
    intro x hx
    obtain ⟨i, y, hy⟩ := hg.surj ⟨x, hx⟩
    refine ⟨ea.symm.functor.obj (W i),
      leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
        (ea.symm.functor.map (g i))), ?_, ?_⟩
    · have h2 : y.1 = x := by
        have h : ((Lf.map (g i)) y).val = x := congrArg Subtype.val hy
        exact (Scheme.homOfLE_apply (leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
          (ea.symm.functor.map (g i)))) y).symm.trans h
      rw [← h2]
      exact y.2
    · exact (Sieve.mem_ofArrows_iff W g _).mpr
        ⟨i, (ea.counitIso.app (W i)).inv, Subsingleton.elim _ _⟩
  have hTop : ∀ W0 : X.Opens, W0.ι ''ᵁ ⊤ = W0 := by
    intro W0
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, trivial, rfl⟩
  have key : ∀ {U V : X.Opens} (h : U = V) (t : ↥(X.sheaf.obj.obj (Opposite.op U))),
      cast (congrArg (fun W => ↥(X.sheaf.obj.obj (Opposite.op W))) h) t =
        (X.sheaf.obj.map (eqToHom (congrArg Opposite.op h))).hom t := by
    intro U V h t
    subst h
    simp
  haveI : G.IsContinuous J JLift := inferInstance
  haveI : e.inverse.IsContinuous JLift (Opens.grothendieckTopology X) := inferInstance
  have hΓ : ∀ A : X.Opens,
      (Scheme.Γ.obj (Opposite.op A.toScheme)) = X.sheaf.obj.obj (Opposite.op A) := by
    intro A
    rw [Scheme.Γ_obj]
    exact congrArg (X.sheaf.obj.obj) (congrArg Opposite.op (hTop A))
  have hcast : ∀ (A : X.Opens) (x : ↥(Scheme.Γ.obj (Opposite.op A.toScheme))),
      (eqToHom (hΓ A)).hom x =
        X.sheaf.obj.map (eqToHom (congrArg Opposite.op (hTop A))) x := by
    intro A x
    have h1 : (eqToHom (hΓ A)).hom x =
        cast (congrArg (fun W => ↥(X.sheaf.obj.obj (Opposite.op W))) (hTop A)) x :=
      eq_of_heq ((TauCeti.eqToHom_apply_heq _ x).trans (cast_heq _ x).symm)
    rw [h1]
    exact key (hTop A) x
  have happTop : ∀ {A B : X.Opens} (h : A ≤ B)
      (x : ↥(Scheme.Γ.obj (Opposite.op B.toScheme))),
      X.sheaf.obj.map (eqToHom (congrArg Opposite.op (hTop A)))
          ((X.homOfLE h).appTop.hom x) =
        X.sheaf.obj.map (Opposite.op (homOfLE (le_trans h (hTop B).ge))) x := by
    intro A B h x
    have happ : (X.homOfLE h).appTop =
        X.sheaf.obj.map (Opposite.op (homOfLE (show A.ι ''ᵁ ⊤ ≤ B.ι ''ᵁ ⊤ from by
          rw [hTop A, hTop B]; exact h))) := by
      have hmap : ∀ {C D : Type u} [CategoryTheory.Category.{u} C] [CategoryTheory.Category.{u} D]
          (F : C ⥤ D) {X Y : C} (p : X = Y),
          F.map (eqToHom p) = eqToHom (congrArg F.obj p) := by
        intro C D _ _ F X Y p
        rw [← eqToIso.hom, ← eqToIso.hom (congrArg F.obj p), ← eqToIso_map, Functor.mapIso_hom]
      ext t
      show ((X.homOfLE h).app ⊤).hom t = _
      simp only [Scheme.homOfLE, AlgebraicGeometry.IsOpenImmersion.lift_app]
      rw [Scheme.Opens.ι_appIso]
      show ((A.toScheme).presheaf.map (eqToHom (_ : (X.homOfLE h) ⁻¹ᵁ ⊤ = A.ι ⁻¹ᵁ (B.ι ''ᵁ ⊤))).op).hom
          ((A.ι.app (B.ι ''ᵁ ⊤)).hom t) = _
      change ((X.presheaf.map _ ≫ X.presheaf.map _).hom t) = _
      erw [← Functor.map_comp]
      exact congrArg (fun φ => (X.presheaf.map φ).hom t) (Subsingleton.elim (α := Opposite.op (B.ι ''ᵁ ⊤) ⟶ Opposite.op (A.ι ''ᵁ ⊤)) _ _)
    rw [happ]
    have h1 : eqToHom (congrArg Opposite.op (hTop A)) = (homOfLE (hTop A).ge).op :=
      Subsingleton.elim _ _
    rw [h1]
    change ((X.sheaf.obj.map _ ≫ X.sheaf.obj.map _).hom x) = _
    erw [← Functor.map_comp]
    exact congrArg (fun φ => (X.sheaf.obj.map φ).hom x) (Subsingleton.elim (α := Opposite.op (B.ι ''ᵁ ⊤) ⟶ Opposite.op A) _ _)
  have hringsNat : ∀ {U V : (AsSmall.{u + 1} (↥X.affineOpens))ᵒᵖ} (f : U ⟶ V),
      (Stacks.FlatAffineSite.rings Lf).map f ≫
          (eqToIso (hΓ (((ea.symm.functor.obj V.unop : ↥X.affineOpens) : X.Opens)))).hom =
        (eqToIso (hΓ (((ea.symm.functor.obj U.unop : ↥X.affineOpens) : X.Opens)))).hom ≫
          (G.op ⋙ e.inverse.op ⋙ X.sheaf.obj).map f := by
    intro U V f
    ext x
    have key : ∀ y : ↥(Scheme.Γ.obj (Opposite.op
          (((ea.symm.functor.obj U.unop : ↥X.affineOpens) : X.Opens).toScheme))),
        (eqToHom (hΓ (((ea.symm.functor.obj V.unop : ↥X.affineOpens) : X.Opens)))).hom
            (((Stacks.FlatAffineSite.rings Lf).map f).hom y) =
          (X.sheaf.obj.map (Opposite.op (homOfLE (leOfHom
            ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
              (ea.symm.functor.map f.unop)))))).hom
            ((eqToHom (hΓ (((ea.symm.functor.obj U.unop : ↥X.affineOpens) : X.Opens)))).hom y) := by
      intro y
      set hle' := leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
        (ea.symm.functor.map f.unop)) with hle'_def
      rw [show ((Stacks.FlatAffineSite.rings Lf).map f).hom y =
          (X.homOfLE hle').appTop.hom y from rfl]
      have step1 : (eqToHom (hΓ (((ea.symm.functor.obj V.unop : ↥X.affineOpens) : X.Opens)))).hom
          ((X.homOfLE hle').appTop.hom y) =
        (X.sheaf.obj.map (Opposite.op (homOfLE (le_trans hle'
          (hTop (((ea.symm.functor.obj U.unop : ↥X.affineOpens) : X.Opens))).ge)))).hom y :=
        (hcast _ _).trans (happTop hle' y)
      have step2 : (eqToHom (hΓ (((ea.symm.functor.obj U.unop : ↥X.affineOpens) : X.Opens)))).hom y =
          X.sheaf.obj.map (eqToHom (congrArg Opposite.op (hTop
            (((ea.symm.functor.obj U.unop : ↥X.affineOpens) : X.Opens))))) y :=
        hcast _ y
      rw [step1, step2]
      have h1 : ∀ W : X.Opens, eqToHom (congrArg Opposite.op (hTop W)) =
          (homOfLE (hTop W).ge).op := fun W => Subsingleton.elim _ _
      rw [h1]
      show _ = ((X.sheaf.obj.map (homOfLE (hTop
          (((ea.symm.functor.obj U.unop : ↥X.affineOpens) : X.Opens))).ge).op ≫
        X.sheaf.obj.map (Opposite.op (homOfLE hle'))).hom y)
      rw [← Functor.map_comp]
      exact congrArg (fun φ => (X.sheaf.obj.map φ).hom y) (Subsingleton.elim _ _)
    exact key x
  have hringsIsoComm : (Stacks.FlatAffineSite.rings Lf) ≅
      G.op ⋙ (e.inverse.op ⋙ X.sheaf.obj) :=
    NatIso.ofComponents (fun U => eqToIso (hΓ (((ea.symm.functor.obj U.unop : ↥X.affineOpens) : X.Opens)))) hringsNat
  have hringsIso : (Stacks.FlatAffineSite.rings Lf ⋙ forget₂ CommRingCat RingCat) ≅
      G.op ⋙ (e.inverse.op ⋙ X.ringCatSheaf.obj) :=
    (CategoryTheory.Functor.whiskeringRight _ _ _).obj (forget₂ CommRingCat RingCat)
      |>.mapIso hringsIsoComm
  have hR : Presheaf.IsSheaf J
      (Stacks.FlatAffineSite.rings Lf ⋙ forget₂ CommRingCat RingCat) := by
    rw [Presheaf.isSheaf_of_iso_iff hringsIso]
    exact Functor.op_comp_isSheaf G J JLift
      ⟨e.inverse.op ⋙ X.ringCatSheaf.obj,
        Functor.op_comp_isSheaf e.inverse JLift (Opens.grothendieckTopology X) X.ringCatSheaf⟩
  let R₀ : Sheaf J RingCat.{u + 1} :=
    ⟨G.op ⋙ (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj,
      Functor.op_comp_isSheaf G J JLift (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)⟩
  let liftRing : RingCat.{u} ⥤ RingCat.{u + 1} :=
    { obj := fun R => RingCat.of (ULift.{u + 1} R)
      map := fun f => RingCat.ofHom
        (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
      map_id := by intro R; ext x; rfl
      map_comp := by intro R S T f g; ext x; rfl }
  have hPsh : Presheaf.IsSheaf JLift
      (e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing) := by
    refine Functor.op_comp_isSheaf e.inverse JLift (Opens.grothendieckTopology X)
      ⟨X.ringCatSheaf.obj ⋙ liftRing, ?_⟩
    have : CategoryTheory.Limits.ReflectsLimitsOfSize.{u, u} (forget RingCat.{u + 1}) :=
      CategoryTheory.Limits.reflectsLimits_of_reflectsIsomorphisms
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget RingCat.{u + 1})
    rw [isSheaf_iff_isSheaf_of_type]
    change Presieve.IsSheaf (Opens.grothendieckTopology X)
      ((X.ringCatSheaf.obj ⋙ forget RingCat.{u}) ⋙ uliftFunctor.{u + 1})
    apply Presieve.isSheaf_comp_uliftFunctor
    rw [← isSheaf_iff_isSheaf_of_type]
    exact Presheaf.isSheaf_comp_of_isSheaf _ _ (forget RingCat.{u}) X.ringCatSheaf.property
  have hθkey : ∀ (Y Y' : (AsSmall.{u + 1} (↥X.affineOpens))ᵒᵖ) (f : Y ⟶ Y')
      (y : ↥(Scheme.Γ.obj (Opposite.op
        (((ea.symm.functor.obj Y.unop : ↥X.affineOpens) : X.Opens).toScheme)))),
      ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).symm.hom.app (Opposite.op (G.obj Y'.unop))).hom
        ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
          (sheafificationIso ⟨e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing, hPsh⟩)).hom.app (Opposite.op (G.obj Y'.unop))).hom
        (ULift.up ((eqToHom (hΓ (((ea.symm.functor.obj Y'.unop : ↥X.affineOpens) : X.Opens)))).hom
          ((X.homOfLE (leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
            (ea.symm.functor.map f.unop)))).appTop.hom y))))) =
      ((R₀.obj.map f).hom ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).symm.hom.app (Opposite.op (G.obj Y.unop))).hom
        ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
          (sheafificationIso ⟨e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing, hPsh⟩)).hom.app _).hom
        (ULift.up ((eqToHom (hΓ (((ea.symm.functor.obj Y.unop : ↥X.affineOpens) : X.Opens)))).hom y))))) := by
    intro Y Y' f
    set AY := ((ea.symm.functor.obj Y.unop : ↥X.affineOpens) : X.Opens) with hAY_def
    set AY' := ((ea.symm.functor.obj Y'.unop : ↥X.affineOpens) : X.Opens) with hAY'_def
    set hle' := leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
      (ea.symm.functor.map f.unop)) with hle'_def
    intro y
    have step1 : (eqToHom (hΓ AY')).hom ((X.homOfLE hle').appTop.hom y) =
        (X.sheaf.obj.map (Opposite.op (homOfLE (le_trans hle' (hTop AY).ge)))).hom y :=
      (hcast AY' _).trans (happTop hle' y)
    have stepA : ULift.up ((X.sheaf.obj.map (Opposite.op (homOfLE (le_trans hle' (hTop AY).ge)))).hom y) =
        ((e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing).map (Opposite.op (G.map f.unop))).hom
          (ULift.up ((X.sheaf.obj.map (Opposite.op (homOfLE (hTop AY).ge))).hom y)) := by
      show ULift.up ((X.sheaf.obj.map (Opposite.op (homOfLE (le_trans hle' (hTop AY).ge)))).hom y) =
        ULift.up ((X.sheaf.obj.map (Opposite.op (homOfLE hle'))).hom
          ((X.sheaf.obj.map (Opposite.op (homOfLE (hTop AY).ge))).hom y))
      congr 1
      show (X.sheaf.obj.map (Opposite.op (homOfLE (le_trans hle' (hTop AY).ge)))).hom y =
        ((X.sheaf.obj.map (Opposite.op (homOfLE (hTop AY).ge)) ≫
          X.sheaf.obj.map (Opposite.op (homOfLE hle')))).hom y
      rw [← Functor.map_comp]
      exact congrArg (fun φ => (X.sheaf.obj.map φ).hom y) (Subsingleton.elim _ _)
    have stepB : ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
          (sheafificationIso ⟨e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing, hPsh⟩)).hom.app (Opposite.op (G.obj Y'.unop))).hom
        (((e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing).map (Opposite.op (G.map f.unop))).hom
          (ULift.up ((X.sheaf.obj.map (Opposite.op (homOfLE (hTop AY).ge))).hom y)))) =
      ((((presheafToSheaf JLift RingCat.{u + 1}).obj
          (e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing)).obj.map (Opposite.op (G.map f.unop))).hom
        ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
          (sheafificationIso ⟨e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing, hPsh⟩)).hom.app (Opposite.op (G.obj Y.unop))).hom
          (ULift.up ((X.sheaf.obj.map (Opposite.op (homOfLE (hTop AY).ge))).hom y)))) := by
      exact ConcreteCategory.congr_hom
        (((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
          (sheafificationIso ⟨e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing, hPsh⟩)).hom.naturality
            (Opposite.op (G.map f.unop)))
        (ULift.up ((X.sheaf.obj.map (Opposite.op (homOfLE (hTop AY).ge))).hom y))
    have stepC : ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).symm.hom.app (Opposite.op (G.obj Y'.unop))).hom
        ((((presheafToSheaf JLift RingCat.{u + 1}).obj
            (e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing)).obj.map (Opposite.op (G.map f.unop))).hom
          ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
            (sheafificationIso ⟨e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing, hPsh⟩)).hom.app (Opposite.op (G.obj Y.unop))).hom
            (ULift.up ((X.sheaf.obj.map (Opposite.op (homOfLE (hTop AY).ge))).hom y))))) =
      ((R₀.obj.map f).hom ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).symm.hom.app (Opposite.op (G.obj Y.unop))).hom
        ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
          (sheafificationIso ⟨e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing, hPsh⟩)).hom.app (Opposite.op (G.obj Y.unop))).hom
          (ULift.up ((X.sheaf.obj.map (Opposite.op (homOfLE (hTop AY).ge))).hom y))))) := by
      exact ConcreteCategory.congr_hom
        (((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).symm.hom.naturality
            (Opposite.op (G.map f.unop)))
        ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso (sheafificationIso ⟨e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing, hPsh⟩)).hom.app (Opposite.op (G.obj Y.unop))).hom (ULift.up ((X.sheaf.obj.map (Opposite.op (homOfLE (hTop AY).ge))).hom y)))
    have stepD : (eqToHom (hΓ AY)).hom y =
        (X.sheaf.obj.map (Opposite.op (homOfLE (hTop AY).ge))).hom y := by
      rw [hcast AY y]
      exact congrArg (fun φ => (X.sheaf.obj.map φ).hom y) (Subsingleton.elim _ _)
    rw [step1]
    erw [stepA, stepB, stepC, stepD] <;> rfl
  let θ : Stacks.UniverseLift.RingTransport CategoryTheory.Equivalence.refl
      R₀.obj (⟨Stacks.FlatAffineSite.rings Lf ⋙ forget₂ CommRingCat RingCat, hR⟩ :
        Sheaf J RingCat.{u}).obj :=
    { iso := fun U => (eqToIso (hΓ _)).commRingCatIsoToRingEquiv.trans
        (ULift.ringEquiv.symm.trans
          ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
            (sheafificationIso ⟨e.inverse.op ⋙ X.ringCatSheaf.obj ⋙ liftRing, hPsh⟩)).app
              (Opposite.op (G.obj U.unop))).ringCatIsoToRingEquiv.trans
            ((((sheafToPresheaf JLift RingCat.{u + 1}).mapIso
              (zariskiLiftedCommRingSheaf.{u, u + 1} X).2).symm.app
                (Opposite.op (G.obj U.unop))).ringCatIsoToRingEquiv)))
      naturality := fun {Y Y'} f x => by
        simp only [RingEquiv.trans_apply]
        exact hθkey Y Y' f x
    }
  haveI : CategoryTheory.Equivalence.refl.inverse.IsContinuous J J :=
    inferInstanceAs ((𝟭 _).IsContinuous J J)
  let M₀ : SheafOfModules.{u + 1} R₀ :=
    ⟨(PresheafOfModules.pushforward₀ G
      ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj)).obj M.val,
      Functor.op_comp_isSheaf G J JLift ⟨M.val.presheaf, M.isSheaf⟩⟩
  let M' : SheafOfModules.{u + 1}
      (⟨Stacks.FlatAffineSite.rings Lf ⋙ forget₂ CommRingCat RingCat, hR⟩ :
        Sheaf J RingCat.{u}) :=
    θ.sheafFunctor.obj M₀
  haveI : M.IsQuasicoherent := hM
  have hMOn : Stacks.SheafOfModules.IsQuasicoherentOnSite M :=
    Stacks.SheafOfModules.isQuasicoherentOnSite_of_isQuasicoherent M
  haveI : G.Full := by
    show ((AsSmall.equiv : (↥X.affineOpens) ≌
      AsSmall.{u + 1} (↥X.affineOpens)).symm.functor ⋙
        (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X) ⋙ e.functor).Full
    infer_instance
  haveI : G.Faithful := by
    show ((AsSmall.equiv : (↥X.affineOpens) ≌
      AsSmall.{u + 1} (↥X.affineOpens)).symm.functor ⋙
        (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X) ⋙ e.functor).Faithful
    infer_instance
  haveI : G.IsCoverDense JLift := by
    refine ⟨fun U => ?_⟩
    show Sieve.coverByImage G U ∈
      e.inverse.inducedTopology (Opens.grothendieckTopology X) U
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    refine (Opens.grothendieckTopology X).superset_covering ?_
      (Functor.is_cover_of_isCoverDense (Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X)
        (Opens.grothendieckTopology X) (e.inverse.obj U))
    intro Y f hf
    obtain ⟨Z, t, g, hfac⟩ := hf
    rw [Sieve.mem_functorPushforward_inverse, ← hfac, Functor.map_comp, CategoryTheory.Category.assoc]
    exact (Sieve.coverByImage G U).downward_closed
      (Presieve.in_coverByImage G (Y := ea.functor.obj Z) _) _
  haveI : G.IsCocontinuous J JLift := by
    show G.IsCocontinuous (G.inducedTopology JLift) JLift
    rw [← Functor.restrictedTopology_eq_inducedTopology]
    infer_instance
  haveI : ∀ U : AsSmall.{u + 1} (↥X.affineOpens), HasWeakSheafify (J.over U)
      AddCommGrpCat.{u + 1} := fun U =>
    (Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{u + 1}
      (J.over U)).isRightAdjoint
  haveI : ∀ U : AsSmall.{u + 1} (↥X.affineOpens),
      (J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    fun U => Stacks.AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{u + 1} _
  haveI : ∀ V : AsSmall.{u + 1} X.Opens, HasWeakSheafify (JLift.over V)
      AddCommGrpCat.{u + 1} := fun V =>
    (Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{u + 1}
      (JLift.over V)).isRightAdjoint
  haveI : ∀ V : AsSmall.{u + 1} X.Opens,
      (JLift.over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    fun V => Stacks.AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{u + 1} _
  haveI : ∀ (U : AsSmall.{u + 1} (↥X.affineOpens)) (X : (Over (G.obj U))ᵒᵖ),
      CategoryTheory.Limits.HasLimitsOfShape (StructuredArrow X (Over.post G).op) AddCommGrpCat.{u + 1} :=
    fun U X => CategoryTheory.Limits.hasLimitsOfShape_of_essentiallySmall.{u + 1} _ _
  haveI : ∀ X : (AsSmall.{u + 1} X.Opens)ᵒᵖ,
      CategoryTheory.Limits.HasLimitsOfShape (StructuredArrow X G.op) AddCommGrpCat.{u + 1} :=
    fun X => CategoryTheory.Limits.hasLimitsOfShape_of_essentiallySmall.{u + 1} _ _
  have hM₀on : Stacks.SheafOfModules.IsQuasicoherentOnSite M₀ := by
    have h := (Stacks.Sheaves.SpecialCocontinuous.isQuasicoherentOnSite_iff J JLift G
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) M).mp hMOn
    refine ⟨fun U => ?_⟩
    obtain ⟨I, V, f, hcover, hpres⟩ := h.locally_hasGlobalPresentation U
    refine ⟨I, V, f, hcover, fun i => ?_⟩
    have e : (Stacks.DenseSubsiteModules.moduleRestriction J JLift G
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)).obj M = M₀ := rfl
    rw [← e]
    exact hpres i
  have hM' : Stacks.SheafOfModules.IsQuasicoherentOnSite M' :=
    Stacks.SheafOfModules.CoefficientChange.isQuasicoherentOnSite_restrictCoefficients.{u + 1, u, u + 1, u + 1, u + 1}
      R₀ _ θ.iso (fun f a => θ.naturality f a) M₀ hM₀on
  have hQ : ∀ ⦃U V : AsSmall.{u + 1} (↥X.affineOpens)⦄ (f : U ⟶ V),
      (⊤ : MorphismProperty _) f → Flat (Lf.map f) := by
    intro U V f _
    show Flat (X.homOfLE (leOfHom ((Stacks.AlgebraicGeometry.Scheme.affineOpensToOpens X).map
      (ea.symm.functor.map f))))
    infer_instance
  haveI : (⊤ : MorphismProperty (AsSmall.{u + 1} (↥X.affineOpens))).IsStableUnderBaseChange :=
    ⟨fun _ _ => trivial⟩
  haveI : (⊤ : MorphismProperty (AsSmall.{u + 1} (↥X.affineOpens))).IsStableUnderComposition :=
    ⟨fun _ _ _ _ => trivial⟩
  have hcart : IsIso (Stacks.PresheafOfModules.restrictionBaseChange M'.val
      (ea.functor.map (homOfLE (show ((⟨V', hV'⟩ : ↥X.affineOpens) : X.Opens) ≤
        ((⟨V, hV⟩ : ↥X.affineOpens) : X.Opens) from hle))).op) :=
    Stacks.FlatAffineSite.isIso_restrictionBaseChange_of_isQuasicoherentOnSite.{_, 0, _, _, _}
      (L := Lf) (Q := ⊤) (J := J) hR hQ hL hJ hcov M' hM' _
  have hmorph : G.map (ea.functor.map (homOfLE (show ((⟨V', hV'⟩ : ↥X.affineOpens) : X.Opens) ≤
        ((⟨V, hV⟩ : ↥X.affineOpens) : X.Opens) from hle))) =
      e.functor.map (homOfLE hle) := by
    apply e.symm.functor.map_injective
    exact Subsingleton.elim _ _
  have hcartAll : ∀ ⦃A B : (AsSmall.{u + 1} (↥X.affineOpens))ᵒᵖ⦄ (f : A ⟶ B),
      IsIso (Stacks.PresheafOfModules.restrictionBaseChange M'.val f) :=
    fun {A B} f =>
      Stacks.FlatAffineSite.isIso_restrictionBaseChange_of_isQuasicoherentOnSite.{_, 0, _, _, _}
        (L := Lf) (Q := ⊤) (J := J) hR hQ hL hJ hcov M' hM' f.unop
  have hcartM' : Stacks.ModulesOnACategory.ChaoticComparison.IsCartesianPresheaf M'.val :=
    (Stacks.ModulesOnACategory.ChaoticComparison.isCartesianPresheaf_iff_isIso_restrictionBaseChange.{u + 1, u + 1, u + 1, u}
      M'.val).mpr hcartAll
  have hcartM₀ : Stacks.ModulesOnACategory.ChaoticComparison.IsCartesianPresheaf M₀.val :=
    (θ.isCartesianPresheaf_functor_obj_iff M₀.val).mp hcartM'
  have hM₀iso := (Stacks.ModulesOnACategory.ChaoticComparison.isCartesianPresheaf_iff_isIso_restrictionBaseChange.{u + 1, u + 1, u + 1, u + 1}
    (R := G.op ⋙ (zariskiLiftedCommRingSheaf.{u, u + 1} X).1.obj) M₀.val).mp hcartM₀
    (ea.functor.map (homOfLE (show ((⟨V', hV'⟩ : ↥X.affineOpens) : X.Opens) ≤
      ((⟨V, hV⟩ : ↥X.affineOpens) : X.Opens) from hle))).op
  exact hM₀iso

end HodgeAtoms.SchemeEtaleZariski

