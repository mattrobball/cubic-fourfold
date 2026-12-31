module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_etale_vanishing
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.OlssonLaszloSituation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_affine_vanishing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.common_predecessor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuousAux
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.VanishingAlongAContinuousFunctor
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.AcyclicityForAContinuousPushforward
import StacksFrontier.Homology.CompositeCollapse
import StacksFrontier.AlgebraicGeometry.Spaces.Topologies.SpacesEtaleAffineVanishing
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentRestrictionOfUniv
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import StacksFrontier.Topology.Sheaves.Cohomology.Vanishing.NoetherianSpaces
import StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.ModuleCohomologyOverObjectVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedExactFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_h1_vanish
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_qcoherent_locality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GrothendieckAbelian
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SitePointStalkAdditive
import TauCeti.CategoryTheory.ConcreteCategory.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))

set_option quotPrecheck false in
local notation "CechD" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)

/-- Enough injectives for sheaves of modules over the degree-`n` structure ring in
universe `u + 1`, from the Grothendieck-abelian instance at independent universes. -/
private noncomputable instance (priority := 1000) enoughInjectivesDegreeRing
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ) :
    EnoughInjectives (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))) := by
  haveI : HasWeakSheafify (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} := inferInstance
  haveI : (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} := inferInstance
  exact @Stacks.SheafOfModules.enoughInjectivesU.{0, u + 1, u + 1} _ _ _ _
    (inferInstanceAs (HasWeakSheafify (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}))
    (inferInstanceAs ((etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1}))


/-- The small étale site of an algebraic space has sheafification for abelian groups
in the same universe. -/
private noncomputable instance (priority := 1000) hasSheafifyDegreeEtale
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ) :
    HasSheafify (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} := by infer_instance

/-- The small étale site of an algebraic space is locally bijective for abelian groups
in the same universe. -/
private noncomputable instance (priority := 1000) wEqualsDegreeEtale
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ) :
    (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} := by infer_instance

/-- Slices of the small étale site of an algebraic space have sheafification for abelian
groups in the same universe. -/
private noncomputable instance (priority := 1000) hasSheafifyDegreeEtaleOver
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    (X : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor) :
    HasSheafify ((etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).over X)
      AddCommGrpCat.{u + 1} := by infer_instance

/-- Slices of the small étale site of an algebraic space are locally bijective for abelian
groups in the same universe. -/
private noncomputable instance (priority := 1000) wEqualsDegreeEtaleOver
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    (X : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor) :
    ((etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).over X).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} := by infer_instance

/-- Restriction of an injective total module to a degree has no higher cohomology over
any degree chart. -/
private theorem acyclic_degreeModuleRestriction_injective
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    {Z : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
    (hZ : Injective Z) (p : ℕ) (hp : 0 < p) :
    Limits.IsZero (Stacks.Cohomology.moduleCohomology.{u + 1, u + 1, u + 1, u + 1}
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor)) V p
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj Z)) := by
  haveI : (SimplicialSpaceEtaleSite.degreeInclusion D n).IsContinuous
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology D) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n H)⟩
  haveI := preservesCoveringPullbacks_degreeInclusion (D := D) n
  haveI : HasExt (Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}) := HasExt.standard _
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  refine Stacks.Cohomology.isZero_moduleCohomology_of_subsingleton_sheafH_over _ V (m + 1) _ ?_
  have h : Subsingleton (CategoryTheory.Abelian.Ext.{u + 1}
      ((presheafToSheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        AddCommGrpCat.{u + 1}).obj
        (uliftYoneda.{u + 1, u + 1}.obj V ⋙ AddCommGrpCat.free))
      (((SimplicialSpaceEtaleSite.degreeInclusion D n).sheafPushforwardContinuous
        AddCommGrpCat.{u + 1} (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (SimplicialSpaceEtaleSite.topology D)).obj
        ((SheafOfModules.toSheaf _).obj
          (Z : SheafOfModules.{u + 1}
            (Stacks.SheafOfModules.Tensor.ringSheaf (SimplicialSpaceEtaleSite.structureSheaf D))))) (m + 1)) :=
    @Stacks.CechSite.injective_module_subsingleton_ext_of_continuous.{u + 1, 0, u + 1, u + 1, u + 1, u + 1, u + 1}
      _ _ ({ C := SimplicialSpaceEtaleSite D,
              J := SimplicialSpaceEtaleSite.topology D,
              O := SimplicialSpaceEtaleSite.structureSheaf D }) _ _ _ _ _ _ Z hZ V (m + 1) (Nat.succ_pos m)
  have h2 := Stacks.CohomologyVanishing.subsingleton_ext_of_iso_source
    ((presheafToSheaf _ _).mapIso (Functor.isoWhiskerRight
      (uliftYonedaIsoYoneda.{u + 1, u + 1}.app V) AddCommGrpCat.free)) (m + 1) h
  haveI : Limits.PreservesFiniteColimits
      ((etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).overPullback
        AddCommGrpCat.{u + 1} V) :=
    Stacks.Cohomology.LocalizedSite.preservesFiniteColimits_overPullback
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) V
  haveI : HasSheafify (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} := hasSheafifyDegreeEtale n
  haveI : ∀ X : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor,
      HasSheafify ((etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).over X)
        AddCommGrpCat.{u + 1} := fun X => hasSheafifyDegreeEtaleOver n X
  haveI : ((etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).overPullback
        AddCommGrpCat.{u + 1} V).PreservesInjectiveObjects :=
    Stacks.Cohomology.LocalizedSite.preservesInjectiveObjects_overPullback.{u + 1, u + 1, u + 1}
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) V
  have h3 : Subsingleton (Sheaf.H'
      ((SheafOfModules.toSheaf _).obj ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj Z))
      (m + 1) V : AddCommGrpCat.{u + 1}) := by
    rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq]
    exact h2
  exact (Stacks.Cohomology.OverObjectCohomology.subsingleton_H_over_iff_subsingleton_H'.{u + 1}
    (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) V
    (Functor.sheafAdjunctionContinuous (Over.forget V) AddCommGrpCat.{u + 1}
      ((etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).over V)
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor))
    ((SheafOfModules.toSheaf _).obj ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj Z))
    (m + 1)).mpr h3

/-- The degree-`n` restriction of a quasi-coherent total module is quasi-coherent. -/
private theorem isQuasicoherent_degreeModuleRestriction_obj
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    {F : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
    (hF : SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) F) :
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj F) := by
  haveI : (SimplicialSpaceEtaleSite.degreeInclusion D n).IsContinuous
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology D) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n H)⟩
  haveI : (SimplicialSpaceEtaleSite.degreeInclusion D n).IsCocontinuous
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology D) :=
    simplicial_degreeInclusion_isCocontinuous_aux D n
  haveI : ∀ X : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor,
      (Over.post (SimplicialSpaceEtaleSite.degreeInclusion D n)).IsContinuous
        ((etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).over X)
        ((SimplicialSpaceEtaleSite.topology D).over
          ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj X)) :=
    fun X => Stacks.CategoryTheory.Functor.isContinuous_overPost _ _ _ X
  haveI : F.IsQuasicoherent := hF
  have hFsite : Stacks.SheafOfModules.IsQuasicoherentOnSite F :=
    Stacks.SheafOfModules.IsQuasicoherentOnSite.of_isQuasicoherent F
  let eSheaf : (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor) ≅
      ((SimplicialSpaceEtaleSite.degreeInclusion D n).sheafPushforwardContinuous
        CommRingCat.{u + 1} (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (SimplicialSpaceEtaleSite.topology D)).obj
        (SimplicialSpaceEtaleSite.structureSheaf D) :=
    { hom := ⟨(simplicialDegreeStructureSheafIso n).hom⟩
      inv := ⟨(simplicialDegreeStructureSheafIso n).inv⟩
      hom_inv_id := by
        apply Sheaf.hom_ext
        exact (simplicialDegreeStructureSheafIso n).hom_inv_id
      inv_hom_id := by
        apply Sheaf.hom_ext
        exact (simplicialDegreeStructureSheafIso n).inv_hom_id }
  haveI : IsIso (⟨(simplicialDegreeStructureSheafIso n).hom⟩ :
      (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor) ⟶
      ((SimplicialSpaceEtaleSite.degreeInclusion D n).sheafPushforwardContinuous
        CommRingCat.{u + 1} (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (SimplicialSpaceEtaleSite.topology D)).obj
        (SimplicialSpaceEtaleSite.structureSheaf D)) :=
    ⟨⟨eSheaf.inv, ⟨eSheaf.hom_inv_id, eSheaf.inv_hom_id⟩⟩⟩
  let φ : ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor) ⟶
      ((SimplicialSpaceEtaleSite.degreeInclusion D n).sheafPushforwardContinuous
        RingCat.{u + 1} (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (SimplicialSpaceEtaleSite.topology D)).obj
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) :=
    (sheafCompose (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
      (⟨(simplicialDegreeStructureSheafIso n).hom⟩ :
        (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor) ⟶
        ((SimplicialSpaceEtaleSite.degreeInclusion D n).sheafPushforwardContinuous
          CommRingCat.{u + 1} (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
          (SimplicialSpaceEtaleSite.topology D)).obj
          (SimplicialSpaceEtaleSite.structureSheaf D))
  haveI : IsIso φ := Functor.map_isIso _ _
  have hsite := Stacks.SheafOfModules.SiteTransport.isQuasicoherentOnSite_pushforward_ofUniv.{u + 1, u + 1, u + 1, u + 1, u + 1, 0}
    (SimplicialSpaceEtaleSite.degreeInclusion D n) φ inferInstance F hFsite
  have hE : (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj F =
      (SheafOfModules.pushforward φ).obj F := by
    have h := congrArg (fun G => G.obj F) (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)
    dsimp only at h
    exact h
  rw [hE]
  haveI := hsite
  haveI : ∀ X : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor,
      HasSheafify ((etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).over X)
        AddCommGrpCat.{u + 1} := fun X => inferInstance
  haveI : ∀ X : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor,
      ((etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor).over X).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} := fun X => inferInstance
  exact Stacks.SheafOfModules.IsQuasicoherentOnSite.isQuasicoherent
    (M := (SheafOfModules.pushforward φ).obj F) hsite

/-- Higher module cohomology vanishes on an affine chart of the relative Čech total site. -/
@[blueprint "relative_cech_total_qc_affine_vanishing"]
theorem total_vanishing
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f) (a : SmoothAtlas S.toSchPseudofunctor)
    (hX : IsDeligneMumford X)
    [HasSheafify (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
        (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)))
      AddCommGrpCat.{u + 1}]
    [CategoryTheory.GrothendieckTopology.WEqualsLocallyBijective
      (SimplicialSpaceEtaleSite.topology
        (strictifyRepresentedDiagram
          (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
          (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)))
      AddCommGrpCat.{u + 1}]
    [EnoughInjectives (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (W : SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram
        (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
        (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)))
    (hW : ∃ (A : Scheme.{u}) (_ : IsAffine A),
      Nonempty ((_root_.HodgeAtoms.Stack.SimplicialSpaceEtaleSite.obj W).left ≅
        AlgSpace.ofScheme.obj A))
    (p : ℕ) (hp : 0 < p)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
    (hF : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) F) :
    Limits.IsZero (Stacks.Cohomology.moduleCohomology
      (ringCatSheaf (TotalRing X hS f hf a)) W p F) := by
  classical
  obtain ⟨A, hA, ⟨eSpace⟩⟩ := hW
  obtain ⟨n, W₀, hW₀eq⟩ : ∃ (n : SemiSimplexCategoryᵒᵖ)
      (W₀ : AlgebraicSpaceEtaleObject (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor),
      (SimplicialSpaceEtaleSite.degreeInclusion (CechD X hS f hf a) n).obj W₀ = W :=
    ⟨_, _, SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total W⟩
  have hW₀aff : IsAffineEtaleObject W₀ := (isAffineEtaleObject_iff W₀).2 ⟨A, hA, ⟨
    eqToIso (SimplicialSpaceEtaleSite.degreeInclusion_obj_space n W₀).symm ≪≫
    eqToIso (congrArg Comma.left
      (SimplicialSpaceEtaleSite.obj_eq ((SimplicialSpaceEtaleSite.degreeInclusion (CechD X hS f hf a) n).obj W₀))).symm ≪≫
    eqToIso (congrArg (fun U => (SimplicialSpaceEtaleSite.obj U).left) hW₀eq) ≪≫ eSpace⟩⟩
  haveI : HasSheafify (etaleTopology (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} := inferInstance
  haveI : (etaleTopology (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} := inferInstance
  have hFdeg : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor))
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n).obj F) :=
    isQuasicoherent_degreeModuleRestriction_obj n hF
  have hdeg : Limits.IsZero (Stacks.Cohomology.moduleCohomology
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor)) W₀ p
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n).obj F)) :=
    etale_vanishing (algebraicSpace_isDeligneMumford ((CechD X hS f hf a).obj n)) W₀ hW₀aff p hp _ hFdeg
  haveI : HasSheafify (etaleTopology (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor)
      AddCommGrpCat.{u + 1} := inferInstance
  haveI : (etaleTopology (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} := inferInstance
  haveI hPresFlG : Limits.PreservesFiniteLimits (SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n) :=
    (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor (CechD X hS f hf a) n).1
  haveI : (SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n).Additive :=
    SimplicialSpaceEtaleSite.degreeModuleRestriction_additive _ _
  haveI : HasExt (Sheaf (etaleTopology (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor)
      AddCommGrpCat.{u + 1}) := HasExt.standard _
  haveI hTdegAddAb : @CategoryTheory.Functor.Additive _ _ _ _
      (inferInstance : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor)))).toPreadditive _
      (SheafOfModules.evaluation
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor))
        (Opposite.op W₀)) := by
    dsimp only [SheafOfModules.evaluation]
    infer_instance
  haveI hTtotAddAb : @CategoryTheory.Functor.Additive _ _ _ _
      ((inferInstance : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))).toPreadditive _
      (SheafOfModules.evaluation
        (ringCatSheaf (TotalRing X hS f hf a))
        (Opposite.op W)) := by
    dsimp only [SheafOfModules.evaluation]
    infer_instance
  have hGAdd : @CategoryTheory.Functor.Additive _ _ _ _ ((inferInstance : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))).toPreadditive
      (inferInstance : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor)))).toPreadditive
      (SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n) := by
    letI : Limits.PreservesFiniteLimits
        (SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n) := hPresFlG
    letI : (SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n).PreservesZeroMorphisms :=
      ⟨fun X Y => by
        rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq] <;> rfl⟩
    exact CategoryTheory.Functor.additive_of_preserves_binary_products _
  haveI hCompAddAb : @CategoryTheory.Functor.Additive _ _ _ _
      ((inferInstance : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))).toPreadditive _
      (((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n) ⋙
      SheafOfModules.evaluation
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor))
        (Opposite.op W₀))) :=
    @Stacks.additive_comp _ _ _ _ _ _ _ _ _
      (SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n)
      (SheafOfModules.evaluation
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor))
        (Opposite.op W₀))
      hGAdd hTdegAddAb
  have hcomp : (((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n) ⋙
        SheafOfModules.evaluation
          (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor))
          (Opposite.op W₀)).rightDerived p).obj F ≅
      ((SheafOfModules.evaluation
          (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor))
          (Opposite.op W₀)).rightDerived p).obj
        ((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n).obj F) :=
    @Stacks.RightDerivedComp.objIsoOfAcyclicImage _ _ _ _ _ _ (inferInstance : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
      (inferInstance : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor)))) (inferInstance : Abelian (ModuleCat.{u + 1} _)) (inferInstance : HasInjectiveResolutions (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
      (enoughInjectivesDegreeRing (D := CechD X hS f hf a) n)
      (SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n)
      hGAdd hPresFlG
      (SheafOfModules.evaluation
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor))
        (Opposite.op W₀)) hTdegAddAb (SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _) _
      (fun m hm => @Stacks.CategoryTheory.Functor.isZero_rightDerived_of_exactFunctor _ _ _ _
        (inferInstance : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))) (inferInstance : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor)))) _
        (SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n)
        hGAdd
        (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor (CechD X hS f hf a) n) F m hm)
    (fun Z hZ m hm => acyclic_degreeModuleRestriction_injective (n := n) (V := W₀) (hZ := hZ) (p := m) (hp := hm)) p
  have hzeroComp : Limits.IsZero
      (((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n ⋙
        SheafOfModules.evaluation
          (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor))
          (Opposite.op W₀)).rightDerived p).obj F) := by
    have h1 : Limits.IsZero (((SheafOfModules.evaluation
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor))
        (Opposite.op W₀)).rightDerived p).obj
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n).obj F)) := by
      simpa only [Stacks.Cohomology.moduleCohomology] using hdeg
    exact h1.of_iso hcomp
  have htype : ∀ Z : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)),
      (↑(Z.val.obj (Opposite.op W)) : Type (u + 1)) =
        ↑(((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n).obj Z).val.obj
          (Opposite.op W₀)) :=
    fun Z => (congrArg (fun U => (↑(Z.val.obj (Opposite.op U)) : Type (u + 1))) hW₀eq.symm).trans
      (SimplicialSpaceEtaleSite.degreeModuleRestriction_obj_carrier_eq n Z W₀).symm
  have eforget : (SheafOfModules.evaluation
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (CechD X hS f hf a))) (Opposite.op W)) ⋙
        forget₂ (ModuleCat.{u + 1} _) AddCommGrpCat.{u + 1} ≅
      (SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n ⋙
        SheafOfModules.evaluation
          (ringCatSheaf (structureSheafCommRing (ofAlgSpace ((CechD X hS f hf a).obj n)).toSchPseudofunctor))
          (Opposite.op W₀)) ⋙ forget₂ (ModuleCat.{u + 1} _) AddCommGrpCat.{u + 1} :=
    NatIso.ofComponents (fun Z => eqToIso (by
      rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq]
      show AddCommGrpCat.of (Z.val.obj (Opposite.op W)) =
        AddCommGrpCat.of (Z.val.obj (Opposite.op
          ((SimplicialSpaceEtaleSite.degreeInclusion (CechD X hS f hf a) n).obj W₀)))
      rw [hW₀eq])) (fun {U V} φ => by
      ext x
      cases hW₀eq
      simp only [SheafOfModules.evaluation, Functor.comp_map, SheafOfModules.forget_map,
        AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply]
      erw [PresheafOfModules.evaluation_map, PresheafOfModules.evaluation_map]
      change (eqToIso (show AddCommGrpCat.of (V.val.obj (Opposite.op ((SimplicialSpaceEtaleSite.degreeInclusion (CechD X hS f hf a) n).obj W₀))) =
        AddCommGrpCat.of (((((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n)).obj V).val.obj (Opposite.op W₀))) from by
        rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq]
        rfl)).hom
          (φ.val.app (Opposite.op ((SimplicialSpaceEtaleSite.degreeInclusion (CechD X hS f hf a) n).obj W₀)) x) =
        ((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n).map φ).val.app
          (Opposite.op W₀)
          ((eqToIso (show AddCommGrpCat.of (U.val.obj (Opposite.op ((SimplicialSpaceEtaleSite.degreeInclusion (CechD X hS f hf a) n).obj W₀))) =
        AddCommGrpCat.of (((((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n)).obj U).val.obj (Opposite.op W₀))) from by
        rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq]
        rfl)).hom x)
      erw [SimplicialSpaceEtaleSite.degreeModuleRestriction_map_val_app_apply]
      simp only [eqToIso.hom]
      have hX : cast (SimplicialSpaceEtaleSite.degreeModuleRestriction_obj_carrier_eq n U W₀)
          ((eqToHom (show AddCommGrpCat.of (U.val.obj (Opposite.op ((SimplicialSpaceEtaleSite.degreeInclusion (CechD X hS f hf a) n).obj W₀))) =
        AddCommGrpCat.of (((((SimplicialSpaceEtaleSite.degreeModuleRestriction (CechD X hS f hf a) n)).obj U).val.obj (Opposite.op W₀))) from by
        rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq]
        rfl)) x) = x :=
        eq_of_heq ((cast_heq _ _).trans (TauCeti.eqToHom_apply_heq _ x))
      rw [hX]
      exact eq_of_heq ((TauCeti.eqToHom_apply_heq _ _).trans (cast_heq _ _).symm))
  have hzero := @Stacks.CategoryTheory.Functor.isZero_rightDerived_of_iso_comp_forget₂_spacesEtaleAffineVanishing _ _
      (inferInstance : Abelian (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
      (inferInstance : HasInjectiveResolutions (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
      _ _ _ _ _ _ hTtotAddAb hCompAddAb eforget p F hzeroComp
  exact hzero

end HodgeAtoms.Stack
