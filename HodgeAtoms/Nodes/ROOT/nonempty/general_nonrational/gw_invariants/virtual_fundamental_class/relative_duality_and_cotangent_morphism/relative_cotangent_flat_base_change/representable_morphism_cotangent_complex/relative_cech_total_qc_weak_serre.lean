module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site.api
public import StacksCore.CategoryTheory.Abelian.SerreClass.Weak
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_weak_serre_aux2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_degree_restr_slice_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_space_etale_qc_of_cartesian_degreewise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_face_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f :
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj _ ⟶
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)

set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))

/-- Quasi-coherent modules on the relative Čech total site form a weak Serre class. -/
@[blueprint "relative_cech_total_qc_weak_serre"]
theorem isWeakSerreClass_isQuasicoherent_totalRing
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f) (a : SmoothAtlas S.toSchPseudofunctor)
    (hX : IsDeligneMumford X) :
    Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass
      (SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))) := by
  classical
  let D : SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
    strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
  let E : SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme)
        (𝟙 S.toSchPseudofunctor) a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).2.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).2.2)
  let g : D ⟶ E := relativeCechDiagramMap f a.map
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).2.2)
  have hflat : ∀ {k m : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ m),
      Limits.PreservesFiniteLimits (modulePullback (Ring (D.obj m)) (Ring (D.obj k))
        (EtMap (D.obj k) (D.obj m) (D.map φ))) := by
    intro k m φ
    haveI := derivedSheafLocallySmall (ringCatSheaf (Ring (D.obj m)))
    haveI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (Ring (D.obj m)))) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    haveI := derivedSheafLocallySmall (ringCatSheaf (Ring (D.obj k)))
    haveI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (Ring (D.obj k)))) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    exact (relativeCechDiagramMap_face_baseChange g φ
      (relativeCechDiagram_target_map_smooth hf.2.1 a.isSmooth.1 a.map a.isSmooth
        (fun t => (relativeCechAlgebraicSpaceModels hS f hf a t).2.2) φ)
      (relativeCechDiagramMap_reindex_isPullback f a.map
        (fun t => (relativeCechAlgebraicSpaceModels hS f hf a t).1.2)
        (fun t => (relativeCechAlgebraicSpaceModels hS f hf a t).2.2) φ)).1.1
  have hsmall : ∀ n : SemiSimplexCategoryᵒᵖ,
      Stacks.CategoryTheory.ObjectProperty.IsWeakSerreClass
        (SheafOfModules.isQuasicoherent
          (ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))) :=
    fun n => isWeakSerreClass_isQuasicoherent_smallRing_aux (algebraicSpace_isDeligneMumford (D.obj n))
  have hdegRestrK : ∀ {M N : SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
      (f : M ⟶ N) (kk : KernelFork f), IsLimit kk → M.IsQuasicoherent → N.IsQuasicoherent →
      ∀ n : SemiSimplexCategoryᵒᵖ,
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj kk.pt).IsQuasicoherent := by
    intro M N f kk hk hM hN n
    haveI : Limits.PreservesFiniteLimits (SimplicialSpaceEtaleSite.degreeModuleRestriction D n) :=
      CategoryTheory.exactFunctor.preservesFiniteLimits
        (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor D n)
    have hk' := KernelFork.mapIsLimit kk hk (SimplicialSpaceEtaleSite.degreeModuleRestriction D n)
    haveI := hsmall n
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))).prop_of_isLimit_kernelFork hk'
      (degreeModuleRestriction_isQuasicoherent_aux n hM)
      (degreeModuleRestriction_isQuasicoherent_aux n hN)
  have hdegRestrC : ∀ {M N : SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
      (f : M ⟶ N) (cc : CokernelCofork f), IsColimit cc → M.IsQuasicoherent → N.IsQuasicoherent →
      ∀ n : SemiSimplexCategoryᵒᵖ,
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj cc.pt).IsQuasicoherent := by
    intro M N f cc hc hM hN n
    haveI : Limits.PreservesFiniteColimits (SimplicialSpaceEtaleSite.degreeModuleRestriction D n) :=
      CategoryTheory.exactFunctor.preservesFiniteColimits
        (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor D n)
    have hc' := CokernelCofork.mapIsColimit cc hc (SimplicialSpaceEtaleSite.degreeModuleRestriction D n)
    haveI := hsmall n
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))).prop_of_isColimit_cokernelCofork hc'
      (degreeModuleRestriction_isQuasicoherent_aux n hM)
      (degreeModuleRestriction_isQuasicoherent_aux n hN)
  have hdegRestrE : ∀ (S : ShortComplex (SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))),
      S.ShortExact → S.X₁.IsQuasicoherent → S.X₃.IsQuasicoherent →
      ∀ n : SemiSimplexCategoryᵒᵖ,
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj S.X₂).IsQuasicoherent := by
    intro S hS h₁ h₃ n
    haveI : Limits.PreservesFiniteLimits (SimplicialSpaceEtaleSite.degreeModuleRestriction D n) :=
      CategoryTheory.exactFunctor.preservesFiniteLimits
        (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor D n)
    haveI : Limits.PreservesFiniteColimits (SimplicialSpaceEtaleSite.degreeModuleRestriction D n) :=
      CategoryTheory.exactFunctor.preservesFiniteColimits
        (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor D n)
    have hS' := hS.map_of_exact (SimplicialSpaceEtaleSite.degreeModuleRestriction D n)
    haveI := hsmall n
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (ofAlgSpace (D.obj n)).toSchPseudofunctor))).prop_X₂_of_shortExact hS'
      (degreeModuleRestriction_isQuasicoherent_aux n h₁)
      (degreeModuleRestriction_isQuasicoherent_aux n h₃)
  have hdegK : ∀ {M N : SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
      (f : M ⟶ N) (kk : KernelFork f), IsLimit kk → M.IsQuasicoherent → N.IsQuasicoherent →
      ∀ (n : SemiSimplexCategoryᵒᵖ)
        (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      (kk.pt.over ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj V)).IsQuasicoherent := by
    intro M N f kk hk hM hN n V
    obtain ⟨hc, p, a, -, hcK, -, -⟩ := slice_counit_aux2 n V hflat
    exact simplicialDegreeRestrSlice_isQuasicoherent kk.pt n V (hdegRestrK f kk hk hM hN n)
      ⟨hc, p, a, hcK f kk hk hM hN⟩
  have hdegC : ∀ {M N : SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
      (f : M ⟶ N) (cc : CokernelCofork f), IsColimit cc → M.IsQuasicoherent → N.IsQuasicoherent →
      ∀ (n : SemiSimplexCategoryᵒᵖ)
        (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      (cc.pt.over ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj V)).IsQuasicoherent := by
    intro M N f cc hc hM hN n V
    obtain ⟨hcont, p, a, -, -, hcC, -⟩ := slice_counit_aux2 n V hflat
    exact simplicialDegreeRestrSlice_isQuasicoherent cc.pt n V (hdegRestrC f cc hc hM hN n)
      ⟨hcont, p, a, hcC f cc hc hM hN⟩
  have hdegE : ∀ (S : ShortComplex (SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))),
      S.ShortExact → S.X₁.IsQuasicoherent → S.X₃.IsQuasicoherent →
      ∀ (n : SemiSimplexCategoryᵒᵖ)
        (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      (S.X₂.over ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj V)).IsQuasicoherent := by
    intro S hS h₁ h₃ n V
    obtain ⟨hc, p, a, -, -, -, hcE⟩ := slice_counit_aux2 n V hflat
    exact simplicialDegreeRestrSlice_isQuasicoherent S.X₂ n V (hdegRestrE S hS h₁ h₃ n)
      ⟨hc, p, a, hcE S hS h₁ h₃⟩
  have hK : ∀ {M N : SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
      (f : M ⟶ N) (kk : KernelFork f), IsLimit kk → M.IsQuasicoherent → N.IsQuasicoherent →
      kk.pt.IsQuasicoherent := by
    intro M N f kk hk hM hN
    refine simplicialSpaceEtale_isQuasicoherent_of_cartesian_and_degreewise kk.pt
      (fun n V => hdegK f kk hk hM hN n V) ?_
    intro m n φ V
    exact ⟨identityChart (D.obj n), hdegK f kk hk hM hN n _⟩
  have hC : ∀ {M N : SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
      (f : M ⟶ N) (cc : CokernelCofork f), IsColimit cc → M.IsQuasicoherent → N.IsQuasicoherent →
      cc.pt.IsQuasicoherent := by
    intro M N f cc hc hM hN
    refine simplicialSpaceEtale_isQuasicoherent_of_cartesian_and_degreewise cc.pt
      (fun n V => hdegC f cc hc hM hN n V) ?_
    intro m n φ V
    exact ⟨identityChart (D.obj n), hdegC f cc hc hM hN n _⟩
  have hE : ∀ (S : ShortComplex (SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))),
      S.ShortExact → S.X₁.IsQuasicoherent → S.X₃.IsQuasicoherent → S.X₂.IsQuasicoherent := by
    intro S hS h₁ h₃
    refine simplicialSpaceEtale_isQuasicoherent_of_cartesian_and_degreewise S.X₂
      (fun n V => hdegE S hS h₁ h₃ n V) ?_
    intro m n φ V
    exact ⟨identityChart (D.obj n), hdegE S hS h₁ h₃ n _⟩
  haveI : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))).IsClosedUnderKernels := ⟨by
    intro Z hZ
    obtain ⟨f, k, hk, hf⟩ := hZ
    exact hK f k hk hf.1 hf.2⟩
  haveI : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))).IsClosedUnderCokernels := ⟨by
    intro Z hZ
    obtain ⟨f, c, hc, hf⟩ := hZ
    exact hC f c hc hf.1 hf.2⟩
  haveI : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))).IsClosedUnderExtensions :=
    ⟨fun {S} hS h₁ h₃ => hE S hS h₁ h₃⟩
  have qc_of_iso {M N : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
      (ε : M ≅ N) (hM : M.IsQuasicoherent) : N.IsQuasicoherent := by
    obtain ⟨⟨q⟩⟩ := hM
    exact SheafOfModules.QuasicoherentData.isQuasicoherent
      (C := SimplicialSpaceEtaleSite D) (J := SimplicialSpaceEtaleSite.topology D)
      (R := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) (M := N)
      { I := q.I
        X := q.X
        coversTop := q.coversTop
        presentation := fun i =>
          (q.presentation i).ofIsIso (SheafOfModules.Hom.over ε.hom (q.X i)) }
  haveI : CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms
      (SheafOfModules.isQuasicoherent
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) :=
    ⟨fun ε hM => qc_of_iso ε hM⟩
  haveI : CategoryTheory.ObjectProperty.ContainsZero
      (SheafOfModules.isQuasicoherent
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) :=
    ⟨⟨0, isZero_zero _, isQuasicoherent_of_zero_object (0 : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))) (isZero_zero _)⟩⟩
  exact {}

end HodgeAtoms.Stack
