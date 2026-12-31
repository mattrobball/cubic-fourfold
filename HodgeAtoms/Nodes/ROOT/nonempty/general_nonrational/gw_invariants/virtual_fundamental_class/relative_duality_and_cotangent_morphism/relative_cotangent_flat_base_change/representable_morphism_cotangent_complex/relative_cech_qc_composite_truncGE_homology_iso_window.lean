module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_composite_truncGE_homology_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_quasicoherent_unit_iso_single
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import StacksFrontier.Algebra.Homology.DerivedCategory.AdjunctionUnitTruncations
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncation_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_direct_image_isLE_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_direct_image_homology_truncGE_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_isQuasicoherent

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2))

/-- Window dependence for the specific composite along `ε`: for every complex `M` on the
small site with quasi-coherent cohomology and every degree `i`, there is `m ≤ i` such that
`F ⋙ G` sends the canonical morphism `M → truncGE m M` to an isomorphism on cohomology in
degree `i`. No adjunction or unit hypothesis is assumed. -/
@[blueprint "relative_cech_qc_composite_truncGE_homology_iso_window"]
theorem relativeCechQCCompositeTruncGEHomologyIsoWindow
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    :
    let ε := relativeCotangentAugmentation hS f hf a hX
    let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
    letI := _root_.Child1 ε
    let G := unboundedTotalDirectImage ε
    ∀ (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
      (hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj M))
      (i : ℤ),
      ∃ m : ℤ, m ≤ i ∧ IsIso ((DerivedCategory.homologyFunctor _ i).map
        ((F ⋙ G).map ((DerivedCategory.TStructure.t.truncGEπ m).app M))) := by
  dsimp only
  intro M hqc i
  let ε := relativeCotangentAugmentation hS f hf a hX
  let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
  let _ := _root_.Child1 ε
  let G := unboundedTotalDirectImage ε
  -- Exactness of the ordinary pullback (flat augmentation), for the homology comparison.
  let T := strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
  let K := SimplicialSpaceEtaleSite.topology T
  let αring := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map ε.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app
      (ringCatSheaf (TotalRing X hS f hf a))
  haveI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) αring.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) αring.hom)
  haveI : (SheafOfModules.pushforward (F := 𝟭 _) (J := K) (K := K) αring).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction (F := 𝟭 _) (J := K) (K := K) αring).isRightAdjoint
  have hFlat := relativeCotangentAugmentation_flat hS f hf a hX
  haveI hPullExact : Limits.PreservesFiniteLimits
      (modulePullback (SmallRing X) (TotalRing X hS f hf a) ε) :=
    ((modulePullback_preserves_flat (SmallRing X) (TotalRing X hS f hf a) ε).2 hFlat).1
  haveI : Limits.PreservesColimitsOfSize.{0, 0}
      (modulePullback (SmallRing X) (TotalRing X hS f hf a) ε) :=
    (modulePullbackDirectImageAdjunction (SmallRing X) (TotalRing X hS f hf a) ε).leftAdjoint_preservesColimits
  haveI : Limits.PreservesFiniteColimits
      (modulePullback (SmallRing X) (TotalRing X hS f hf a) ε) := inferInstance
  haveI : (modulePullback (SmallRing X) (TotalRing X hS f hf a) ε).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso (SmallRing X) (TotalRing X hS f hf a) ε).choose
  obtain ⟨⟨hFCS, hFTri⟩, hFLE, hSt3⟩ :=
    CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures (SmallRing X)
      (TotalRing X hS f hf a) ε
  obtain ⟨_, hFHom⟩ := hSt3
  letI : F.CommShift ℤ := hFCS
  letI : F.IsTriangulated := hFTri
  obtain ⟨_, _, hGTri⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage_isTriangulated ε
  letI : G.CommShift ℤ := HodgeAtoms.SchemeEtaleZariski.curveIndexDirectImageCommShift ε
  letI : G.IsTriangulated := hGTri
  letI : (F ⋙ G).CommShift ℤ := inferInstance
  letI : (F ⋙ G).IsTriangulated := inferInstance
  -- Ordinary module pullback along `ε` preserves quasi-coherence
  -- (inverse image, then scalar extension, as in `relativeDmCotangentTotal_modulePullback_isQuasicoherent`).
  have hpullQC : ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))),
      SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) N →
      SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
        ((modulePullback (SmallRing X) (TotalRing X hS f hf a) ε).obj N) := by
    intro N hN
    have h1 := CategoryTheory.Sheaf.moduleInverseImage_isQuasicoherent ε.geometric
      (SmallRing X) N hN
    let α := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map ε.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app
        (ringCatSheaf (TotalRing X hS f hf a))
    letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
    letI := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
      (F := 𝟭 _) (J := _) (K := _) α).isRightAdjoint
    exact CategoryTheory.Sheaf.scalarExtension_isQuasicoherent α
      ((moduleInverseImage ε.geometric (SmallRing X)).obj N) h1
  refine ⟨min i 0, min_le_left i 0, ?_⟩
  set m := min i 0 with hm
  have hm_i : m ≤ i := min_le_left i 0
  have hm0 : m ≤ 0 := min_le_right i 0
  let tS := DerivedCategory.TStructure.t
    (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
  let tT := DerivedCategory.TStructure.t
    (C := SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
  let L := (tS.truncLT m).obj M
  haveI hLLE : L.IsLE (m - 1) := inferInstance
  have hqcL : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj L) :=
    fun j => relativeCechQcTruncLTPreservesQC M hqc m j
  -- Quasi-coherence of the cohomology of `F.obj L` on the total site:
  -- `H^q (F L) ≅ φ* H^q L` by exactness of the pullback, and `φ*` preserves QC.
  have hqcFL : ∀ q : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) q).obj (F.obj L)) := by
    intro q
    obtain ⟨e, -⟩ := hFHom (DerivedCategory.Q.objPreimage L) q
    let iso1 := ((DerivedCategory.homologyFunctor _ q).mapIso
      (F.mapIso (DerivedCategory.Q.objObjPreimageIso L))).symm ≪≫ e
    let iso2 := ((DerivedCategory.homologyFunctorFactors _ q).symm.app _) ≪≫
      (DerivedCategory.homologyFunctor _ q).mapIso (DerivedCategory.Q.objObjPreimageIso L)
    have hqcK : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
        ((DerivedCategory.Q.objPreimage L).homology q) :=
      (SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))).prop_of_iso iso2.symm (hqcL q)
    have hqcPull := hpullQC _ hqcK
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))).prop_of_iso
      iso1.symm hqcPull
  have hFLLE : (F.obj L).IsLE (m - 1) := hFLE (m - 1) L hLLE
  -- Upper bound for `G` on `F` of the negative tail, via the mono convergence
  -- lemma and the bounded case (the route of the counit window sibling).
  have hGFL : (G.obj (F.obj L)).IsLE (m - 1) := by
    rw [DerivedCategory.isLE_iff]
    intro j hj
    obtain ⟨lo, hmono⟩ :=
      relativeCechQcDirectImageHomologyTruncGEMono hS f hf a hX (F.obj L) hqcFL (m - 1) hFLLE j
    obtain ⟨hLE', hqc'⟩ := relativeCechQuasicoherentTruncationPreservesQC (F.obj L) hqcFL lo (m - 1) hFLLE
    have hGE' : ((tT.truncGE lo).obj (F.obj L)).IsGE lo := inferInstance
    have hb : (G.obj ((tT.truncGE lo).obj (F.obj L))).IsLE (m - 1) :=
      relativeCechQcDirectImageIsLEBounded hS f hf a hX ((tT.truncGE lo).obj (F.obj L)) hqc' lo (m - 1)
        hGE' hLE'
    exact Limits.IsZero.of_mono ((DerivedCategory.homologyFunctor _ j).map
      (G.map ((tT.truncGEπ lo).app (F.obj L)))) (DerivedCategory.isZero_of_isLE _ (m - 1) j hj)
  haveI := hGFL
  -- Truncation triangle for `M` at `m`, mapped under `F ⋙ G`:
  -- the first term has no cohomology in degrees `i` or `i + 1`.
  let Triangle := (tS.triangleLTGE m).obj M
  have hTdist : Triangle ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    tS.triangleLTGE_distinguished m M
  let T' := ((F ⋙ G).mapTriangle).obj Triangle
  have hT' : T' ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    CategoryTheory.Functor.map_distinguished (F ⋙ G) Triangle hTdist
  haveI : T'.obj₁.IsLE (m - 1) := hGFL
  have hz₁ : CategoryTheory.Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj T'.obj₁) :=
    DerivedCategory.isZero_of_isLE T'.obj₁ (m - 1) i (by omega)
  have hz₂ : CategoryTheory.Limits.IsZero ((DerivedCategory.homologyFunctor _ (i + 1)).obj T'.obj₁) :=
    DerivedCategory.isZero_of_isLE T'.obj₁ (m - 1) (i + 1) (by omega)
  have hex₂ := DerivedCategory.HomologySequence.exact₂ T' hT' i
  have hex₃ := DerivedCategory.HomologySequence.exact₃ T' hT' i (i + 1) rfl
  have _ : Mono ((DerivedCategory.homologyFunctor _ i).map T'.mor₂) :=
    hex₂.mono_g (hz₁.eq_zero_of_src _)
  have _ : Epi ((DerivedCategory.homologyFunctor _ i).map T'.mor₂) :=
    hex₃.epi_f (hz₂.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ i).map T'.mor₂)

end HodgeAtoms.Stack
