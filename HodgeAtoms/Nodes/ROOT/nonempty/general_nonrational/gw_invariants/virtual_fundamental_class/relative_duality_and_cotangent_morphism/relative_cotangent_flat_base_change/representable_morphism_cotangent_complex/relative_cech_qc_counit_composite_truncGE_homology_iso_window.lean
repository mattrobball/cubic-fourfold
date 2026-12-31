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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncation_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_direct_image_isLE_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_direct_image_homology_truncGE_mono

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

/-- Window dependence for the specific composite along `ε`: for every complex `K` on the
total site with quasi-coherent cohomology and every degree `i`, there is `m ≤ i` such that
`G ⋙ F` sends the canonical morphism `K → truncGE m K` to an isomorphism on cohomology in
degree `i`. No adjunction or counit hypothesis is assumed. -/
@[blueprint "relative_cech_qc_counit_composite_truncGE_homology_iso_window"]
theorem relativeCechQcCounitCompositeTruncGEHomologyIsoWindow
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
    ∀ (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
      (hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj K))
      (i : ℤ),
      ∃ m : ℤ, m ≤ i ∧ IsIso ((DerivedCategory.homologyFunctor _ i).map
        ((G ⋙ F).map ((DerivedCategory.TStructure.t.truncGEπ m).app K))) := by
  dsimp only
  intro K hqc i
  let ε := relativeCotangentAugmentation hS f hf a hX
  let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
  let _ := _root_.Child1 ε
  let G := unboundedTotalDirectImage ε
  obtain ⟨⟨hFCS, hFTri⟩, hFLE, _⟩ :=
    CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures (SmallRing X)
      (TotalRing X hS f hf a) ε
  let _ : F.CommShift ℤ := hFCS
  let _ : F.IsTriangulated := hFTri
  obtain ⟨_, _, hGTri⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage_isTriangulated ε
  let _ : G.CommShift ℤ := HodgeAtoms.SchemeEtaleZariski.curveIndexDirectImageCommShift ε
  let _ : G.IsTriangulated := hGTri
  let _ : (G ⋙ F).CommShift ℤ := inferInstance
  let _ : (G ⋙ F).IsTriangulated := inferInstance
  let A := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction (SmallRing X)
    (TotalRing X hS f hf a) ε).derivedAdj
  refine ⟨min i 0, min_le_left i 0, ?_⟩
  set m := min i 0 with hm
  have hm_i : m ≤ i := min_le_left i 0
  have hm0 : m ≤ 0 := min_le_right i 0
  let tT := DerivedCategory.TStructure.t
    (C := SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
  let tS := DerivedCategory.TStructure.t
    (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
  let L := (tT.truncLT m).obj K
  haveI hLLE : L.IsLE (m - 1) := inferInstance
  have hqcL : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj L) :=
    fun j => relativeCechQcTruncLTPreservesQC K hqc m j
  have hGL : (G.obj L).IsLE (m - 1) := by
    rw [DerivedCategory.isLE_iff]
    intro j hj
    obtain ⟨lo, hmono⟩ :=
      relativeCechQcDirectImageHomologyTruncGEMono hS f hf a hX L hqcL (m - 1) hLLE j
    obtain ⟨hLE', hqc'⟩ := relativeCechQuasicoherentTruncationPreservesQC L hqcL lo (m - 1) hLLE
    have hGE' : ((tT.truncGE lo).obj L).IsGE lo := inferInstance
    have hb : (G.obj ((tT.truncGE lo).obj L)).IsLE (m - 1) :=
      relativeCechQcDirectImageIsLEBounded hS f hf a hX ((tT.truncGE lo).obj L) hqc' lo (m - 1)
        hGE' hLE'
    exact Limits.IsZero.of_mono ((DerivedCategory.homologyFunctor _ j).map
      (G.map ((tT.truncGEπ lo).app L))) (DerivedCategory.isZero_of_isLE _ (m - 1) j hj)
  haveI := hGL
  have hFGL : ((G ⋙ F).obj L).IsLE (m - 1) := hFLE (m - 1) (G.obj L) hGL
  haveI := hFGL
  let T := (tT.triangleLTGE m).obj K
  have hTdist : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    tT.triangleLTGE_distinguished m K
  let T' := ((G ⋙ F).mapTriangle).obj T
  have hT' : T' ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    CategoryTheory.Functor.map_distinguished (G ⋙ F) T hTdist
  have _ : T'.obj₁.IsLE (m - 1) := hFGL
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
