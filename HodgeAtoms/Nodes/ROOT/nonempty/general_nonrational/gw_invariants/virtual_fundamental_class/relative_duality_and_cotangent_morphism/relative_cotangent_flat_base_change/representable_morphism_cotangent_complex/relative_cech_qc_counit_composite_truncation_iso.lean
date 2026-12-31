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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncation_preserves_qc
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.ObjectProperty.EpiMono

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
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

/-- The composite derived direct image and pullback give an isomorphism on cohomology of a
lower truncation projection in every degree at or above the truncation degree. -/
@[blueprint "relative_cech_qc_counit_composite_truncation_iso"]
theorem relativeCechQuasicoherentCounitCompositeTruncationIso
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))] :
    let ε := relativeCotangentAugmentation hS f hf a hX
    let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
    letI := _root_.Child1 ε
    let G := unboundedTotalDirectImage ε
    (∀ (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
      (k : ℤ), K.IsLE k →
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj K)) →
      (F.obj (G.obj K)).IsLE k) →
    ∀ (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
      (n : ℤ) (hK : K.IsLE n)
      (hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj K))
      (i : ℤ),
        ∀ j : ℤ, i - 1 ≤ j →
          IsIso ((DerivedCategory.homologyFunctor _ j).map
            ((G ⋙ F).map ((DerivedCategory.TStructure.t.truncGEπ (i - 1)).app K))) := by
  dsimp only
  intro hBound K n hK hqc i j hij
  let ε := relativeCotangentAugmentation hS f hf a hX
  let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
  let _ := _root_.Child1 ε
  let G := unboundedTotalDirectImage ε
  obtain ⟨⟨hFCS, hFTri⟩, _, _⟩ :=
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
  let t := DerivedCategory.TStructure.t
    (C := SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
  have hle : i - 2 + 1 = i - 1 := by omega
  let T := (t.triangleLEGE (i - 2) (i - 1) hle).obj K
  have hTdist : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    t.triangleLEGE_distinguished (i - 2) (i - 1) hle K
  let T' := ((G ⋙ F).mapTriangle).obj T
  have hT' : T' ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    CategoryTheory.Functor.map_distinguished (G ⋙ F) T hTdist
  have hKLE : ((t.truncLE (i - 2)).obj K).IsLE (i - 2) := inferInstance
  have hKqc : ∀ r : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) r).obj
        ((t.truncLE (i - 2)).obj K)) := by
    intro r
    by_cases hr : r ≤ i - 2
    · have hIso : IsIso ((DerivedCategory.homologyFunctor _ r).map
          ((t.truncLEι (i - 2)).app K)) :=
        DerivedCategory.isIso_homologyFunctor_map_truncLTι_app K (show r < i - 2 + 1 by omega)
      have e : (DerivedCategory.homologyFunctor _ r).obj ((t.truncLE (i - 2)).obj K) ≅
          (DerivedCategory.homologyFunctor _ r).obj K :=
        asIso ((DerivedCategory.homologyFunctor _ r).map ((t.truncLEι (i - 2)).app K))
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))).prop_of_iso
        e.symm (hqc r)
    · have _ := hKLE
      have hN : IsZero ((DerivedCategory.homologyFunctor _ r).obj ((t.truncLE (i - 2)).obj K)) :=
        DerivedCategory.isZero_of_isLE ((t.truncLE (i - 2)).obj K) (i - 2) r (by omega)
      have hTqc := (relativeCechQuasicoherentTruncationPreservesQC K hqc (r + 1) n hK).2 r
      have _ : ((t.truncGE (r + 1)).obj K).IsGE (r + 1) := inferInstance
      have hZ : IsZero ((DerivedCategory.homologyFunctor _ r).obj ((t.truncGE (r + 1)).obj K)) :=
        DerivedCategory.isZero_of_isGE ((t.truncGE (r + 1)).obj K) (r + 1) r (by omega)
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))).prop_of_iso
        (hZ.iso hN) hTqc
  have hFGKLE : (F.obj (G.obj ((t.truncLE (i - 2)).obj K))).IsLE (i - 2) :=
    hBound ((t.truncLE (i - 2)).obj K) (i - 2) hKLE hKqc
  have _ : T'.obj₁.IsLE (i - 2) := hFGKLE
  have hz₁ : IsZero ((DerivedCategory.homologyFunctor _ j).obj T'.obj₁) :=
    DerivedCategory.isZero_of_isLE T'.obj₁ (i - 2) j (by omega)
  have hz₂ : IsZero ((DerivedCategory.homologyFunctor _ (j + 1)).obj T'.obj₁) :=
    DerivedCategory.isZero_of_isLE T'.obj₁ (i - 2) (j + 1) (by omega)
  have hex₂ := DerivedCategory.HomologySequence.exact₂ T' hT' j
  have hex₃ := DerivedCategory.HomologySequence.exact₃ T' hT' j (j + 1) rfl
  have _ : Mono ((DerivedCategory.homologyFunctor _ j).map T'.mor₂) :=
    hex₂.mono_g (hz₁.eq_zero_of_src _)
  have _ : Epi ((DerivedCategory.homologyFunctor _ j).map T'.mor₂) :=
    hex₃.epi_f (hz₂.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ j).map T'.mor₂)

end HodgeAtoms.Stack
