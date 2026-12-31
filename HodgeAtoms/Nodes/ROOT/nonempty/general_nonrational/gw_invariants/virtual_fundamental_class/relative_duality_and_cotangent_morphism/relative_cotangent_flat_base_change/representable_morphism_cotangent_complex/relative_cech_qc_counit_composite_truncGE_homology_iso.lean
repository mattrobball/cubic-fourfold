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
import StacksFrontier.Algebra.Homology.DerivedCategory.AdjunctionCounitTruncations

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

/-- If the counit of `F ⊣ G` is an isomorphism on every quasi-coherent module sheaf on the
total site in every single degree, then for every bounded-below complex `K` on the total
site with quasi-coherent cohomology, the composite `G ⋙ F` applied to the canonical
morphism `K → truncGE n K` induces an isomorphism on cohomology in every degree `i ≥ n`.
Finite devissage on the window `[m, n)`; no unbounded-below conclusion is claimed. -/
@[blueprint "relative_cech_qc_counit_composite_truncGE_homology_iso"]
theorem relativeCechQcCounitCompositeTruncGEHomologyIso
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
    ∀ A : F ⊣ G,
      (∀ (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
        (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) N)
        (i : ℤ), IsIso (A.counit.app ((DerivedCategory.singleFunctor _ i).obj N))) →
      ∀ (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
        (m : ℤ) (hm : K.IsGE m)
        (n : ℤ)
        (hqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
          ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj K))
        (i : ℤ) (hi : n ≤ i),
        IsIso ((DerivedCategory.homologyFunctor _ i).map
          ((G ⋙ F).map ((DerivedCategory.TStructure.t.truncGEπ n).app K))) := by
  dsimp only
  intro A hsingle K m hm n hqc i hi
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
  haveI : K.IsGE m := hm
  let Tobj := (t.truncLT n).obj K
  haveI hGE : Tobj.IsGE m := inferInstance
  haveI hLE1 : Tobj.IsLE (n - 1) := inferInstance
  have hHom : Stacks.DerivedCategory.AdjunctionUnitTruncations.HomologyIn
      (SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))) Tobj := by
    intro q
    by_cases hq : q ≤ n - 1
    · left
      have hIso : IsIso ((DerivedCategory.homologyFunctor _ q).map
          ((t.truncLTι n).app K)) :=
        DerivedCategory.isIso_homologyFunctor_map_truncLTι_app K (show q < n by omega)
      have e : (DerivedCategory.homologyFunctor _ q).obj Tobj ≅
          (DerivedCategory.homologyFunctor _ q).obj K :=
        asIso ((DerivedCategory.homologyFunctor _ q).map ((t.truncLTι n).app K))
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))).prop_of_iso
        e.symm (hqc q)
    · right
      exact DerivedCategory.isZero_of_isLE Tobj (n - 1) q (by omega)
  have hcounit : IsIso (A.counit.app Tobj) := by
    by_cases hmn : m ≤ n - 1
    · have hk : m + ((n - 1 - m).toNat : ℤ) = n - 1 := by omega
      have hLE : Tobj.IsLE (m + ((n - 1 - m).toNat : ℤ)) := by
        rw [hk]
        exact hLE1
      exact Stacks.DerivedCategory.AdjunctionUnitTruncations.isIso_counit_app_of_isGE_of_isLE
        A _ hsingle (n - 1 - m).toNat Tobj m hGE hLE hHom
    · have hLE : Tobj.IsLE (m + ((0 : ℕ) : ℤ)) := by
        simp only [Nat.cast_zero, add_zero]
        exact t.isLE_of_le Tobj (n - 1) m (by omega)
      exact Stacks.DerivedCategory.AdjunctionUnitTruncations.isIso_counit_app_of_isGE_of_isLE
        A _ hsingle 0 Tobj m hGE hLE hHom
  haveI := hcounit
  have eFG : ((G ⋙ F).obj Tobj) ≅ Tobj := asIso (A.counit.app Tobj)
  have hFGLE : ((G ⋙ F).obj Tobj).IsLE (n - 1) :=
    t.isLE_of_iso eFG.symm (n - 1)
  let T := (t.triangleLTGE n).obj K
  have hTdist : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    t.triangleLTGE_distinguished n K
  let T' := ((G ⋙ F).mapTriangle).obj T
  have hT' : T' ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    CategoryTheory.Functor.map_distinguished (G ⋙ F) T hTdist
  have _ : T'.obj₁.IsLE (n - 1) := hFGLE
  have hz₁ : IsZero ((DerivedCategory.homologyFunctor _ i).obj T'.obj₁) :=
    DerivedCategory.isZero_of_isLE T'.obj₁ (n - 1) i (by omega)
  have hz₂ : IsZero ((DerivedCategory.homologyFunctor _ (i + 1)).obj T'.obj₁) :=
    DerivedCategory.isZero_of_isLE T'.obj₁ (n - 1) (i + 1) (by omega)
  have hex₂ := DerivedCategory.HomologySequence.exact₂ T' hT' i
  have hex₃ := DerivedCategory.HomologySequence.exact₃ T' hT' i (i + 1) rfl
  have _ : Mono ((DerivedCategory.homologyFunctor _ i).map T'.mor₂) :=
    hex₂.mono_g (hz₁.eq_zero_of_src _)
  have _ : Epi ((DerivedCategory.homologyFunctor _ i).map T'.mor₂) :=
    hex₃.epi_f (hz₂.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi ((DerivedCategory.homologyFunctor _ i).map T'.mor₂)

end HodgeAtoms.Stack
