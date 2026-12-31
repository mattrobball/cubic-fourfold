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
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import StacksFrontier.Algebra.Homology.DerivedCategory.AdjunctionUnitTruncations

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

/-- If the unit of `F ⊣ G` is an isomorphism on every quasi-coherent module sheaf on `X`
in every single degree, then for every bounded-below complex `M` on `X` with
quasi-coherent cohomology, the composite `F ⋙ G` applied to the lower truncation
projection at `n` induces an isomorphism on cohomology in every degree `i ≥ n`.
Finite devissage on the window `[m, n)`; no unbounded-below conclusion is claimed. -/
@[blueprint "relative_cech_qc_composite_truncGE_homology_iso"]
theorem relativeCechQCCompositeTruncGEHomologyIso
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
      (∀ (N : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
        (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) N)
        (i : ℤ), IsIso (A.unit.app ((DerivedCategory.singleFunctor _ i).obj N))) →
      ∀ (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
        (m : ℤ) (hm : M.IsGE m)
        (n : ℤ)
        (hqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
          ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj M))
        (i : ℤ) (hi : n ≤ i),
        IsIso ((DerivedCategory.homologyFunctor _ i).map
          ((F ⋙ G).map ((DerivedCategory.TStructure.t.truncGEπ n).app M))) := by
  dsimp only
  intro A hsingle M m hm n hqc i hi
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
  let t := DerivedCategory.TStructure.t
    (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
  let W := (t.truncLT n).obj M
  have hGE : W.IsGE m := inferInstance
  have hLE : W.IsLE (n - 1) := inferInstance
  -- Below n the window has the cohomology of M, and above it the cohomology vanishes.
  have hW : Stacks.DerivedCategory.AdjunctionUnitTruncations.HomologyIn
      (SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))) W := by
    intro q
    by_cases hq : q < n
    · have : IsIso ((DerivedCategory.homologyFunctor _ q).map ((t.truncLTι n).app M)) :=
        DerivedCategory.isIso_homologyFunctor_map_truncLTι_app M hq
      let e := asIso ((DerivedCategory.homologyFunctor _ q).map ((t.truncLTι n).app M))
      exact Or.inl ((SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))).prop_of_iso
        e.symm (hqc q))
    · exact Or.inr (DerivedCategory.isZero_of_isLE W (n - 1) q (by omega))
  -- The chosen width also works for an empty window.
  have hunit : IsIso (A.unit.app W) :=
    Stacks.DerivedCategory.AdjunctionUnitTruncations.isIso_unit_app_of_isGE_of_isLE
      A _ hsingle (n - 1 - m).toNat W m hGE
      (t.isLE_of_le W (n - 1) _ (by omega)) hW
  let T := (t.triangleLTGE n).obj M
  let T' := (F ⋙ G).mapTriangle.obj T
  have hT' : T' ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    Functor.map_distinguished (F ⋙ G) T (t.triangleLTGE_distinguished n M)
  have eW : W ≅ (F ⋙ G).obj W := asIso (A.unit.app W)
  have hbound : T'.obj₁.IsLE (n - 1) := t.isLE_of_iso eW (n - 1)
  exact Stacks.DerivedCategory.AdjunctionUnitTruncations.isIso_homologyMap_mor₂_of_isZero
    T' hT' i
    (DerivedCategory.isZero_of_isLE T'.obj₁ (n - 1) i (by omega))
    (DerivedCategory.isZero_of_isLE T'.obj₁ (n - 1) (i + 1) (by omega))

end HodgeAtoms.Stack
