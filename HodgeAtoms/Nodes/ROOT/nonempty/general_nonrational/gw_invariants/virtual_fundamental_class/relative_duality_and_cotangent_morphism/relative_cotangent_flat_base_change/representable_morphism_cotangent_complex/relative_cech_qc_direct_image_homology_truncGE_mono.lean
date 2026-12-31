module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_direct_image_isLE_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction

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

/-- Convergence for the relative Čech direct image: for `L` on the total site with
quasi-coherent cohomology and bounded above, and every degree `j`, some upper truncation
`L → truncGE lo L` induces a monomorphism on the degree-`j` cohomology of the unbounded total
direct image along `ε`. -/
@[blueprint "relative_cech_qc_direct_image_homology_truncGE_mono"]
theorem relativeCechQcDirectImageHomologyTruncGEMono
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    :
    let ε := relativeCotangentAugmentation hS f hf a hX
    letI := _root_.Child1 ε
    ∀ (L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
      (_hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj L))
      (n : ℤ), L.IsLE n → ∀ j : ℤ, ∃ lo : ℤ,
        Mono ((DerivedCategory.homologyFunctor _ j).map
          ((unboundedTotalDirectImage ε).map
            ((DerivedCategory.TStructure.t.truncGEπ lo).app L))) := by
  intro ε L hqc n hn j
  obtain ⟨hAdd, hDer, hGTri⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage_isTriangulated ε
  letI := hAdd
  letI := hDer
  letI : (unboundedTotalDirectImage ε).CommShift ℤ :=
    HodgeAtoms.SchemeEtaleZariski.curveIndexDirectImageCommShift ε
  letI : (unboundedTotalDirectImage ε).IsTriangulated := hGTri
  refine ⟨j - 1, ?_⟩
  have hGA : Limits.IsZero ((DerivedCategory.homologyFunctor _ j).obj
      ((unboundedTotalDirectImage ε).obj
        ((DerivedCategory.TStructure.t.truncLT (j - 1)).obj L))) :=
    relativeCechTruncLTHomologyVanishing hS f hf a hX L hqc n hn j
  let tT := DerivedCategory.TStructure.t
    (C := SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
  let T := (tT.triangleLTGE (j - 1)).obj L
  have hTdist : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    tT.triangleLTGE_distinguished (j - 1) L
  let T' := ((unboundedTotalDirectImage ε).mapTriangle).obj T
  have hT' : T' ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    CategoryTheory.Functor.map_distinguished (unboundedTotalDirectImage ε) T hTdist
  have hex₂ := DerivedCategory.HomologySequence.exact₂ T' hT' j
  exact hex₂.mono_g (hGA.eq_zero_of_src _)

end HodgeAtoms.Stack
