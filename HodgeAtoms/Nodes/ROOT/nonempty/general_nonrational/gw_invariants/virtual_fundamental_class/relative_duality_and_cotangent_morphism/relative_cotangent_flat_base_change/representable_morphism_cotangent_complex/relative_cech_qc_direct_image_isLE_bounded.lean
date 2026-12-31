module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.PushforwardBoundedCohomologicalDimension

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

/-- Bounded case of the upper bound for the relative Čech direct image: if `L` on the total
site has quasi-coherent cohomology and lives in degrees `[a, b]`, then the unbounded total
direct image of `L` along `ε` lives in degrees `≤ b`. -/
@[blueprint "relative_cech_qc_direct_image_isLE_bounded"]
theorem relativeCechQcDirectImageIsLEBounded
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
      (lo hi : ℤ), L.IsGE lo → L.IsLE hi →
      ((unboundedTotalDirectImage ε).obj L).IsLE hi := by
  intro ε L hqc lo hi hlo hhi
  letI := _root_.Child1 ε
  let G := unboundedTotalDirectImage ε
  obtain ⟨_, _, hGTri⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage_isTriangulated ε
  let _ : G.CommShift ℤ := HodgeAtoms.SchemeEtaleZariski.curveIndexDirectImageCommShift ε
  let _ : G.IsTriangulated := hGTri
  let P := SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
  have : P.IsClosedUnderIsomorphisms := inferInstance
  -- a zero object with quasi-coherent underlying module: the cohomology of `L` above `hi`
  have : P.ContainsZero :=
    ⟨⟨_, DerivedCategory.isZero_of_isLE L hi (hi + 1) (by omega), hqc (hi + 1)⟩⟩
  have hsingle : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))) (n : ℤ),
      P M → (G.obj ((DerivedCategory.singleFunctor _ n).obj M)).IsLE (n + 0) := by
    intro M n hM
    refine Stacks.Cohomology.OlssonLaszlo.isLE_map_singleFunctor_obj_of_isLE_zero G M 0 ?_ n
    rw [DerivedCategory.isLE_iff]
    intro p hp
    exact relativeCechDescentModuleHigherVanishing hS f hf a hX M hM p (by omega)
  have hlo' : L.IsGE (min lo hi) :=
    DerivedCategory.TStructure.t.isGE_of_ge L (min lo hi) lo (min_le_left _ _)
  have h := Stacks.Cohomology.OlssonLaszlo.isLE_map_obj_of_bounded G P 0 hsingle
    (hi - min lo hi).toNat L hqc (min lo hi) hi hlo' hhi (by omega)
  simpa using h

end HodgeAtoms.Stack
