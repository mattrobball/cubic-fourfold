module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_counit_iso_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_counit_preserves_isLE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_counit_composite_truncation_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncation_preserves_qc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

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

/-- Derived-category devissage: single-degree counit isomorphisms imply the bounded-above
case when all cohomology modules are quasi-coherent. -/
@[blueprint "relative_cech_quasicoherent_counit_iso_devissage"]
theorem relativeCechQuasicoherentCounitIsoDevissage
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
    (n : ℤ) (hK : K.IsLE n)
    (hqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj K)) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
    letI := _root_.Child1 ε
    let G := unboundedTotalDirectImage ε
    ∀ A : F ⊣ G,
      (∀ (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
        (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) N)
        (i : ℤ), IsIso (A.counit.app ((DerivedCategory.singleFunctor _ i).obj N))) →
      IsIso (A.counit.app K) := by
  dsimp only
  intro A hsingle
  let ε := relativeCotangentAugmentation hS f hf a hX
  let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
  letI := _root_.Child1 ε
  let G := unboundedTotalDirectImage ε
  have hBound₀ :=
    relativeCechQuasicoherentCounitPreservesIsLE hS f hf a hX
  dsimp only at hBound₀
  have hBound : ∀ (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
      (k : ℤ), K.IsLE k →
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj K)) →
      (F.obj (G.obj K)).IsLE k := hBound₀ A hsingle
  have hHomology : ∀ i : ℤ,
      IsIso ((DerivedCategory.homologyFunctor _ i).map (A.counit.app K)) := by
    intro i
    let T := (DerivedCategory.TStructure.t
      (C := SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))).truncGE (i - 1)
    let π := (DerivedCategory.TStructure.t.truncGEπ (i - 1)).app K
    have hTdata := relativeCechQuasicoherentTruncationPreservesQC K hqc (i - 1) n hK
    have hTLE : (T.obj K).IsLE n := by
      simpa only [T] using hTdata.1
    have hTQC : ∀ j : ℤ, SheafOfModules.isQuasicoherent
        (ringCatSheaf (TotalRing X hS f hf a))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj
          (T.obj K)) := by
      simpa only [T] using hTdata.2
    have hTGE : (T.obj K).IsGE (i - 1) :=
      CategoryTheory.Triangulated.TStructure.isGE_truncGE_obj
        (DerivedCategory.TStructure.t) K (i - 1) (i - 1) (by omega)
    have hCounitT₀ :=
      relativeCechQuasicoherentCounitIsoBounded hS f hf a hX (T.obj K)
        (i - 1) n hTGE hTLE ((DerivedCategory.homologyIn_iff (T.obj K)).mpr hTQC)
    dsimp only at hCounitT₀
    have hCounitT : IsIso (A.counit.app (T.obj K)) := hCounitT₀ A hsingle
    have hTruncMapIso₀ :=
      relativeCechQuasicoherentCounitCompositeTruncationIso hS f hf a hX
    dsimp only at hTruncMapIso₀
    have hTruncMapIso : IsIso
        ((DerivedCategory.homologyFunctor _ i).map ((G ⋙ F).map π)) :=
      hTruncMapIso₀ hBound K n hK hqc i i (by omega)
    have hPiIso : IsIso ((DerivedCategory.homologyFunctor _ i).map π) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app K (by omega)
    have hNaturality :
        (DerivedCategory.homologyFunctor _ i).map ((G ⋙ F).map π) ≫
          (DerivedCategory.homologyFunctor _ i).map (A.counit.app (T.obj K)) =
        (DerivedCategory.homologyFunctor _ i).map (A.counit.app K) ≫
          (DerivedCategory.homologyFunctor _ i).map π := by
      simpa only [Functor.map_comp, Functor.id_map, Functor.id_obj] using
        congrArg (fun g => (DerivedCategory.homologyFunctor _ i).map g)
          (A.counit.naturality π)
    letI := hPiIso
    letI := hCounitT
    letI := hTruncMapIso
    have hComposite : IsIso
        ((DerivedCategory.homologyFunctor _ i).map ((G ⋙ F).map π) ≫
          (DerivedCategory.homologyFunctor _ i).map (A.counit.app (T.obj K))) := by
      infer_instance
    rw [hNaturality] at hComposite
    exact IsIso.of_isIso_comp_right
      ((DerivedCategory.homologyFunctor _ i).map (A.counit.app K))
      ((DerivedCategory.homologyFunctor _ i).map π)
  exact (DerivedCategory.isIso_iff _ (A.counit.app K)).2 hHomology

end HodgeAtoms.Stack
