module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_unit_iso_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_unit_preserves_isLE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_composite_truncation_iso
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

/-- Derived-category devissage: single-degree unit isomorphisms imply the bounded-above
case when all cohomology modules are quasi-coherent. -/
@[blueprint "relative_cech_quasicoherent_unit_iso_devissage"]
theorem relativeCechQuasicoherentUnitIsoDevissage
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (n : ℤ) (hM : M.IsLE n)
    (hqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj M)) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
    letI := _root_.Child1 ε
    let G := unboundedTotalDirectImage ε
    ∀ A : F ⊣ G,
      (∀ (N : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
        (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) N)
        (i : ℤ), IsIso (A.unit.app ((DerivedCategory.singleFunctor _ i).obj N))) →
      IsIso (A.unit.app M) := by
  dsimp only
  intro A hsingle
  let ε := relativeCotangentAugmentation hS f hf a hX
  let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
  letI := _root_.Child1 ε
  let G := unboundedTotalDirectImage ε
  have hBound₀ :=
    relativeCechQuasicoherentUnitPreservesIsLE hS f hf a hX
  dsimp only at hBound₀
  have hBound : ∀ (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
      (k : ℤ), K.IsLE k →
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj K)) →
      (G.obj (F.obj K)).IsLE k := hBound₀ A hsingle
  have hHomology : ∀ i : ℤ,
      IsIso ((DerivedCategory.homologyFunctor _ i).map (A.unit.app M)) := by
    intro i
    let T := (DerivedCategory.TStructure.t
      (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).truncGE (i - 1)
    let π := (DerivedCategory.TStructure.t.truncGEπ (i - 1)).app M
    have hTdata := relativeCechQuasicoherentTruncationPreservesQC M hqc (i - 1) n hM
    have hTLE : (T.obj M).IsLE n := by
      simpa only [T] using hTdata.1
    have hTQC : ∀ j : ℤ, SheafOfModules.isQuasicoherent
        (ringCatSheaf (SmallRing X))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj
          (T.obj M)) := by
      simpa only [T] using hTdata.2
    have hTGE : (T.obj M).IsGE (i - 1) :=
      CategoryTheory.Triangulated.TStructure.isGE_truncGE_obj
        (DerivedCategory.TStructure.t) M (i - 1) (i - 1) (by omega)
    have hUnitT₀ :=
      relativeCechQuasicoherentUnitIsoBounded hS f hf a hX (T.obj M)
        (i - 1) n hTGE hTLE hTQC
    dsimp only at hUnitT₀
    have hUnitT : IsIso (A.unit.app (T.obj M)) := hUnitT₀ A hsingle
    have hTruncMapIso₀ :=
      relativeCechQuasicoherentCompositeTruncationIso hS f hf a hX
    dsimp only at hTruncMapIso₀
    have hTruncMapIso : IsIso
        ((DerivedCategory.homologyFunctor _ i).map ((F ⋙ G).map π)) :=
      hTruncMapIso₀ hBound M n hM hqc i i (by omega)
    have hPiIso : IsIso ((DerivedCategory.homologyFunctor _ i).map π) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app M (by omega)
    have hNaturality :
        (DerivedCategory.homologyFunctor _ i).map (A.unit.app M) ≫
          (DerivedCategory.homologyFunctor _ i).map ((F ⋙ G).map π) =
        (DerivedCategory.homologyFunctor _ i).map π ≫
          (DerivedCategory.homologyFunctor _ i).map (A.unit.app (T.obj M)) := by
      simpa only [Functor.map_comp, Functor.id_map, Functor.id_obj] using
        congrArg (fun g => (DerivedCategory.homologyFunctor _ i).map g)
          (A.unit.naturality π).symm
    letI := hPiIso
    letI := hUnitT
    have hComposite : IsIso
        ((DerivedCategory.homologyFunctor _ i).map (A.unit.app M) ≫
          (DerivedCategory.homologyFunctor _ i).map ((F ⋙ G).map π)) := by
      rw [hNaturality]
      infer_instance
    letI := hTruncMapIso
    exact IsIso.of_isIso_comp_right
      ((DerivedCategory.homologyFunctor _ i).map (A.unit.app M))
      ((DerivedCategory.homologyFunctor _ i).map ((F ⋙ G).map π))
  exact (DerivedCategory.isIso_iff _ (A.unit.app M)).2 hHomology

end HodgeAtoms.Stack
