module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_single_preserves_isLE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_composite_truncGE_homology_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_composite_truncGE_homology_iso_window
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncation_preserves_qc
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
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

/-- The composite relative Čech pullback and direct image preserves the upper cohomological bound on quasi-coherent cohomology. -/
@[blueprint "relative_cech_qc_unit_preserves_isLE"]
theorem relativeCechQuasicoherentUnitPreservesIsLE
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
        (n : ℤ) (hM : M.IsLE n)
        (hqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
          ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj M)),
        (G.obj (F.obj M)).IsLE n := by
  dsimp only
  intro A hsingle M n hM hqc
  let ε := relativeCotangentAugmentation hS f hf a hX
  let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
  letI := _root_.Child1 ε
  let G := unboundedTotalDirectImage ε
  haveI : M.IsLE n := hM
  rw [DerivedCategory.isLE_iff]
  intro i hi
  have hTGE : ((DerivedCategory.TStructure.t.truncGE n).obj M).IsGE n := inferInstance
  have hTLE : ((DerivedCategory.TStructure.t.truncGE n).obj M).IsLE n := inferInstance
  haveI : ((DerivedCategory.TStructure.t.truncGE n).obj M).IsGE n := hTGE
  haveI : ((DerivedCategory.TStructure.t.truncGE n).obj M).IsLE n := hTLE
  have hHnIso : IsIso ((DerivedCategory.homologyFunctor _ n).map
      ((DerivedCategory.TStructure.t.truncGEπ n).app M)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app M (le_refl n)
  have hQnT : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
      ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj M)) := by
    haveI := hHnIso
    have hQnM : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
        ((DerivedCategory.homologyFunctor _ n).obj M) := hqc n
    have ey : ((DerivedCategory.homologyFunctor _ n).obj M) ≅
        ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj M)) :=
      asIso ((DerivedCategory.homologyFunctor _ n).map ((DerivedCategory.TStructure.t.truncGEπ n).app M))
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))).prop_of_iso ey hQnM
  haveI hSLE : (G.obj (F.obj ((DerivedCategory.singleFunctor _ n).obj
      ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj M))))).IsLE n := by
    have hSingle0 := relativeCechQCSinglePreservesIsLE hS f hf a hX
    dsimp only at hSingle0
    exact hSingle0 A hsingle _ hQnT n
  have hGFTLE : (G.obj (F.obj ((DerivedCategory.TStructure.t.truncGE n).obj M))).IsLE n := by
    have hFM : (G.obj (F.obj ((DerivedCategory.TStructure.t.truncGE n).obj M))) ≅
        (G.obj (F.obj ((DerivedCategory.singleFunctor _ n).obj
          ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj M))))) :=
      G.mapIso (F.mapIso (DerivedCategory.isoSingleFunctorHomology
        ((DerivedCategory.TStructure.t.truncGE n).obj M) n))
    exact DerivedCategory.TStructure.t.isLE_of_iso hFM.symm n
  haveI : (G.obj (F.obj ((DerivedCategory.TStructure.t.truncGE n).obj M))).IsLE n := hGFTLE
  have hZeroT : Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj
      (G.obj (F.obj ((DerivedCategory.TStructure.t.truncGE n).obj M)))) :=
    DerivedCategory.isZero_of_isLE _ n i hi
  -- Window dependence for the specific augmentation: homology in degree `i` of the
  -- composite at `M` is already seen at the bounded-below truncation `truncGE m M`.
  obtain ⟨m, _hmi, hlim⟩ := by
    have hw := relativeCechQCCompositeTruncGEHomologyIsoWindow hS f hf a hX
    dsimp only at hw
    exact hw M hqc i
  haveI := hlim
  have htrunc := relativeCechQuasicoherentTruncationPreservesQC M hqc m n hM
  haveI : ((DerivedCategory.TStructure.t.truncGE m).obj M).IsLE n := htrunc.1
  have hqcL : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj
        ((DerivedCategory.TStructure.t.truncGE m).obj M)) := htrunc.2
  -- Bounded-below finite-window step applied to `truncGE m M` at `n + 1`.
  have hbound : IsIso ((DerivedCategory.homologyFunctor _ i).map
      ((F ⋙ G).map ((DerivedCategory.TStructure.t.truncGEπ (n + 1)).app
        ((DerivedCategory.TStructure.t.truncGE m).obj M)))) := by
    have h0 := relativeCechQCCompositeTruncGEHomologyIso hS f hf a hX
    dsimp only at h0
    exact h0 A hsingle _ m inferInstance (n + 1) hqcL i (by omega)
  haveI := hbound
  have hz : Limits.IsZero ((DerivedCategory.TStructure.t.truncGE (n + 1)).obj
      ((DerivedCategory.TStructure.t.truncGE m).obj M)) :=
    DerivedCategory.TStructure.t.isZero_truncGE_obj_of_isLE n (n + 1) rfl _
  haveI : F.IsLeftAdjoint := A.isLeftAdjoint
  haveI : G.IsRightAdjoint := A.isRightAdjoint
  have hzFG : Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((F ⋙ G).obj ((DerivedCategory.TStructure.t.truncGE (n + 1)).obj
        ((DerivedCategory.TStructure.t.truncGE m).obj M)))) :=
    Functor.map_isZero _ (Functor.map_isZero _ hz)
  have e1 := asIso ((DerivedCategory.homologyFunctor _ i).map
    ((F ⋙ G).map ((DerivedCategory.TStructure.t.truncGEπ m).app M)))
  have e2 := asIso ((DerivedCategory.homologyFunctor _ i).map
    ((F ⋙ G).map ((DerivedCategory.TStructure.t.truncGEπ (n + 1)).app
      ((DerivedCategory.TStructure.t.truncGE m).obj M))))
  exact hzFG.of_iso (e1.trans e2)

end HodgeAtoms.Stack
