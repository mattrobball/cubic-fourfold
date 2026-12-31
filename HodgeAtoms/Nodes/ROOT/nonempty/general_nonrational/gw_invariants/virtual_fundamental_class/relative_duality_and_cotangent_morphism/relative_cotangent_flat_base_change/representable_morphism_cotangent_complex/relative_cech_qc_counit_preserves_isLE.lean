module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_counit_composite_truncGE_homology_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_counit_composite_truncGE_homology_iso_window
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncation_preserves_qc
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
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

/-- The composite relative Čech direct image and pullback preserves the upper cohomological bound on quasi-coherent cohomology. -/
@[blueprint "relative_cech_qc_counit_preserves_isLE"]
theorem relativeCechQuasicoherentCounitPreservesIsLE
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
        (n : ℤ) (hK : K.IsLE n)
        (hqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
          ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj K)),
        (F.obj (G.obj K)).IsLE n := by
  dsimp only
  intro A hsingle K n hK hqc
  let ε := relativeCotangentAugmentation hS f hf a hX
  let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
  letI := _root_.Child1 ε
  let G := unboundedTotalDirectImage ε
  haveI : K.IsLE n := hK
  rw [DerivedCategory.isLE_iff]
  intro i hi
  have hTGE : ((DerivedCategory.TStructure.t.truncGE n).obj K).IsGE n := inferInstance
  have hTLE : ((DerivedCategory.TStructure.t.truncGE n).obj K).IsLE n := inferInstance
  haveI : ((DerivedCategory.TStructure.t.truncGE n).obj K).IsGE n := hTGE
  haveI : ((DerivedCategory.TStructure.t.truncGE n).obj K).IsLE n := hTLE
  have hHnIso : IsIso ((DerivedCategory.homologyFunctor _ n).map
      ((DerivedCategory.TStructure.t.truncGEπ n).app K)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app K (le_refl n)
  have hQnT : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
      ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj K)) := by
    haveI := hHnIso
    have hQnK : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
        ((DerivedCategory.homologyFunctor _ n).obj K) := hqc n
    have ey : ((DerivedCategory.homologyFunctor _ n).obj K) ≅
        ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj K)) :=
      asIso ((DerivedCategory.homologyFunctor _ n).map ((DerivedCategory.TStructure.t.truncGEπ n).app K))
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))).prop_of_iso ey hQnK
  haveI hSLE : (F.obj (G.obj ((DerivedCategory.singleFunctor _ n).obj
      ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj K))))).IsLE n := by
    have hIsoSingle : IsIso (A.counit.app ((DerivedCategory.singleFunctor _ n).obj
        ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj K)))) :=
      hsingle _ hQnT n
    haveI := hIsoSingle
    have e : (F.obj (G.obj ((DerivedCategory.singleFunctor _ n).obj
        ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj K))))) ≅
        ((DerivedCategory.singleFunctor _ n).obj
          ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj K))) :=
      asIso (A.counit.app _)
    have hLEsingle : ((DerivedCategory.singleFunctor _ n).obj
        ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj K))).IsLE n :=
      inferInstance
    haveI : ((DerivedCategory.singleFunctor _ n).obj
        ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj K))).IsLE n :=
      hLEsingle
    exact DerivedCategory.TStructure.t.isLE_of_iso e.symm n
  have hFGTLE : (F.obj (G.obj ((DerivedCategory.TStructure.t.truncGE n).obj K))).IsLE n := by
    have hFG : (F.obj (G.obj ((DerivedCategory.TStructure.t.truncGE n).obj K))) ≅
        (F.obj (G.obj ((DerivedCategory.singleFunctor _ n).obj
          ((DerivedCategory.homologyFunctor _ n).obj ((DerivedCategory.TStructure.t.truncGE n).obj K))))) :=
      F.mapIso (G.mapIso (DerivedCategory.isoSingleFunctorHomology
        ((DerivedCategory.TStructure.t.truncGE n).obj K) n))
    exact DerivedCategory.TStructure.t.isLE_of_iso hFG.symm n
  haveI : (F.obj (G.obj ((DerivedCategory.TStructure.t.truncGE n).obj K))).IsLE n := hFGTLE
  have hZeroT : Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj
      (F.obj (G.obj ((DerivedCategory.TStructure.t.truncGE n).obj K)))) :=
    DerivedCategory.isZero_of_isLE _ n i hi
  -- Window dependence for the specific augmentation: homology in degree `i` of the
  -- composite at `K` is already seen at the bounded-below truncation `truncGE m K`.
  obtain ⟨m, _hmi, hlim⟩ := by
    have hw := relativeCechQcCounitCompositeTruncGEHomologyIsoWindow hS f hf a hX
    dsimp only at hw
    exact hw K hqc i
  haveI := hlim
  have htrunc := relativeCechQuasicoherentTruncationPreservesQC K hqc m n hK
  haveI : ((DerivedCategory.TStructure.t.truncGE m).obj K).IsLE n := htrunc.1
  have hqcL : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj
        ((DerivedCategory.TStructure.t.truncGE m).obj K)) := htrunc.2
  -- Bounded-below finite-window step applied to `truncGE m K` at `n + 1`.
  have hbound : IsIso ((DerivedCategory.homologyFunctor _ i).map
      ((G ⋙ F).map ((DerivedCategory.TStructure.t.truncGEπ (n + 1)).app
        ((DerivedCategory.TStructure.t.truncGE m).obj K)))) := by
    have h0 := relativeCechQcCounitCompositeTruncGEHomologyIso hS f hf a hX
    dsimp only at h0
    exact h0 A hsingle _ m inferInstance (n + 1) hqcL i (by omega)
  haveI := hbound
  have hz : Limits.IsZero ((DerivedCategory.TStructure.t.truncGE (n + 1)).obj
      ((DerivedCategory.TStructure.t.truncGE m).obj K)) :=
    DerivedCategory.TStructure.t.isZero_truncGE_obj_of_isLE n (n + 1) rfl _
  haveI : F.IsLeftAdjoint := A.isLeftAdjoint
  haveI : G.IsRightAdjoint := A.isRightAdjoint
  have hzFG : Limits.IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((G ⋙ F).obj ((DerivedCategory.TStructure.t.truncGE (n + 1)).obj
        ((DerivedCategory.TStructure.t.truncGE m).obj K)))) :=
    Functor.map_isZero _ (Functor.map_isZero _ hz)
  have e1 := asIso ((DerivedCategory.homologyFunctor _ i).map
    ((G ⋙ F).map ((DerivedCategory.TStructure.t.truncGEπ m).app K)))
  have e2 := asIso ((DerivedCategory.homologyFunctor _ i).map
    ((G ⋙ F).map ((DerivedCategory.TStructure.t.truncGEπ (n + 1)).app
      ((DerivedCategory.TStructure.t.truncGE m).obj K))))
  exact hzFG.of_iso (e1.trans e2)

end HodgeAtoms.Stack
