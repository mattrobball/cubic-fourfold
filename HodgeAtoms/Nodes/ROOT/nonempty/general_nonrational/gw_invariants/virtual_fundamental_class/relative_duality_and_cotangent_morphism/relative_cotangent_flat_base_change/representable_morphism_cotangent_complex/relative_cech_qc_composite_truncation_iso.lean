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
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import Mathlib.CategoryTheory.Sites.Pullback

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

/-- The composite derived pullback and direct image give an isomorphism on cohomology of a
lower truncation projection in every degree at or above the truncation degree. -/
@[blueprint "relative_cech_qc_composite_truncation_iso"]
theorem relativeCechQuasicoherentCompositeTruncationIso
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
    (∀ (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
      (k : ℤ), K.IsLE k →
      (∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj K)) →
      (G.obj (F.obj K)).IsLE k) →
    ∀ (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
      (n : ℤ) (hM : M.IsLE n)
      (hqc : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) j).obj M))
      (i : ℤ),
        ∀ j : ℤ, i - 1 ≤ j →
          IsIso ((DerivedCategory.homologyFunctor _ j).map
            ((F ⋙ G).map ((DerivedCategory.TStructure.t.truncGEπ (i - 1)).app M))) := by
  dsimp only
  intro hPres M n hM hqc i j hj
  let ε := relativeCotangentAugmentation hS f hf a hX
  let F := ringedToposTotalLeftPullback (SmallRing X) (TotalRing X hS f hf a) ε
  letI := _root_.Child1 ε
  let G := unboundedTotalDirectImage ε
  obtain ⟨⟨hFCS, hFTri⟩, -, -⟩ :=
    CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures (SmallRing X)
      (TotalRing X hS f hf a) ε
  letI : F.CommShift ℤ := hFCS
  letI : F.IsTriangulated := hFTri
  obtain ⟨hGAdd, hGDerived, hGTri⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage_isTriangulated ε
  letI : G.CommShift ℤ := HodgeAtoms.SchemeEtaleZariski.curveIndexDirectImageCommShift ε
  letI : G.IsTriangulated := hGTri
  letI : (F ⋙ G).CommShift ℤ := inferInstance
  letI : (F ⋙ G).IsTriangulated := inferInstance
  -- Quasi-coherence of the cohomology of the lower truncation τ_{< i-1} M.
  have hqcLT : ∀ q : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) q).obj
        ((DerivedCategory.TStructure.t.truncLT (i - 1)).obj M)) := by
    intro q
    by_cases hq : q < i - 1
    · have hmap : IsIso ((DerivedCategory.homologyFunctor _ q).map
          ((DerivedCategory.TStructure.t.truncLTι (i - 1)).app M)) :=
        DerivedCategory.isIso_homologyFunctor_map_truncLTι_app M hq
      let e := asIso ((DerivedCategory.homologyFunctor _ q).map
        ((DerivedCategory.TStructure.t.truncLTι (i - 1)).app M))
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))).prop_of_iso
        e.symm (hqc q)
    · have hq' : i - 1 ≤ q := by omega
      have hN : Limits.IsZero
          ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) q).obj
            ((DerivedCategory.TStructure.t.truncLT (i - 1)).obj M)) := by
        have hle : ((DerivedCategory.TStructure.t.truncLT (i - 1)).obj M).IsLE (i - 2) :=
          DerivedCategory.TStructure.t.isLE_truncLT_obj M (i - 1) (i - 2) (by omega)
        haveI := hle
        exact DerivedCategory.isZero_of_isLE _ (i - 2) q (by omega)
      show SheafOfModules.IsQuasicoherent
        (((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) q).obj
          ((DerivedCategory.TStructure.t.truncLT (i - 1)).obj M)) :
          SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
      apply SheafOfModules.QuasicoherentData.isQuasicoherent
      refine { I := AlgebraicSpaceEtaleObject X.toSchPseudofunctor, X := id, coversTop := fun Y => ?_, presentation := fun Y => ?_ }
      · apply GrothendieckTopology.covering_of_eq_top (etaleTopology X.toSchPseudofunctor)
        apply Sieve.ext
        intro Z f
        show (∃ i : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, Nonempty (Z ⟶ i)) ↔ True
        exact ⟨fun _ => trivial, fun _ => ⟨Z, ⟨𝟙 Z⟩⟩⟩
      · have hNZ : Limits.IsZero
            (((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) q).obj
              ((DerivedCategory.TStructure.t.truncLT (i - 1)).obj M)).over Y) :=
          Functor.map_isZero
            (SheafOfModules.overFunctor (ringCatSheaf (SmallRing X)) Y) hN
        let gen : (((HomologicalComplexUpToQuasiIso.homologyFunctor _
            (ComplexShape.up ℤ) q).obj
              ((DerivedCategory.TStructure.t.truncLT (i - 1)).obj M)).over Y).GeneratingSections :=
          { I := PEmpty.{u + 2},
            s := PEmpty.elim,
            epi := ⟨fun g h _ => by rw [hNZ.eq_zero_of_src g, hNZ.eq_zero_of_src h]⟩ }
        have hK : Limits.IsZero (Limits.kernel gen.π) :=
          Limits.IsZero.of_mono (Limits.kernel.ι gen.π)
            (TauCeti.SheafOfModules.isZero_free PEmpty.{u + 2})
        refine ⟨gen, ?_⟩
        exact
          { I := PEmpty.{u + 2},
            s := PEmpty.elim,
            epi := ⟨fun g h _ => by rw [hK.eq_zero_of_src g, hK.eq_zero_of_src h]⟩ }
  have hLTle : ((DerivedCategory.TStructure.t.truncLT (i - 1)).obj M).IsLE (i - 2) :=
    DerivedCategory.TStructure.t.isLE_truncLT_obj M (i - 1) (i - 2) (by omega)
  have hΦLT : (G.obj (F.obj ((DerivedCategory.TStructure.t.truncLT (i - 1)).obj M))).IsLE
      (i - 2) := hPres _ (i - 2) hLTle hqcLT
  have hz : ∀ q : ℤ, i - 1 ≤ q → Limits.IsZero
      ((DerivedCategory.homologyFunctor _ q).obj
        ((F ⋙ G).obj ((DerivedCategory.TStructure.t.truncLT (i - 1)).obj M))) := by
    intro q hq
    haveI : ((F ⋙ G).obj ((DerivedCategory.TStructure.t.truncLT (i - 1)).obj M)).IsLE
        (i - 2) := hΦLT
    exact DerivedCategory.isZero_of_isLE _ (i - 2) q (by omega)
  let t := DerivedCategory.TStructure.t
    (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
  let T := (t.triangleLTGE (i - 1)).obj M
  have hT : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    t.triangleLTGE_distinguished (i - 1) M
  let T' := ((F ⋙ G).mapTriangle).obj T
  have hT' : T' ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
    CategoryTheory.Functor.map_distinguished (F ⋙ G) T hT
  have hz1 : Limits.IsZero ((DerivedCategory.homologyFunctor _ j).obj T'.obj₁) := hz j hj
  have hz2 : Limits.IsZero ((DerivedCategory.homologyFunctor _ (j + 1)).obj T'.obj₁) :=
    hz (j + 1) (by omega)
  have hmono : Mono ((DerivedCategory.homologyFunctor _ j).map T'.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ hT' j).2
      (hz1.eq_of_src _ _)
  have hepi : Epi ((DerivedCategory.homologyFunctor _ j).map T'.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ hT' j (j + 1) (by omega)).2
      (hz2.eq_of_tgt _ _)
  haveI : Mono ((DerivedCategory.homologyFunctor _ j).map
      ((F ⋙ G).map ((DerivedCategory.TStructure.t.truncGEπ (i - 1)).app M))) := hmono
  haveI : Epi ((DerivedCategory.homologyFunctor _ j).map
      ((F ⋙ G).map ((DerivedCategory.TStructure.t.truncGEπ (i - 1)).app M))) := hepi
  exact isIso_of_mono_of_epi _

end HodgeAtoms.Stack
