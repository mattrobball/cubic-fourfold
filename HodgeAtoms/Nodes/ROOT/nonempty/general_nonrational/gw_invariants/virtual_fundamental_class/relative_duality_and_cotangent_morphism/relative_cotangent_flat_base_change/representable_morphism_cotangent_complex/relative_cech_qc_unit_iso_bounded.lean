module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncation_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_five_lemma
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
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

/-- Finite cohomological truncation devissage for the relative Čech unit. -/
@[blueprint "relative_cech_qc_unit_iso_bounded"]
theorem relativeCechQuasicoherentUnitIsoBounded
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
    (m n : ℤ) (hMlow : M.IsGE m) (hMhigh : M.IsLE n)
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
  -- PROBE A: F triangulation from structures theorem
  obtain ⟨⟨hFCS, hFTri⟩, -, -⟩ :=
    CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures (SmallRing X)
      (TotalRing X hS f hf a) ε
  letI : F.CommShift ℤ := hFCS
  letI : F.IsTriangulated := hFTri
  -- PROBE B: G triangulation from triangulatedness theorem
  obtain ⟨hGAdd, hGDerived, hGTri⟩ :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.unboundedTotalDirectImage_isTriangulated ε
  letI : G.CommShift ℤ := HodgeAtoms.SchemeEtaleZariski.curveIndexDirectImageCommShift ε
  letI : G.IsTriangulated := hGTri
  -- PROBE C: composite triangulated
  letI : (F ⋙ G).CommShift ℤ := inferInstance
  letI : (F ⋙ G).IsTriangulated := inferInstance
  -- PROBE D: truncation bounds instances
  haveI := hMlow
  haveI := hMhigh
  -- PROBE E: QC iso closure
  have hQCiso :
      (SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))).IsClosedUnderIsomorphisms :=
    inferInstance
  -- PROBE F: single identification availability
  letI := hMlow
  letI := hMhigh
  -- unit iso transfers along isos
  have hTransfer : ∀ (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
      (N : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) (i : ℤ),
      SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X)) N →
      CategoryTheory.Iso K ((DerivedCategory.singleFunctor _ i).obj N) → IsIso (A.unit.app K) := by
    intro K N i hN e
    haveI : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
    haveI hS : IsIso (A.unit.app ((DerivedCategory.singleFunctor _ i).obj N)) := hsingle N hN i
    have hcomp : IsIso (A.unit.app K ≫ (F ⋙ G).map e.hom) := by
      rw [← A.unit.naturality e.hom]; infer_instance
    haveI hmap : IsIso ((F ⋙ G).map e.hom) := inferInstance
    exact CategoryTheory.IsIso.of_isIso_comp_right (A.unit.app K) ((F ⋙ G).map e.hom)
  -- homology vanishing transfers to the composite along unit isos
  have hTrans : ∀ (P : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))))
      (j : ℤ), IsIso (A.unit.app P) →
      CategoryTheory.Limits.IsZero ((DerivedCategory.homologyFunctor _ j).obj P) →
      CategoryTheory.Limits.IsZero
        ((DerivedCategory.homologyFunctor _ j).obj ((F ⋙ G).obj P)) := by
    intro P j hP hz
    haveI := hP
    exact CategoryTheory.Limits.IsZero.of_iso hz
      (((DerivedCategory.homologyFunctor _ j).mapIso (asIso (A.unit.app P))).symm)
  -- the induction
  have key : ∀ (L : ℕ) (a : ℤ)
      (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))),
      K.IsGE a → K.IsLE (a + (L : ℤ)) →
      (∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
        ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj K)) →
      IsIso (A.unit.app K) := by
    intro L
    induction L with
    | zero =>
      intro a K hKlow hKhigh hKqc
      haveI := hKlow
      haveI : K.IsLE a := by simpa using hKhigh
      let e := DerivedCategory.isoSingleFunctorHomology K a
      exact hTransfer K ((DerivedCategory.homologyFunctor _ a).obj K) a (hKqc a) e
    | succ L ih =>
      intro a K hKlow hKhigh hKqc
      letI := hKlow
      haveI := hKhigh
      letI hQCIso : (SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))).IsClosedUnderIsomorphisms :=
        inferInstance
      let t := DerivedCategory.TStructure.t
        (C := SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
      have hX₃LE : ((t.truncGE (a + 1)).obj K).IsLE (a + ((L + 1 : ℕ) : ℤ)) :=
        (relativeCechQuasicoherentTruncationPreservesQC K hKqc (a + 1)
          (a + ((L + 1 : ℕ) : ℤ)) hKhigh).1
      have hX₃QC : (∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
          ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
            ((t.truncGE (a + 1)).obj K))) :=
        (relativeCechQuasicoherentTruncationPreservesQC K hKqc (a + 1)
          (a + ((L + 1 : ℕ) : ℤ)) hKhigh).2
      haveI hX₃GE : ((t.truncGE (a + 1)).obj K).IsGE (a + 1) := inferInstance
      have hU3 : IsIso (A.unit.app ((t.truncGE (a + 1)).obj K)) := by
        have hbnd : (a + 1) + (L : ℤ) = a + ((L + 1 : ℕ) : ℤ) := by push_cast; ring
        have hX₃LE' : ((t.truncGE (a + 1)).obj K).IsLE ((a + 1) + (L : ℤ)) := by
          rw [hbnd]; exact hX₃LE
        exact ih (a + 1) _ hX₃GE hX₃LE' hX₃QC
      haveI hX₁GE : ((t.truncLE a).obj K).IsGE a := inferInstance
      haveI hX₁LE : ((t.truncLE a).obj K).IsLE a := inferInstance
      have hU1 : IsIso (A.unit.app ((t.truncLE a).obj K)) := by
        let e := DerivedCategory.isoSingleFunctorHomology ((t.truncLE a).obj K) a
        haveI hIsosingle : IsIso
            ((DerivedCategory.homologyFunctor _ a).map ((t.truncLEι a).app K)) :=
          DerivedCategory.isIso_homologyFunctor_map_truncLTι_app K (show a < a + 1 by omega)
        have eHM : CategoryTheory.Iso
            ((DerivedCategory.homologyFunctor _ a).obj ((t.truncLE a).obj K))
            ((DerivedCategory.homologyFunctor _ a).obj K) :=
          asIso ((DerivedCategory.homologyFunctor _ a).map ((t.truncLEι a).app K))
        have hNQC : SheafOfModules.isQuasicoherent (ringCatSheaf (SmallRing X))
            ((DerivedCategory.homologyFunctor _ a).obj ((t.truncLE a).obj K)) :=
          hQCIso.of_iso eHM.symm (hKqc a)
        exact hTransfer ((t.truncLE a).obj K) ((DerivedCategory.homologyFunctor _ a).obj
          ((t.truncLE a).obj K)) a hNQC e
      let T := (t.triangleLEGE a (a + 1) rfl).obj K
      have hT : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
        t.triangleLEGE_distinguished a (a + 1) rfl K
      let T' := ((F ⋙ G).mapTriangle).obj T
      have hT' : T' ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
        CategoryTheory.Functor.map_distinguished (F ⋙ G) T hT
      have hT'1 : T'.mor₁ = (F ⋙ G).map T.mor₁ := rfl
      have hT'2 : T'.mor₂ = (F ⋙ G).map T.mor₂ := rfl
      have hHom : ∀ j : ℤ,
          IsIso ((DerivedCategory.homologyFunctor _ j).map (A.unit.app K)) := by
        intro j
        have hT1 : T.obj₁ = (t.truncLE a).obj K := rfl
        have hT2 : T.obj₂ = K := rfl
        have hT3 : T.obj₃ = (t.truncGE (a + 1)).obj K := rfl
        have hsq₁ : (DerivedCategory.homologyFunctor _ j).map T.mor₁ ≫
              (DerivedCategory.homologyFunctor _ j).map (A.unit.app T.obj₂) =
            (DerivedCategory.homologyFunctor _ j).map (A.unit.app T.obj₁) ≫
              (DerivedCategory.homologyFunctor _ j).map T'.mor₁ := by
          rw [hT'1, ← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (fun g => (DerivedCategory.homologyFunctor _ j).map g)
            (A.unit.naturality T.mor₁)
        have hsq₂ : (DerivedCategory.homologyFunctor _ j).map T.mor₂ ≫
              (DerivedCategory.homologyFunctor _ j).map (A.unit.app T.obj₃) =
            (DerivedCategory.homologyFunctor _ j).map (A.unit.app T.obj₂) ≫
              (DerivedCategory.homologyFunctor _ j).map T'.mor₂ := by
          rw [hT'2, ← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (fun g => (DerivedCategory.homologyFunctor _ j).map g)
            (A.unit.naturality T.mor₂)
        have hU1T : IsIso (A.unit.app T.obj₁) := by rw [hT1]; exact hU1
        have hU3T : IsIso (A.unit.app T.obj₃) := by rw [hT3]; exact hU3
        have hz0 : ∀ (h' : (j - 1) + 1 = j),
            DerivedCategory.HomologySequence.δ T (j - 1) j h' = 0 := by
          intro h'
          by_cases hj : j ≤ a + 1
          · have hz : CategoryTheory.Limits.IsZero
                ((DerivedCategory.homologyFunctor _ (j - 1)).obj T.obj₃) := by
              rw [hT3]
              exact DerivedCategory.isZero_of_isGE ((t.truncGE (a + 1)).obj K) (a + 1) (j - 1)
                (by omega)
            exact hz.eq_zero_of_src _
          · have hz : CategoryTheory.Limits.IsZero
                ((DerivedCategory.homologyFunctor _ j).obj T.obj₁) := by
              rw [hT1]
              exact DerivedCategory.isZero_of_isLE ((t.truncLE a).obj K) a j (by omega)
            exact hz.eq_zero_of_tgt _
        have hz0' : ∀ (h' : (j - 1) + 1 = j),
            DerivedCategory.HomologySequence.δ T' (j - 1) j h' = 0 := by
          intro h'
          by_cases hj : j ≤ a + 1
          · exact (hTrans T.obj₃ (j - 1) hU3T
              (by
                rw [hT3]
                exact DerivedCategory.isZero_of_isGE ((t.truncGE (a + 1)).obj K) (a + 1) (j - 1)
                  (by omega))).eq_zero_of_src _
          · exact (hTrans T.obj₁ j hU1T
              (by
                rw [hT1]
                exact DerivedCategory.isZero_of_isLE ((t.truncLE a).obj K) a j (by omega))).eq_zero_of_tgt _
        have hz3 : ∀ (h' : j + 1 = j + 1),
            DerivedCategory.HomologySequence.δ T j (j + 1) h' = 0 := by
          intro h'
          by_cases hj : j < a + 1
          · have hz : CategoryTheory.Limits.IsZero
                ((DerivedCategory.homologyFunctor _ j).obj T.obj₃) := by
              rw [hT3]
              exact DerivedCategory.isZero_of_isGE ((t.truncGE (a + 1)).obj K) (a + 1) j (by omega)
            exact hz.eq_zero_of_src _
          · have hz : CategoryTheory.Limits.IsZero
                ((DerivedCategory.homologyFunctor _ (j + 1)).obj T.obj₁) := by
              rw [hT1]
              exact DerivedCategory.isZero_of_isLE ((t.truncLE a).obj K) a (j + 1) (by omega)
            exact hz.eq_zero_of_tgt _
        have hz3' : ∀ (h' : j + 1 = j + 1),
            DerivedCategory.HomologySequence.δ T' j (j + 1) h' = 0 := by
          intro h'
          by_cases hj : j < a + 1
          · exact (hTrans T.obj₃ j hU3T
              (by
                rw [hT3]
                exact DerivedCategory.isZero_of_isGE ((t.truncGE (a + 1)).obj K) (a + 1) j
                  (by omega))).eq_zero_of_src _
          · exact (hTrans T.obj₁ (j + 1) hU1T
              (by
                rw [hT1]
                exact DerivedCategory.isZero_of_isLE ((t.truncLE a).obj K) a (j + 1)
                  (by omega))).eq_zero_of_tgt _
        haveI h1 : IsIso ((DerivedCategory.homologyFunctor _ j).map (A.unit.app T.obj₁)) := by
          rw [hT1]; haveI := hU1; infer_instance
        haveI h3 : IsIso ((DerivedCategory.homologyFunctor _ j).map (A.unit.app T.obj₃)) := by
          rw [hT3]; haveI := hU3; infer_instance
        haveI h0 : IsIso ((DerivedCategory.homologyFunctor _ (j - 1)).map (A.unit.app T.obj₃)) := by
          rw [hT3]; haveI := hU3; infer_instance
        haveI h4 : IsIso ((DerivedCategory.homologyFunctor _ (j + 1)).map (A.unit.app T.obj₁)) := by
          rw [hT1]; haveI := hU1; infer_instance
        exact HodgeAtoms.Stack.relativeCechQcFiveLemma T T' hT hT' j
          ((DerivedCategory.homologyFunctor _ (j - 1)).map (A.unit.app T.obj₃))
          ((DerivedCategory.homologyFunctor _ j).map (A.unit.app T.obj₁))
          ((DerivedCategory.homologyFunctor _ j).map (A.unit.app K))
          ((DerivedCategory.homologyFunctor _ j).map (A.unit.app T.obj₃))
          ((DerivedCategory.homologyFunctor _ (j + 1)).map (A.unit.app T.obj₁))
          hsq₁ hsq₂ hz0 hz0' hz3 hz3'
      exact (DerivedCategory.isIso_iff (A.unit.app K) (C :=
        SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))).mpr hHom
  have hbound : M.IsLE (m + ((n - m).toNat : ℤ)) := by
    rw [DerivedCategory.isLE_iff] at hMhigh ⊢
    intro i hi
    exact hMhigh i (by omega)
  exact key (n - m).toNat m M hMlow hbound hqc

end HodgeAtoms.Stack
