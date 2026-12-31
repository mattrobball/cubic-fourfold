module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Homology.DerivedCategory.HomologyIn
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncation_preserves_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_five_lemma
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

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

/-- Finite cohomological truncation devissage for the relative Čech counit. -/
@[blueprint "relative_cech_qc_counit_iso_bounded"]
theorem relativeCechQuasicoherentCounitIsoBounded
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (K : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
    (m n : ℤ) (hKlow : K.IsGE m) (hKhigh : K.IsLE n)
    (hqc : DerivedCategory.homologyIn
      (SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))) K) :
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
  let _ := _root_.Child1 ε
  let G := unboundedTotalDirectImage ε
  obtain ⟨⟨hFCS, hFTri⟩, -, -⟩ :=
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
  have hTransfer : ∀ (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
      (N : SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))) (i : ℤ),
      SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)) N →
      CategoryTheory.Iso M ((DerivedCategory.singleFunctor _ i).obj N) → IsIso (A.counit.app M) := by
    intro M N i hN e
    have : IsIso e.hom := e.isIso_hom
    have hS : IsIso (A.counit.app ((DerivedCategory.singleFunctor _ i).obj N)) := hsingle N hN i
    have hmap : IsIso ((G ⋙ F).map e.hom) := inferInstance
    have hcomp : IsIso ((G ⋙ F).map e.hom ≫ A.counit.app ((DerivedCategory.singleFunctor _ i).obj N)) :=
      inferInstance
    rw [A.counit.naturality e.hom] at hcomp
    have _ : IsIso (A.counit.app M ≫ e.hom) := hcomp
    exact CategoryTheory.IsIso.of_isIso_comp_right (A.counit.app M) e.hom
  have hTrans : ∀ (P : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))))
      (j : ℤ), IsIso (A.counit.app P) →
      CategoryTheory.Limits.IsZero ((DerivedCategory.homologyFunctor _ j).obj P) →
      CategoryTheory.Limits.IsZero
        ((DerivedCategory.homologyFunctor _ j).obj ((G ⋙ F).obj P)) := by
    intro P j hP hz
    have := hP
    exact CategoryTheory.Limits.IsZero.of_iso hz
      ((DerivedCategory.homologyFunctor _ j).mapIso (asIso (A.counit.app P)))
  have key : ∀ (L : ℕ) (a₀ : ℤ)
      (M : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))),
      M.IsGE a₀ → M.IsLE (a₀ + (L : ℤ)) →
      DerivedCategory.homologyIn
        (SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))) M →
      IsIso (A.counit.app M) := by
    intro L
    induction L with
    | zero =>
      intro a₀ M hMlow hMhigh hMqc
      have := hMlow
      have : M.IsLE a₀ := by simpa using hMhigh
      let e := DerivedCategory.isoSingleFunctorHomology M a₀
      exact hTransfer M ((DerivedCategory.homologyFunctor _ a₀).obj M) a₀
        ((DerivedCategory.homologyIn_iff M).mp hMqc a₀) e
    | succ L ih =>
      intro a₀ M hMlow hMhigh hMqc
      have hMqcDegree := (DerivedCategory.homologyIn_iff M).mp hMqc
      have := hMlow
      have := hMhigh
      have hQCIso : (SheafOfModules.isQuasicoherent
          (ringCatSheaf (TotalRing X hS f hf a))).IsClosedUnderIsomorphisms := inferInstance
      let t := DerivedCategory.TStructure.t
        (C := SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))
      have hX₃LE : ((t.truncGE (a₀ + 1)).obj M).IsLE (a₀ + ((L + 1 : ℕ) : ℤ)) :=
        (relativeCechQuasicoherentTruncationPreservesQC M hMqcDegree (a₀ + 1)
          (a₀ + ((L + 1 : ℕ) : ℤ)) hMhigh).1
      have hX₃QC : DerivedCategory.homologyIn
          (SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a)))
          ((t.truncGE (a₀ + 1)).obj M) :=
        (DerivedCategory.homologyIn_iff _).mpr
          (relativeCechQuasicoherentTruncationPreservesQC M hMqcDegree (a₀ + 1)
            (a₀ + ((L + 1 : ℕ) : ℤ)) hMhigh).2
      have hX₃GE : ((t.truncGE (a₀ + 1)).obj M).IsGE (a₀ + 1) := inferInstance
      have hU3 : IsIso (A.counit.app ((t.truncGE (a₀ + 1)).obj M)) := by
        have hbnd : (a₀ + 1) + (L : ℤ) = a₀ + ((L + 1 : ℕ) : ℤ) := by push_cast; ring
        have hX₃LE' : ((t.truncGE (a₀ + 1)).obj M).IsLE ((a₀ + 1) + (L : ℤ)) := by
          rw [hbnd]; exact hX₃LE
        exact ih (a₀ + 1) _ hX₃GE hX₃LE' hX₃QC
      have hX₁GE : ((t.truncLE a₀).obj M).IsGE a₀ := inferInstance
      have hX₁LE : ((t.truncLE a₀).obj M).IsLE a₀ := inferInstance
      have hU1 : IsIso (A.counit.app ((t.truncLE a₀).obj M)) := by
        let e := DerivedCategory.isoSingleFunctorHomology ((t.truncLE a₀).obj M) a₀
        have hIsosingle : IsIso
            ((DerivedCategory.homologyFunctor _ a₀).map ((t.truncLEι a₀).app M)) :=
          DerivedCategory.isIso_homologyFunctor_map_truncLTι_app M (show a₀ < a₀ + 1 by omega)
        have eHM : CategoryTheory.Iso
            ((DerivedCategory.homologyFunctor _ a₀).obj ((t.truncLE a₀).obj M))
            ((DerivedCategory.homologyFunctor _ a₀).obj M) :=
          asIso ((DerivedCategory.homologyFunctor _ a₀).map ((t.truncLEι a₀).app M))
        have hNQC : SheafOfModules.isQuasicoherent (ringCatSheaf (TotalRing X hS f hf a))
            ((DerivedCategory.homologyFunctor _ a₀).obj ((t.truncLE a₀).obj M)) :=
          hQCIso.of_iso eHM.symm (hMqcDegree a₀)
        exact hTransfer ((t.truncLE a₀).obj M) ((DerivedCategory.homologyFunctor _ a₀).obj
          ((t.truncLE a₀).obj M)) a₀ hNQC e
      let T := (t.triangleLEGE a₀ (a₀ + 1) rfl).obj M
      have hT : T ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
        t.triangleLEGE_distinguished a₀ (a₀ + 1) rfl M
      let T' := ((G ⋙ F).mapTriangle).obj T
      have hT' : T' ∈ CategoryTheory.Pretriangulated.distinguishedTriangles :=
        CategoryTheory.Functor.map_distinguished (G ⋙ F) T hT
      have hT'1 : T'.mor₁ = (G ⋙ F).map T.mor₁ := rfl
      have hT'2 : T'.mor₂ = (G ⋙ F).map T.mor₂ := rfl
      have hHom : ∀ j : ℤ,
          IsIso ((DerivedCategory.homologyFunctor _ j).map (A.counit.app M)) := by
        intro j
        have hT1 : T.obj₁ = (t.truncLE a₀).obj M := rfl
        have hT2 : T.obj₂ = M := rfl
        have hT3 : T.obj₃ = (t.truncGE (a₀ + 1)).obj M := rfl
        have hsq₁ : (DerivedCategory.homologyFunctor _ j).map T'.mor₁ ≫
              (DerivedCategory.homologyFunctor _ j).map (A.counit.app T.obj₂) =
            (DerivedCategory.homologyFunctor _ j).map (A.counit.app T.obj₁) ≫
              (DerivedCategory.homologyFunctor _ j).map T.mor₁ := by
          rw [hT'1, ← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (fun g => (DerivedCategory.homologyFunctor _ j).map g)
            (A.counit.naturality T.mor₁)
        have hsq₂ : (DerivedCategory.homologyFunctor _ j).map T'.mor₂ ≫
              (DerivedCategory.homologyFunctor _ j).map (A.counit.app T.obj₃) =
            (DerivedCategory.homologyFunctor _ j).map (A.counit.app T.obj₂) ≫
              (DerivedCategory.homologyFunctor _ j).map T.mor₂ := by
          rw [hT'2, ← Functor.map_comp, ← Functor.map_comp]
          exact congrArg (fun g => (DerivedCategory.homologyFunctor _ j).map g)
            (A.counit.naturality T.mor₂)
        have hU1T : IsIso (A.counit.app T.obj₁) := by rw [hT1]; exact hU1
        have hU3T : IsIso (A.counit.app T.obj₃) := by rw [hT3]; exact hU3
        have hz0 : ∀ (h' : (j - 1) + 1 = j),
            DerivedCategory.HomologySequence.δ T (j - 1) j h' = 0 := by
          intro h'
          by_cases hj : j ≤ a₀ + 1
          · exact (DerivedCategory.isZero_of_isGE ((t.truncGE (a₀ + 1)).obj M) (a₀ + 1) (j - 1)
              (by omega)).eq_zero_of_src _
          · exact (DerivedCategory.isZero_of_isLE ((t.truncLE a₀).obj M) a₀ j
              (by omega)).eq_zero_of_tgt _
        have hz0' : ∀ (h' : (j - 1) + 1 = j),
            DerivedCategory.HomologySequence.δ T' (j - 1) j h' = 0 := by
          intro h'
          by_cases hj : j ≤ a₀ + 1
          · refine (hTrans T.obj₃ (j - 1) hU3T ?_).eq_zero_of_src _
            rw [hT3]
            exact DerivedCategory.isZero_of_isGE ((t.truncGE (a₀ + 1)).obj M) (a₀ + 1) (j - 1) (by omega)
          · refine (hTrans T.obj₁ j hU1T ?_).eq_zero_of_tgt _
            rw [hT1]
            exact DerivedCategory.isZero_of_isLE ((t.truncLE a₀).obj M) a₀ j (by omega)
        have hz3 : ∀ (h' : j + 1 = j + 1),
            DerivedCategory.HomologySequence.δ T j (j + 1) h' = 0 := by
          intro h'
          by_cases hj : j < a₀ + 1
          · exact (DerivedCategory.isZero_of_isGE ((t.truncGE (a₀ + 1)).obj M) (a₀ + 1) j
              (by omega)).eq_zero_of_src _
          · exact (DerivedCategory.isZero_of_isLE ((t.truncLE a₀).obj M) a₀ (j + 1)
              (by omega)).eq_zero_of_tgt _
        have hz3' : ∀ (h' : j + 1 = j + 1),
            DerivedCategory.HomologySequence.δ T' j (j + 1) h' = 0 := by
          intro h'
          by_cases hj : j < a₀ + 1
          · refine (hTrans T.obj₃ j hU3T ?_).eq_zero_of_src _
            rw [hT3]
            exact DerivedCategory.isZero_of_isGE ((t.truncGE (a₀ + 1)).obj M) (a₀ + 1) j (by omega)
          · refine (hTrans T.obj₁ (j + 1) hU1T ?_).eq_zero_of_tgt _
            rw [hT1]
            exact DerivedCategory.isZero_of_isLE ((t.truncLE a₀).obj M) a₀ (j + 1) (by omega)
        have h1 : IsIso ((DerivedCategory.homologyFunctor _ j).map (A.counit.app T.obj₁)) := by
          rw [hT1]; have := hU1; infer_instance
        have h3 : IsIso ((DerivedCategory.homologyFunctor _ j).map (A.counit.app T.obj₃)) := by
          rw [hT3]; have := hU3; infer_instance
        have h0 : IsIso ((DerivedCategory.homologyFunctor _ (j - 1)).map (A.counit.app T.obj₃)) := by
          rw [hT3]; have := hU3; infer_instance
        have h4 : IsIso ((DerivedCategory.homologyFunctor _ (j + 1)).map (A.counit.app T.obj₁)) := by
          rw [hT1]; have := hU1; infer_instance
        exact HodgeAtoms.Stack.relativeCechQcFiveLemma T' T hT' hT j
          ((DerivedCategory.homologyFunctor _ (j - 1)).map (A.counit.app T.obj₃))
          ((DerivedCategory.homologyFunctor _ j).map (A.counit.app T.obj₁))
          ((DerivedCategory.homologyFunctor _ j).map (A.counit.app M))
          ((DerivedCategory.homologyFunctor _ j).map (A.counit.app T.obj₃))
          ((DerivedCategory.homologyFunctor _ (j + 1)).map (A.counit.app T.obj₁))
          hsq₁ hsq₂ hz0' hz0 hz3' hz3
      exact (DerivedCategory.isIso_iff (A.counit.app M) (C :=
        SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))).mpr hHom
  have hbound : K.IsLE (m + ((n - m).toNat : ℤ)) := by
    rw [DerivedCategory.isLE_iff] at hKhigh ⊢
    intro i hi
    exact hKhigh i (by omega)
  exact key (n - m).toNat m K hKlow hbound hqc

end HodgeAtoms.Stack
