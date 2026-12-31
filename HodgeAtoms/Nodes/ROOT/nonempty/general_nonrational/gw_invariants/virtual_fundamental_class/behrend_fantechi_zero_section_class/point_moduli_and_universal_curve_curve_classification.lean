module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import Mathlib.Analysis.CStarAlgebra.Classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.stable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.standard_isomorphism

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- Every stable genus-zero three-pointed curve over a complex base has a unique
isomorphism to the standard projective line, compatible with base change. -/
@[blueprint "point_moduli_curve_classification"]
theorem pointModuliCurveClassification :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI : IsProjective (𝟙 S) := complexSpecIdentity_isProjective
    let Y : SmoothProjectiveComplexVariety :=
      { scheme := S
        structureMap := 𝟙 S }
    let β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over) := 0
    letI := degreeStableMapProperty_isClosed Y 3 β
    letI := stableMapObjectProperty_isClosed (𝟙 S) 3
    let Mstack := stableMapDMRealization Y 3 β
    let Mslice := (degreeStableMapProperty Y 3 β).fullsubcategory
    let Mlift := Mslice.comp catULift.{1}
    let pkg := universalCurveEvaluationsAndForgetting Y 3 β
    let U := pkg.1.1
    let π := pkg.1.2
    let F := pkg.2.1
    let σ := pkg.2.2.1
    let p := pkg.2.2.2.2
    let P1C : Scheme.{0} := projectiveLine ℂ
    let p1ToC : P1C ⟶ S := P1C ↘ S
    let pt0 : S ⟶ P1C := projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 0
    let pt1 : S ⟶ P1C := projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 0 1
    let ptInf : S ⟶ P1C := projectiveLine.infinitySection ℂ
    let stdPt : Fin 3 → (S ⟶ P1C) := ![pt0, pt1, ptInf]
    let stdPt_over (i : Fin 3) : stdPt i ≫ p1ToC = 𝟙 S := by
      have hId : Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = 𝟙 S := by
        rw [CommRingCat.ofHom_id, Spec.map_id]
      fin_cases i
      · exact (projectiveLine.polynomialPoint_over ℂ (RingHom.id ℂ) 0 0).trans hId
      · exact (projectiveLine.polynomialPoint_over ℂ (RingHom.id ℂ) 0 1).trans hId
      · exact projectiveLine.infinitySection_over ℂ
    let P1T (T : Over S) : Scheme.{0} := pullback p1ToC T.hom
    let p1TToBase (T : Over S) : P1T T ⟶ T.left := pullback.snd p1ToC T.hom
    let stdSecT (T : Over S) (i : Fin 3) : T.left ⟶ P1T T :=
      pullback.lift (T.hom ≫ stdPt i) (𝟙 T.left) (by
        rw [Category.assoc, stdPt_over i, Category.comp_id, Category.id_comp])
    let isThreePointedStable (T : Over S) (C : PointedPrestableFamily T.left 3) : Prop :=
      ∀ (K : Type 0) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left)
        (E : Set (C.pullback s).total) (hE : E ∈ irreducibleComponents (C.pullback s).total),
        let Cs := C.pullback s
        3 ≤ specialPointCount Cs hE.1.genericPoint
-- (1) Unique T-isomorphism (C; x₁, x₂, x₃) ≃ (ℙ¹_T; 0, 1, ∞), commuting with base change.
    (∃ iso : ∀ (T : Over S) (C : PointedPrestableFamily T.left 3),
        GenusZero C.toBase → isThreePointedStable T C → (C.total ≅ P1T T),
      (∀ (T : Over S) (C : PointedPrestableFamily T.left 3)
          (hG : GenusZero C.toBase) (hSt : isThreePointedStable T C),
        (iso T C hG hSt).hom ≫ p1TToBase T = C.toBase ∧
        (∀ i : Fin 3, C.marking i ≫ (iso T C hG hSt).hom = stdSecT T i) ∧
        ∀ (φ : C.total ≅ P1T T),
          φ.hom ≫ p1TToBase T = C.toBase →
          (∀ i : Fin 3, C.marking i ≫ φ.hom = stdSecT T i) →
          φ = iso T C hG hSt) ∧
      (∀ {T T' : Over S} (a : T' ⟶ T) (C : PointedPrestableFamily T.left 3)
          (hG : GenusZero C.toBase) (hSt : isThreePointedStable T C)
          (hG' : GenusZero (C.pullback a.left).toBase)
          (hSt' : isThreePointedStable T' (C.pullback a.left)),
        (iso T' (C.pullback a.left) hG' hSt').hom ≫
          pullback.map p1ToC T'.hom p1ToC T.hom (𝟙 P1C) a.left (𝟙 S)
            (by simp) (by simp [Over.w a]) =
          pullback.fst C.toBase a.left ≫ (iso T C hG hSt).hom)) := by
  intro S Y β Mstack Mslice Mlift pkg U π F σ p P1C p1ToC pt0 pt1 ptInf stdPt stdPt_over
    P1T p1TToBase stdSecT isThreePointedStable
  have hsm (T : Over S) (C : PointedPrestableFamily T.left 3) (hG : GenusZero C.toBase)
      (hSt : isThreePointedStable T C) : Smooth C.toBase :=
    smooth_of_three_le_specialPointCount C hG hSt
  have hstd (i : Fin 3) (T : Over S) : stdSecT T i ≫ pullback.fst p1ToC T.hom = T.hom ≫ stdPt i :=
    pullback.lift_fst _ _ _
  have hstd' (i : Fin 3) (T : Over S) : stdSecT T i ≫ pullback.snd p1ToC T.hom = 𝟙 T.left :=
    pullback.lift_snd _ _ _
  have hInf : stdPt 2 = projectiveLine.polynomialPoint ℂ (RingHom.id ℂ) 1 0 :=
    (projectiveLine.polynomialPoint_zero ℂ).symm
  have hex (T : Over S) (C : PointedPrestableFamily T.left 3) (hG : GenusZero C.toBase)
      (hSt : isThreePointedStable T C) : ∃ φ : C.total ≅ P1T T,
      φ.hom ≫ p1TToBase T = C.toBase ∧ ∀ i : Fin 3, C.marking i ≫ φ.hom = stdSecT T i := by
    have := hsm T C hG hSt
    obtain ⟨φ, hφ, h0, h1, h2⟩ := exists_iso_projectiveLine C hG T.hom
    refine ⟨φ, hφ, fun i => pullback.hom_ext ?_ ?_⟩
    · rw [hstd, Category.assoc]
      fin_cases i
      · exact h0
      · exact h1
      · exact h2.trans (congrArg (T.hom ≫ ·) hInf.symm)
    · rw [hstd', Category.assoc]
      exact (congrArg (C.marking i ≫ ·) hφ).trans (C.marking_comp_toBase i)
  have hfst (T : Over S) (C : PointedPrestableFamily T.left 3) (φ : C.total ≅ P1T T)
      (h : ∀ i : Fin 3, C.marking i ≫ φ.hom = stdSecT T i) (i : Fin 3) :
      C.marking i ≫ φ.hom ≫ pullback.fst p1ToC T.hom = T.hom ≫ stdPt i := by
    rw [← Category.assoc, h i, hstd]
  choose iso hbase hmark using hex
  refine ⟨iso, fun T C hG hSt => ⟨hbase T C hG hSt, hmark T C hG hSt, fun φ hφ hφm => ?_⟩,
    fun {T T'} a C hG hSt hG' hSt' => ?_⟩
  · have := hsm T C hG hSt
    have k := hfst T C φ hφm
    have k' := hfst T C (iso T C hG hSt) (hmark T C hG hSt)
    exact iso_projectiveLine_unique C T.hom φ (iso T C hG hSt) hφ (k 0) (k 1)
      ((k 2).trans (congrArg (T.hom ≫ ·) hInf)) (hbase T C hG hSt) (k' 0) (k' 1)
      ((k' 2).trans (congrArg (T.hom ≫ ·) hInf))
  · have := hsm T C hG hSt
    have k := hfst T C (iso T C hG hSt) (hmark T C hG hSt)
    have k' := hfst T' (C.pullback a.left) (iso T' _ hG' hSt') (hmark T' _ hG' hSt')
    exact iso_projectiveLine_base_change C T.hom a.left (Over.w a) (iso T C hG hSt)
      (hbase T C hG hSt) (k 0) (k 1) ((k 2).trans (congrArg (T.hom ≫ ·) hInf))
      (iso T' _ hG' hSt') (hbase T' _ hG' hSt') (k' 0) (k' 1)
      ((k' 2).trans (congrArg (T'.hom ≫ ·) hInf)) _ _

end HodgeAtoms.Stack
