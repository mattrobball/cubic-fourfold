module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import Hironaka.AnalyticSpace.KSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.curve_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.standard_projective_o1_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Degree.Power
import TauCeti.AlgebraicGeometry.Curves.Normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- Against a morphism over `Spec ℂ` into standard projective space pulling `𝒪(1)` back to the
`m`-th power of `A` with `0 < m`, degrees scale by `m` and the `A`-degree of a map from the
projective line over `ℂ` is nonnegative. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.degree_proportional"]
theorem binaryFormDegreeProportional
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [IsProper f]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) {m n : ℕ} (hm : 0 < m)
    [IsProper (standardProjectiveO1 n).1.hom]
    [IsNoetherian ℙ(Fin 2; Spec (.of ℂ))]
    (j : Y ⟶ (standardProjectiveO1 n).1.left)
    (hji : j ≫ (standardProjectiveO1 n).1.hom = f)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y)
    (hL : TauCeti.AlgebraicGeometry.LineBundleClass.mk L =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk A) ^ m)
    (hLiso : Nonempty (L.obj ≅ (Scheme.Modules.pullback j).obj ((standardProjectiveO1 n).2.obj)))
    (g : ℙ(Fin 2; Spec (.of ℂ)) ⟶ Y)
    (hg : g ≫ f = ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) :
    cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2 (imageCycle (g ≫ j)) =
      (m : ℤ) * cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A
        (imageCycle g) ∧
      0 ≤ cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A
        (imageCycle g) := by
  letI : Y.Over (Spec (.of ℂ)) := ⟨f⟩
  letI : (ℙ(Fin 2; Spec (.of ℂ))).Over (Spec (.of ℂ)) :=
    ⟨ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))⟩
  letI : ((standardProjectiveO1 n).1.left).Over (Spec (.of ℂ)) :=
    ⟨(standardProjectiveO1 n).1.hom⟩
  letI : (ℙ(Fin 2; Spec (.of ℂ))).IsCurveOver ℂ := HodgeAtoms.projectiveLine_isCurveOver
  letI : IsProper (Y ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper f)
  letI : IsProper ((standardProjectiveO1 n).1.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper (standardProjectiveO1 n).1.hom)
  haveI : IsIntegral (standardProjectiveO1 1).1.left :=
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected ℂ 1).1
  haveI : IsIntegral ℙ(Fin 2; Spec (.of ℂ)) :=
    IsIntegral.of_isIso (HodgeAtoms.standardProjectiveComparison 1).hom
  haveI : IsProper (ℙ(Fin 2; Spec (.of ℂ)) ↘ Spec (.of ℂ)) :=
    inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))))
  haveI : SmoothOfRelativeDimension 1 (ℙ(Fin 2; Spec (.of ℂ)) ↘ Spec (.of ℂ)) :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  letI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1
      (ℙ(Fin 2; Spec (.of ℂ)) ↘ Spec (.of ℂ)) :=
    ⟨fun y ↦ by
      have hy := (Scheme.Hom.fiberHomeo (ℙ(Fin 2; Spec (.of ℂ)) ↘ Spec (.of ℂ)) y).isHomeomorph.topologicalKrullDim_eq
      rw [hy]
      exact le_trans (Topology.IsInducing.topologicalKrullDim_le Topology.IsInducing.subtypeVal)
        (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one
          (X := ℙ(Fin 2; Spec (.of ℂ))) ℂ).le⟩
  have hdimP : topologicalKrullDim ℙ(Fin 2; Spec (.of ℂ)) ≤ 1 :=
    (AlgebraicGeometry.Scheme.IsCurveOver.topologicalKrullDim_eq_one
      (X := ℙ(Fin 2; Spec (.of ℂ))) ℂ).le
  haveI : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial ℙ(Fin 2; Spec (.of ℂ))).obj 0) :=
    AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
      ℂ hdimP 0
  haveI : FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial ℙ(Fin 2; Spec (.of ℂ))).obj 1) :=
    AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_trivial_of_topologicalKrullDim_le_one
      ℂ hdimP 1
  have hg2 : (g ≫ j) ≫ ((standardProjectiveO1 n).1.left ↘ Spec (.of ℂ)) =
      ℙ(Fin 2; Spec (.of ℂ)) ↘ Spec (.of ℂ) := by
    change g ≫ j ≫ (standardProjectiveO1 n).1.hom =
      ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    rw [hji]
    exact hg
  have h1 := HodgeAtoms.curveImageCyclePairing ℙ(Fin 2; Spec (.of ℂ)) Y g hg A
  have h2 := HodgeAtoms.curveImageCyclePairing ℙ(Fin 2; Spec (.of ℂ))
    (standardProjectiveO1 n).1.left (g ≫ j) hg2 (standardProjectiveO1 n).2
  have hclass : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ j)).obj
          (standardProjectiveO1 n).2) =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj A)) ^ m := by
    have hLmk : TauCeti.AlgebraicGeometry.LineBundleClass.mk L =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj
            (standardProjectiveO1 n).2) :=
      TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mpr hLiso
    calc TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ j)).obj
            (standardProjectiveO1 n).2) =
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback (g ≫ j)
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk (standardProjectiveO1 n).2) :=
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk (g ≫ j) _).symm
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback g
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback j
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk (standardProjectiveO1 n).2)) :=
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp g j _).symm
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback g
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback j).obj
              (standardProjectiveO1 n).2)) := by
        rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback g
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk L) := by
        rw [← hLmk]
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.pullback g
          ((TauCeti.AlgebraicGeometry.LineBundleClass.mk A) ^ m) := by
        rw [hL]
      _ = (TauCeti.AlgebraicGeometry.LineBundleClass.pullback g
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk A)) ^ m :=
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow g _ m
      _ = (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj A)) ^ m := by
        rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
  have heq : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ j)).obj
        (standardProjectiveO1 n).2).eulerDegree ℂ =
      (m : ℤ) * ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj A).eulerDegree ℂ := by
    calc ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ j)).obj
          (standardProjectiveO1 n).2).eulerDegree ℂ =
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ j)).obj
              (standardProjectiveO1 n).2)) :=
        (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ _).symm
      _ = TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj A)) ^ m) := by
        rw [hclass]
      _ = (m : ℤ) * TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj A)) :=
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pow_of_isIntegral ℂ _ m
      _ = (m : ℤ) * ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj A).eulerDegree ℂ :=
        congrArg ((m : ℤ) * ·)
          (TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ _)
  have hnonneg2 : 0 ≤ ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ j)).obj
      (standardProjectiveO1 n).2).eulerDegree ℂ := by
    have hv : (fun _ : Fin 2 => (1 : ℂ)) ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      norm_num at h0
    let q : Spec ↧ℂ ⟶ ProjectiveSpace (Fin 2) (Spec ↧ℂ) :=
      AlgebraicGeometry.ComplexProjectiveSpace.vectorToProjectiveSpace
        (fun _ : Fin 2 => (1 : ℂ)) hv
    let x : ℙ(Fin 2; Spec (.of ℂ)) := q (IsLocalRing.closedPoint ℂ)
    obtain ⟨e, he, J, hJ, t, htx, -⟩ :=
      (HodgeAtoms.standardProjectiveO1_isAmple n).exists_isAffineOpen_nonvanishingLocus
        ((g ≫ j) x)
    let M := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ j)).obj J
    let sPB : Γ(M.obj, ⊤) :=
      ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction (g ≫ j)).unit.app
        J.obj).app ⊤ t
    let s : Γ(M.obj, ⊤) := sPB
    have hsPB : sPB ≠ 0 := by
      have hpre : x ∈ (g ≫ j) ⁻¹ᵁ J.obj.nonvanishingLocus t := by
        simpa using htx
      have hnonvanish := HodgeAtoms.le_nonvanishingLocus_pullback_unit (g ≫ j) J.obj t hpre
      intro hs0
      change ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ j)).unit.app J.obj).app
        ⊤ t = 0 at hs0
      rw [hs0] at hnonvanish
      change x ∈ M.obj.nonvanishingLocus (0 : Γ(M.obj, ⊤)) at hnonvanish
      rw [Scheme.Modules.nonvanishingLocus_zero] at hnonvanish
      simp at hnonvanish
    have hs : s ≠ 0 := by
      intro hs0
      exact hsPB (by simpa [s] using hs0)
    have hdegJ : 0 ≤ M.eulerDegree ℂ :=
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_nonneg_of_ne_zero ℂ M s hs
    have hclassM :
        TauCeti.AlgebraicGeometry.LineBundleClass.mk M =
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ j)).obj
              (standardProjectiveO1 n).2)) ^ e := by
      dsimp [M]
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk (g ≫ j) J,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk (g ≫ j)
          (standardProjectiveO1 n).2,
        hJ, TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow]
    have hdegree : M.eulerDegree ℂ =
        (e : ℤ) * ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ j)).obj
          (standardProjectiveO1 n).2).eulerDegree ℂ := by
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ M, hclassM,
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pow_of_isIntegral ℂ _ e,
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ j)).obj
            (standardProjectiveO1 n).2)]
    have he' : (0 : ℤ) < (e : ℤ) := by exact_mod_cast he
    rw [hdegree] at hdegJ
    exact nonneg_of_mul_nonneg_right hdegJ he'
  have h1' : cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A
        (imageCycle g) =
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback g).obj A).eulerDegree ℂ := h1
  have h2' : cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2 (imageCycle (g ≫ j)) =
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ≫ j)).obj
        (standardProjectiveO1 n).2).eulerDegree ℂ := h2
  refine ⟨?_, ?_⟩
  · rw [h2', h1', heq]
  · rw [h1']
    have hmpos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    rw [heq] at hnonneg2
    exact nonneg_of_mul_nonneg_right hnonneg2 hmpos

end HodgeAtoms
