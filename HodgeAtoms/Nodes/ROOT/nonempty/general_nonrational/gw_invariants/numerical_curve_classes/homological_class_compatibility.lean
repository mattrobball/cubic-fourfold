module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree.structure_map
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.pairing_eq_singular_kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.curve_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_zpow
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- For a finite family of morphisms from the complex projective line, the degree pairing with
the sum of the image cycles equals the integral Kronecker pairing of the first Chern class of the
line bundle with the sum of the pushed-forward complex fundamental classes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility"]
theorem homologicalClassCompatibility
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    [IsProper Y.hom] (V : Type) [Fintype V]
    (g : V → (Over.mk (ProjectiveSpace.toBase (Fin 2)
      (Spec (CommRingCat.of ℂ))) ⟶ Y))
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    letI : AlgebraicGeometry.IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2)
      (Spec (CommRingCat.of ℂ)))).left := by
      let p := ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))
      exact
        { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
          toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        Y.hom L (∑ v : V,
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle
            (g v).left) =
      let X := TopCat.of (ComplexPoint Y)
      ((X.singularKronecker ℤ 2
        ((HodgeAtoms.cochainModelComparison ℤ X 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass Y d L))).hom
        (HodgeAtoms.IntegralKronecker.homologyComparison X 2
          (HodgeAtoms.stableMapHomologyClass Y V
            (fun v => ⟨Point.map (g v), Point.continuous_map (g v)⟩)))) := by
  classical
  let hN : AlgebraicGeometry.IsNoetherian (Over.mk (ProjectiveSpace.toBase (Fin 2)
      (Spec (CommRingCat.of ℂ)))).left := by
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))
    exact
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian p
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p }
  let P : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
  let _ : SmoothOfRelativeDimension 1 P.hom :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  let _ : IsProjective P.hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 P.left
        immersion_toBase := Category.id_comp _ }⟩⟩
  let _ : ConnectedSpace P.left := HodgeAtoms.projective_line_connected
  let _ : SecondCountableTopology (ComplexPoint P) :=
    HodgeAtoms.generalAnalyticLineBundle_finite_type_second_countable P
  let X := TopCat.of (ComplexPoint Y)
  let XP := TopCat.of (ComplexPoint P)
  let η : AlgebraicTopology.Singular.IntegralSingularHomology 2 XP :=
    (HodgeAtoms.IntegralKronecker.homologyComparison XP 2).symm
      (Classical.choose (HodgeAtoms.integral_complex_fundamental_class 1 P))
  let _ : P.left.Over (Spec (CommRingCat.of ℂ)) := ⟨P.hom⟩
  have hB : ∀ M : TauCeti.AlgebraicGeometry.InvertibleSheaf P.left,
      (XP.integralKronecker 2
        ((XP.integralCohomologyEquiv 2).symm
          ((HodgeAtoms.cochainModelComparison ℤ XP 2).hom
            (HodgeAtoms.algebraicLineBundleFirstChernClass P 1 M))))
        (HodgeAtoms.IntegralKronecker.homologyComparison XP 2 η) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ M := by
    intro M
    have h := projectiveLineChernEulerDegree
    extract_lets S' Y' X' fund R a Q hR t hp h' e O at h
    let _ : Q.Over (Spec (CommRingCat.of ℂ)) :=
      HodgeAtoms.projMvPolynomialOver ℂ 1
    have key := h.1 ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj M)
    have hover : e.hom ≫ P.hom = (Q ↘ Spec (CommRingCat.of ℂ)) := by
      have h1 : e.hom ≫ P.hom = Proj.projToSpec (Fin 2) ℂ := h'.isoPullback_hom_fst
      rw [h1]
      exact HodgeAtoms.lineDegreeStructureMap (Fin 2) ℂ
    have hdeg : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj M) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ M := by
      have hex := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso
        (k := ℂ) (X := P.left) (Y := Q) e.hom hover
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk M)
      simpa [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] using hex
    have hmk : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.inv).obj
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom).obj M)) =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk M ^ (1 : ℤ) := by
      rw [zpow_one, ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp, e.inv_hom_id,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_id]
    have hc := algebraicLineBundleFirstChernClass_of_mk_eq_zpow P 1 _ _ 1 hmk
    rw [← hdeg, ← key]
    change _ = (XP.integralKronecker 2
      ((XP.integralCohomologyEquiv 2).symm
        ((HodgeAtoms.cochainModelComparison ℤ XP 2).hom
          (HodgeAtoms.algebraicLineBundleFirstChernClass P 1 _))))
      (HodgeAtoms.IntegralKronecker.homologyComparison XP 2 η)
    rw [hc, one_smul]
  let _ : Y.left.Over (Spec (CommRingCat.of ℂ)) := ⟨Y.hom⟩
  have hC : P.left.IsCurveOver ℂ := HodgeAtoms.projectiveLine_isCurveOver
  have hA : ∀ v : V,
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
          Y.hom L
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle
            (g v).left) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g v).left).obj L) := by
    intro v
    have : IsProper (Y.left ↘ Spec (CommRingCat.of ℂ)) := ‹IsProper Y.hom›
    exact HodgeAtoms.curveImageCyclePairing P.left Y.left (g v).left (Over.w (g v)) L
  have hone : ∀ v : V,
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
          Y.hom L
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle
            (g v).left) =
        (X.integralKronecker 2
          ((X.integralCohomologyEquiv 2).symm
            ((HodgeAtoms.cochainModelComparison ℤ X 2).hom
              (HodgeAtoms.algebraicLineBundleFirstChernClass Y d L))))
          (HodgeAtoms.IntegralKronecker.homologyComparison X 2
            (HodgeAtoms.IntegralKronecker.integralHomologyMap 2
              (TopCat.ofHom (Point.continuousMap (g v))) η)) := by
    intro v
    rw [← HodgeAtoms.IntegralKronecker.pairing_naturality,
      HodgeAtoms.algebraicLineBundleFirstChernClass_pullback P Y 1 d (g v) L, hB, hA]
  rw [map_sum]
  simp only [hone]
  have hβ : HodgeAtoms.stableMapHomologyClass Y V
      (fun v => ⟨Point.map (g v), Point.continuous_map (g v)⟩) =
      ∑ v : V, HodgeAtoms.IntegralKronecker.integralHomologyMap 2
        (TopCat.ofHom (Point.continuousMap (g v))) η := by
    unfold HodgeAtoms.stableMapHomologyClass
    apply Finset.sum_congr rfl
    intro v _
    rw [HodgeAtoms.IntegralKronecker.integralHomologyMap_def]
    rfl
  refine Eq.trans ?_ (HodgeAtoms.IntegralKronecker.pairing_eq_singularKronecker X 2
    (HodgeAtoms.algebraicLineBundleFirstChernClass Y d L)
    (HodgeAtoms.stableMapHomologyClass Y V
      (fun v => ⟨Point.map (g v), Point.continuous_map (g v)⟩)))
  rw [hβ, map_sum, map_sum]

end HodgeAtoms
