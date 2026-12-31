module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.reads_evaluated_section_coefficient
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import TauCeti.Geometry.Manifold.VectorBundle.CoordinateHom
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.finite_type_second_countable.finite_type_second_countable_countable_open_cover
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.restrict_generator_frame_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
public import Mathlib.Topology.Instances.ENat
public import TauCeti.RingTheory.Ideal.AssociatedGraded

/-!
# Analytic gluing of an algebraic invertible sheaf

The chosen-atlas core is built on the space of rational points over a nontrivially
normed field. Its coordinate changes are evaluated algebraic transition units.
The holomorphic results use the complex specialization.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For every constant-relative-dimension smooth complex scheme X, a VectorBundleCore with fibre C whose chart bases are complex-point preimages of Zariski opens and whose coordinate changes multiply by evaluated regular transition coefficients has the order-omega IsContMDiff structure in the existing algebraic smooth-coordinate atlas. -/
@[blueprint "def.general_analytic_line_bundle_of_invertible_sheaf.holomorphic_gluing"]
theorem generalAnalyticLineBundle_holomorphic_gluing
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (ι : Type) (U : ι → X.left.Opens)
    (g : ∀ i j, Γ(X.left, U i ⊓ U j))
    (Z : VectorBundleCore ℂ (ComplexPoint X) ℂ ι)
    (hbase : ∀ i, Z.baseSet i = Point.overOpen (U i))
    (hcoord : ∀ i j z, Z.coordChange i j z =
      Point.evaluate (U i ⊓ U j) (g i j) z • ContinuousLinearMap.id ℂ ℂ) :
    Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω := by
  constructor
  intro i j
  -- The same point-to-scheme map used by the evaluation morphism.
  let a : TopCat.of (ComplexPoint X) ⟶ X.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski X⟩
  let e := exists_pointwiseEvaluationSheafMorphism X d
  have hφ := Classical.choose_spec e
  let V : Opens (ComplexPoint X) := (Opens.map a).obj (U i ⊓ U j)
  have hset : Z.baseSet i ∩ Z.baseSet j = (V : Set (ComplexPoint X)) := by
    rw [hbase i, hbase j]
    ext z
    rw [Set.mem_inter_iff]
    unfold Point.overOpen
    rw [Set.mem_ofPred, Set.mem_ofPred]
    change _ ↔ z ∈ ((Opens.map a).obj (U i ⊓ U j) : Set (ComplexPoint X))
    rw [Opens.map_coe, Set.mem_preimage, TopCat.ofHom_apply, ContinuousMap.coe_mk,
      Opens.coe_inf, Set.mem_inter_iff]
    simp only [SetLike.mem_coe]
  rw [hset]
  -- Evaluation of the regular transition is the underlying map of a holomorphic section.
  let raw := ConcreteCategory.hom ((Classical.choose e).hom.app (op (U i ⊓ U j))) (g i j)
  have hsec : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
      (fun z : V => Point.evaluate (U i ⊓ U j) (g i j) z.1) := by
    have hmd : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X) (op V) raw) := by
      simpa [TauCeti.holomorphicStructureSheaf.toFun] using
        (show C^ω⟮𝓘(ℂ, Fin d → ℂ), V; ℂ⟯ from raw).contMDiff
    refine hmd.congr ?_
    intro z
    exact (hφ (U i ⊓ U j) (g i j) z.1 z.2).symm
  have hsmul : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
      (fun z : V =>
        Point.evaluate (U i ⊓ U j) (g i j) z.1 • ContinuousLinearMap.id ℂ ℂ) :=
    hsec.smul (contMDiff_const (c := ContinuousLinearMap.id ℂ ℂ))
  rw [show Z.coordChange i j =
      (fun w => Point.evaluate (U i ⊓ U j) (g i j) w • ContinuousLinearMap.id ℂ ℂ) by
    funext w; exact hcoord i j w]
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  rw [← contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩)]
  exact hsmul ⟨z, hz⟩

/-- For every complex-scheme morphism f:X to Y with X smooth of constant relative dimension d, a fibre-C VectorBundleCore on Y(C) with evaluated regular coordinate changes pulls back by the existing complex-point map to an order-omega ContMDiffVectorBundle on X(C), using its algebraic smooth-coordinate atlas. -/
@[blueprint "def.general_analytic_line_bundle_of_invertible_sheaf.holomorphic_restriction"]
theorem generalAnalyticLineBundle_holomorphic_restriction
    (X Y : Over (Spec ↧ℂ)) (f : X ⟶ Y)
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (ι : Type) (U : ι → Y.left.Opens)
    (g : ∀ i j, Γ(Y.left, U i ⊓ U j))
    (Z : VectorBundleCore ℂ (ComplexPoint Y) ℂ ι)
    (hbase : ∀ i, Z.baseSet i = Point.overOpen (U i))
    (hcoord : ∀ i j z, Z.coordChange i j z =
      Point.evaluate (U i ⊓ U j) (g i j) z • ContinuousLinearMap.id ℂ ℂ) :
    ContMDiffVectorBundle ω ℂ ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y)
      *ᵖ Z.Fiber) 𝓘(ℂ, Fin d → ℂ) := by
  constructor
  -- Atlas trivializations of the pullback are pullbacks of the core charts on Y(C).
  rintro _ _ ⟨e, he, rfl⟩ ⟨e', he', rfl⟩
  obtain ⟨i, hi⟩ := he.out
  obtain ⟨j, hj⟩ := he'.out
  -- Pull the regular transition back to X and identify it with a holomorphic section.
  let a : TopCat.of (ComplexPoint X) ⟶ X.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski X⟩
  let evalMor := exists_pointwiseEvaluationSheafMorphism X d
  have hφ := Classical.choose_spec evalMor
  let W : X.left.Opens := f.left ⁻¹ᵁ (U i ⊓ U j)
  let sW : Γ(X.left, W) := f.left.app (U i ⊓ U j) (g i j)
  let V : Opens (ComplexPoint X) := (Opens.map a).obj W
  have hcm : (Point.continuousMap f : ComplexPoint X → ComplexPoint Y) = Point.map f := rfl
  have hbaseE : e.baseSet = Point.overOpen (U i) := by
    rw [← hi]
    have hproj : (Z.toFiberBundleCore.localTriv i).baseSet = Z.toFiberBundleCore.baseSet i := rfl
    rw [hproj, VectorBundleCore.toFiberBundleCore_baseSet, hbase]
  have hbaseE' : e'.baseSet = Point.overOpen (U j) := by
    rw [← hj]
    have hproj : (Z.toFiberBundleCore.localTriv j).baseSet = Z.toFiberBundleCore.baseSet j := rfl
    rw [hproj, VectorBundleCore.toFiberBundleCore_baseSet, hbase]
  have hset :
      (e.pullback (Point.continuousMap f)).baseSet ∩
        (e'.pullback (Point.continuousMap f)).baseSet =
        (V : Set (ComplexPoint X)) := by
    ext z
    simp only [Bundle.Trivialization.pullback_baseSet, hbaseE, hbaseE', hcm, Point.overOpen]
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      Point.underlying_map]
    simp only [← SetLike.mem_coe]
    rw [← Set.mem_inter_iff, ← Opens.coe_inf, SetLike.mem_coe,
      ← Scheme.Hom.mem_preimage (f := f.left), ← SetLike.mem_coe]
    conv_rhs =>
      rw [show (V : Set (ComplexPoint X)) = ((Opens.map a).obj W : Set _) from rfl,
        SetLike.mem_coe, Opens.mem_map, TopCat.hom_ofHom,
        show W = f.left ⁻¹ᵁ (U i ⊓ U j) from rfl]
    simp only [ContinuousMap.coe_mk, SetLike.mem_coe]
  rw [hset]
  let raw := ConcreteCategory.hom ((Classical.choose evalMor).hom.app (op W)) sW
  have hsec : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
      (fun z : V => Point.evaluate W sW z.1) := by
    have hmd : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X) (op V) raw) := by
      simpa [TauCeti.holomorphicStructureSheaf.toFun] using
        (show C^ω⟮𝓘(ℂ, Fin d → ℂ), V; ℂ⟯ from raw).contMDiff
    refine hmd.congr ?_
    intro z
    exact (hφ W sW z.1 z.2).symm
  have hsmul : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
      (fun z : V => Point.evaluate W sW z.1 • ContinuousLinearMap.id ℂ ℂ) :=
    hsec.smul (contMDiff_const (c := ContinuousLinearMap.id ℂ ℂ))
  have hsmooth : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
      (fun z : ComplexPoint X => Point.evaluate W sW z • ContinuousLinearMap.id ℂ ℂ)
      (V : Set (ComplexPoint X)) := by
    intro z hz
    apply ContMDiffAt.contMDiffWithinAt
    rw [← contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩)]
    exact hsmul ⟨z, hz⟩
  refine hsmooth.congr ?_
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  have hbPull : z ∈ (e.pullback (Point.continuousMap f)).baseSet ∩
      (e'.pullback (Point.continuousMap f)).baseSet := by
    rw [hset]
    exact hz
  have hbY : Point.map f z ∈ e.baseSet ∩ e'.baseSet := by
    rw [hbaseE, hbaseE', Set.mem_inter_iff, Point.mem_overOpen_map_iff f z (U i),
      Point.mem_overOpen_map_iff f z (U j)]
    simp only [Point.overOpen, Set.mem_ofPred_eq]
    rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_preimage]
    simp only [← SetLike.mem_coe, ← Set.mem_inter_iff, ← Opens.coe_inf]
    have hzW : Point.underlying z ∈ (W : Set X.left) := by
      rw [show (V : Set (ComplexPoint X)) = (Opens.map a).obj W from rfl, Opens.map_coe,
        Set.mem_preimage, TopCat.ofHom_apply, ContinuousMap.coe_mk] at hz
      exact hz
    rw [show W = f.left ⁻¹ᵁ (U i ⊓ U j) from rfl, SetLike.mem_coe, Scheme.Hom.mem_preimage,
      ← SetLike.mem_coe] at hzW
    exact hzW
  rw [← Point.evaluate_map f (U i ⊓ U j) (g i j) z, ← hcoord i j (Point.map f z)]
  have hbCore : Point.map f z ∈ (Z.localTriv i).baseSet ∩ (Z.localTriv j).baseSet := by
    rw [← VectorBundleCore.baseSet_at, ← VectorBundleCore.baseSet_at, hbase i, hbase j,
      ← hbaseE, ← hbaseE']
    exact hbY
  have hcore : (e.coordChangeL ℂ e' (Point.map f z) : ℂ →L[ℂ] ℂ) =
      Z.coordChange i j (Point.map f z) := by
    have htriv : Z.localTriv i = e := by
      unfold VectorBundleCore.localTriv
      exact hi
    have htriv' : Z.localTriv j = e' := by
      unfold VectorBundleCore.localTriv
      exact hj
    apply ContinuousLinearMap.ext
    intro w
    simpa [htriv, htriv'] using
      VectorBundleCore.localTriv_coordChange_eq (Z := Z) (i := i) (j := j) hbCore w
  rw [← hcore]
  change ((e.pullback (Point.continuousMap f)).coordChangeL ℂ
      (e'.pullback (Point.continuousMap f)) z) v =
    (e.coordChangeL ℂ e' (Point.map f z)) v
  rw [Bundle.Trivialization.coordChangeL_apply e e' hbY,
    Bundle.Trivialization.coordChangeL_apply'
      (e.pullback (Point.continuousMap f)) (e'.pullback (Point.continuousMap f)) hbPull]
  rfl

/-- For every complex scheme Y whose structural morphism is locally of finite type and quasi-compact, the existing analytic topology on AlgebraicGeometry.ComplexPoint Y is second countable. -/
@[blueprint "def.general_analytic_line_bundle_of_invertible_sheaf.finite_type_second_countable"]
theorem generalAnalyticLineBundle_finite_type_second_countable
    (Y : Over (Spec ↧ℂ)) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] :
    SecondCountableTopology (ComplexPoint Y) := by
  obtain ⟨ι, hι, U, hUopen, hUcover, hUsecondCountable⟩ :=
    finiteTypeSecondCountableCountableOpenCover Y
  exact @secondCountableTopology_of_countable_cover
    (ComplexPoint Y) Point.analyticTopology ι hι U hUsecondCountable hUopen hUcover

/-- For every complex-scheme morphism f:X to Y with X smooth of constant relative dimension d and with its existing analytic complex-point space X(C) Hausdorff and second countable, every module sheaf M on Y with a rank-one local trivialization atlas t and its regular transition units g, and every holomorphic VectorBundleCore on X(C) whose bases and transitions are the inverse images and evaluations of t and g, the sheaf-module pullback along the actual pointwise evaluation morphism from O_Y to the direct image of the holomorphic-function sheaf of X(C) has a unique isomorphism to the existing holomorphic-section sheaf that sends each local regular section to a section with coefficient equal to the evaluation of its algebraic coefficient in every local frame. -/
@[blueprint "def.general_analytic_line_bundle_of_invertible_sheaf.coefficient_identification"]
theorem generalAnalyticLineBundle_coefficient_identification
    (X Y : Over (Spec ↧ℂ)) (f : X ⟶ Y)
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (M : Y.left.Modules) (t : TauCeti.SheafOfModules.LocalTrivializations M)
    (g : ∀ i j : t.I, Γ(Y.left, t.X i ⊓ t.X j)ˣ)
    (hg : ∀ i j,
      M.presheaf.map (infLELeft (t.X i) (t.X j)).op
          (Scheme.Modules.trivializationGenerator M (t.iso i)) =
        (g i j : Γ(Y.left, t.X i ⊓ t.X j)) •
          M.presheaf.map (infLERight (t.X i) (t.X j)).op
            (Scheme.Modules.trivializationGenerator M (t.iso j)))
    (a : TopCat.of (ComplexPoint X) ⟶ Y.left.toTopCat)
    (ha : ∀ z, a z = Point.underlying (Point.map f z))
    [hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint X))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint X))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X))))
    (hφ : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
      (z : ComplexPoint X) (hz : a z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map a).obj U))
        (φ.hom.app (op U) s) ⟨z, hz⟩ = Point.evaluate U s (Point.map f z))
    [hAdj : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [hSheafAdj : (SheafOfModules.pushforward φ).IsRightAdjoint]
    (Z : VectorBundleCore ℂ (ComplexPoint X) ℂ t.I)
    [Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω]
    (hbase : ∀ i, Z.baseSet i = (Point.map f) ⁻¹' Point.overOpen (t.X i))
    (hcoord : ∀ i j z, Z.coordChange i j z =
      Point.evaluate (t.X i ⊓ t.X j) (g i j) (Point.map f z) •
        ContinuousLinearMap.id ℂ ℂ) :
    ∃! e : (SheafOfModules.pullback φ).obj M ≅
        holomorphicSectionSheaf d (ComplexPoint X) ℂ t.I Z,
      readsEvaluatedSectionCoefficient X Y f d M a φ t Z e := by
  set_option backward.isDefEq.respectTransparency false in
  classical
  let R := (sheafCompose (Opens.grothendieckTopology (ComplexPoint X))
    (forget₂ CommRingCat RingCat)).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X))
  let S : SheafOfModules R := holomorphicSectionSheaf d (ComplexPoint X) ℂ t.I Z
  let P : SheafOfModules R := (SheafOfModules.pullback φ).obj M
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ
  have hcover : IsOpenCover t.X :=
    (Opens.coversTop_iff (Y.left : Type) t.X).mp t.coversTop
  have hbase_iff : ∀ (i : t.I) (z : ComplexPoint X), z ∈ Z.baseSet i ↔ a z ∈ t.X i := by
    intro i z
    rw [hbase i, Set.mem_preimage, Point.overOpen, Set.mem_ofPred_eq, ha z]
  -- Step 1: Coordinate transition between charts on overlaps.
  have hcoord_change : ∀ (i j : t.I) (U : Y.left.Opens) (s : Γ(M, U))
      (z : ComplexPoint X) (hU : a z ∈ U) (hi : a z ∈ t.X i) (hj : a z ∈ t.X j),
      Point.evaluate (U ⊓ t.X j)
          (Scheme.Modules.trivializationCoordinate M (t.iso j) (infLERight U (t.X j))
            (M.presheaf.map (infLELeft U (t.X j)).op s)) (Point.map f z) =
        Point.evaluate (t.X i ⊓ t.X j) (g i j) (Point.map f z) *
          Point.evaluate (U ⊓ t.X i)
            (Scheme.Modules.trivializationCoordinate M (t.iso i) (infLERight U (t.X i))
              (M.presheaf.map (infLELeft U (t.X i)).op s)) (Point.map f z) := by
    intro i j U s z hU hi hj
    let W : Y.left.Opens := U ⊓ (t.X i ⊓ t.X j)
    have hWU : W ≤ U := inf_le_left
    have hWi : W ≤ t.X i := inf_le_right.trans inf_le_left
    have hWj : W ≤ t.X j := inf_le_right.trans inf_le_right
    have hWUi : W ≤ U ⊓ t.X i := le_inf hWU hWi
    have hWUj : W ≤ U ⊓ t.X j := le_inf hWU hWj
    have hWij : W ≤ t.X i ⊓ t.X j := inf_le_right
    let sW : Γ(M, W) := M.presheaf.map (homOfLE hWU).op s
    let ci : Γ(Y.left, W) := Scheme.Modules.trivializationCoordinate M (t.iso i) (homOfLE hWi) sW
    let cj : Γ(Y.left, W) := Scheme.Modules.trivializationCoordinate M (t.iso j) (homOfLE hWj) sW
    let gW : Γ(Y.left, W) :=
      Y.left.presheaf.map (homOfLE hWij).op (g i j : Γ(Y.left, t.X i ⊓ t.X j))
    have hgen_i : M.presheaf.map (homOfLE hWi).op
        (Scheme.Modules.trivializationGenerator M (t.iso i)) =
        gW • M.presheaf.map (homOfLE hWj).op
          (Scheme.Modules.trivializationGenerator M (t.iso j)) := by
      have hL : M.presheaf.map (homOfLE hWi).op
          (Scheme.Modules.trivializationGenerator M (t.iso i)) =
          M.presheaf.map (homOfLE hWij).op
            (M.presheaf.map (infLELeft (t.X i) (t.X j)).op
              (Scheme.Modules.trivializationGenerator M (t.iso i))) := by
        rw [← Functor.map_comp_apply, ← op_comp]
        rfl
      have hR : M.presheaf.map (homOfLE hWj).op
          (Scheme.Modules.trivializationGenerator M (t.iso j)) =
          M.presheaf.map (homOfLE hWij).op
            (M.presheaf.map (infLERight (t.X i) (t.X j)).op
              (Scheme.Modules.trivializationGenerator M (t.iso j))) := by
        rw [← Functor.map_comp_apply, ← op_comp]
        rfl
      rw [hL, hg i j, Scheme.Modules.map_smul, ← hR]
    have hsW_eq : sW = (ci * gW) • M.presheaf.map (homOfLE hWj).op
        (Scheme.Modules.trivializationGenerator M (t.iso j)) := by
      calc sW = ci • M.presheaf.map (homOfLE hWi).op
              (Scheme.Modules.trivializationGenerator M (t.iso i)) :=
            Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
              M (t.iso i) (homOfLE hWi) sW
        _ = ci • (gW • M.presheaf.map (homOfLE hWj).op
              (Scheme.Modules.trivializationGenerator M (t.iso j))) := by
            rw [hgen_i]
        _ = (ci * gW) • M.presheaf.map (homOfLE hWj).op
              (Scheme.Modules.trivializationGenerator M (t.iso j)) := (mul_smul ci gW _).symm
    have hcj_eq : cj = ci * gW := by
      dsimp only [cj]
      conv_lhs => rw [hsW_eq]
      rw [LinearEquiv.map_smul,
        Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
        smul_eq_mul, mul_one]
    have hci_res : Y.left.presheaf.map (homOfLE hWUi).op
        (Scheme.Modules.trivializationCoordinate M (t.iso i) (infLERight U (t.X i))
          (M.presheaf.map (infLELeft U (t.X i)).op s)) = ci := by
      rw [← Scheme.Modules.trivializationCoordinate_map, ← Functor.map_comp_apply, ← op_comp]
      rfl
    have hcj_res : Y.left.presheaf.map (homOfLE hWUj).op
        (Scheme.Modules.trivializationCoordinate M (t.iso j) (infLERight U (t.X j))
          (M.presheaf.map (infLELeft U (t.X j)).op s)) = cj := by
      rw [← Scheme.Modules.trivializationCoordinate_map, ← Functor.map_comp_apply, ← op_comp]
      rfl
    have hzW : Point.map f z ∈ Point.overOpen W :=
      ⟨by simpa [ha z] using hU, by simpa [ha z] using hi, by simpa [ha z] using hj⟩
    let ev := (Point.evaluationHom W ⟨Point.map f z, hzW⟩).hom
    have hev_i : Point.evaluate (U ⊓ t.X i)
        (Scheme.Modules.trivializationCoordinate M (t.iso i) (infLERight U (t.X i))
          (M.presheaf.map (infLELeft U (t.X i)).op s)) (Point.map f z) = ev ci := by
      rw [Point.evaluate_res hWUi _ _ hzW, hci_res, Point.evaluationHom_apply]
    have hev_j : Point.evaluate (U ⊓ t.X j)
        (Scheme.Modules.trivializationCoordinate M (t.iso j) (infLERight U (t.X j))
          (M.presheaf.map (infLELeft U (t.X j)).op s)) (Point.map f z) = ev cj := by
      rw [Point.evaluate_res hWUj _ _ hzW, hcj_res, Point.evaluationHom_apply]
    have hev_g : Point.evaluate (t.X i ⊓ t.X j) (g i j) (Point.map f z) = ev gW := by
      rw [Point.evaluate_res hWij _ _ hzW, Point.evaluationHom_apply]
    rw [hev_j, hev_i, hev_g, hcj_eq, map_mul, mul_comm]
  -- Helper: two holomorphic sections with equal chart coordinates everywhere are equal.
  have hsec_eq_of_coord : ∀ {V : Opens (ComplexPoint X)} {σ₁ σ₂ : S.val.obj (op V)},
      (∀ (x : V) (i : t.I) (_ : a x.1 ∈ t.X i),
        (Z.localTriv i (⟨x.1,
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ₁ x⟩ :
            Bundle.TotalSpace ℂ Z.Fiber)).2 =
        (Z.localTriv i (⟨x.1,
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ₂ x⟩ :
            Bundle.TotalSpace ℂ Z.Fiber)).2) →
      σ₁ = σ₂ := by
    intro V σ₁ σ₂ h
    refine TauCeti.holomorphicSectionSheaf.ext fun x => ?_
    obtain ⟨i, hi⟩ := hcover.exists_mem (a x.1)
    have hbase_x : x.1 ∈ Z.baseSet i := (hbase_iff i x.1).mpr hi
    have htriv :
        Z.localTriv i ⟨x.1, TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ₁ x⟩ =
        Z.localTriv i ⟨x.1, TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ₂ x⟩ :=
      Prod.ext (by simp [VectorBundleCore.localTriv_apply]) (h x i hi)
    exact congrArg (fun p : Bundle.TotalSpace ℂ Z.Fiber => p.2) <|
      (Z.localTriv i).toOpenPartialHomeomorph.injOn
        ((Z.mem_localTriv_source i _).mpr hbase_x)
        ((Z.mem_localTriv_source i _).mpr hbase_x) htriv
  have hS_smul : ∀ (V : Opens (ComplexPoint X)) (r : R.obj.obj (op V)) (σ : S.val.obj (op V))
      (x : V),
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber (r • σ) x =
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X) (op V) r x •
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ x := by
    intro V r σ x
    exact TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ x
  have htriv_add : ∀ (j : t.I) (z : ComplexPoint X) (v₁ v₂ : Z.Fiber z),
      (Z.localTriv j (⟨z, v₁ + v₂⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 =
        (Z.localTriv j (⟨z, v₁⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 +
          (Z.localTriv j (⟨z, v₂⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 := by
    intro j z v₁ v₂
    simp only [VectorBundleCore.localTriv_apply]
    exact (Z.coordChange (Z.indexAt z) j z).map_add v₁ v₂
  have htriv_smul : ∀ (j : t.I) (z : ComplexPoint X) (c : ℂ) (v : Z.Fiber z),
      (Z.localTriv j (⟨z, c • v⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 =
        c * (Z.localTriv j (⟨z, v⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 := by
    intro j z c v
    simp only [VectorBundleCore.localTriv_apply]
    exact ((Z.coordChange (Z.indexAt z) j z).map_smul c v).trans (smul_eq_mul _ _)
  -- Step 2: Construct `ψ : M ⟶ (SheafOfModules.pushforward φ).obj S` sending each algebraic
  -- section to the holomorphic section with the evaluated algebraic coordinate in every chart.
  have hψ_exists : ∃ ψ : M ⟶ (SheafOfModules.pushforward φ).obj S,
      ∀ (i : t.I) (U : Y.left.Opens) (hU : U ≤ t.X i) (s : Γ(M, U))
        (z : ComplexPoint X) (hz : a z ∈ U),
        (Z.localTriv i (⟨z,
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
            (ψ.val.app (op U) s) ⟨z, hz⟩⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 =
          Point.evaluate U (Scheme.Modules.trivializationCoordinate M (t.iso i)
            (homOfLE hU) s) (Point.map f z) := by
    let secFun (U : Y.left.Opens) (s : Γ(M, U)) (x : (Opens.map a).obj U) : Z.Fiber x.1 :=
      let i : t.I := (hcover.exists_mem (a x.1)).choose
      (Z.localTriv i).symm x.1
        (Point.evaluate (U ⊓ t.X i)
          (Scheme.Modules.trivializationCoordinate M (t.iso i) (infLERight U (t.X i))
            (M.presheaf.map (infLELeft U (t.X i)).op s))
          (Point.map f x.1))
    have hsecFun_coord : ∀ (U : Y.left.Opens) (s : Γ(M, U)) (j : t.I)
        (x : (Opens.map a).obj U) (hj : a x.1 ∈ t.X j),
        (Z.localTriv j (⟨x.1, secFun U s x⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 =
          Point.evaluate (U ⊓ t.X j)
            (Scheme.Modules.trivializationCoordinate M (t.iso j) (infLERight U (t.X j))
              (M.presheaf.map (infLELeft U (t.X j)).op s))
            (Point.map f x.1) := by
      intro U s j x hj
      let i : t.I := (hcover.exists_mem (a x.1)).choose
      have hi : a x.1 ∈ t.X i := (hcover.exists_mem (a x.1)).choose_spec
      have hb : x.1 ∈ (Z.localTriv i).baseSet ∧ x.1 ∈ (Z.localTriv j).baseSet :=
        ⟨by rw [← VectorBundleCore.baseSet_at]; exact (hbase_iff i x.1).mpr hi,
         by rw [← VectorBundleCore.baseSet_at]; exact (hbase_iff j x.1).mpr hj⟩
      change (Z.localTriv j ⟨x.1, (Z.localTriv i).symm x.1 _⟩).2 = _
      rw [← Bundle.Trivialization.coordChangeL_apply (R := ℂ) (Z.localTriv i) (Z.localTriv j) hb,
        VectorBundleCore.localTriv_coordChange_eq (Z := Z) (i := i) (j := j) hb, hcoord i j x.1]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      exact (hcoord_change i j U s x.1 x.2 hi hj).symm
    have hsecFun_mdiff : ∀ (U : Y.left.Opens) (s : Γ(M, U)),
        ContMDiff 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) ω
          (fun x : (Opens.map a).obj U =>
            Bundle.TotalSpace.mk' ℂ (E := Z.Fiber) x.1 (secFun U s x)) := by
      intro U s x
      obtain ⟨j, hj⟩ := hcover.exists_mem (a x.1)
      have : MemTrivializationAtlas (Z.localTriv j) := ⟨Set.mem_range_self j⟩
      have hsrc : Bundle.TotalSpace.mk' ℂ (E := Z.Fiber) x.1 (secFun U s x) ∈
          (Z.localTriv j).source :=
        (Z.mem_localTriv_source j _).mpr ((hbase_iff j x.1).mpr hj)
      rw [(Z.localTriv j).contMDiffAt_iff
        (f := fun y : (Opens.map a).obj U =>
          Bundle.TotalSpace.mk' ℂ (E := Z.Fiber) y.1 (secFun U s y)) hsrc]
      refine ⟨contMDiff_subtypeVal x, ?_⟩
      let Uj : Y.left.Opens := U ⊓ t.X j
      let Vj : Opens (ComplexPoint X) := (Opens.map a).obj Uj
      let c := Scheme.Modules.trivializationCoordinate M (t.iso j) (infLERight U (t.X j))
        (M.presheaf.map (infLELeft U (t.X j)).op s)
      let raw := φ.hom.app (op Uj) c
      let g_ext : ComplexPoint X → ℂ := fun z => Point.evaluate Uj c (Point.map f z)
      have hg_at : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω g_ext x.1 := by
        rw [← contMDiffAt_subtype_iff (U := Vj) (x := ⟨x.1, ⟨x.2, hj⟩⟩)]
        have hraw : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
            (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
              (op Vj) raw) :=
          TauCeti.holomorphicStructureSheaf.contMDiff raw
        have heq : (fun y : Vj => g_ext y.1) =
            TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
              (op Vj) raw := by
          funext y
          exact (hφ Uj c y.1 y.2).symm
        rw [heq]
        exact hraw ⟨x.1, ⟨x.2, hj⟩⟩
      have hg_V : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
          (fun y : (Opens.map a).obj U => g_ext y.1) x :=
        hg_at.comp x (contMDiff_subtypeVal x)
      refine hg_V.congr_of_eventuallyEq ?_
      have hopen : IsOpen {y : (Opens.map a).obj U | a y.1 ∈ t.X j} :=
        (t.X j).isOpen.preimage (a.hom.continuous.comp continuous_subtypeVal)
      filter_upwards [hopen.mem_nhds hj] with y hy
      exact hsecFun_coord U s j y hy
    let ψSec (U : Y.left.Opens) (s : Γ(M, U)) : S.val.obj (op ((Opens.map a).obj U)) :=
      TauCeti.holomorphicSectionSheaf.ofContMDiff (secFun U s) (hsecFun_mdiff U s)
    have hψSec_coord : ∀ (U : Y.left.Opens) (s : Γ(M, U)) (j : t.I)
        (x : (Opens.map a).obj U) (hj : a x.1 ∈ t.X j),
        (Z.localTriv j (⟨x.1,
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber (ψSec U s) x⟩ :
            Bundle.TotalSpace ℂ Z.Fiber)).2 =
          Point.evaluate (U ⊓ t.X j)
            (Scheme.Modules.trivializationCoordinate M (t.iso j) (infLERight U (t.X j))
              (M.presheaf.map (infLELeft U (t.X j)).op s))
            (Point.map f x.1) := by
      intro U s j x hj
      rw [TauCeti.holomorphicSectionSheaf.ofContMDiff_apply]
      exact hsecFun_coord U s j x hj
    let ψHom : M ⟶ (SheafOfModules.pushforward φ).obj S :=
      { val :=
        { app := fun W =>
            ModuleCat.ofHom (X := M.val.obj W)
              (Y := ((SheafOfModules.pushforward φ).obj S).val.obj W)
              { toFun := fun s => ψSec W.unop s
                map_add' := fun s₁ s₂ => by
                  refine hsec_eq_of_coord fun x j hj => ?_
                  rw [hψSec_coord W.unop (s₁ + s₂) j x hj]
                  erw [TauCeti.holomorphicSectionSheaf.add_apply]
                  rw [htriv_add, hψSec_coord W.unop s₁ j x hj, hψSec_coord W.unop s₂ j x hj]
                  have hmem : Point.map f x.1 ∈ Point.overOpen (W.unop ⊓ t.X j) := by
                    refine ⟨?_, ?_⟩
                    · change Point.underlying (Point.map f x.1) ∈ W.unop; rw [← ha x.1]; exact x.2
                    · change Point.underlying (Point.map f x.1) ∈ t.X j; rw [← ha x.1]; exact hj
                  rw [← Point.evaluationHom_apply _ ⟨Point.map f x.1, hmem⟩,
                    ← Point.evaluationHom_apply _ ⟨Point.map f x.1, hmem⟩,
                    ← Point.evaluationHom_apply _ ⟨Point.map f x.1, hmem⟩,
                    map_add, map_add, map_add]
                map_smul' := fun r s => by
                  refine hsec_eq_of_coord fun x j hj => ?_
                  rw [hψSec_coord W.unop (r • s) j x hj]
                  let rHol : R.obj.obj (op ((Opens.map a).obj W.unop)) := φ.hom.app W r
                  change _ = (Z.localTriv j ⟨x.1,
                    TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
                      (rHol • ψSec W.unop s) x⟩).2
                  rw [hS_smul, htriv_smul, hψSec_coord W.unop s j x hj]
                  have hr_val :
                      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
                          (op ((Opens.map a).obj W.unop)) rHol x =
                        Point.evaluate W.unop r (Point.map f x.1) :=
                    hφ W.unop r x.1 x.2
                  rw [hr_val]
                  have hmem : Point.map f x.1 ∈ Point.overOpen (W.unop ⊓ t.X j) := by
                    refine ⟨?_, ?_⟩
                    · change Point.underlying (Point.map f x.1) ∈ W.unop; rw [← ha x.1]; exact x.2
                    · change Point.underlying (Point.map f x.1) ∈ t.X j; rw [← ha x.1]; exact hj
                  rw [Scheme.Modules.map_smul, LinearEquiv.map_smul, smul_eq_mul]
                  rw [← Point.evaluationHom_apply _ ⟨Point.map f x.1, hmem⟩, map_mul,
                    Point.evaluationHom_apply, Point.evaluationHom_apply]
                  dsimp only
                  rw [Point.evaluate_res (infLELeft W.unop (t.X j)).le r (Point.map f x.1) hmem]
                  rfl }
          naturality := fun {W₁ W₂} h => by
            ext s
            refine hsec_eq_of_coord fun x j hj => ?_
            change (Z.localTriv j ⟨x.1,
              TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
                (ψSec W₂.unop (M.presheaf.map h s)) x⟩).2 =
              (Z.localTriv j ⟨x.1,
                TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
                  (S.val.map ((Opens.map a).map h.unop).op (ψSec W₁.unop s)) x⟩).2
            rw [hψSec_coord W₂.unop (M.presheaf.map h s) j x hj]
            erw [TauCeti.holomorphicSectionSheaf.map_apply]
            have hx1 : a x.1 ∈ W₁.unop := h.unop.le x.2
            have hle : W₂.unop ⊓ t.X j ≤ W₁.unop ⊓ t.X j :=
              inf_le_inf_right (t.X j) h.unop.le
            have hmem : Point.map f x.1 ∈ Point.overOpen (W₂.unop ⊓ t.X j) := by
              refine ⟨?_, ?_⟩
              · change Point.underlying (Point.map f x.1) ∈ W₂.unop; rw [← ha x.1]; exact x.2
              · change Point.underlying (Point.map f x.1) ∈ t.X j; rw [← ha x.1]; exact hj
            have hres := hψSec_coord W₁.unop s j ⟨x.1, hx1⟩ hj
            change _ = (Z.localTriv j ⟨x.1,
              TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
                (ψSec W₁.unop s) ⟨x.1, hx1⟩⟩).2
            rw [hres, Point.evaluate_res hle _ (Point.map f x.1) hmem]
            refine congrArg (fun c => Point.evaluate (W₂.unop ⊓ t.X j) c (Point.map f x.1)) ?_
            rw [← Scheme.Modules.trivializationCoordinate_map]
            have hsec_eq :
                M.presheaf.map (infLELeft W₂.unop (t.X j)).op (M.presheaf.map h s) =
                  M.presheaf.map (homOfLE hle).op
                    (M.presheaf.map (infLELeft W₁.unop (t.X j)).op s) := by
              rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
              congr 1
            rw [hsec_eq]
            rfl } }
    refine ⟨ψHom, ?_⟩
    intro i U hU s z hz
    have hi : a z ∈ t.X i := hU hz
    have hcoord_pt := hψSec_coord U s i ⟨z, hz⟩ hi
    have hmem : Point.map f z ∈ Point.overOpen (U ⊓ t.X i) :=
      ⟨by simpa [ha z] using hz, by simpa [ha z] using hi⟩
    change (Z.localTriv i (⟨z,
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
        (ψSec U s) ⟨z, hz⟩⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 = _
    rw [hcoord_pt]
    symm
    rw [Point.evaluate_res (infLELeft U (t.X i)).le _ (Point.map f z) hmem,
      ← Scheme.Modules.trivializationCoordinate_map]
    rfl
  obtain ⟨ψ, hψ⟩ := hψ_exists
  let eHom : P ⟶ S := (adj.homEquiv M S).symm ψ
  have heHom_adj : adj.unit.app M ≫ (SheafOfModules.pushforward φ).map eHom = ψ :=
    (adj.homEquiv M S).apply_symm_apply ψ
  -- Step 3: Local coordinate function of a holomorphic section of `Z` in chart `i`.
  have hcoordFun : ∀ (i : t.I) (W : Opens (ComplexPoint X)) (hW : W ≤ (Opens.map a).obj (t.X i))
      (σ : S.val.obj (op W)),
      ∃ c : R.obj.obj (op W), ∀ x : W,
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X) (op W) c x =
          (Z.localTriv i (⟨x.1,
            TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ x⟩ :
              Bundle.TotalSpace ℂ Z.Fiber)).2 := by
    intro i W hW σ
    have : MemTrivializationAtlas (Z.localTriv i) := ⟨Set.mem_range_self i⟩
    have hsrc : ∀ x : W,
        Bundle.TotalSpace.mk' ℂ (E := Z.Fiber) x.1
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ x) ∈
          (Z.localTriv i).source := fun x =>
      (Z.mem_localTriv_source i _).mpr ((hbase_iff i x.1).mpr (hW x.2))
    have hmd : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun x : W =>
        (Z.localTriv i (⟨x.1,
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ x⟩ :
            Bundle.TotalSpace ℂ Z.Fiber)).2) :=
      (((Z.localTriv i).contMDiff_iff hsrc).mp (TauCeti.holomorphicSectionSheaf.contMDiff σ)).2
    exact ⟨⟨_, hmd⟩, fun _ => rfl⟩
  -- Step 4: Construct the inverse morphism `eInv : S ⟶ P` by gluing `coord_i(σ) • η_i`
  -- on the open cover `W ⊓ (Opens.map a).obj (t.X i)`.
  have heInv_exists : ∃ eInv : S ⟶ P,
      eHom ≫ eInv = 𝟙 P ∧ eInv ≫ eHom = 𝟙 S := by
    let PSheaf : TopCat.Sheaf Ab (TopCat.of (ComplexPoint X)) := ⟨P.val.presheaf, P.isSheaf⟩
    let Vi (i : t.I) : Opens (ComplexPoint X) := (Opens.map a).obj (t.X i)
    let η (i : t.I) : P.val.obj (op (Vi i)) :=
      (adj.unit.app M).val.app (op (t.X i)) (Scheme.Modules.trivializationGenerator M (t.iso i))
    have hP_map_smul : ∀ {W₁ W₂ : (Opens (ComplexPoint X))ᵒᵖ} (h : W₁ ⟶ W₂)
        (r : R.obj.obj W₁) (m : P.val.obj W₁),
        P.val.map h (r • m) = R.obj.map h r • P.val.map h m :=
      fun h r m => PresheafOfModules.map_smul P.val h r m
    have hP_map_add : ∀ {W₁ W₂ : (Opens (ComplexPoint X))ᵒᵖ} (h : W₁ ⟶ W₂)
        (m₁ m₂ : P.val.obj W₁),
        P.val.map h (m₁ + m₂) = P.val.map h m₁ + P.val.map h m₂ :=
      fun h m₁ m₂ => map_add (P.val.map h).hom m₁ m₂
    have hP_map_comp : ∀ {W₁ W₂ W₃ : (Opens (ComplexPoint X))ᵒᵖ} (h₁ : W₁ ⟶ W₂) (h₂ : W₂ ⟶ W₃)
        (m : P.val.obj W₁),
        P.val.map h₂ (P.val.map h₁ m) = P.val.map (h₁ ≫ h₂) m :=
      fun h₁ h₂ m => (CategoryTheory.Functor.map_comp_apply P.val.presheaf h₁ h₂ m).symm
    have hVcover : ∀ V : Opens (ComplexPoint X), V ≤ iSup (fun i : t.I => V ⊓ Vi i) := by
      intro V z hz
      obtain ⟨i, hi⟩ := hcover.exists_mem (a z)
      exact Opens.mem_iSup.mpr ⟨i, ⟨hz, hi⟩⟩
    have hη_trans : ∀ (i j : t.I) (W : Opens (ComplexPoint X))
        (hWi : W ≤ Vi i) (hWj : W ≤ Vi j),
        P.val.map (homOfLE hWi).op (η i) =
          R.obj.map (homOfLE (le_inf hWi hWj : W ≤ (Opens.map a).obj (t.X i ⊓ t.X j))).op
              (φ.hom.app (op (t.X i ⊓ t.X j)) (g i j : Γ(Y.left, t.X i ⊓ t.X j))) •
            P.val.map (homOfLE hWj).op (η j) := by
      intro i j W hWi hWj
      let Uij : Y.left.Opens := t.X i ⊓ t.X j
      let Vij : Opens (ComplexPoint X) := (Opens.map a).obj Uij
      let gVij : R.obj.obj (op Vij) := φ.hom.app (op Uij) (g i j : Γ(Y.left, Uij))
      have h1 := congrArg ((adj.unit.app M).val.app (op Uij)) (hg i j)
      have hnatL := PresheafOfModules.naturality_apply (adj.unit.app M).val
        (infLELeft (t.X i) (t.X j)).op (Scheme.Modules.trivializationGenerator M (t.iso i))
      have hnatR := PresheafOfModules.naturality_apply (adj.unit.app M).val
        (infLERight (t.X i) (t.X j)).op (Scheme.Modules.trivializationGenerator M (t.iso j))
      have hsmul := ((adj.unit.app M).val.app (op Uij)).hom.map_smul
        (g i j : Γ(Y.left, Uij))
        (M.presheaf.map (infLERight (t.X i) (t.X j)).op
          (Scheme.Modules.trivializationGenerator M (t.iso j)))
      have hVij :
          P.val.map ((Opens.map a).map (infLELeft (t.X i) (t.X j))).op (η i) =
            gVij • P.val.map ((Opens.map a).map (infLERight (t.X i) (t.X j))).op (η j) := by
        erw [← hnatL, ← hnatR]
        exact h1.trans hsmul
      have hW_Vij : W ≤ Vij := le_inf hWi hWj
      have happ := congrArg (P.val.map (homOfLE hW_Vij).op) hVij
      rw [hP_map_smul, hP_map_comp, hP_map_comp] at happ
      exact happ
    let coordFun (i : t.I) (W : Opens (ComplexPoint X)) (hW : W ≤ Vi i) (σ : S.val.obj (op W)) :
        R.obj.obj (op W) :=
      (hcoordFun i W hW σ).choose
    have hcoordFun_spec : ∀ (i : t.I) {W : Opens (ComplexPoint X)} {hW : W ≤ Vi i}
        (σ : S.val.obj (op W)) (x : W),
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X) (op W)
            (coordFun i W hW σ) x =
          (Z.localTriv i (⟨x.1,
            TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ x⟩ :
              Bundle.TotalSpace ℂ Z.Fiber)).2 :=
      fun i W hW σ => (hcoordFun i W hW σ).choose_spec
    have hR_map_apply : ∀ {W₁ W₂ : (Opens (ComplexPoint X))ᵒᵖ} (h : W₁ ⟶ W₂)
        (c : R.obj.obj W₁) (x : W₂.unop),
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X) W₂
            (R.obj.map h c) x =
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X) W₁ c
            ⟨x.1, h.unop.le x.2⟩ := by
      intro W₁ W₂ h c x
      rfl
    let sf (V : Opens (ComplexPoint X)) (σ : S.val.obj (op V)) (i : t.I) :
        P.val.obj (op (V ⊓ Vi i)) :=
      coordFun i (V ⊓ Vi i) inf_le_right (S.val.map (homOfLE inf_le_left).op σ) •
        P.val.map (homOfLE inf_le_right).op (η i)
    have hsf_compat : ∀ (V : Opens (ComplexPoint X)) (σ : S.val.obj (op V)),
        TopCat.Presheaf.IsCompatible PSheaf.obj (fun i => V ⊓ Vi i) (sf V σ) := by
      intro V σ i j
      let W : Opens (ComplexPoint X) := (V ⊓ Vi i) ⊓ (V ⊓ Vi j)
      have hWi : W ≤ Vi i := inf_le_left.trans inf_le_right
      have hWj : W ≤ Vi j := inf_le_right.trans inf_le_right
      have hWV : W ≤ V := inf_le_left.trans inf_le_left
      change P.val.map (homOfLE (inf_le_left : W ≤ V ⊓ Vi i)).op (sf V σ i) =
        P.val.map (homOfLE (inf_le_right : W ≤ V ⊓ Vi j)).op (sf V σ j)
      dsimp only [sf]
      rw [hP_map_smul, hP_map_smul, hP_map_comp, hP_map_comp]
      change R.obj.map (homOfLE (inf_le_left : W ≤ V ⊓ Vi i)).op _ •
          P.val.map (homOfLE hWi).op (η i) =
        R.obj.map (homOfLE (inf_le_right : W ≤ V ⊓ Vi j)).op _ •
          P.val.map (homOfLE hWj).op (η j)
      rw [hη_trans i j W hWi hWj, smul_smul]
      congr 1
      refine TauCeti.holomorphicStructureSheaf.ext fun x => ?_
      rw [TauCeti.holomorphicStructureSheaf.mul_apply,
        hR_map_apply, hR_map_apply, hR_map_apply]
      rw [hcoordFun_spec i (hW := inf_le_right), hcoordFun_spec j (hW := inf_le_right)]
      erw [TauCeti.holomorphicSectionSheaf.map_apply,
        TauCeti.holomorphicSectionSheaf.map_apply]
      erw [hφ (t.X i ⊓ t.X j) (g i j) x.1 ⟨hWi x.2, hWj x.2⟩]
      have hbi : x.1 ∈ Z.baseSet i := (hbase_iff i x.1).mpr (hWi x.2)
      have hbj : x.1 ∈ Z.baseSet j := (hbase_iff j x.1).mpr (hWj x.2)
      have hb : x.1 ∈ (Z.localTriv i).baseSet ∧ x.1 ∈ (Z.localTriv j).baseSet :=
        ⟨by rw [← VectorBundleCore.baseSet_at]; exact hbi,
         by rw [← VectorBundleCore.baseSet_at]; exact hbj⟩
      let v : Z.Fiber x.1 :=
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ ⟨x.1, hWV x.2⟩
      change (Z.localTriv i ⟨x.1, v⟩).2 *
          Point.evaluate (t.X i ⊓ t.X j) (g i j) (Point.map f x.1) =
        (Z.localTriv j ⟨x.1, v⟩).2
      have hleft_v :
          (Z.localTriv i).symm x.1 (Z.localTriv i ⟨x.1, v⟩).2 = v :=
        (Z.localTriv i).symm_apply_apply_mk hb.1 v
      calc (Z.localTriv i ⟨x.1, v⟩).2 *
            Point.evaluate (t.X i ⊓ t.X j) (g i j) (Point.map f x.1)
          = Point.evaluate (t.X i ⊓ t.X j) (g i j) (Point.map f x.1) *
              (Z.localTriv i ⟨x.1, v⟩).2 := mul_comm _ _
        _ = Z.coordChange i j x.1 (Z.localTriv i ⟨x.1, v⟩).2 := by
            rw [hcoord i j x.1]
            simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        _ = (Z.localTriv j ⟨x.1, (Z.localTriv i).symm x.1 (Z.localTriv i ⟨x.1, v⟩).2⟩).2 := by
            rw [← VectorBundleCore.localTriv_coordChange_eq (Z := Z) (i := i) (j := j) hb,
              Bundle.Trivialization.coordChangeL_apply (R := ℂ) (Z.localTriv i) (Z.localTriv j) hb]
        _ = (Z.localTriv j ⟨x.1, v⟩).2 := by rw [hleft_v]
    let eInvFun (V : Opens (ComplexPoint X)) (σ : S.val.obj (op V)) : P.val.obj (op V) :=
      (PSheaf.existsUnique_gluing' (fun i => V ⊓ Vi i) V (fun _ => homOfLE inf_le_left)
        (hVcover V) (sf V σ) (hsf_compat V σ)).choose
    have heInvFun_res : ∀ (V : Opens (ComplexPoint X)) (σ : S.val.obj (op V)) (i : t.I),
        P.val.map (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op (eInvFun V σ) = sf V σ i := by
      intro V σ i
      exact (PSheaf.existsUnique_gluing' (fun i => V ⊓ Vi i) V (fun _ => homOfLE inf_le_left)
        (hVcover V) (sf V σ) (hsf_compat V σ)).choose_spec.1 i
    have heInvFun_uniq : ∀ (V : Opens (ComplexPoint X)) (σ : S.val.obj (op V))
        (p : P.val.obj (op V)),
        (∀ i : t.I, P.val.map (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op p = sf V σ i) →
        p = eInvFun V σ := by
      intro V σ p hp
      have hspec := (PSheaf.existsUnique_gluing' (fun i => V ⊓ Vi i) V (fun _ => homOfLE inf_le_left)
        (hVcover V) (sf V σ) (hsf_compat V σ)).choose_spec.2
      exact hspec p (fun i => (hp i : PSheaf.obj.map (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op p = sf V σ i))
    let eInv : S ⟶ P :=
      { val :=
        { app := fun W =>
            ModuleCat.ofHom (X := S.val.obj W) (Y := P.val.obj W)
              { toFun := fun σ => eInvFun W.unop σ
                map_add' := fun σ₁ σ₂ => by
                  symm
                  refine heInvFun_uniq W.unop (σ₁ + σ₂) (eInvFun W.unop σ₁ + eInvFun W.unop σ₂)
                    fun i => ?_
                  rw [hP_map_add, heInvFun_res, heInvFun_res]
                  dsimp only [sf]
                  rw [← add_smul]
                  congr 1
                  refine TauCeti.holomorphicStructureSheaf.ext fun x => ?_
                  rw [TauCeti.holomorphicStructureSheaf.add_apply,
                    hcoordFun_spec i (hW := inf_le_right),
                    hcoordFun_spec i (hW := inf_le_right),
                    hcoordFun_spec i (hW := inf_le_right),
                    map_add]
                  erw [TauCeti.holomorphicSectionSheaf.add_apply]
                  exact (htriv_add i x.1 _ _).symm
                map_smul' := fun r σ => by
                  symm
                  refine heInvFun_uniq W.unop (r • σ) (r • eInvFun W.unop σ) fun i => ?_
                  rw [hP_map_smul, heInvFun_res]
                  dsimp only [sf]
                  rw [smul_smul]
                  congr 1
                  refine TauCeti.holomorphicStructureSheaf.ext fun x => ?_
                  rw [TauCeti.holomorphicStructureSheaf.mul_apply,
                    hR_map_apply,
                    hcoordFun_spec i (hW := inf_le_right),
                    hcoordFun_spec i (hW := inf_le_right),
                    PresheafOfModules.map_smul, hS_smul,
                    hR_map_apply]
                  exact (htriv_smul i x.1 _ _).symm }
          naturality := fun {W₁ W₂} h => by
            ext σ
            symm
            refine heInvFun_uniq W₂.unop (S.val.map h σ) (P.val.map h (eInvFun W₁.unop σ))
              fun i => ?_
            have hle : W₂.unop ⊓ Vi i ≤ W₁.unop ⊓ Vi i := inf_le_inf_right (Vi i) h.unop.le
            have hcomm : P.val.map (homOfLE (inf_le_left : W₂.unop ⊓ Vi i ≤ W₂.unop)).op
                (P.val.map h (eInvFun W₁.unop σ)) =
                P.val.map (homOfLE hle).op
                  (P.val.map (homOfLE (inf_le_left : W₁.unop ⊓ Vi i ≤ W₁.unop)).op
                    (eInvFun W₁.unop σ)) := by
              rw [hP_map_comp, hP_map_comp]
              rfl
            rw [hcomm, heInvFun_res]
            dsimp only [sf]
            rw [hP_map_smul, hP_map_comp]
            change _ • P.val.map (homOfLE inf_le_right).op (η i) = _
            congr 1
            refine TauCeti.holomorphicStructureSheaf.ext fun x => ?_
            rw [hR_map_apply, hcoordFun_spec i (hW := inf_le_right),
              hcoordFun_spec i (hW := inf_le_right)]
            erw [TauCeti.holomorphicSectionSheaf.map_apply,
              TauCeti.holomorphicSectionSheaf.map_apply,
              TauCeti.holomorphicSectionSheaf.map_apply] } }
    refine ⟨eInv, ?_, ?_⟩
    · -- `eHom ≫ eInv = 𝟙 P`: check via the adjunction `adj.homEquiv M P`
      apply (adj.homEquiv M P).injective
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro W
      rcases W with ⟨U⟩
      ext s
      let V : Opens (ComplexPoint X) := (Opens.map a).obj U
      have hlhs :
          ((adj.homEquiv M P) (eHom ≫ eInv)).val.app (op U) s =
            eInvFun V (ψ.val.app (op U) s) := by
        change ((adj.unit.app M ≫ (SheafOfModules.pushforward φ).map (eHom ≫ eInv)).val.app
          (op U)) s = _
        rw [CategoryTheory.Functor.map_comp, ← Category.assoc, heHom_adj]
        rfl
      have hrhs :
          ((adj.homEquiv M P) (𝟙 P)).val.app (op U) s = (adj.unit.app M).val.app (op U) s := by
        have h : adj.unit.app M ≫ (SheafOfModules.pushforward φ).map (𝟙 P) = adj.unit.app M := by
          rw [CategoryTheory.Functor.map_id]
          exact Category.comp_id _
        exact congrArg (fun (k : M ⟶ (SheafOfModules.pushforward φ).obj P) => k.val.app (op U) s) h
      rw [hlhs, hrhs]
      symm
      refine heInvFun_uniq V (ψ.val.app (op U) s) ((adj.unit.app M).val.app (op U) s) fun i => ?_
      let Ui : Y.left.Opens := U ⊓ t.X i
      let sUi : Γ(M, Ui) := M.presheaf.map (infLELeft U (t.X i)).op s
      let ci : Γ(Y.left, Ui) :=
        Scheme.Modules.trivializationCoordinate M (t.iso i) (infLERight U (t.X i)) sUi
      let ciHol : R.obj.obj (op (V ⊓ Vi i)) := φ.hom.app (op Ui) ci
      have hsUi : sUi = ci • M.presheaf.map (infLERight U (t.X i)).op
          (Scheme.Modules.trivializationGenerator M (t.iso i)) :=
        Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
          M (t.iso i) (infLERight U (t.X i)) sUi
      have hnat1 := PresheafOfModules.naturality_apply (adj.unit.app M).val
        (infLELeft U (t.X i)).op s
      have hnat2 := PresheafOfModules.naturality_apply (adj.unit.app M).val
        (infLERight U (t.X i)).op (Scheme.Modules.trivializationGenerator M (t.iso i))
      have hsmul := ((adj.unit.app M).val.app (op Ui)).hom.map_smul ci
        (M.presheaf.map (infLERight U (t.X i)).op
          (Scheme.Modules.trivializationGenerator M (t.iso i)))
      have hL : P.val.map (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op
          ((adj.unit.app M).val.app (op U) s) =
          ciHol • P.val.map (homOfLE inf_le_right).op (η i) := by
        have h1 : P.val.map (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op
            ((adj.unit.app M).val.app (op U) s) =
            (adj.unit.app M).val.app (op Ui) sUi := by
          exact hnat1.symm
        rw [h1, hsUi]
        let y : P.val.obj (op (V ⊓ Vi i)) :=
          (adj.unit.app M).val.app (op Ui)
            (M.presheaf.map (infLERight U (t.X i)).op
              (Scheme.Modules.trivializationGenerator M (t.iso i)))
        have hsmul' :
            (adj.unit.app M).val.app (op Ui)
                (ci • M.presheaf.map (infLERight U (t.X i)).op
                  (Scheme.Modules.trivializationGenerator M (t.iso i))) =
              ciHol • y := hsmul
        have hnat2' : y = P.val.map (homOfLE (inf_le_right : V ⊓ Vi i ≤ Vi i)).op (η i) := hnat2
        exact hsmul'.trans (congrArg (fun x : P.val.obj (op (V ⊓ Vi i)) => ciHol • x) hnat2')
      rw [hL]
      dsimp only [sf]
      congr 1
      refine TauCeti.holomorphicStructureSheaf.ext fun x => ?_
      have hci_val :
          TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
              (op (V ⊓ Vi i)) ciHol x =
            Point.evaluate Ui ci (Point.map f x.1) :=
        hφ Ui ci x.1 x.2
      rw [hci_val, hcoordFun_spec i (hW := inf_le_right)]
      have hnatψ := PresheafOfModules.naturality_apply ψ.val (infLELeft U (t.X i)).op s
      have hψ_eq :
          S.val.map (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op (ψ.val.app (op U) s) =
            ψ.val.app (op Ui) sUi := by
        exact hnatψ.symm
      erw [hψ_eq]
      exact (hψ i Ui inf_le_right sUi x.1 x.2).symm
    · -- `eInv ≫ eHom = 𝟙 S`: check locally on `V ⊓ Vi i`
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro W
      rcases W with ⟨V⟩
      ext σ
      refine hsec_eq_of_coord fun x i hi => ?_
      have hnat := PresheafOfModules.naturality_apply eHom.val
        (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op (eInvFun V σ)
      have heval_res :
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
            (eHom.val.app (op V) (eInvFun V σ)) x =
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
            (eHom.val.app (op (V ⊓ Vi i)) (sf V σ i)) ⟨x.1, ⟨x.2, hi⟩⟩ := by
        rw [← heInvFun_res V σ i]
        erw [hnat]
        exact (TauCeti.holomorphicSectionSheaf.map_apply
          (homOfLE (inf_le_left : V ⊓ Vi i ≤ V)).op
          (eHom.val.app (op V) (eInvFun V σ)) ⟨x.1, ⟨x.2, hi⟩⟩).symm
      change (Z.localTriv i ⟨x.1,
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
          (eHom.val.app (op V) (eInvFun V σ)) x⟩).2 = _
      rw [heval_res]
      dsimp only [sf]
      have hsm :
          eHom.val.app (op (V ⊓ Vi i))
            (coordFun i (V ⊓ Vi i) inf_le_right (S.val.map (homOfLE inf_le_left).op σ) •
              P.val.map (homOfLE inf_le_right).op (η i)) =
            coordFun i (V ⊓ Vi i) inf_le_right (S.val.map (homOfLE inf_le_left).op σ) •
              eHom.val.app (op (V ⊓ Vi i)) (P.val.map (homOfLE inf_le_right).op (η i)) :=
        (eHom.val.app (op (V ⊓ Vi i))).hom.map_smul _ _
      rw [hsm, hS_smul, hcoordFun_spec i (hW := inf_le_right)]
      erw [TauCeti.holomorphicSectionSheaf.map_apply]
      have hnat_η := PresheafOfModules.naturality_apply eHom.val
        (homOfLE (inf_le_right : V ⊓ Vi i ≤ Vi i)).op (η i)
      have heHom_η :
          eHom.val.app (op (Vi i)) (η i) =
            ψ.val.app (op (t.X i)) (Scheme.Modules.trivializationGenerator M (t.iso i)) := by
        rw [← heHom_adj]
        rfl
      have hη_app :
          eHom.val.app (op (V ⊓ Vi i))
            (P.val.map (homOfLE (inf_le_right : V ⊓ Vi i ≤ Vi i)).op (η i)) =
            S.val.map (homOfLE (inf_le_right : V ⊓ Vi i ≤ Vi i)).op
              (ψ.val.app (op (t.X i)) (Scheme.Modules.trivializationGenerator M (t.iso i))) := by
        rw [← heHom_η]
        exact hnat_η
      rw [hη_app]
      erw [TauCeti.holomorphicSectionSheaf.map_apply]
      rw [htriv_smul]
      have hgen_coord := hψ i (t.X i) le_rfl
        (Scheme.Modules.trivializationGenerator M (t.iso i)) x.1 hi
      rw [show homOfLE (le_rfl : t.X i ≤ t.X i) = 𝟙 (t.X i) from rfl,
        Scheme.Modules.trivializationCoordinate_trivializationGenerator] at hgen_coord
      have hmem : Point.map f x.1 ∈ Point.overOpen (t.X i) := by
        change Point.underlying (Point.map f x.1) ∈ t.X i
        rw [← ha x.1]; exact hi
      have hone : Point.evaluate (t.X i) (1 : Γ(Y.left, t.X i)) (Point.map f x.1) = 1 := by
        rw [← Point.evaluationHom_apply (t.X i) ⟨Point.map f x.1, hmem⟩, map_one]
      rw [hone] at hgen_coord
      change (Z.localTriv i ⟨x.1,
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber σ x⟩).2 *
        (Z.localTriv i ⟨x.1,
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
            (ψ.val.app (op (t.X i)) (Scheme.Modules.trivializationGenerator M (t.iso i)))
            ⟨x.1, hi⟩⟩).2 = _
      rw [hgen_coord, mul_one]
      rfl
  obtain ⟨eInv, hleft, hright⟩ := heInv_exists
  let e : P ≅ S := ⟨eHom, eInv, hleft, hright⟩
  refine ⟨e, ?_, ?_⟩
  · intro i U hU s z hz
    have h := hψ i U hU s z hz
    rw [← heHom_adj] at h
    exact h
  · intro e' he'
    -- Uniqueness: `readsEvaluatedSectionCoefficient` determines the adjunct `M ⟶ φ_* S`.
    apply Iso.ext
    apply (adj.homEquiv M S).injective
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    ext s
    refine hsec_eq_of_coord fun x i hi => ?_
    let U : Y.left.Opens := W.unop
    let Ui : Y.left.Opens := U ⊓ t.X i
    have hUi : Ui ≤ t.X i := inf_le_right
    have hUiU : Ui ≤ U := inf_le_left
    have hxUi : a x.1 ∈ Ui := ⟨x.2, hi⟩
    let sUi : Γ(M, Ui) := M.presheaf.map (homOfLE hUiU).op s
    have hcoord_of : ∀ (e₀ : P ≅ S),
        readsEvaluatedSectionCoefficient X Y f d M a φ t Z e₀ →
        (Z.localTriv i (⟨x.1,
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
            (((adj.homEquiv M S) e₀.hom).val.app W s) x⟩ :
              Bundle.TotalSpace ℂ Z.Fiber)).2 =
          Point.evaluate Ui (Scheme.Modules.trivializationCoordinate M (t.iso i)
            (homOfLE hUi) sUi) (Point.map f x.1) := by
      intro e₀ he₀
      have hnat := PresheafOfModules.naturality_apply
        ((adj.unit.app M ≫ (SheafOfModules.pushforward φ).map e₀.hom).val)
        (homOfLE hUiU).op s
      have hsec_eq :
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
            (((adj.homEquiv M S) e₀.hom).val.app (op Ui) sUi) ⟨x.1, hxUi⟩ =
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
            (((adj.homEquiv M S) e₀.hom).val.app W s) x := by
        change TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
            ((adj.unit.app M ≫ (SheafOfModules.pushforward φ).map e₀.hom).val.app (op Ui)
              (M.val.map (homOfLE hUiU).op s)) ⟨x.1, hxUi⟩ = _
        erw [hnat]
        exact TauCeti.holomorphicSectionSheaf.map_apply
          ((Opens.map a).map (homOfLE hUiU)).op
          (((adj.unit.app M ≫ (SheafOfModules.pushforward φ).map e₀.hom).val.app W) s)
          ⟨x.1, hxUi⟩
      rw [← hsec_eq]
      exact he₀ i Ui hUi sUi x.1 hxUi
    have he_reads : readsEvaluatedSectionCoefficient X Y f d M a φ t Z e := by
      intro j V hV sV z hz
      have h := hψ j V hV sV z hz
      rw [← heHom_adj] at h
      exact h
    rw [hcoord_of e' he', hcoord_of e he_reads]

/-- The pullback of the regular change of frame acts holomorphically on the chart overlap. -/
private theorem contMDiffOn_evaluatedFrameChange
    (X Y : Over (Spec ↧ℂ)) (f : X ⟶ Y)
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (M : Y.left.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left M]
    (t t' : TauCeti.SheafOfModules.LocalTrivializations M)
    (Z : VectorBundleCore ℂ (ComplexPoint X) ℂ t.I)
    (Z' : VectorBundleCore ℂ (ComplexPoint X) ℂ t'.I)
    (hbase : ∀ i, Z.baseSet i = (Point.map f) ⁻¹' Point.overOpen (t.X i))
    (hbase' : ∀ j, Z'.baseSet j = (Point.map f) ⁻¹' Point.overOpen (t'.X j))
    (i : t.I) (j : t'.I) :
    ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
      (fun z => Point.evaluate (t.X i ⊓ t'.X j)
        (Scheme.Modules.trivializationCoordinate M (t'.iso j)
          (infLERight (t.X i) (t'.X j))
          (M.presheaf.map (infLELeft (t.X i) (t'.X j)).op
            (Scheme.Modules.trivializationGenerator M (t.iso i))))
        (Point.map f z) • ContinuousLinearMap.id ℂ ℂ)
      (Z.baseSet i ∩ Z'.baseSet j) := by
  let cross :=
    Scheme.Modules.trivializationCoordinate M (t'.iso j)
      (infLERight (t.X i) (t'.X j))
      (M.presheaf.map (infLELeft (t.X i) (t'.X j)).op
        (Scheme.Modules.trivializationGenerator M (t.iso i)))
  let coeff (z : ComplexPoint X) := Point.evaluate (t.X i ⊓ t'.X j) cross (Point.map f z)
  let aTop : TopCat.of (ComplexPoint X) ⟶ X.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski X⟩
  let evalMor := exists_pointwiseEvaluationSheafMorphism X d
  have hφ := Classical.choose_spec evalMor
  let UY : Y.left.Opens := t.X i ⊓ t'.X j
  let W : X.left.Opens := f.left ⁻¹ᵁ UY
  let sW : Γ(X.left, W) := f.left.app UY (cross)
  let V : Opens (ComplexPoint X) := (Opens.map aTop).obj W
  have hset : Z.baseSet i ∩ Z'.baseSet j = (V : Set (ComplexPoint X)) := by
    ext z
    rw [hbase i, hbase' j]
    simp only [Point.overOpen]
    rw [Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, Set.mem_ofPred_eq,
      Set.mem_ofPred_eq, Point.underlying_map]
    simp only [← SetLike.mem_coe]
    rw [← Set.mem_inter_iff, ← Opens.coe_inf, SetLike.mem_coe,
      ← Scheme.Hom.mem_preimage (f := f.left), ← SetLike.mem_coe]
    conv_rhs =>
      rw [show (V : Set (ComplexPoint X)) = ((Opens.map aTop).obj W : Set _) from rfl,
        SetLike.mem_coe, Opens.mem_map, TopCat.hom_ofHom,
        show W = f.left ⁻¹ᵁ (t.X i ⊓ t'.X j) from rfl]
    simp only [ContinuousMap.coe_mk, SetLike.mem_coe]
  let raw := ConcreteCategory.hom ((Classical.choose evalMor).hom.app (op W)) sW
  have hsec : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
      (fun z : V => Point.evaluate W sW z.1) := by
    have hmd : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X)
          (op V) raw) := by
      simpa [TauCeti.holomorphicStructureSheaf.toFun] using
        (show C^ω⟮𝓘(ℂ, Fin d → ℂ), V; ℂ⟯ from raw).contMDiff
    refine hmd.congr ?_
    intro z
    exact (hφ W sW z.1 z.2).symm
  have hsmul : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
      (fun z : V => Point.evaluate W sW z.1 • ContinuousLinearMap.id ℂ ℂ) :=
    hsec.smul (contMDiff_const (c := ContinuousLinearMap.id ℂ ℂ))
  have hcoeff : ∀ z, coeff z = Point.evaluate W sW z := by
    intro z
    simpa [coeff] using Point.evaluate_map f UY (cross) z
  change ContMDiffOn _ _ _ (fun z => coeff z • ContinuousLinearMap.id ℂ ℂ) _
  rw [hset]
  rw [show (fun z => coeff z • ContinuousLinearMap.id ℂ ℂ) =
      (fun z => Point.evaluate W sW z • ContinuousLinearMap.id ℂ ℂ) by
    funext z; rw [hcoeff]]
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  rw [← contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩)]
  exact hsmul ⟨z, hz⟩

/-- On a common overlap, the two paths between frames have equal evaluated coefficients. -/
private theorem evaluatedFrameChange_cocycle
    (Y : Over (Spec ↧ℂ)) (M : Y.left.Modules)
    (t t' : TauCeti.SheafOfModules.LocalTrivializations M) (i i' : t.I) (j j' : t'.I)
    (z : ComplexPoint Y) (hui : z.underlying ∈ t.X i) (hui' : z.underlying ∈ t.X i')
    (huj : z.underlying ∈ t'.X j) (huj' : z.underlying ∈ t'.X j') :
    let coord {U V : Y.left.Opens}
        (e : SheafOfModules.free (R := Y.left.ringCatSheaf.over U) PUnit ≅ M.over U)
        (e' : SheafOfModules.free (R := Y.left.ringCatSheaf.over V) PUnit ≅ M.over V) :
        Γ(Y.left, U ⊓ V) :=
      Scheme.Modules.trivializationCoordinate M e' (infLERight U V)
        (M.presheaf.map (infLELeft U V).op (Scheme.Modules.trivializationGenerator M e))
    Point.evaluate (t'.X j ⊓ t'.X j') (coord (t'.iso j) (t'.iso j')) z *
        Point.evaluate (t.X i ⊓ t'.X j) (coord (t.iso i) (t'.iso j)) z =
      Point.evaluate (t.X i' ⊓ t'.X j') (coord (t.iso i') (t'.iso j')) z *
        Point.evaluate (t.X i ⊓ t.X i') (coord (t.iso i) (t.iso i')) z := by
  intro coord
  let W : Y.left.Opens := (t.X i ⊓ t.X i') ⊓ (t'.X j ⊓ t'.X j')
  have h_i : W ≤ t.X i := inf_le_left.trans inf_le_left
  have h_i' : W ≤ t.X i' := inf_le_left.trans inf_le_right
  have h_j : W ≤ t'.X j := inf_le_right.trans inf_le_left
  have h_j' : W ≤ t'.X j' := inf_le_right.trans inf_le_right
  have hWU_ij : W ≤ t.X i ⊓ t'.X j := le_inf h_i h_j
  have hWU_jj : W ≤ t'.X j ⊓ t'.X j' := inf_le_right
  have hWU_ii : W ≤ t.X i ⊓ t.X i' := inf_le_left
  have hWU_i'j' : W ≤ t.X i' ⊓ t'.X j' := le_inf h_i' h_j'
  let res {U V : Y.left.Opens} (h : V ≤ U) (s : Γ(Y.left, U)) : Γ(Y.left, V) :=
    Y.left.presheaf.map (homOfLE h).op s
  let gen {V : Y.left.Opens} (h : W ≤ V)
      (iso : SheafOfModules.free (R := Y.left.ringCatSheaf.over V) PUnit ≅ M.over V) :=
    M.presheaf.map (homOfLE h).op (Scheme.Modules.trivializationGenerator M iso)
  let c₁ := res hWU_ij (coord (t.iso i) (t'.iso j))
  let c₂ := res hWU_jj (coord (t'.iso j) (t'.iso j'))
  let c₃ := res hWU_ii (coord (t.iso i) (t.iso i'))
  let c₄ := res hWU_i'j' (coord (t.iso i') (t'.iso j'))
  have h1 : gen h_i (t.iso i) = c₁ • gen h_j (t'.iso j) :=
    restrictGenerator_eq_frameChange_smul M (t.iso i) (t'.iso j) h_i h_j
  have h2 : gen h_j (t'.iso j) = c₂ • gen h_j' (t'.iso j') :=
    restrictGenerator_eq_frameChange_smul M (t'.iso j) (t'.iso j') h_j h_j'
  have h3 : gen h_i (t.iso i) = c₃ • gen h_i' (t.iso i') :=
    restrictGenerator_eq_frameChange_smul M (t.iso i) (t.iso i') h_i h_i'
  have h4 : gen h_i' (t.iso i') = c₄ • gen h_j' (t'.iso j') :=
    restrictGenerator_eq_frameChange_smul M (t.iso i') (t'.iso j') h_i' h_j'
  have hpath1 : gen h_i (t.iso i) = (c₁ * c₂) • gen h_j' (t'.iso j') :=
    h1.trans ((congrArg (fun s : Γ(M, W) => c₁ • s) h2).trans (mul_smul _ _ _).symm)
  have hpath2 : gen h_i (t.iso i) = (c₃ * c₄) • gen h_j' (t'.iso j') :=
    h3.trans ((congrArg (fun s : Γ(M, W) => c₃ • s) h4).trans (mul_smul _ _ _).symm)
  obtain ⟨_, _, hu⟩ :=
    Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator M (t'.iso j')
      (homOfLE h_j') (gen h_i (t.iso i))
  have hsec : c₁ * c₂ = c₃ * c₄ := (hu _ hpath1).trans (hu _ hpath2).symm
  have hzW : z ∈ Point.overOpen W := ⟨⟨hui, hui'⟩, huj, huj'⟩
  let ev := (Point.evaluationHom W ⟨z, hzW⟩).hom
  have eval_res {U : Y.left.Opens} (h : W ≤ U) (s : Γ(Y.left, U)) :
      Point.evaluate U s z = ev (res h s) :=
    (Point.evaluate_res h s z hzW).trans (Point.evaluationHom_apply W ⟨z, hzW⟩ _).symm
  calc
    Point.evaluate (t'.X j ⊓ t'.X j') (coord (t'.iso j) (t'.iso j')) z *
        Point.evaluate (t.X i ⊓ t'.X j) (coord (t.iso i) (t'.iso j)) z
      = ev c₂ * ev c₁ :=
        congrArg₂ (· * ·) (eval_res hWU_jj (coord (t'.iso j) (t'.iso j'))) (eval_res hWU_ij (coord (t.iso i) (t'.iso j)))
    _ = ev (c₁ * c₂) := (mul_comm _ _).trans (map_mul ev c₁ c₂).symm
    _ = ev (c₃ * c₄) := congrArg (fun c : Γ(Y.left, W) => ev c) hsec
    _ = ev c₄ * ev c₃ := (map_mul ev c₃ c₄).trans (mul_comm _ _)
    _ = Point.evaluate (t.X i' ⊓ t'.X j') (coord (t.iso i') (t'.iso j')) z *
          Point.evaluate (t.X i ⊓ t.X i') (coord (t.iso i) (t.iso i')) z :=
        congrArg₂ (· * ·) (eval_res hWU_i'j' (coord (t.iso i') (t'.iso j'))).symm
          (eval_res hWU_ii (coord (t.iso i) (t.iso i'))).symm

/-- Evaluated changes of frame intertwine the two within-atlas coordinate maps. -/
private theorem evaluatedFrameChange_compatible
    (Y : Over (Spec ↧ℂ)) (M : Y.left.Modules)
    (t t' : TauCeti.SheafOfModules.LocalTrivializations M) (i i' : t.I) (j j' : t'.I)
    (z : ComplexPoint Y) (hui : z.underlying ∈ t.X i) (hui' : z.underlying ∈ t.X i')
    (huj : z.underlying ∈ t'.X j) (huj' : z.underlying ∈ t'.X j')
    (a b : ℂ →L[ℂ] ℂ) :
    let coord {U V : Y.left.Opens}
        (e : SheafOfModules.free (R := Y.left.ringCatSheaf.over U) PUnit ≅ M.over U)
        (e' : SheafOfModules.free (R := Y.left.ringCatSheaf.over V) PUnit ≅ M.over V) :
        Γ(Y.left, U ⊓ V) :=
      Scheme.Modules.trivializationCoordinate M e' (infLERight U V)
        (M.presheaf.map (infLELeft U V).op (Scheme.Modules.trivializationGenerator M e))
    a = Point.evaluate (t.X i ⊓ t.X i') (coord (t.iso i) (t.iso i')) z •
      ContinuousLinearMap.id ℂ ℂ →
    b = Point.evaluate (t'.X j ⊓ t'.X j') (coord (t'.iso j) (t'.iso j')) z •
      ContinuousLinearMap.id ℂ ℂ →
    ∀ v : ℂ,
      b ((Point.evaluate (t.X i ⊓ t'.X j) (coord (t.iso i) (t'.iso j)) z •
        ContinuousLinearMap.id ℂ ℂ) v) =
      (Point.evaluate (t.X i' ⊓ t'.X j') (coord (t.iso i') (t'.iso j')) z •
        ContinuousLinearMap.id ℂ ℂ) (a v) := by
  intro coord ha hb v
  rw [ha, hb]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, ← mul_assoc]
  exact congrArg (fun c : ℂ => c * v)
    (evaluatedFrameChange_cocycle Y M t t' i i' j j' z hui hui' huj huj')

/-- A regular change of frame evaluates to a unit at points in the overlap. -/
private theorem isUnit_evaluatedFrameChange
    {R : Type} [CommRing R] [IsLocalRing R] {Y : Over (Spec ↧R)}
    (M : Y.left.Modules) {U V : Y.left.Opens}
    (e : SheafOfModules.free (R := Y.left.ringCatSheaf.over U) PUnit ≅ M.over U)
    (e' : SheafOfModules.free (R := Y.left.ringCatSheaf.over V) PUnit ≅ M.over V)
    (z : Point R Y) (hz : z ∈ Point.overOpen (U ⊓ V)) :
    IsUnit (Point.evaluate (U ⊓ V)
      (Scheme.Modules.trivializationCoordinate M e' (infLERight U V)
        (M.presheaf.map (infLELeft U V).op (Scheme.Modules.trivializationGenerator M e))) z) := by
  let s := M.presheaf.map (infLELeft U V).op (Scheme.Modules.trivializationGenerator M e)
  let i := infLERight U V
  obtain ⟨u, hu, -⟩ :=
    Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul M e e' (infLELeft U V) i
  obtain ⟨_, _, hlimit⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator M e' i s
  have hc : Scheme.Modules.trivializationCoordinate M e' i s = (u : Γ(Y.left, U ⊓ V)) :=
    (hlimit _ (Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      M e' i s)).trans (hlimit _ hu).symm
  rw [hc, ← Point.evaluationHom_apply (U ⊓ V) ⟨z, hz⟩]
  exact IsUnit.map (Point.evaluationHom (U ⊓ V) ⟨z, hz⟩).hom u.isUnit

/-- Compatible nonzero scalar operators on overlaps determine a unique holomorphic diffeomorphism. -/
private theorem existsUnique_diffeomorph_of_scalarOperators
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    {ι κ : Type} (Z : VectorBundleCore ℂ (ComplexPoint X) ℂ ι)
    (Z' : VectorBundleCore ℂ (ComplexPoint X) ℂ κ)
    [Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω] [Z'.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω]
    (coeff : ι → κ → ComplexPoint X → ℂ)
    (hsmulOn : ∀ i j, ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
      (fun x => coeff i j x • ContinuousLinearMap.id ℂ ℂ) (Z.baseSet i ∩ Z'.baseSet j))
    (hne : ∀ i j x, x ∈ Z.baseSet i → x ∈ Z'.baseSet j → coeff i j x ≠ 0)
    (hcompat : ∀ i i' j j' x, x ∈ Z.baseSet i → x ∈ Z.baseSet i' →
      x ∈ Z'.baseSet j → x ∈ Z'.baseSet j' → ∀ v : ℂ,
      Z'.coordChange j j' x ((coeff i j x • ContinuousLinearMap.id ℂ ℂ) v) =
        (coeff i' j' x • ContinuousLinearMap.id ℂ ℂ) (Z.coordChange i i' x v)) :
    ∃! e : Diffeomorph ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
        ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
        (Bundle.TotalSpace ℂ Z.Fiber) (Bundle.TotalSpace ℂ Z'.Fiber) ω,
      ∀ i j (p : Bundle.TotalSpace ℂ Z.Fiber),
        p.proj ∈ Z.baseSet i → p.proj ∈ Z'.baseSet j →
        Z'.localTriv j (e p) = (p.proj, coeff i j p.proj * (Z.localTriv i p).2) := by
  classical
  -- Keep the chart formula available without unfolding the coordinate homomorphism.
  obtain ⟨a, hop⟩ : ∃ a : VectorBundleCore.CoordinateHom Z Z',
      ∀ (i : ι) (j : κ) (z : ↥(Z.baseSet i ∩ Z'.baseSet j)),
        a.operator i j z = coeff i j z • ContinuousLinearMap.id ℂ ℂ := by
    let op (i : ι) (j : κ) : C(↥(Z.baseSet i ∩ Z'.baseSet j), ℂ →L[ℂ] ℂ) :=
      ⟨(Z.baseSet i ∩ Z'.baseSet j).domRestrict
          (fun z => coeff i j z • ContinuousLinearMap.id ℂ ℂ),
        (hsmulOn i j).continuousOn.domRestrict⟩
    refine ⟨{ operator := op, compatible := ?_ }, ?_⟩
    · intro i i' j j' x hi hi' hj hj' v
      exact hcompat i i' j j' x hi hi' hj hj' v
    · intros
      rfl
  have ha : ∀ (i : ι) (j : κ),
      ContMDiffOn (𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
        (fun x => Z.inChartCoordinates Z' i j x (a.fiberMap x))
        (Z.baseSet i ∩ Z'.baseSet j) := by
    intro i j
    refine (hsmulOn i j).congr ?_
    intro z hz
    rw [← a.operator_eq i j ⟨z, hz⟩, hop]
  have hbij : ∀ x, Function.Bijective (a.fiberMap x) := by
    intro x
    let i := Z.indexAt x
    let j := Z'.indexAt x
    have hi : x ∈ Z.baseSet i := Z.mem_baseSet_at x
    have hj : x ∈ Z'.baseSet j := Z'.mem_baseSet_at x
    have hfm : a.fiberMap x = coeff i j x • ContinuousLinearMap.id ℂ ℂ := by
      rw [VectorBundleCore.CoordinateHom.fiberMap_def, hop]
    rw [hfm]
    have hne' := hne i j x hi hj
    have hScale : (⇑(coeff i j x • ContinuousLinearMap.id ℂ ℂ) : ℂ → ℂ) =
        ⇑(LinearEquiv.smulOfNeZero ℂ ℂ (coeff i j x) hne') := by
      funext v
      simp only [smul_apply, ContinuousLinearMap.id_apply, LinearEquiv.smulOfNeZero_apply]
    rw [hScale]
    exact (LinearEquiv.smulOfNeZero ℂ ℂ (coeff i j x) hne').bijective
  let e := a.toDiffeomorph ha hbij
  have hformula : ∀ i j (p : Bundle.TotalSpace ℂ Z.Fiber),
      p.proj ∈ Z.baseSet i → p.proj ∈ Z'.baseSet j →
      Z'.localTriv j (e p) = (p.proj, coeff i j p.proj * (Z.localTriv i p).2) := by
    intro i j p hi hj
    have he : e p = a.totalSpaceMap p :=
      congrFun (a.coe_toDiffeomorph ha hbij) p
    refine Prod.ext ?_ ?_
    · exact (congrArg Bundle.TotalSpace.proj he).trans (a.totalSpaceMap_proj p)
    · refine (congrArg (fun q => (Z'.localTriv j q).2) he).trans
        ((a.localTriv_fiberMap i j p hi hj).trans ?_)
      rw [hop]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  refine ⟨e, hformula, ?_⟩
  intro e' he'
  apply Diffeomorph.ext
  intro p
  let i := Z.indexAt p.proj
  let j := Z'.indexAt p.proj
  have hi : p.proj ∈ Z.baseSet i := Z.mem_baseSet_at p.proj
  have hj : p.proj ∈ Z'.baseSet j := Z'.mem_baseSet_at p.proj
  have h1 := he' i j p hi hj
  have h2 := hformula i j p hi hj
  have hproj₁ : (e' p).proj = p.proj := congrArg Prod.fst h1
  have hproj₂ : (e p).proj = p.proj := congrArg Prod.fst h2
  exact (Z'.localTriv j).toOpenPartialHomeomorph.injOn
    ((Z'.mem_localTriv_source j _).mpr (hproj₁.symm ▸ hj))
    ((Z'.mem_localTriv_source j _).mpr (hproj₂.symm ▸ hj)) (h1.trans h2.symm)

/-- For a morphism f:X to Y of complex schemes with X smooth of constant relative dimension, any two evaluated gluing cores obtained from algebraic local trivializations of the same module sheaf admit a unique holomorphic diffeomorphism of total spaces whose local formula is the evaluated change of algebraic frame; the formula forces preservation of the base and complex linearity on each fibre. -/
@[blueprint "def.general_analytic_line_bundle_of_invertible_sheaf.trivialization_independence"]
theorem generalAnalyticLineBundle_trivialization_independence
    (X Y : Over (Spec ↧ℂ)) (f : X ⟶ Y)
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (M : Y.left.Modules)
    (t t' : TauCeti.SheafOfModules.LocalTrivializations M)
    (Z : VectorBundleCore ℂ (ComplexPoint X) ℂ t.I)
    (Z' : VectorBundleCore ℂ (ComplexPoint X) ℂ t'.I)
    [Z.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω]
    [Z'.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω]
    (hbase : ∀ i, Z.baseSet i = (Point.map f) ⁻¹' Point.overOpen (t.X i))
    (hbase' : ∀ j, Z'.baseSet j = (Point.map f) ⁻¹' Point.overOpen (t'.X j)) :
    let coord {U V : Y.left.Opens}
        (e : SheafOfModules.free (R := Y.left.ringCatSheaf.over U) PUnit ≅ M.over U)
        (e' : SheafOfModules.free (R := Y.left.ringCatSheaf.over V) PUnit ≅ M.over V) :
        Γ(Y.left, U ⊓ V) :=
      Scheme.Modules.trivializationCoordinate M e' (infLERight U V)
        (M.presheaf.map (infLELeft U V).op (Scheme.Modules.trivializationGenerator M e))
    ∀ (hcoord : ∀ i j z, Point.map f z ∈ Point.overOpen (t.X i ⊓ t.X j) →
        Z.coordChange i j z = Point.evaluate (t.X i ⊓ t.X j) (coord (t.iso i) (t.iso j))
          (Point.map f z) • ContinuousLinearMap.id ℂ ℂ)
      (hcoord' : ∀ i j z, Point.map f z ∈ Point.overOpen (t'.X i ⊓ t'.X j) →
        Z'.coordChange i j z = Point.evaluate (t'.X i ⊓ t'.X j) (coord (t'.iso i) (t'.iso j))
          (Point.map f z) • ContinuousLinearMap.id ℂ ℂ),
    ∃! e : Diffeomorph ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
        ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
        (Bundle.TotalSpace ℂ Z.Fiber) (Bundle.TotalSpace ℂ Z'.Fiber) ω,
      ∀ (i : t.I) (j : t'.I) (p : Bundle.TotalSpace ℂ Z.Fiber)
        (hp : Point.map f p.proj ∈ Point.overOpen (t.X i ⊓ t'.X j)),
        Z'.localTriv j (e p) =
          (p.proj, Point.evaluate (t.X i ⊓ t'.X j) (coord (t.iso i) (t'.iso j))
            (Point.map f p.proj) * (Z.localTriv i p).2) := by
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y.left M :=
    TauCeti.SheafOfModules.LocalTrivializations.isInvertible t
  intro coord hcoord hcoord'
  let coeff (i : t.I) (j : t'.I) (z : ComplexPoint X) :=
    Point.evaluate (t.X i ⊓ t'.X j) (coord (t.iso i) (t'.iso j)) (Point.map f z)
  have hsmulOn (i : t.I) (j : t'.I) :
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
        (fun z => coeff i j z • ContinuousLinearMap.id ℂ ℂ)
        (Z.baseSet i ∩ Z'.baseSet j) :=
    contMDiffOn_evaluatedFrameChange X Y f d M t t' Z Z' hbase hbase' i j
  have ht (i : t.I) (x : ComplexPoint X) :
      x ∈ Z.baseSet i ↔ (Point.map f x).underlying ∈ t.X i := by
    rw [hbase i]
    rfl
  have ht' (j : t'.I) (x : ComplexPoint X) :
      x ∈ Z'.baseSet j ↔ (Point.map f x).underlying ∈ t'.X j := by
    rw [hbase' j]
    rfl
  have hne (i : t.I) (j : t'.I) (x : ComplexPoint X)
      (hi : x ∈ Z.baseSet i) (hj : x ∈ Z'.baseSet j) : coeff i j x ≠ 0 :=
    (isUnit_evaluatedFrameChange M (t.iso i) (t'.iso j) (Point.map f x)
      ⟨(ht i x).mp hi, (ht' j x).mp hj⟩).ne_zero
  have hcompat (i i' : t.I) (j j' : t'.I) (x : ComplexPoint X)
      (hi : x ∈ Z.baseSet i) (hi' : x ∈ Z.baseSet i')
      (hj : x ∈ Z'.baseSet j) (hj' : x ∈ Z'.baseSet j') (v : ℂ) :
      Z'.coordChange j j' x ((coeff i j x • ContinuousLinearMap.id ℂ ℂ) v) =
        (coeff i' j' x • ContinuousLinearMap.id ℂ ℂ) (Z.coordChange i i' x v) := by
    have hui := (ht i x).mp hi
    have hui' := (ht i' x).mp hi'
    have huj := (ht' j x).mp hj
    have huj' := (ht' j' x).mp hj'
    exact evaluatedFrameChange_compatible Y M t t' i i' j j' (Point.map f x) hui hui' huj huj'
      (Z.coordChange i i' x) (Z'.coordChange j j' x) (hcoord i i' x ⟨hui, hui'⟩)
      (hcoord' j j' x ⟨huj, huj'⟩) v
  obtain ⟨e, he, huniq⟩ :=
    existsUnique_diffeomorph_of_scalarOperators X d Z Z' coeff hsmulOn hne hcompat
  refine ⟨e, ?_, ?_⟩
  · intro i j p hp
    exact he i j p ((ht i p.proj).mpr hp.1) ((ht' j p.proj).mpr hp.2)
  · intro e' he'
    exact huniq e' (fun i j p hi hj =>
      he' i j p ⟨(ht i p.proj).mp hi, (ht' j p.proj).mp hj⟩)

set_option backward.isDefEq.respectTransparency false in
/-- If a gluing core on X(C) has exactly the pulled-back chart domains and coordinate changes of a core on Y(C), the standard Bundle.Pullback of the latter has a unique holomorphic total-space diffeomorphism to the former preserving every local coefficient. -/
@[blueprint "def.general_analytic_line_bundle_of_invertible_sheaf.restriction_identification"]
theorem generalAnalyticLineBundle_restriction_identification
    (X Y : Over (Spec ↧ℂ)) (f : X ⟶ Y)
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (ι : Type) (Z : VectorBundleCore ℂ (ComplexPoint Y) ℂ ι)
    (W : VectorBundleCore ℂ (ComplexPoint X) ℂ ι)
    [W.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω]
    [ContMDiffVectorBundle ω ℂ ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y)
      *ᵖ Z.Fiber) 𝓘(ℂ, Fin d → ℂ)]
    (hbase : ∀ i, W.baseSet i = (Point.map f) ⁻¹' Z.baseSet i)
    (hcoord : ∀ i j x, W.coordChange i j x = Z.coordChange i j (Point.map f x)) :
    ∃! e : Diffeomorph ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
        ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
        (Bundle.TotalSpace ℂ ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y)
          *ᵖ Z.Fiber)) (Bundle.TotalSpace ℂ W.Fiber) ω,
      ∀ (i : ι)
        (p : Bundle.TotalSpace ℂ
          ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ Z.Fiber))
        (hp : Point.map f p.proj ∈ Z.baseSet i),
        W.localTriv i (e p) = (Z.localTriv i).pullback (Point.continuousMap f) p := by
  -- `φ` is the complex-point map of `f`. Both total spaces have fibre `ℂ`, and the
  -- hypotheses say the cores use the same base sets and the same coordinate changes, so
  -- reading a pullback vector in `Z`'s preferred chart and writing it in `W`'s preferred
  -- chart is a fibrewise linear identification.
  let φ : ComplexPoint X → ComplexPoint Y := Point.map f
  let E := (Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ Z.Fiber
  have hbase_mem (i : ι) (x : ComplexPoint X) : x ∈ W.baseSet i ↔ φ x ∈ Z.baseSet i := by
    rw [hbase, Set.mem_preimage]
  let toFun : Bundle.TotalSpace ℂ E → Bundle.TotalSpace ℂ W.Fiber := fun p =>
    ⟨p.proj, Z.coordChange (Z.indexAt (φ p.proj)) (W.indexAt p.proj) (φ p.proj) p.2⟩
  let invFun : Bundle.TotalSpace ℂ W.Fiber → Bundle.TotalSpace ℂ E := fun q =>
    ⟨q.proj, Z.coordChange (W.indexAt q.proj) (Z.indexAt (φ q.proj)) (φ q.proj) q.2⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro p
    refine Bundle.TotalSpace.ext rfl ?_
    have hx : φ p.proj ∈ Z.baseSet (W.indexAt p.proj) :=
      (hbase_mem _ _).mp (W.mem_baseSet_at p.proj)
    have hx' : φ p.proj ∈ Z.baseSet (Z.indexAt (φ p.proj)) := Z.mem_baseSet_at _
    dsimp [toFun, invFun]
    rw [Z.coordChange_comp (Z.indexAt (φ p.proj)) (W.indexAt p.proj) (Z.indexAt (φ p.proj))
      (φ p.proj) ⟨⟨hx', hx⟩, hx'⟩]
    rw [Z.coordChange_self _ _ hx']
  have hright : Function.RightInverse invFun toFun := by
    intro q
    refine Bundle.TotalSpace.ext rfl ?_
    have hx : φ q.proj ∈ Z.baseSet (W.indexAt q.proj) :=
      (hbase_mem _ _).mp (W.mem_baseSet_at q.proj)
    have hx' : φ q.proj ∈ Z.baseSet (Z.indexAt (φ q.proj)) := Z.mem_baseSet_at _
    dsimp [toFun, invFun]
    rw [Z.coordChange_comp (W.indexAt q.proj) (Z.indexAt (φ q.proj)) (W.indexAt q.proj)
      (φ q.proj) ⟨⟨hx, hx'⟩, hx⟩]
    rw [Z.coordChange_self _ _ hx]
  have htriv : ∀ (i : ι) (p : Bundle.TotalSpace ℂ E) (hp : φ p.proj ∈ Z.baseSet i),
      W.localTriv i (toFun p) = (Z.localTriv i).pullback (Point.continuousMap f) p := by
    intro i p hp
    rw [W.localTriv_apply, Bundle.Trivialization.pullback_apply]
    refine Prod.ext ?_ ?_
    · rfl
    · have hx : φ p.proj ∈ Z.baseSet (W.indexAt p.proj) :=
        (hbase_mem _ _).mp (W.mem_baseSet_at p.proj)
      have hx' : φ p.proj ∈ Z.baseSet (Z.indexAt (φ p.proj)) := Z.mem_baseSet_at _
      have hlift : Bundle.Pullback.lift (Point.continuousMap f) p = ⟨φ p.proj, p.2⟩ := rfl
      rw [hlift, Z.localTriv_apply]
      dsimp [toFun]
      rw [hcoord (W.indexAt p.proj) i p.proj]
      exact Z.coordChange_comp (Z.indexAt (φ p.proj)) (W.indexAt p.proj) i (φ p.proj)
        ⟨⟨hx', hx⟩, hp⟩ _
  have hto : ContMDiff ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
      ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) ω toFun := by
    intro p₀
    let i := W.indexAt p₀.proj
    have : MemTrivializationAtlas (W.localTriv i) := ⟨⟨i, rfl⟩⟩
    have hsrc : toFun p₀ ∈ (W.localTriv i).source := by
      rw [W.mem_localTriv_source]
      exact W.mem_baseSet_at p₀.proj
    rw [(W.localTriv i).contMDiffAt_iff hsrc]
    refine ⟨?_, ?_⟩
    · simpa [toFun] using Bundle.contMDiffAt_proj (p := p₀) E
    · let j := Z.indexAt (φ p₀.proj)
      have : MemTrivializationAtlas (W.localTriv j) := ⟨⟨j, rfl⟩⟩
      have hi : p₀.proj ∈ W.baseSet i := W.mem_baseSet_at p₀.proj
      have hj : p₀.proj ∈ W.baseSet j :=
        (hbase_mem j p₀.proj).mpr (Z.mem_baseSet_at (φ p₀.proj))
      have heS : trivializationAt ℂ E p₀.proj =
          (Z.localTriv j).pullback (Point.continuousMap f) := rfl
      have hsnd : ContMDiffAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ) ω
          (fun p => ((trivializationAt ℂ E p₀.proj) p).2) p₀ := by
        have hid : ContMDiffAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
            ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) ω (id : Bundle.TotalSpace ℂ E → _) p₀ :=
          contMDiffAt_id
        have hsrcS : p₀ ∈ (trivializationAt ℂ E p₀.proj).source :=
          (trivializationAt ℂ E p₀.proj).mem_source.mpr
            (mem_baseSet_trivializationAt ℂ E p₀.proj)
        rw [(trivializationAt ℂ E p₀.proj).contMDiffAt_iff hsrcS] at hid
        exact hid.2
      have hproj : ContMDiffAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
          (fun p : Bundle.TotalSpace ℂ E => p.proj) p₀ :=
        Bundle.contMDiffAt_proj (p := p₀) E
      have hchg : ContMDiffAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ) ω
          (fun p => (W.localTriv j).coordChange (W.localTriv i) p.proj
            ((trivializationAt ℂ E p₀.proj) p).2) p₀ :=
        hproj.coordChange hsnd hj hi
      refine hchg.congr_of_eventuallyEq ?_
      have hnhds : W.baseSet i ∩ W.baseSet j ∈ nhds p₀.proj :=
        ((W.isOpen_baseSet i).inter (W.isOpen_baseSet j)).mem_nhds ⟨hi, hj⟩
      filter_upwards [((Bundle.contMDiff_proj (IB := 𝓘(ℂ, Fin d → ℂ)) (n := ω) E).continuous.continuousAt.preimage_mem_nhds
        hnhds)] with p hp
      have hpj : φ p.proj ∈ Z.baseSet j := (hbase_mem j p.proj).mp hp.2
      have htr := htriv j p hpj
      have hmem : (toFun p).proj ∈ (W.localTriv j).baseSet := by
        rw [show (toFun p).proj = p.proj from rfl, ← W.baseSet_at]
        exact hp.2
      calc (W.localTriv i (toFun p)).2
          = (W.localTriv j).coordChange (W.localTriv i) (toFun p).proj
              (W.localTriv j (toFun p)).2 :=
            (Bundle.Trivialization.coordChange_apply_snd (W.localTriv j) (W.localTriv i) hmem).symm
        _ = (W.localTriv j).coordChange (W.localTriv i) p.proj
              ((trivializationAt ℂ E p₀.proj) p).2 := by
            rw [show (toFun p).proj = p.proj from rfl, htr, heS]
  have hinv : ContMDiff ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
      ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) ω invFun := by
    intro q₀
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨?_, ?_⟩
    · simpa [invFun] using Bundle.contMDiffAt_proj (p := q₀) W.Fiber
    · let j := Z.indexAt (φ q₀.proj)
      have : MemTrivializationAtlas (W.localTriv j) := ⟨⟨j, rfl⟩⟩
      have hj : q₀.proj ∈ W.baseSet j :=
        (hbase_mem j q₀.proj).mpr (Z.mem_baseSet_at (φ q₀.proj))
      have hsrc : q₀ ∈ (W.localTriv j).source := by
        rw [W.mem_localTriv_source]
        exact hj
      have hchart : ContMDiffAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
          ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) ω (W.localTriv j) q₀ :=
        (W.localTriv j).contMDiffOn.contMDiffAt ((W.localTriv j).open_source.mem_nhds hsrc)
      have hsnd : ContMDiffAt ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) 𝓘(ℂ) ω
          (fun q => (W.localTriv j q).2) q₀ :=
        (contMDiffAt_snd (p := (W.localTriv j) q₀)).comp q₀ hchart
      have heS : trivializationAt ℂ E q₀.proj =
          (Z.localTriv j).pullback (Point.continuousMap f) := rfl
      refine hsnd.congr_of_eventuallyEq ?_
      have hnhds : W.baseSet j ∈ nhds q₀.proj := (W.isOpen_baseSet j).mem_nhds hj
      filter_upwards [W.continuous_proj.continuousAt.preimage_mem_nhds hnhds] with q hq
      have hqj : φ q.proj ∈ Z.baseSet j := (hbase_mem j q.proj).mp hq
      -- In chart `j`, the inverse puts back the coordinate that `W.localTriv j` reads.
      have hgoal :
          ((trivializationAt ℂ E q₀.proj) (invFun q)).2 = (W.localTriv j q).2 := by
        rw [heS, Bundle.Trivialization.pullback_apply, W.localTriv_apply]
        have hlift : Bundle.Pullback.lift (Point.continuousMap f) (invFun q) =
            ⟨φ q.proj, (invFun q).2⟩ := rfl
        rw [hlift, Z.localTriv_apply]
        dsimp [invFun]
        have hx : φ q.proj ∈ Z.baseSet (W.indexAt q.proj) :=
          (hbase_mem _ _).mp (W.mem_baseSet_at q.proj)
        have hx' : φ q.proj ∈ Z.baseSet (Z.indexAt (φ q.proj)) := Z.mem_baseSet_at _
        rw [Z.coordChange_comp (W.indexAt q.proj) (Z.indexAt (φ q.proj)) j (φ q.proj)
          ⟨⟨hx, hx'⟩, hqj⟩]
        rw [hcoord]
      exact hgoal
  let eDiff : Diffeomorph ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
      ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) (Bundle.TotalSpace ℂ E) (Bundle.TotalSpace ℂ W.Fiber) ω :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := hto
      contMDiff_invFun := hinv }
  have heDiff : ∀ p, eDiff p = toFun p := fun _ => rfl
  refine ExistsUnique.intro eDiff ?_ ?_
  · intro i p hp
    rw [heDiff]
    exact htriv i p hp
  · intro e' he'
    apply Diffeomorph.ext
    intro p
    let i := W.indexAt p.proj
    have hp : φ p.proj ∈ Z.baseSet i := (hbase_mem i p.proj).mp (W.mem_baseSet_at p.proj)
    have h1 := he' i p hp
    have h2 := htriv i p hp
    have hsrc₁ : e' p ∈ (W.localTriv i).source := by
      rw [W.mem_localTriv_source]
      have hfst : (e' p).proj = p.proj := by
        have hpair := congrArg Prod.fst h1
        simp only [W.localTriv_apply, Bundle.Trivialization.pullback_apply] at hpair
        exact hpair
      rw [hfst]
      exact W.mem_baseSet_at p.proj
    have hsrc₂ : toFun p ∈ (W.localTriv i).source := by
      rw [W.mem_localTriv_source]
      exact W.mem_baseSet_at p.proj
    calc e' p
        = (W.localTriv i).toOpenPartialHomeomorph.symm (W.localTriv i (e' p)) :=
          ((W.localTriv i).toOpenPartialHomeomorph.left_inv hsrc₁).symm
      _ = (W.localTriv i).toOpenPartialHomeomorph.symm (W.localTriv i (toFun p)) := by
          rw [h1.trans h2.symm]
      _ = toFun p := (W.localTriv i).toOpenPartialHomeomorph.left_inv hsrc₂
      _ = eDiff p := (heDiff p).symm

/-- The topological line-bundle core on `K`-points using the chosen local
trivializations of the invertible sheaf. -/
@[blueprint "def.general_analytic_line_bundle_of_invertible_sheaf"]
noncomputable def generalAnalyticLineBundle
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K))
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    @VectorBundleCore K (Point K Y) K _ _ _ Point.analyticTopology
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).I :=
  topologicalLineBundleOnPoints Y N.obj
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj)

end HodgeAtoms
