module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.marked_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projected_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_spine_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.master_degree
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map_point
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates.api
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_class_intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_coordinate_divisor_aux
import TauCeti.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist.api

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import HodgeAtoms.Nodes.def.iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates

public import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
public import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.projective_closure.diagProjActionMorphism

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.descent

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open AlgebraicGeometry.ComplexProjectiveSpace AlgebraicGeometry.ComplexPoint CategoryTheory.Limits
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Pn[" d "]" => Over.mk (ProjectiveSpace.toBase (Fin (d+1)) S)
local notation "Dc[" i "]" =>
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
local notation "UE[" π ", " i "]" =>
  (π).left ⁻¹ᵁ ((standardProjectiveComparison 1).inv ⁻¹ᵁ Dc[i])
attribute [local instance high] SubMulAction.mulAction
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A complex point of the punctured plane times `Y` maps to the class in the Seidel space of
its vector of chart values and its point of `Y`. -/
theorem sdcd_quotient_point {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (q : ComplexPoint (puncturedPlane ⊗ Y.over)) :
    ∃ v : SeidelVector,
      (∀ l, SeidelVarietyHelpers.ptEval q (SeidelVarietyHelpers.chartFun Y l) = v.val l) ∧
      q ≫ E.quotient = E.points (seidelMk k v (q ≫ snd puncturedPlane Y.over)) := by
  obtain ⟨_, _, _, _, ex⟩ := SeidelVarietyHelpers.exists_puncturePt
  obtain ⟨v, hv⟩ := ex (q ≫ fst _ _)
  refine ⟨v, fun l => ?_, ?_⟩
  · rw [SeidelVarietyHelpers.ptEval_chartFun]
    exact hv l
  · have h : lift (q ≫ fst puncturedPlane Y.over) (q ≫ snd puncturedPlane Y.over) = q :=
      CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.lift_fst _ _)
        (CartesianMonoidalCategory.lift_snd _ _)
    exact (congrArg (· ≫ E.quotient) h.symm).trans
      (E.quotient_points _ _ v
        (fun l => (hv l).symm.trans (SeidelVarietyHelpers.ptEval_coordP _ l).symm))

/-- A complex point of the punctured plane times `Y` lies in the locus where a chart function is
invertible exactly when the chart function does not vanish there. -/
theorem sdcd_mem_basicOpen_chartFun_iff {Y : SmoothProjectiveComplexVariety}
    (p : ComplexPoint (puncturedPlane ⊗ Y.over)) (j : Fin 2) :
    p.left (default : S) ∈
        (puncturedPlane ⊗ Y.over).left.basicOpen (SeidelVarietyHelpers.chartFun Y j) ↔
      SeidelVarietyHelpers.ptEval p (SeidelVarietyHelpers.chartFun Y j) ≠ 0 := by
  constructor
  · intro h hp0
    have hunit : IsUnit ((puncturedPlane ⊗ Y.over).left.presheaf.germ ⊤ _ trivial
        (SeidelVarietyHelpers.chartFun Y j)) :=
      ((puncturedPlane ⊗ Y.over).left.mem_basicOpen _ _ trivial).mp h
    have h1 : (p.left : S ⟶ (puncturedPlane ⊗ Y.over).left).appTop
        (SeidelVarietyHelpers.chartFun Y j) = 0 := by
      apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      exact (SeidelVarietyHelpers.ptEval_apply p _).symm.trans hp0
    have h0 : p.left.app ⊤ (SeidelVarietyHelpers.chartFun Y j) = 0 := h1
    have hstalk := Scheme.Hom.germ_stalkMap_apply p.left ⊤ (default : S) trivial
      (SeidelVarietyHelpers.chartFun Y j)
    rw [h0, map_zero] at hstalk
    exact (hunit.map (p.left.stalkMap (default : S)).hom).ne_zero hstalk
  · intro h
    exact SeidelVarietyHelpers.mem_basicOpen_of_ptEval_ne_zero p _ h (default)

/-- The point of the projective line with coordinates `w` lies in the `j`th standard chart exactly
when `w j` does not vanish. -/
theorem sdcd_vector_mem_chart_iff (w : Fin 2 → ℂ) (hw : w ≠ 0) (j : Fin 2) :
    (vectorToComplexPoint (n := 1) w hw).left (default : S) ∈
        (standardProjectiveComparison 1).inv ⁻¹ᵁ Dc[j] ↔ w j ≠ 0 := by
  rw [← sdcd_nonvanishingLocus_coordSection 1 j]
  exact sdcd_vector_mem_coord_iff w hw j

/-- The preimage of a standard chart of the line under the quotient map of the Seidel space is the
locus where the corresponding chart function is invertible. -/
theorem sdcd_quotient_preimage_chart {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y) (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over, Point.map π z =
      projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z))) (i : Fin 2) :
    E.quotient.left ⁻¹ᵁ UE[π, i] =
      (puncturedPlane ⊗ Y.over).left.basicOpen (SeidelVarietyHelpers.chartFun Y i) := by
  haveI : Smooth (puncturedPlane ⊗ Y.over).hom := by
    rw [← Over.w E.quotient]
    haveI : Smooth E.quotient.left := E.smooth
    haveI : Smooth E.variety.over.hom := E.variety.smooth
    infer_instance
  apply sdcd_opens_eq_of_complexPoints (Z := puncturedPlane ⊗ Y.over)
  intro q
  obtain ⟨v, hv, hq⟩ := sdcd_quotient_point E q
  have hbase : (q ≫ E.quotient) ≫ π = vectorToComplexPoint (n := 1) v.val v.property := by
    rw [hq]
    refine (hπ _).trans ?_
    rw [Homeomorph.symm_apply_apply, seidelProjection_mk]
    exact projectivizationToComplexPoint_mk v.val v.property
  rw [sdcd_mem_basicOpen_chartFun_iff, hv i,
    ← sdcd_vector_mem_chart_iff v.val v.property i, ← hbase]
  exact Iff.rfl

/-- On the preimage of a chart of the line in the punctured plane times `Y`, the coordinates of
the embedding rescaled by powers of the chart function define a morphism to projective space. -/
theorem sdcd_exists_quotient_chart_map {Y : SmoothProjectiveComplexVariety} (i : Fin 2)
    (V : (puncturedPlane ⊗ Y.over).left.Opens)
    (hV : V ≤ (puncturedPlane ⊗ Y.over).left.basicOpen (SeidelVarietyHelpers.chartFun Y i))
    (d : ℕ) (emb : Y.over ⟶ Pn[d]) (u : ComplexPoint Y.over → CoordinateSpace d)
    (hu : ∀ z, u z ≠ 0)
    (hemb : ∀ z, Point.map emb z = vectorToComplexPoint (n := d) (u z) (hu z))
    (m : Fin (d + 1) → ℤ) :
    ∃ Φ : openScheme (puncturedPlane ⊗ Y.over) V ⟶ Pn[d],
      ∀ (p : ComplexPoint (openScheme (puncturedPlane ⊗ Y.over) V)) (v : SeidelVector),
        (∀ l, SeidelVarietyHelpers.ptEval (p ≫ openInclusion (puncturedPlane ⊗ Y.over) V)
          (SeidelVarietyHelpers.chartFun Y l) = v.val l) →
        v.val i ≠ 0 →
        ∀ (w' : CoordinateSpace d) (hw' : w' ≠ 0),
          (∀ j, w' j = (v.val i)⁻¹ ^ m j *
            u ((p ≫ openInclusion (puncturedPlane ⊗ Y.over) V) ≫
              snd puncturedPlane Y.over) j) →
          p ≫ Φ = vectorToComplexPoint (n := d) w' hw' := by
  let Q : Over S := puncturedPlane ⊗ Y.over
  let ψ : Q.left ⟶ Y.scheme := (snd puncturedPlane Y.over).left
  let h : V.toScheme ⟶ ProjectiveSpace (Fin (d + 1)) S := V.ι ≫ ψ ≫ emb.left
  let vf : Γ(V.toScheme, ⊤) := V.ι.appTop (SeidelVarietyHelpers.chartFun Y i)
  have hvf : IsUnit vf :=
    SeidelVarietyHelpers.isUnit_appTop_of_mem V.ι (SeidelVarietyHelpers.chartFun Y i)
      (fun pt => hV pt.2)
  let M : InvertibleSheaf V.toScheme := (InvertibleSheaf.pullback h).obj (sdcdO1 d)
  let a : Fin (d + 1) → Γ(V.toScheme, ⊤)ˣ := fun j => hvf.unit⁻¹ ^ m j
  let σ : Fin (d + 1) → Γ(M.obj, ⊤) := fun j =>
    (a j : Γ(V.toScheme, ⊤)) •
      h.pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ h.preimage_top.ge (sdcdCoordSection d j)
  have hcoordgen : ⨆ j, (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) = ⊤ := by
    simp only [sdcd_nonvanishingLocus_coordSection]
    refine (Scheme.Hom.preimage_iSup _ _).symm.trans ?_
    refine (congrArg ((standardProjectiveComparison d).inv ⁻¹ᵁ ·) ?_).trans
      (Scheme.Hom.preimage_top _)
    apply Proj.iSup_basicOpen_X_eq_top
  have hσ : ⨆ j, M.obj.nonvanishingLocus (σ j) = ⊤ := by
    have e : ∀ j, M.obj.nonvanishingLocus (σ j) =
        h ⁻¹ᵁ (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) := by
      intro j
      refine (Scheme.Modules.nonvanishingLocus_smul _ _).trans ?_
      rw [Scheme.basicOpen_of_isUnit _ (a j).isUnit, top_inf_eq]
      refine (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE h h.preimage_top.ge
        (sdcdCoordSection d j)).trans ?_
      rw [top_inf_eq]
    rw [iSup_congr e, ← Scheme.Hom.preimage_iSup, hcoordgen, Scheme.Hom.preimage_top]
  let c : ℂ →+* Γ(V.toScheme, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (V.ι ≫ Q.hom).appTop).hom
  have hc : V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) = V.ι ≫ Q.hom := by
    show V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (V.ι ≫ Q.hom).appTop).hom)) = _
    change V.toScheme.toSpecΓ ≫ Spec.map
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (V.ι ≫ Q.hom).appTop) = _
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  have hover : (M.projectiveMap σ c hσ ≫ (standardProjectiveComparison d).hom) ≫
      ProjectiveSpace.toBase (Fin (d + 1)) S = V.ι ≫ Q.hom := by
    refine (Category.assoc _ _ _).trans ((congrArg _ (standardProjectiveComparison_hom_toBase d)).trans ?_)
    have h0 := M.projectiveMap_toSpecCoeff σ c hσ
    rw [Proj.toSpecCoeff_def] at h0
    exact h0.trans hc
  refine ⟨Over.homMk (M.projectiveMap σ c hσ ≫ (standardProjectiveComparison d).hom) hover,
    fun p v hv hvi w' hw' haw' => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y : ComplexPoint Y.over,
      y = (p ≫ openInclusion Q V) ≫ snd puncturedPlane Y.over := ⟨_, rfl⟩
  have hpw : (p.left : S ⟶ (openScheme Q V).left) ≫ h =
      vectorToProjectiveSpace (u y) (hu y) := by
    have h1 : y.left ≫ emb.left = vectorToProjectiveSpace (u y) (hu y) :=
      congrArg Over.Hom.left (hemb y)
    refine Eq.trans ?_ h1
    rw [hy]
    show p.left ≫ V.ι ≫ ψ ≫ emb.left = ((p.left ≫ V.ι) ≫ ψ) ≫ emb.left
    simp only [Category.assoc]
  let φ : Γ(V.toScheme, ⊤) →+* ℂ :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp
      (Scheme.Hom.appTop (p.left : S ⟶ V.toScheme)).hom
  have hφv : φ vf = v.val i := by
    have h1 := hv i
    rw [SeidelVarietyHelpers.ptEval_apply] at h1
    exact h1
  have haw : ∀ j, w' j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (Scheme.Hom.appTop p.left (a j : Γ(V.toScheme, ⊤))) * u y j := by
    intro j
    have h1 : φ (a j : Γ(V.toScheme, ⊤)) = (v.val i)⁻¹ ^ m j := by
      have h2 := congrArg Units.val (map_zpow (Units.map (φ : Γ(V.toScheme, ⊤) →* ℂ))
        hvf.unit⁻¹ (m j))
      refine (h2.trans (Units.val_zpow_eq_zpow_val _ _)).trans ?_
      rw [map_inv, Units.val_inv_eq_inv_val]
      exact congrArg (fun t : ℂ => t⁻¹ ^ m j) hφv
    rw [haw' j, ← hy]
    exact congrArg (· * u y j) h1.symm
  exact Over.OverMorphism.ext (sdcd_point_projectiveMap_smul (Z := openScheme Q V) h
    c hc a σ (fun _ => rfl) hσ p (u y) w' (hu y) hw' hpw haw)

/-- The rescaled coordinates of two representatives of the same point of the Seidel space define
the same point of projective space. -/
theorem sdcd_chart_value_invariant {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (d : ℕ) (u : ComplexPoint Y.over → CoordinateSpace d)
    (b : Fin (d + 1) → ℤ)
    (hact : ∀ (t : ℂˣ) z, ∃ a : ℂˣ, ∀ i,
      u (t • z) i = (a : ℂ) * ((t ^ b i : ℂˣ) : ℂ) * u z i)
    (n : ℤ) (m : Fin (d + 1) → ℤ) (hm : ∀ j, m j = k * (b j - n)) (i : Fin 2)
    (v1 v2 : SeidelVector) (a1 a2 : ComplexPoint Y.over)
    (h : seidelMk k v1 a1 = seidelMk k v2 a2) (w1 w2 : CoordinateSpace d)
    (hw1 : w1 ≠ 0) (hw2 : w2 ≠ 0)
    (e1 : ∀ j, w1 j = (v1.val i)⁻¹ ^ m j * u a1 j)
    (e2 : ∀ j, w2 j = (v2.val i)⁻¹ ^ m j * u a2 j) :
    vectorToComplexPoint (n := d) w1 hw1 = vectorToComplexPoint (n := d) w2 hw2 := by
  obtain ⟨t, ht1, ht2⟩ := (seidelMk_eq_seidelMk_iff k _).mp h
  obtain ⟨α, hα⟩ := hact (t ^ k) a2
  have ht0 : (t : ℂ) ≠ 0 := t.ne_zero
  have key : ∀ a b c e f : ℂ, a ≠ 0 → a⁻¹ * b * (c * (a * e) * f) = c * e * (b * f) := by
    intro a b c e f ha
    rw [show a⁻¹ * b * (c * (a * e) * f) = (a⁻¹ * a) * (c * e * (b * f)) by ring,
      inv_mul_cancel₀ ha, one_mul]
  have hprop : ∀ j, w1 j = ((α : ℂ) * (t : ℂ) ^ (k * n)) * w2 j := by
    intro j
    rw [e1 j, e2 j, ← ht2, hα j, ← ht1, seidelVector_smul_val]
    have h1 : (((t ^ k) ^ b j : ℂˣ) : ℂ) = (t : ℂ) ^ (m j) * (t : ℂ) ^ (k * n) := by
      rw [← zpow_mul, Units.val_zpow_eq_zpow_val, ← zpow_add₀ ht0]
      congr 1
      rw [hm]
      ring
    rw [h1, mul_inv, mul_zpow, inv_zpow (t : ℂ)]
    exact key _ _ _ _ _ (zpow_ne_zero _ ht0)
  obtain ⟨l, hl⟩ := exists_coordinate_ne_zero w1 hw1
  refine sdcd_vectorToComplexPoint_eq_of_forall_mul hw1 hw2 l hl (fun j => ?_)
  rw [hprop j, hprop l]
  ring

/-- Over each standard chart of the line, the coordinates of the embedding rescaled by powers of
the chart coordinate define a morphism from the Seidel space to projective space. -/
theorem sdcd_exists_chart_map {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y) (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over, Point.map π z =
      projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)))
    (i : Fin 2) (d : ℕ) (emb : Y.over ⟶ Pn[d]) (u : ComplexPoint Y.over → CoordinateSpace d)
    (hu : ∀ z, u z ≠ 0)
    (hemb : ∀ z, Point.map emb z = vectorToComplexPoint (n := d) (u z) (hu z))
    (b : Fin (d + 1) → ℤ)
    (hact : ∀ (t : ℂˣ) z, ∃ a : ℂˣ, ∀ i,
      u (t • z) i = (a : ℂ) * ((t ^ b i : ℂˣ) : ℂ) * u z i)
    (n : ℤ) (m : Fin (d + 1) → ℤ) (hm : ∀ j, m j = k * (b j - n)) :
    ∃ Φ : openScheme E.variety.over UE[π, i] ⟶ Pn[d],
      ∀ (z : ComplexPoint (openScheme E.variety.over UE[π, i])) (v : SeidelVector)
        (a : ComplexPoint Y.over),
        z ≫ openInclusion E.variety.over UE[π, i] = E.points (seidelMk k v a) →
        v.val i ≠ 0 ∧ ∀ (w' : CoordinateSpace d) (hw' : w' ≠ 0),
          (∀ j, w' j = (v.val i)⁻¹ ^ m j * u a j) →
          z ≫ Φ = vectorToComplexPoint (n := d) w' hw' := by
  haveI : Smooth E.quotient.left := E.smooth
  haveI : Surjective E.quotient.left := E.surjective
  haveI : Smooth E.variety.over.hom := E.variety.smooth
  haveI : IsNoetherian 𝔸(ULift.{0} (Fin 2); S) :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (𝔸(ULift.{0} (Fin 2); S) ↘ S)
  haveI : IsNoetherian puncturedPlaneOpen.toScheme :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_isOpenImmersion puncturedPlaneOpen.ι
  haveI : QuasiCompact puncturedPlaneOpen.ι := quasiCompact_of_noetherianSpace_source _
  haveI : QuasiCompact puncturedPlane.hom := by
    change QuasiCompact (puncturedPlaneOpen.ι ≫ (𝔸(ULift.{0} (Fin 2); S) ↘ S))
    infer_instance
  haveI : IsProjective Y.structureMap := Y.projective
  haveI : IsProper Y.over.hom := inferInstanceAs (IsProper Y.structureMap)
  haveI : QuasiCompact (puncturedPlane ⊗ Y.over).hom := by
    change QuasiCompact (Limits.pullback.fst puncturedPlane.hom Y.over.hom ≫ puncturedPlane.hom)
    infer_instance
  haveI : LocallyOfFiniteType (puncturedPlane ⊗ Y.over).hom := by
    rw [← Over.w E.quotient]
    infer_instance
  haveI : IsNoetherian (puncturedPlane ⊗ Y.over).left :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (puncturedPlane ⊗ Y.over).hom
  haveI : QuasiCompact E.quotient.left := quasiCompact_of_noetherianSpace_source _
  let V : (puncturedPlane ⊗ Y.over).left.Opens := E.quotient.left ⁻¹ᵁ UE[π, i]
  let q : openScheme (puncturedPlane ⊗ Y.over) V ⟶ openScheme E.variety.over UE[π, i] :=
    Over.homMk (E.quotient.left ∣_ UE[π, i]) (by
      show (E.quotient.left ∣_ UE[π, i]) ≫ (UE[π, i]).ι ≫ E.variety.over.hom =
        V.ι ≫ (puncturedPlane ⊗ Y.over).hom
      rw [morphismRestrict_ι_assoc, Over.w E.quotient])
  have hq : q ≫ openInclusion E.variety.over UE[π, i] =
      openInclusion (puncturedPlane ⊗ Y.over) V ≫ E.quotient :=
    Over.OverMorphism.ext (morphismRestrict_ι _ _)
  haveI : Smooth q.left := MorphismProperty.of_isPullback (P := @Smooth)
    (isPullback_morphismRestrict E.quotient.left _).flip E.smooth
  haveI : Surjective q.left := MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_morphismRestrict E.quotient.left _).flip E.surjective
  haveI : QuasiCompact q.left := MorphismProperty.of_isPullback (P := @QuasiCompact)
    (isPullback_morphismRestrict E.quotient.left _).flip ‹QuasiCompact E.quotient.left›
  obtain ⟨ΦQ, hΦQ⟩ := sdcd_exists_quotient_chart_map i V
    (sdcd_quotient_preimage_chart E π hπ i).le d emb u hu hemb m
  -- The value of the chart morphism of the cover in terms of any representative.
  have hkey : ∀ (p : ComplexPoint (openScheme (puncturedPlane ⊗ Y.over) V)) (v : SeidelVector)
      (a : ComplexPoint Y.over),
      (p ≫ q) ≫ openInclusion E.variety.over UE[π, i] = E.points (seidelMk k v a) →
      v.val i ≠ 0 ∧ ∀ (w' : CoordinateSpace d) (hw' : w' ≠ 0),
        (∀ j, w' j = (v.val i)⁻¹ ^ m j * u a j) →
        p ≫ ΦQ = vectorToComplexPoint (n := d) w' hw' := by
    intro p v a h
    obtain ⟨v', hv', hpq⟩ := sdcd_quotient_point E
      (p ≫ openInclusion (puncturedPlane ⊗ Y.over) V)
    have hmk : seidelMk k v' ((p ≫ openInclusion (puncturedPlane ⊗ Y.over) V) ≫
        snd puncturedPlane Y.over) = seidelMk k v a := by
      apply E.points.injective
      rw [← hpq, ← h, Category.assoc, Category.assoc, hq]
    have hv'i : v'.val i ≠ 0 := by
      rw [← hv' i]
      refine (sdcd_mem_basicOpen_chartFun_iff _ i).mp ?_
      rw [← sdcd_quotient_preimage_chart E π hπ i]
      exact (p.left (default : S)).2
    obtain ⟨t, ht1, -⟩ := (seidelMk_eq_seidelMk_iff k _).mp hmk
    have hvi : v.val i ≠ 0 := by
      intro h0
      apply hv'i
      rw [← ht1, seidelVector_smul_val, h0, mul_zero]
    refine ⟨hvi, fun w' hw' haw' => ?_⟩
    obtain ⟨w'', hw''⟩ : ∃ w'' : CoordinateSpace d, ∀ j, w'' j = (v'.val i)⁻¹ ^ m j *
        u ((p ≫ openInclusion (puncturedPlane ⊗ Y.over) V) ≫ snd puncturedPlane Y.over) j :=
      ⟨fun j => (v'.val i)⁻¹ ^ m j *
        u ((p ≫ openInclusion (puncturedPlane ⊗ Y.over) V) ≫ snd puncturedPlane Y.over) j,
        fun _ => rfl⟩
    have hne : w'' ≠ 0 := by
      obtain ⟨l, hl⟩ := exists_coordinate_ne_zero _ (hu ((p ≫ openInclusion
        (puncturedPlane ⊗ Y.over) V) ≫ snd puncturedPlane Y.over))
      intro h0
      have h1 : w'' l = 0 := congrFun h0 l
      rw [hw''] at h1
      exact mul_ne_zero (zpow_ne_zero (m l) (inv_ne_zero hv'i)) hl h1
    rw [hΦQ p v' hv' hv'i w'' hne hw'']
    exact sdcd_chart_value_invariant d u b hact n m hm i _ _ _ _ hmk w'' w' hne hw' hw'' haw'
  have hrep : ∀ y : ComplexPoint (openScheme E.variety.over UE[π, i]),
      ∃ p : ComplexPoint (openScheme (puncturedPlane ⊗ Y.over) V), Point.map q p = y :=
    fun y => exists_complexPoint_lift_of_surjective q y
  have hconst : ∀ p p' : ComplexPoint (openScheme (puncturedPlane ⊗ Y.over) V),
      Point.map q p = Point.map q p' → Point.map ΦQ p = Point.map ΦQ p' := by
    intro p p' hpp
    obtain ⟨v, hv⟩ : ∃ (x : SeidelVector × ComplexPoint Y.over),
        (p ≫ q) ≫ openInclusion E.variety.over UE[π, i] = E.points (seidelMk k x.1 x.2) := by
      obtain ⟨x, hx⟩ := Quotient.exists_rep
        (E.points.symm ((p ≫ q) ≫ openInclusion E.variety.over UE[π, i]))
      exact ⟨x, (E.points.apply_symm_apply _).symm.trans (congrArg E.points hx.symm)⟩
    have hv' : (p' ≫ q) ≫ openInclusion E.variety.over UE[π, i] =
        E.points (seidelMk k v.1 v.2) :=
      (congrArg (· ≫ openInclusion E.variety.over UE[π, i]) hpp.symm).trans hv
    obtain ⟨hvi, h1⟩ := hkey p v.1 v.2 hv
    obtain ⟨-, h2⟩ := hkey p' v.1 v.2 hv'
    obtain ⟨w, hw⟩ : ∃ w : CoordinateSpace d, ∀ j, w j = (v.1.val i)⁻¹ ^ m j * u v.2 j :=
      ⟨fun j => (v.1.val i)⁻¹ ^ m j * u v.2 j, fun _ => rfl⟩
    have hne : w ≠ 0 := by
      obtain ⟨l, hl⟩ := exists_coordinate_ne_zero _ (hu v.2)
      intro h0
      have h3 : w l = 0 := congrFun h0 l
      rw [hw] at h3
      exact mul_ne_zero (zpow_ne_zero (m l) (inv_ne_zero hvi)) hl h3
    exact (h1 w hne hw).trans (h2 w hne hw).symm
  haveI : Smooth (openScheme E.variety.over UE[π, i]).hom :=
    inferInstanceAs (Smooth ((UE[π, i]).ι ≫ E.variety.over.hom))
  haveI : IsProper (Pn[d]).hom := ProjectiveSpace.toBaseProper _ _
  obtain ⟨Φ, hΦ, -⟩ := exists_descent_of_smooth_complexPoints q ΦQ
    (fun y => Point.map ΦQ (Classical.choose (hrep y))) (fun x =>
      hconst _ _ (Classical.choose_spec (hrep (Point.map q x))).symm)
  refine ⟨Φ, fun z v a hz => ?_⟩
  obtain ⟨p, hp⟩ := hrep z
  have hp' : p ≫ q = z := hp
  obtain ⟨hvi, h1⟩ := hkey p v a (by rw [hp']; exact hz)
  refine ⟨hvi, fun w' hw' haw' => ?_⟩
  rw [← hp', Category.assoc, hΦ]
  exact h1 w' hw' haw'

end HodgeAtoms
