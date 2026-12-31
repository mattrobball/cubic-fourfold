module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Local.LocalHomology
public import HodgeAtoms.Nodes.def.relative_homology_tau_ceti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.standard_complex_orientation_sign
public import TauCeti.Topology.VectorBundle.EulerClass
public import Mathlib.Topology.VectorBundle.Basic
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.standard_complex_orientation_sign.api
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular
open AlgebraicGeometry.ComplexPoint

namespace HodgeAtoms

/-- A continuous section of a complex line bundle core on `X(ℂ)`, nonzero outside `i(V(ℂ))`,
whose fiber coordinate in the local chart at `b = j(q(z))` has a simple complex zero along the
normal slice at `z`, sends the positive rational normal class `ν` to the standard complex local
class in the fiber over `b`. -/
@[blueprint "section_normal_image_of_simple_zero"]
theorem section_normal_image_of_simple_zero
    (k : ℕ) (X V U Z : Over (Spec ↧ℂ))
    (i : V ⟶ X) (j : U ⟶ X) (q : Z ⟶ U) [IsClosedImmersion q.left]
    [SmoothOfRelativeDimension (k + 1) U.hom] [SmoothOfRelativeDimension k Z.hom]
    (z : ComplexPoint Z)
    (hpreimage : ∀ x : ComplexPoint U,
      Point.map j x ∈ Set.range (Point.map i) ↔ x ∈ Set.range (Point.map q))
    {ι : Type*} (L : VectorBundleCore ℂ (ComplexPoint X) ℂ ι)
    (s : ∀ x, L.Fiber x) (hs : Continuous fun x => Bundle.TotalSpace.mk' ℂ x (s x))
    (hS : ∀ x ∉ Set.range (Point.map i), s x ≠ 0)
    (hsimple :
      let b := Point.map j (Point.map q z)
      let α := L.indexAt b
      let e := smoothClosedSupportRestrictionChart U Z q k (k + 1) z ⊤
      let g : ℂ → ℂ := fun u =>
        (L.localTriv α ⟨Point.map j (e.symm (localChart Z k z z, fun _ => u)),
          s (Point.map j (e.symm (localChart Z k z z, fun _ => u)))⟩).2
      g 0 = 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt g c 0) :
    let P := TopPair.ofSubset (X := TopCat.of (ComplexPoint X)) (Set.range (Point.map i))ᶜ
    let W := smoothClosedSupportNeighborhood U Z q k (k + 1) z ⊤ (by trivial)
    let Q := smoothClosedSupportNeighborhoodPair U Z q k (k + 1) z ⊤ (by trivial)
    let f : Q ⟶ P := TopPair.ofSubsetMap
      (TopCat.ofHom ((Point.continuousMap j).comp (ContinuousMap.subtypeVal (W : Set _))))
      (B := {x : W | x.1 ∉ Set.range (Point.map q)})
      (B' := (Set.range (Point.map i))ᶜ)
      (fun x hx hi => hx ((hpreimage x.1).mp hi))
    let A := ModuleCat.of ℚ ℚ
    let ν := (relativeHomologyTauCetiIso ℚ Q 2).hom
      (show RelativeHomology ℚ Q 2 from
        (show 2 * (k + 1 - k) = 2 by omega) ▸
          smoothClosedSupportNormalClass U Z q k (k + 1) z ⊤ (by trivial))
    let b := Point.map j (Point.map q z)
    let σ : P ⟶ TauCeti.thomPair ℂ L.Fiber := TauCeti.thomPairMapOfNeZero ⟨_, hs⟩ hS
    (TopPair.singularHomologyMap (f ≫ σ) A 2).hom ν =
      (TopPair.singularHomologyMap
        (puncturedOneToComplexPair ℂ ≫ TauCeti.fiberThomPairMap ℂ L.Fiber b) A 2).hom
        ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ 1) 2).hom
          (standardComplexLocalClass ℚ 1)) := by
  intro P W Q f A ν b σ
  let α := L.indexAt b
  let e := smoothClosedSupportRestrictionChart U Z q k (k + 1) z ⊤
  let g : ℂ → ℂ := fun u =>
    (L.localTriv α ⟨Point.map j (e.symm (localChart Z k z z, fun _ => u)),
      s (Point.map j (e.symm (localChart Z k z z, fun _ => u)))⟩).2
  obtain ⟨hg0, c, hc, hgderiv⟩ := hsimple
  -- Step 1: Express `ν` as the image of `standardComplexLocalClass ℚ 1` under the normal slice map.
  let castPair : ∀ {m : ℕ}, m = 1 → (puncturedPair ℂ 1 ⟶ puncturedPair ℂ m) := fun {m} hm =>
    TopPair.ofHom
      (TopCat.ofHom ⟨fun v _ => v 0, continuous_pi fun _ => continuous_apply 0⟩)
      (TopCat.ofHom ⟨fun v => ⟨fun _ => v.1 0, fun h0 => v.2 (by
        ext idx
        fin_cases idx
        exact congrFun h0 ⟨0, by omega⟩)⟩,
        Continuous.subtype_mk (continuous_pi fun _ =>
          (continuous_apply (0 : Fin 1)).comp (continuous_subtypeVal : Continuous (fun v : {v : Fin 1 → ℂ | v ≠ 0} => v.1))) _⟩)
      (by ext v; rfl)
  have hcast_class : ∀ {m : ℕ} (hm : m = 1) (R : TopPair.{0}) (φ : puncturedPair ℂ m ⟶ R),
      ((show 2 * m = 2 by omega) ▸
        relativeHomologyMap ℚ (2 * m) φ (standardComplexLocalClass ℚ m) : RelativeHomology ℚ R 2) =
      relativeHomologyMap ℚ 2 (castPair hm ≫ φ) (standardComplexLocalClass ℚ 1) := by
    intro m hm R φ
    subst hm
    have hid : castPair rfl = 𝟙 (puncturedPair ℂ 1) := by
      apply MorphismProperty.Arrow.Hom.ext
      · ext v; apply Subtype.ext; funext idx; fin_cases idx; rfl
      · ext v; funext idx; fin_cases idx; rfl
    rw [hid, Category.id_comp]
  let φRaw : puncturedPair ℂ (k + 1 - k) ⟶ Q :=
    normalSliceSection (Fin k → ℂ) (k + 1 - k) ≫
      (smoothClosedSupportNeighborhoodPairIso U Z q k (k + 1) z ⊤ (by trivial)).hom
  have hnorm_eq : smoothClosedSupportNormalClass U Z q k (k + 1) z ⊤ (by trivial) =
      relativeHomologyMap ℚ (2 * (k + 1 - k)) φRaw (standardComplexLocalClass ℚ (k + 1 - k)) := by
    change relativeHomologyMap ℚ (2 * (k + 1 - k))
        (smoothClosedSupportNeighborhoodPairIso U Z q k (k + 1) z ⊤ (by trivial)).hom
        (relativeHomologyMap ℚ (2 * (k + 1 - k)) (normalSliceSection (Fin k → ℂ) (k + 1 - k))
          (standardComplexLocalClass ℚ (k + 1 - k))) = _
    rw [← LinearMap.comp_apply, ← relativeHomologyMap_comp]
  let φ : puncturedPair ℂ 1 ⟶ Q := castPair (show k + 1 - k = 1 by omega) ≫ φRaw
  have hν_eq : ν = (TopPair.singularHomologyMap φ A 2).hom
      ((relativeHomologyTauCetiIso ℚ (puncturedPair ℂ 1) 2).hom
        (standardComplexLocalClass ℚ 1)) := by
    dsimp only [ν]
    rw [hnorm_eq, hcast_class (show k + 1 - k = 1 by omega) Q φRaw]
    exact ConcreteCategory.congr_hom (relativeHomologyTauCetiIso_naturality ℚ φ 2)
      (standardComplexLocalClass ℚ 1)
  rw [hν_eq, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← TopPair.singularHomologyMap_comp]
  -- Now it suffices to show `φ ≫ f ≫ σ` and `puncturedOneToComplexPair ℂ ≫ fiberThomPairMap`
  -- are homotopic as morphisms `puncturedPair ℂ 1 ⟶ TauCeti.thomPair ℂ L.Fiber`.
  suffices hhom :
      TopPair.singularHomologyMap (φ ≫ f ≫ σ) A 2 =
        TopPair.singularHomologyMap
          (puncturedOneToComplexPair ℂ ≫ TauCeti.fiberThomPairMap ℂ L.Fiber b) A 2 by
    exact ConcreteCategory.congr_hom hhom _
  -- Step 2: Explicit formula for `(φ ≫ f).fst v`.
  let φf : (Fin 1 → ℂ) → ComplexPoint X := fun v => (TopPair.Hom.fst (φ ≫ f)) v
  have hφf_cont : Continuous φf := (TopPair.Hom.fst (φ ≫ f)).hom.continuous
  let r : ℝ := flattenedSupportRadius (Fin k → ℂ) (k + 1 - k) e (Point.map q z)
    (smoothClosedSupportRestrictionChart_mem_source U Z q k (k + 1) z ⊤ (by trivial))
  have hr_pos : 0 < r := flattenedSupportRadius_pos (Fin k → ℂ) (k + 1 - k) e (Point.map q z)
    (smoothClosedSupportRestrictionChart_mem_source U Z q k (k + 1) z ⊤ (by trivial))
  have hφf_fst : ∀ v : Fin 1 → ℂ,
      φf v = Point.map j (e.symm (localChart Z k z z,
          fun _ => ((r * (Real.sqrt (1 + ‖v 0‖ ^ 2))⁻¹ : ℝ) : ℂ) * v 0)) := by
    intro v
    have hstep : φf v = Point.map j (flattenedSupportHomeomorph (Fin k → ℂ) (k + 1 - k) e (Point.map q z)
        (smoothClosedSupportRestrictionChart_mem_source U Z q k (k + 1) z ⊤ (by trivial))
        (0, fun _ => v 0) : ComplexPoint U) :=
      TopPair.ofSubsetMap_fst_apply
        (TopCat.ofHom ((Point.continuousMap j).comp (ContinuousMap.subtypeVal ↑W)))
        (fun x hx => by
          intro hi
          exact hx ((hpreimage x.1).mp hi))
        ((TopPair.Hom.fst φ) v)
    rw [hstep]
    change Point.map j (e.symm (OpenPartialHomeomorph.univBall (e (Point.map q z)) r
      (0, fun _ => v 0))) = _
    congr 1
    congr 1
    rw [OpenPartialHomeomorph.univBall, dite_eq_left hr_pos]
    have he0 : e (Point.map q z) = (localChart Z k z z, 0) :=
      smoothClosedSupportRestrictionChart_center U Z q k (k + 1) z ⊤
    rw [he0]
    change r • ((Real.sqrt (1 + ‖((0 : Fin k → ℂ), (fun _ : Fin (k + 1 - k) => v 0))‖ ^ 2))⁻¹ •
      ((0 : Fin k → ℂ), (fun _ : Fin (k + 1 - k) => v 0))) + (localChart Z k z z, (0 : Fin (k + 1 - k) → ℂ)) = _
    have hnorm : ‖((0 : Fin k → ℂ), (fun _ : Fin (k + 1 - k) => v 0))‖ = ‖v 0‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Pi.norm_def]
      have hne : (Finset.univ : Finset (Fin (k + 1 - k))).Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      simp [Finset.sup_const hne]
    rw [hnorm]
    ext
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, add_zero, Pi.smul_apply, Complex.real_smul]
      push_cast
      ring
  -- Step 3: Choose `δ > 0` small enough for both chart membership and linear approximation.
  have hbase_nhds : ∀ᶠ v : Fin 1 → ℂ in nhds 0, φf v ∈ L.baseSet α := by
    have h0 : φf 0 = b := by
      rw [hφf_fst 0]
      simp only [Pi.zero_apply, mul_zero]
      have he0 : e (Point.map q z) = (localChart Z k z z, 0) :=
        smoothClosedSupportRestrictionChart_center U Z q k (k + 1) z ⊤
      change Point.map j (e.symm (localChart Z k z z, 0)) = Point.map j (Point.map q z)
      rw [← he0, e.left_inv (smoothClosedSupportRestrictionChart_mem_source U Z q k (k + 1) z ⊤ (by trivial))]
    exact hφf_cont.continuousAt ((L.isOpen_baseSet α).mem_nhds (h0.symm ▸ L.mem_baseSet_at b))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_base⟩ := Metric.mem_nhds_iff.mp hbase_nhds
  -- Linear approximation: for small `u ≠ 0`, `‖g u - c * u‖ < ‖c * u‖`.
  have hlin_nhds : ∀ᶠ u : ℂ in nhds 0, ‖g u - c * u‖ ≤ (‖c‖ / 2) * ‖u‖ := by
    have ho := hgderiv.isLittleO
    have hpos : 0 < ‖c‖ / 2 := half_pos (norm_pos_iff.mpr hc)
    filter_upwards [ho.bound hpos] with u hu
    simpa only [hg0, sub_zero, smul_eq_mul, mul_comm u c] using hu
  obtain ⟨R₀, hR₀_pos, hR₀_lin⟩ := Metric.mem_nhds_iff.mp hlin_nhds
  let δ : ℝ := min δ₁ (R₀ / (2 * r))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (div_pos hR₀_pos (by positivity))
  -- Step 4: Radial compression `ρ : puncturedPair ℂ 1 ⟶ puncturedPair ℂ 1` with `‖ρ v‖ < δ`,
  -- homotopic to `𝟙 (puncturedPair ℂ 1)`.
  let scale : (Fin 1 → ℂ) → ℝ := fun v => δ * (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹
  have hscale_pos : ∀ v, 0 < scale v := fun v => by positivity
  have hscale_cont : Continuous scale := by
    refine continuous_const.mul (Continuous.inv₀ ?_ fun v => by positivity)
    exact Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))
  let ρ : puncturedPair ℂ 1 ⟶ puncturedPair ℂ 1 :=
    TopPair.ofHom
      (TopCat.ofHom ⟨fun v => scale v • v, hscale_cont.smul continuous_id⟩)
      (TopCat.ofHom ⟨fun v => ⟨scale v.1 • v.1,
        smul_ne_zero (hscale_pos v.1).ne' v.2⟩, by
          refine Continuous.subtype_mk ?_ _
          exact (hscale_cont.comp continuous_subtypeVal).smul continuous_subtypeVal⟩)
      (by ext v; rfl)
  have hρ_norm : ∀ v : Fin 1 → ℂ, ‖scale v • v‖ < δ := by
    intro v
    rw [norm_smul, Real.norm_of_nonneg (hscale_pos v).le]
    have hlt : ‖v‖ < Real.sqrt (1 + ‖v‖ ^ 2) :=
      calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
        _ < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_one_add _)
    calc δ * (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ * ‖v‖
        = δ * (‖v‖ / Real.sqrt (1 + ‖v‖ ^ 2)) := by ring
      _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hlt) hδ_pos
      _ = δ := mul_one δ
  have hH0 : TopPair.Homotopy ρ (𝟙 (puncturedPair ℂ 1)) :=
    { fst :=
        { toFun := fun (tv : unitInterval × (Fin 1 → ℂ)) =>
            ((1 - (tv.1 : ℝ)) * scale tv.2 + (tv.1 : ℝ)) • tv.2
          continuous_toFun := by
            have h1 : Continuous (fun tv : unitInterval × (Fin 1 → ℂ) => (tv.1 : ℝ)) :=
              continuous_subtypeVal.comp continuous_fst
            have h2 : Continuous (fun tv : unitInterval × (Fin 1 → ℂ) => scale tv.2) :=
              hscale_cont.comp continuous_snd
            exact (((continuous_const.sub h1).mul h2).add h1).smul continuous_snd
          map_zero_left := fun (v : Fin 1 → ℂ) => by
            change ((1 - (0 : ℝ)) * scale v + (0 : ℝ)) • v = scale v • v
            simp
          map_one_left := fun (v : Fin 1 → ℂ) => by
            change ((1 - (1 : ℝ)) * scale v + (1 : ℝ)) • v = v
            simp }
      snd :=
        { toFun := fun (tv : unitInterval × {v : Fin 1 → ℂ | v ≠ 0}) =>
            ⟨((1 - (tv.1 : ℝ)) * scale tv.2.1 + (tv.1 : ℝ)) • tv.2.1, by
              have hpos : 0 < (1 - (tv.1 : ℝ)) * scale tv.2.1 + (tv.1 : ℝ) := by
                rcases eq_or_lt_of_le tv.1.2.1 with h0 | hpos_t
                · rw [← h0]; simp [hscale_pos]
                · linarith [mul_nonneg (sub_nonneg.mpr tv.1.2.2) (hscale_pos tv.2.1).le]
              exact smul_ne_zero hpos.ne' tv.2.2⟩
          continuous_toFun := by
            refine Continuous.subtype_mk ?_ _
            have h1 : Continuous (fun tv : unitInterval × {v : Fin 1 → ℂ | v ≠ 0} => (tv.1 : ℝ)) :=
              continuous_subtypeVal.comp continuous_fst
            have h2 : Continuous (fun tv : unitInterval × {v : Fin 1 → ℂ | v ≠ 0} => scale tv.2.1) :=
              hscale_cont.comp (continuous_subtypeVal.comp continuous_snd)
            exact (((continuous_const.sub h1).mul h2).add h1).smul
              (continuous_subtypeVal.comp continuous_snd)
          map_zero_left := fun (v : {v : Fin 1 → ℂ | v ≠ 0}) => by
            apply Subtype.ext
            change ((1 - (0 : ℝ)) * scale v.1 + (0 : ℝ)) • v.1 = scale v.1 • v.1
            simp
          map_one_left := fun (v : {v : Fin 1 → ℂ | v ≠ 0}) => by
            apply Subtype.ext
            change ((1 - (1 : ℝ)) * scale v.1 + (1 : ℝ)) • v.1 = v.1
            simp }
      w := by ext x; rfl }
  have hstep0 : TopPair.singularHomologyMap (φ ≫ f ≫ σ) A 2 =
      TopPair.singularHomologyMap (ρ ≫ φ ≫ f ≫ σ) A 2 := by
    have hcomp := ((TopPair.Homotopy.refl (φ ≫ f ≫ σ)).comp hH0).symm
    have h := hcomp.congr_singularHomologyMap A 2
    simpa only [Category.id_comp] using h
  rw [hstep0]
  -- Step 5: Compute `u(v)` for `ρ v`, and check `|u(v)| < R₀` and base points in `L.baseSet α`.
  let lam : (Fin 1 → ℂ) → ℝ := fun v =>
    r * (Real.sqrt (1 + ‖(scale v • v) 0‖ ^ 2))⁻¹ * scale v
  have hlam_pos : ∀ v, 0 < lam v := fun v => by positivity
  have hlam_cont : Continuous lam := by
    refine (continuous_const.mul (Continuous.inv₀ ?_ fun v => by positivity)).mul hscale_cont
    have h0 : Continuous (fun v : Fin 1 → ℂ => (scale v • v) 0) :=
      (continuous_apply 0).comp (hscale_cont.smul continuous_id)
    exact Real.continuous_sqrt.comp (continuous_const.add (h0.norm.pow 2))
  let uf : (Fin 1 → ℂ) → ℂ := fun v => ((lam v : ℝ) : ℂ) * v 0
  have huf_cont : Continuous uf :=
    (Complex.continuous_ofReal.comp hlam_cont).mul (continuous_apply 0)
  have huf_norm : ∀ v : Fin 1 → ℂ, ‖uf v‖ < R₀ := by
    intro v
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hlam_pos v).le]
    have h1 : (Real.sqrt (1 + ‖(scale v • v) 0‖ ^ 2))⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖(scale v • v) 0‖])
    have h2 : scale v * ‖v 0‖ < δ := by
      have hle : ‖v 0‖ ≤ ‖v‖ := norm_le_pi_norm v 0
      calc scale v * ‖v 0‖ ≤ scale v * ‖v‖ := mul_le_mul_of_nonneg_left hle (hscale_pos v).le
        _ = ‖scale v • v‖ := by rw [norm_smul, Real.norm_of_nonneg (hscale_pos v).le]
        _ < δ := hρ_norm v
    have hδ_le : δ ≤ R₀ / (2 * r) := min_le_right _ _
    calc lam v * ‖v 0‖ = r * (Real.sqrt (1 + ‖(scale v • v) 0‖ ^ 2))⁻¹ * (scale v * ‖v 0‖) := by ring
      _ ≤ r * 1 * (scale v * ‖v 0‖) := by
          gcongr
      _ = r * (scale v * ‖v 0‖) := by ring
      _ < r * δ := mul_lt_mul_of_pos_left h2 hr_pos
      _ ≤ r * (R₀ / (2 * r)) := mul_le_mul_of_nonneg_left hδ_le hr_pos.le
      _ = R₀ / 2 := by field_simp [hr_pos.ne']
      _ < R₀ := half_lt_self hR₀_pos
  have hbase_tau : ∀ (τ : unitInterval) (v : Fin 1 → ℂ),
      φf ((1 - (τ : ℝ)) • (scale v • v)) ∈ L.baseSet α := by
    intro τ v
    apply hδ₁_base
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr τ.2.2)]
    calc (1 - (τ : ℝ)) * ‖scale v • v‖ ≤ 1 * ‖scale v • v‖ :=
          mul_le_mul_of_nonneg_right (by linarith [τ.2.1]) (norm_nonneg _)
      _ = ‖scale v • v‖ := one_mul _
      _ < δ := hρ_norm v
      _ ≤ δ₁ := min_le_left _ _
  have hbase_ρ : ∀ v : Fin 1 → ℂ, φf (scale v • v) ∈ L.baseSet α := by
    intro v
    have h := hbase_tau 0 v
    simpa only [Set.Icc.coe_zero, sub_zero, one_smul] using h
  have huf_eq : ∀ v : Fin 1 → ℂ,
      φf (scale v • v) = Point.map j (e.symm (localChart Z k z z, fun _ => uf v)) := by
    intro v
    rw [hφf_fst (scale v • v)]
    congr 1; congr 1; congr 1; ext _
    simp only [uf, lam, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  have hg_uf_eq : ∀ v : Fin 1 → ℂ,
      g (uf v) = (L.localTriv α ⟨φf (scale v • v), s (φf (scale v • v))⟩).2 := by
    intro v
    simp only [g]
    rw [← huf_eq v]
  have hg_uf_cont : Continuous (fun v : Fin 1 → ℂ => g (uf v)) := by
    have hpair : Continuous (fun v : Fin 1 → ℂ =>
        Bundle.TotalSpace.mk' ℂ (φf (scale v • v)) (s (φf (scale v • v)))) :=
      hs.comp (hφf_cont.comp (hscale_cont.smul continuous_id))
    have htriv : Continuous (fun v : Fin 1 → ℂ =>
        (L.localTriv α ⟨φf (scale v • v), s (φf (scale v • v))⟩).2) := by
      rw [continuous_iff_continuousAt]
      intro v
      have hsrc : Bundle.TotalSpace.mk' ℂ (φf (scale v • v)) (s (φf (scale v • v))) ∈
          (L.localTriv α).source :=
        (L.mem_localTriv_source α _).mpr (hbase_ρ v)
      have hpair_at : ContinuousAt
          (fun w : Fin 1 → ℂ => Bundle.TotalSpace.mk' ℂ (φf (scale w • w)) (s (φf (scale w • w)))) v :=
        hpair.continuousAt
      exact ContinuousAt.comp
        (g := fun p : Bundle.TotalSpace ℂ L.Fiber => (L.localTriv α p).2)
        (continuousAt_snd.comp ((L.localTriv α).continuousAt hsrc)) hpair_at
    exact htriv.congr (fun v => (hg_uf_eq v).symm)
  have hg_uf_ne : ∀ v : Fin 1 → ℂ, v ≠ 0 → g (uf v) ≠ 0 := by
    intro v hv
    rw [hg_uf_eq v]
    have hv' : scale v • v ≠ 0 := smul_ne_zero (hscale_pos v).ne' hv
    have hnot : φf (scale v • v) ∉ Set.range (Point.map i) := by
      have hw := ConcreteCategory.congr_hom (φ ≫ f).w ⟨scale v • v, hv'⟩
      change ((TopPair.Hom.snd (φ ≫ f)) ⟨scale v • v, hv'⟩).1 = φf (scale v • v) at hw
      rw [← hw]
      exact ((TopPair.Hom.snd (φ ≫ f)) ⟨scale v • v, hv'⟩).2
    have hsne : s (φf (scale v • v)) ≠ 0 := hS _ hnot
    intro h0
    apply hsne
    have hsrc : Bundle.TotalSpace.mk' ℂ (φf (scale v • v)) (s (φf (scale v • v))) ∈
        (L.localTriv α).source :=
      (L.mem_localTriv_source α _).mpr (hbase_ρ v)
    have hsrc0 : Bundle.TotalSpace.mk' ℂ (φf (scale v • v)) (0 : L.Fiber (φf (scale v • v))) ∈
        (L.localTriv α).source :=
      (L.mem_localTriv_source α _).mpr (hbase_ρ v)
    have heq : (L.localTriv α) ⟨φf (scale v • v), s (φf (scale v • v))⟩ =
        (L.localTriv α) ⟨φf (scale v • v), (0 : L.Fiber (φf (scale v • v)))⟩ := by
      refine Prod.ext rfl ?_
      rw [h0, L.localTriv_apply]
      dsimp only
      exact (map_zero (L.coordChange (L.indexAt (φf (scale v • v))) α (φf (scale v • v)))).symm
    exact congrArg Bundle.TotalSpace.snd ((L.localTriv α).toOpenPartialHomeomorph.injOn hsrc hsrc0 heq)
  -- Step 6: Homotopy 1: Contract base to `b` inside chart `α`, keeping fiber coordinate `g(u(v))`.
  let ψ₁ : puncturedPair ℂ 1 ⟶ TauCeti.thomPair ℂ L.Fiber :=
    TopPair.ofSubsetMap
      (TopCat.ofHom ⟨fun v => Bundle.TotalSpace.mk b (g (uf v) : L.Fiber b),
        (FiberBundle.continuous_totalSpaceMk ℂ L.Fiber b).comp (by exact hg_uf_cont)⟩)
      (fun v hv => TauCeti.mem_zeroSectionCompl.mpr (hg_uf_ne v hv))
  have hH1 : TopPair.Homotopy (ρ ≫ φ ≫ f ≫ σ) ψ₁ := by
    let baseH : unitInterval × (Fin 1 → ℂ) → ComplexPoint X := fun tv =>
      φf ((1 - (tv.1 : ℝ)) • (scale tv.2 • tv.2))
    have hbaseH_cont : Continuous baseH := by
      have h1 : Continuous (fun tv : unitInterval × (Fin 1 → ℂ) => (1 - (tv.1 : ℝ))) :=
        continuous_const.sub (continuous_subtypeVal.comp continuous_fst)
      have h2 : Continuous (fun tv : unitInterval × (Fin 1 → ℂ) => scale tv.2 • tv.2) :=
        (hscale_cont.comp continuous_snd).smul continuous_snd
      exact hφf_cont.comp (h1.smul h2)
    let totH : unitInterval × (Fin 1 → ℂ) → Bundle.TotalSpace ℂ L.Fiber := fun tv =>
      (L.localTriv α).toOpenPartialHomeomorph.symm (baseH tv, g (uf tv.2))
    have htotH_cont : Continuous totH := by
      rw [continuous_iff_continuousAt]
      intro tv
      have hmem : (baseH tv, g (uf tv.2)) ∈ (L.localTriv α).target := by
        rw [Bundle.Trivialization.target_eq]
        exact ⟨hbase_tau tv.1 tv.2, Set.mem_univ _⟩
      have hprod_at : ContinuousAt
          (fun p : unitInterval × (Fin 1 → ℂ) => (baseH p, g (uf p.2))) tv :=
        hbaseH_cont.continuousAt.prodMk (hg_uf_cont.comp continuous_snd).continuousAt
      exact ContinuousAt.comp
        (g := (L.localTriv α).toOpenPartialHomeomorph.symm)
        ((L.localTriv α).toOpenPartialHomeomorph.continuousAt_symm hmem) hprod_at
    have htotH_ne : ∀ (τ : unitInterval) (v : Fin 1 → ℂ), v ≠ 0 → (totH (τ, v)).snd ≠ 0 := by
      intro τ v hv h0
      have hmem : (baseH (τ, v), g (uf v)) ∈ (L.localTriv α).target := by
        rw [Bundle.Trivialization.target_eq]
        exact ⟨hbase_tau τ v, Set.mem_univ _⟩
      have hval := (L.localTriv α).toOpenPartialHomeomorph.right_inv hmem
      have hproj : (totH (τ, v)).proj = baseH (τ, v) := congrArg Prod.fst hval
      have hfst : totH (τ, v) = Bundle.TotalSpace.mk' ℂ (baseH (τ, v)) (0 : L.Fiber (baseH (τ, v))) :=
        Bundle.TotalSpace.ext hproj (heq_of_eq h0)
      change (L.localTriv α).toOpenPartialHomeomorph (totH (τ, v)) = (baseH (τ, v), g (uf v)) at hval
      rw [hfst] at hval
      have hsnd := congrArg Prod.snd hval
      change (L.localTriv α ⟨baseH (τ, v), (0 : L.Fiber (baseH (τ, v)))⟩).2 = g (uf v) at hsnd
      rw [L.localTriv_apply] at hsnd
      change (L.coordChange (L.indexAt (baseH (τ, v))) α (baseH (τ, v))) (0 : ℂ) = g (uf v) at hsnd
      rw [map_zero] at hsnd
      exact hg_uf_ne v hv hsnd.symm
    have htotH_zero : ∀ v : Fin 1 → ℂ, totH (0, v) = (TopPair.Hom.fst (ρ ≫ φ ≫ f ≫ σ)) v := by
      intro v
      have hbase0 : baseH (0, v) = φf (scale v • v) := by
        simp [baseH]
      dsimp only [totH]
      rw [hbase0, hg_uf_eq v]
      have hsrc : Bundle.TotalSpace.mk' ℂ (φf (scale v • v)) (s (φf (scale v • v))) ∈
          (L.localTriv α).source :=
        (L.mem_localTriv_source α _).mpr (hbase_ρ v)
      have hfst_rhs : (TopPair.Hom.fst (ρ ≫ φ ≫ f ≫ σ)) v =
          Bundle.TotalSpace.mk' ℂ (φf (scale v • v)) (s (φf (scale v • v))) :=
        TauCeti.thomPairMapOfNeZero_fst_apply ⟨fun x => Bundle.TotalSpace.mk' ℂ x (s x), hs⟩ hS
          (φf (scale v • v))
      rw [hfst_rhs]
      have hpair_eq : (φf (scale v • v), (L.localTriv α ⟨φf (scale v • v), s (φf (scale v • v))⟩).2) =
          (L.localTriv α).toOpenPartialHomeomorph ⟨φf (scale v • v), s (φf (scale v • v))⟩ :=
        Prod.ext ((L.localTriv α).proj_toFun _ hsrc).symm rfl
      rw [hpair_eq]
      exact (L.localTriv α).toOpenPartialHomeomorph.left_inv hsrc
    have htotH_one : ∀ v : Fin 1 → ℂ, totH (1, v) = (TopPair.Hom.fst ψ₁) v := by
      intro v
      have hbase1 : baseH (1, v) = b := by
        simp only [baseH, Set.Icc.coe_one, sub_self, zero_smul]
        rw [hφf_fst 0]
        simp only [Pi.zero_apply, mul_zero]
        have he0 : e (Point.map q z) = (localChart Z k z z, 0) :=
          smoothClosedSupportRestrictionChart_center U Z q k (k + 1) z ⊤
        change Point.map j (e.symm (localChart Z k z z, 0)) = Point.map j (Point.map q z)
        rw [← he0, e.left_inv (smoothClosedSupportRestrictionChart_mem_source U Z q k (k + 1) z ⊤ (by trivial))]
      dsimp only [totH]
      rw [hbase1]
      have hsrc : Bundle.TotalSpace.mk' ℂ b (g (uf v)) ∈ (L.localTriv α).source :=
        (L.mem_localTriv_source α _).mpr (L.mem_baseSet_at b)
      have htriv : (L.localTriv α) (Bundle.TotalSpace.mk' ℂ b (g (uf v))) = (b, g (uf v)) := by
        refine Prod.ext rfl ?_
        rw [L.localTriv_apply]
        exact L.coordChange_self α b (L.mem_baseSet_at b) (g (uf v))
      rw [← htriv]
      have hfst_rhs : (TopPair.Hom.fst ψ₁) v = Bundle.TotalSpace.mk' ℂ b (g (uf v)) :=
        TopPair.ofSubsetMap_fst_apply
          (TopCat.ofHom ⟨fun w => Bundle.TotalSpace.mk b (g (uf w) : L.Fiber b),
            (FiberBundle.continuous_totalSpaceMk ℂ L.Fiber b).comp (by exact hg_uf_cont)⟩)
          (fun w hw => TauCeti.mem_zeroSectionCompl.mpr (hg_uf_ne w hw)) v
      rw [hfst_rhs]
      exact (L.localTriv α).toOpenPartialHomeomorph.left_inv hsrc
    exact
      { fst :=
          { toFun := totH
            continuous_toFun := htotH_cont
            map_zero_left := htotH_zero
            map_one_left := htotH_one }
        snd :=
          { toFun := fun (tv : unitInterval × {v : Fin 1 → ℂ | v ≠ 0}) =>
              ⟨totH (tv.1, tv.2.1),
                TauCeti.mem_zeroSectionCompl.mpr (htotH_ne tv.1 tv.2.1 tv.2.2)⟩
            continuous_toFun :=
              Continuous.subtype_mk
                (htotH_cont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))) _
            map_zero_left := fun v => Subtype.ext ((htotH_zero v.1).trans
              (ConcreteCategory.congr_hom (ρ ≫ φ ≫ f ≫ σ).w v).symm)
            map_one_left := fun v => Subtype.ext ((htotH_one v.1).trans
              (ConcreteCategory.congr_hom ψ₁.w v).symm) }
        w := by ext x; rfl }
  -- Step 7: Homotopy 2: Linearize `g (uf v)` to `c * uf v` in the fixed fiber over `b`.
  have hc_uf_cont : Continuous (fun v : Fin 1 → ℂ => c * uf v) :=
    (continuous_const (y := c)).mul huf_cont
  let ψ₂ : puncturedPair ℂ 1 ⟶ TauCeti.thomPair ℂ L.Fiber :=
    TopPair.ofSubsetMap
      (TopCat.ofHom ⟨fun v => Bundle.TotalSpace.mk b (c * uf v : L.Fiber b),
        (FiberBundle.continuous_totalSpaceMk ℂ L.Fiber b).comp (by exact hc_uf_cont)⟩)
      (fun v hv => TauCeti.mem_zeroSectionCompl.mpr (mul_ne_zero hc (mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (hlam_pos v).ne')
        (fun hv0 => hv (by ext idx; fin_cases idx; exact hv0)))))
  have hψ₁_fst : ∀ v : Fin 1 → ℂ, (TopPair.Hom.fst ψ₁) v = Bundle.TotalSpace.mk' ℂ b (g (uf v)) :=
    fun v => TopPair.ofSubsetMap_fst_apply (X := TopCat.of (Fin 1 → ℂ)) _ _ v
  have hψ₂_fst : ∀ v : Fin 1 → ℂ, (TopPair.Hom.fst ψ₂) v = Bundle.TotalSpace.mk' ℂ b (c * uf v) :=
    fun v => TopPair.ofSubsetMap_fst_apply (X := TopCat.of (Fin 1 → ℂ)) _ _ v
  have hH2 : TopPair.Homotopy ψ₁ ψ₂ := by
    let linH : unitInterval × (Fin 1 → ℂ) → ℂ := fun tv =>
      ((1 - (tv.1 : ℝ) : ℝ) : ℂ) * g (uf tv.2) + ((tv.1 : ℝ) : ℂ) * (c * uf tv.2)
    have hlinH_cont : Continuous linH := by
      have h1 : Continuous (fun tv : unitInterval × (Fin 1 → ℂ) => ((tv.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)
      have h1' : Continuous (fun tv : unitInterval × (Fin 1 → ℂ) => ((1 - (tv.1 : ℝ) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))
      exact (h1'.mul (hg_uf_cont.comp continuous_snd)).add
        (h1.mul (continuous_const.mul (huf_cont.comp continuous_snd)))
    have hlinH_ne : ∀ (τ : unitInterval) (v : Fin 1 → ℂ), v ≠ 0 → linH (τ, v) ≠ 0 := by
      intro τ v hv h0
      have hv0 : v 0 ≠ 0 := fun h => hv (by ext idx; fin_cases idx; exact h)
      have huf_ne : uf v ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (hlam_pos v).ne') hv0
      have hbound : ‖g (uf v) - c * uf v‖ ≤ (‖c‖ / 2) * ‖uf v‖ :=
        hR₀_lin (by rw [Metric.mem_ball, dist_zero_right]; exact huf_norm v)
      have hdiff : linH (τ, v) = c * uf v + ((1 - (τ : ℝ) : ℝ) : ℂ) * (g (uf v) - c * uf v) := by
        dsimp only [linH]; push_cast; ring
      rw [hdiff] at h0
      have heq_neg : c * uf v = -(((1 - (τ : ℝ) : ℝ) : ℂ) * (g (uf v) - c * uf v)) :=
        eq_neg_of_add_eq_zero_left h0
      have hnorm_eq : ‖c‖ * ‖uf v‖ = (1 - (τ : ℝ)) * ‖g (uf v) - c * uf v‖ :=
        calc ‖c‖ * ‖uf v‖ = ‖c * uf v‖ := (norm_mul _ _).symm
          _ = ‖-(((1 - (τ : ℝ) : ℝ) : ℂ) * (g (uf v) - c * uf v))‖ := congrArg norm heq_neg
          _ = (1 - (τ : ℝ)) * ‖g (uf v) - c * uf v‖ := by
            rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr τ.2.2)]
      have hle : (1 - (τ : ℝ)) * ‖g (uf v) - c * uf v‖ ≤ (‖c‖ / 2) * ‖uf v‖ :=
        calc (1 - (τ : ℝ)) * ‖g (uf v) - c * uf v‖
            ≤ 1 * ‖g (uf v) - c * uf v‖ :=
              mul_le_mul_of_nonneg_right (by linarith [τ.2.1]) (norm_nonneg _)
          _ = ‖g (uf v) - c * uf v‖ := one_mul _
          _ ≤ (‖c‖ / 2) * ‖uf v‖ := hbound
      have hlt : (‖c‖ / 2) * ‖uf v‖ < ‖c‖ * ‖uf v‖ :=
        mul_lt_mul_of_pos_right (half_lt_self (norm_pos_iff.mpr hc)) (norm_pos_iff.mpr huf_ne)
      linarith
    have hlinH_zero : ∀ v : Fin 1 → ℂ,
        Bundle.TotalSpace.mk' ℂ b (linH (0, v)) = (TopPair.Hom.fst ψ₁) v := by
      intro v
      have h : linH (0, v) = g (uf v) := by simp [linH]
      rw [h]
      exact (hψ₁_fst v).symm
    have hlinH_one : ∀ v : Fin 1 → ℂ,
        Bundle.TotalSpace.mk' ℂ b (linH (1, v)) = (TopPair.Hom.fst ψ₂) v := by
      intro v
      have h : linH (1, v) = c * uf v := by simp [linH]
      rw [h]
      exact (hψ₂_fst v).symm
    exact
      { fst :=
          { toFun := fun (tv : unitInterval × (Fin 1 → ℂ)) => Bundle.TotalSpace.mk' ℂ b (linH tv)
            continuous_toFun := (FiberBundle.continuous_totalSpaceMk ℂ L.Fiber b).comp hlinH_cont
            map_zero_left := hlinH_zero
            map_one_left := hlinH_one }
        snd :=
          { toFun := fun (tv : unitInterval × {v : Fin 1 → ℂ | v ≠ 0}) =>
              ⟨Bundle.TotalSpace.mk' ℂ b (linH (tv.1, tv.2.1)),
                TauCeti.mem_zeroSectionCompl.mpr (hlinH_ne tv.1 tv.2.1 tv.2.2)⟩
            continuous_toFun :=
              Continuous.subtype_mk
                ((FiberBundle.continuous_totalSpaceMk ℂ L.Fiber b).comp
                  (hlinH_cont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))) _
            map_zero_left := fun v => Subtype.ext ((hlinH_zero v.1).trans
              (ConcreteCategory.congr_hom ψ₁.w v).symm)
            map_one_left := fun v => Subtype.ext ((hlinH_one v.1).trans
              (ConcreteCategory.congr_hom ψ₂.w v).symm) }
        w := by ext x; rfl }
  -- Step 8: Homotopy 3: Deform `c` to `1` in `ℂ \ {0}` and `lam v` to `1` in `(0, ∞)`.
  let γ : unitInterval → ℂ := fun τ =>
    (((1 - (τ : ℝ)) * ‖c‖ + (τ : ℝ) : ℝ) : ℂ) *
      Complex.exp (((1 - (τ : ℝ)) * Complex.arg c : ℝ) * Complex.I)
  have hγ_cont : Continuous γ := by
    have ht : Continuous (fun τ : unitInterval => (τ : ℝ)) := continuous_subtypeVal
    have hrad : Continuous (fun τ : unitInterval => (((1 - (τ : ℝ)) * ‖c‖ + (τ : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (((continuous_const.sub ht).mul continuous_const).add ht)
    have hang : Continuous (fun τ : unitInterval =>
        Complex.exp (((1 - (τ : ℝ)) * Complex.arg c : ℝ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.sub ht).mul continuous_const)).mul
          continuous_const)
    exact hrad.mul hang
  have hγ_ne : ∀ τ : unitInterval, γ τ ≠ 0 := by
    intro τ
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) (Complex.exp_ne_zero _)
    rcases eq_or_lt_of_le τ.2.1 with h0 | hpos
    · rw [← h0]; simp [hc]
    · have : 0 < (1 - (τ : ℝ)) * ‖c‖ + (τ : ℝ) := by
        linarith [mul_nonneg (sub_nonneg.mpr τ.2.2) (norm_nonneg c)]
      exact this.ne'
  have hγ_zero : γ 0 = c := by
    simp only [γ, Set.Icc.coe_zero, sub_zero, one_mul, add_zero]
    exact Complex.norm_mul_exp_arg_mul_I c
  have hγ_one : γ 1 = 1 := by
    simp [γ]
  have hH3 : TopPair.Homotopy ψ₂
      (puncturedOneToComplexPair ℂ ≫ TauCeti.fiberThomPairMap ℂ L.Fiber b) := by
    let defH : unitInterval × (Fin 1 → ℂ) → ℂ := fun tv =>
      γ tv.1 * (((1 - (tv.1 : ℝ)) * lam tv.2 + (tv.1 : ℝ) : ℝ) : ℂ) * tv.2 0
    have hdefH_cont : Continuous defH := by
      have ht : Continuous (fun tv : unitInterval × (Fin 1 → ℂ) => (tv.1 : ℝ)) :=
        continuous_subtypeVal.comp continuous_fst
      have hfac : Continuous (fun tv : unitInterval × (Fin 1 → ℂ) =>
          (((1 - (tv.1 : ℝ)) * lam tv.2 + (tv.1 : ℝ) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((continuous_const.sub ht).mul (hlam_cont.comp continuous_snd)).add ht)
      exact ((hγ_cont.comp continuous_fst).mul hfac).mul ((continuous_apply 0).comp continuous_snd)
    have hdefH_ne : ∀ (τ : unitInterval) (v : Fin 1 → ℂ), v ≠ 0 → defH (τ, v) ≠ 0 := by
      intro τ v hv
      have hpos : 0 < (1 - (τ : ℝ)) * lam v + (τ : ℝ) := by
        rcases eq_or_lt_of_le τ.2.1 with h0 | hpos_t
        · rw [← h0]; simp [hlam_pos v]
        · linarith [mul_nonneg (sub_nonneg.mpr τ.2.2) (hlam_pos v).le]
      have hv0 : v 0 ≠ 0 := fun h => hv (by ext idx; fin_cases idx; exact h)
      exact mul_ne_zero (mul_ne_zero (hγ_ne τ) (Complex.ofReal_ne_zero.mpr hpos.ne')) hv0
    have hdefH_zero : ∀ v : Fin 1 → ℂ,
        Bundle.TotalSpace.mk' ℂ b (defH (0, v)) = (TopPair.Hom.fst ψ₂) v := by
      intro v
      have h : defH (0, v) = c * uf v := by
        simp only [defH, uf, hγ_zero, Set.Icc.coe_zero, sub_zero, one_mul, add_zero, mul_assoc]
      rw [h]
      exact (hψ₂_fst v).symm
    have hdefH_one : ∀ v : Fin 1 → ℂ,
        Bundle.TotalSpace.mk' ℂ b (defH (1, v)) =
          (TopPair.Hom.fst (puncturedOneToComplexPair ℂ ≫ TauCeti.fiberThomPairMap ℂ L.Fiber b)) v := by
      intro v
      have hp1 : (TopPair.Hom.fst (puncturedOneToComplexPair ℂ)) v = v 0 :=
        congrArg (fun m => (TopPair.Hom.fst m) v) puncturedOneToComplexPair_def
      have htarget_fst :
          (TopPair.Hom.fst (puncturedOneToComplexPair ℂ ≫ TauCeti.fiberThomPairMap ℂ L.Fiber b)) v =
            Bundle.TotalSpace.mk' ℂ b (v 0) :=
        (TauCeti.fiberThomPairMap_fst_apply ℂ L.Fiber b
          ((TopPair.Hom.fst (puncturedOneToComplexPair ℂ)) v)).trans
          (congrArg (Bundle.TotalSpace.mk' ℂ b) hp1)
      have h : defH (1, v) = v 0 := by
        simp only [defH, hγ_one, Set.Icc.coe_one, sub_self, zero_mul, zero_add,
          Complex.ofReal_one, mul_one, one_mul]
      rw [h]
      exact htarget_fst.symm
    exact
      { fst :=
          { toFun := fun (tv : unitInterval × (Fin 1 → ℂ)) => Bundle.TotalSpace.mk' ℂ b (defH tv)
            continuous_toFun := (FiberBundle.continuous_totalSpaceMk ℂ L.Fiber b).comp hdefH_cont
            map_zero_left := hdefH_zero
            map_one_left := hdefH_one }
        snd :=
          { toFun := fun (tv : unitInterval × {v : Fin 1 → ℂ | v ≠ 0}) =>
              ⟨Bundle.TotalSpace.mk' ℂ b (defH (tv.1, tv.2.1)),
                TauCeti.mem_zeroSectionCompl.mpr (hdefH_ne tv.1 tv.2.1 tv.2.2)⟩
            continuous_toFun :=
              Continuous.subtype_mk
                ((FiberBundle.continuous_totalSpaceMk ℂ L.Fiber b).comp
                  (hdefH_cont.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))) _
            map_zero_left := fun v => Subtype.ext ((hdefH_zero v.1).trans
              (ConcreteCategory.congr_hom ψ₂.w v).symm)
            map_one_left := fun v => Subtype.ext ((hdefH_one v.1).trans
              (ConcreteCategory.congr_hom (puncturedOneToComplexPair ℂ ≫ TauCeti.fiberThomPairMap ℂ L.Fiber b).w v).symm) }
        w := by ext x; rfl }
  exact ((hH1.trans hH2).trans hH3).congr_singularHomologyMap A 2

end HodgeAtoms
