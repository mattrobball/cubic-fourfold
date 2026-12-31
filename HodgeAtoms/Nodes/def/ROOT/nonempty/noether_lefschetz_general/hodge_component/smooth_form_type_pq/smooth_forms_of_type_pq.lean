module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_wedge_span
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_type_pieces
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_type_eigenspace
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv

set_option quotPrecheck false in
/-- The degree-`p + q` eigenspace of the complex structure in algebraic alternating maps. -/
local notation "complexTypeEigenspace(" V ", " p ", " q ")" =>
  HodgeAtoms.complexTypeEigenspace V p q

/-!
# Smooth forms of type `(p,q)` on a complex manifold

For a complex manifold `Y` modelled on a finite-dimensional complex normed space `E`, the space
`A^{p,q}(Y)` is the Tau Ceti `(p,q)`-form submodule
`TauCeti.SmoothAlmostComplexStructure.typeForms` of the smooth almost complex structure
`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold` of `Y`, transported across the
identification of the Tau Ceti smooth `ℂ`-valued forms with `A^{p+q}(Y)` of the node
`smooth_k_forms` (the node `complex_valued_forms_is_smooth_form`). Its membership is the pointwise
TauCeti type condition (`HodgeAtoms.mem_smoothFormsOfTypePQ_iff`), and
the chart description is the node `smooth_forms_of_type_pq.chart_description` below.
-/

public section

open scoped Manifold ContDiff BigOperators

universe u v w

/- Multiplication by `i` as a real-linear endomorphism of a complex vector space
is the Mathlib expression `(LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ`
(linearity in complex scalar multiplication restricted to real scalars). -/


/-- The complex vector space `A^{p,q}(Y)` of smooth forms of type `(p,q)` on a complex manifold
`Y`, as a complex subspace of `A^{p+q}(Y) = (HodgeAtoms.smoothKForms Y).1 (p + q)`.

It is the Tau Ceti `(p,q)`-form submodule `TauCeti.SmoothAlmostComplexStructure.typeForms p q` of
the smooth almost complex structure `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y` of
the complex manifold `Y` (multiplication by `i` on every tangent space,
`TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply`), transported across the
canonical `ℂ`-linear equivalence between the Tau Ceti smooth `ℂ`-valued `(p+q)`-forms and
`A^{p+q}(Y)` (`HodgeAtoms.smoothKFormsToSmoothFormEquiv`, whose forward map uses
`TauCeti.SmoothForm.ofContMDiffSection` on the bundled smooth section). The carrier must be `A^{p+q}(Y)` because the nodes
that use this submodule (the exterior derivative, `form_direct_sum`, the dolbeault complex)
are stated on it; the transport is along an equivalence, so this is the Tau Ceti object, not
a second pointwise copy. Membership is the
pointwise TauCeti type condition:
`η ∈ A^{p,q}(Y)` exactly when, for every point `y`, the value `η y`, read as an alternating
real-multilinear map on `T_y Y`, lies in the transported TauCeti eigenspace, the complex
vector space structure on `T_y Y` being the one the node `underlying_real_tangent` puts on the
tangent space of a complex manifold (`HodgeAtoms.mem_smoothFormsOfTypePQ_iff`). -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq"]
noncomputable def HodgeAtoms.smoothFormsOfTypePQ
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p q : ℕ) :
    Submodule ℂ ((HodgeAtoms.smoothKForms (E := E) Y).1 (p + q)) := by
  letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1
  exact ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap
    (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap

set_option maxHeartbeats 800000 in
/-- Membership in `A^{p,q}(Y)` is the pointwise type condition: for every point `y`, the value
`η y`, read as an alternating real-multilinear map on `T_y Y`, lies in the pointwise piece of type
`(p,q)` for the TauCeti type predicate, for the complex structure on `T_y Y` of the node
`underlying_real_tangent`. -/
theorem HodgeAtoms.mem_smoothFormsOfTypePQ_iff
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p q : ℕ) (η : (HodgeAtoms.smoothKForms (E := E) Y).1 (p + q)) :
    η ∈ (letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap) ↔
      ∀ y : Y,
        letI : Module ℂ (TangentSpace 𝓘(ℝ, E) y) :=
          (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).1 y
        letI : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) y) :=
          ((HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.2.2 y).1
        (η.1 y).toAlternatingMap ∈
          complexTypeEigenspace(TangentSpace 𝓘(ℝ, E) y, p, q) := by
  letI : IsManifold 𝓘(ℝ, E) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1
  -- membership in the def is membership in the Tau Ceti type submodule
  have hmemT : η ∈ (letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap) ↔
      ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)) η).IsOfType
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y) p q := by
    simp only [Submodule.mem_comap,
      TauCeti.SmoothAlmostComplexStructure.mem_typeForms]
    exact Iff.rfl
  -- pointwise, the Tau Ceti type condition is the pointwise type piece
  have hkey : ∀ y : Y,
      (((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)) η).1 y).IsOfType
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).toEndomorphism y) p q ↔
      (letI : Module ℂ (TangentSpace 𝓘(ℝ, E) y) :=
        (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).1 y
       letI : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) y) :=
        ((HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.2.2 y).1
       (η.1 y).toAlternatingMap ∈
        complexTypeEigenspace(TangentSpace 𝓘(ℝ, E) y, p, q)) := by
    intro y
    rw [TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
    exact HodgeAtoms.isOfType_iff_mem_complexTypeEigenspace E p q (η.1 y)
  rw [hmemT, TauCeti.SmoothForm.isOfType_iff_forall]
  constructor
  · intro h y
    exact (hkey y).1 (h.2 y)
  · intro h
    refine ⟨rfl, fun y => (hkey y).2 (h y)⟩

/-- The chart description of `A^{p,q}(Y)`, and its independence of the charts.

Let `b` be a complex basis of the model space `E`, with coordinates `z_j = b.coord j`, and let `S`
be any set of charts of the holomorphic atlas of `Y` whose domains cover `Y`. A smooth
`(p+q)`-form `η` is of type `(p,q)` exactly when, on the domain of every chart `c` in `S`, it is a
combination with smooth complex-valued coefficients of the wedge products
`dz_{K 0} ∧ ... ∧ dz_{K (p-1)} ∧ d(bar z)_{K p} ∧ ... ∧ d(bar z)_{K (p+q-1)}`, one for every
multi-index `K : Fin (p + q) → Fin n`. Here `dz_j` at `y` is `v ↦ z_j (dc_y v)`, `d(bar z)_j` is its
complex conjugate, and the wedge product of a family of one-forms is the alternatization of their
product, as in the node `pointwise_type_wedge_span`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq.chart_description"]
theorem HodgeAtoms.smoothFormsOfTypePQ_chart_description
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p q : ℕ) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (S : Set (OpenPartialHomeomorph Y E)) (hS : S ⊆ atlas E Y)
    (hcover : ∀ y : Y, ∃ c ∈ S, y ∈ c.source)
    (η : (HodgeAtoms.smoothKForms (E := E) Y).1 (p + q)) :
    η ∈ (letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap) ↔
      ∀ c ∈ S, ∃ a : (Fin (p + q) → Fin n) → Y → ℂ,
        (∀ K, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (a K) c.source) ∧
        ∀ y ∈ c.source,
          let d : TangentSpace 𝓘(ℝ, E) y →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c y
          (η.1 y).toAlternatingMap =
            ∑ K : Fin (p + q) → Fin n, a K y •
              MultilinearMap.alternatization
                ((MultilinearMap.mkPiAlgebra ℝ (Fin (p + q)) ℂ).compLinearMap fun i =>
                  (if (i : ℕ) < p then (b.coord (K i)).restrictScalars ℝ
                    else Complex.conjAe.toLinearMap.comp
                      ((b.coord (K i)).restrictScalars ℝ)).comp d.toLinearMap) := by
  classical
  have hreal : IsManifold 𝓘(ℝ, E) ∞ Y :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1
  -- the wedge product of a family of one-forms, and the coordinate one-forms of the model space
  let wedge : (Fin (p + q) → E →ₗ[ℝ] ℂ) → E [⋀^Fin (p + q)]→ₗ[ℝ] ℂ := fun f =>
    MultilinearMap.alternatization ((MultilinearMap.mkPiAlgebra ℝ (Fin (p + q)) ℂ).compLinearMap f)
  let Z : Fin n → E →ₗ[ℝ] ℂ := fun j => (b.coord j).restrictScalars ℝ
  let Zb : Fin n → E →ₗ[ℝ] ℂ := fun j => Complex.conjAe.toLinearMap.comp (Z j)
  let θ : Fin (p + q) → Fin n → E →ₗ[ℝ] ℂ := fun i j => if (i : ℕ) < p then Z j else Zb j
  let Θ : (Fin (p + q) → Fin n) → E [⋀^Fin (p + q)]→ₗ[ℝ] ℂ := fun K => wedge fun i => θ i (K i)
  let G : Set (E [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) :=
    {ξ | ∃ (α : Fin p → E →ₗ[ℝ] ℂ) (β : Fin q → E →ₗ[ℝ] ℂ),
      (∀ r v, α r (Complex.I • v) = Complex.I * α r v) ∧
      (∀ s v, β s (Complex.I • v) = -Complex.I * β s v) ∧
      ξ = wedge fun i => Sum.elim α β (finSumFinEquiv.symm i)}
  -- pullback of alternating maps along a real-linear endomorphism of the model space
  let P : (E →ₗ[ℝ] E) → (E [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) →ₗ[ℂ] (E [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) := fun g =>
    { toFun := fun ξ => ξ.compLinearMap g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- the pointwise piece of type `(p,q)` is the span of the wedge products of one-forms
  have hpieces : complexTypeEigenspace(E, p, q) = Submodule.span ℂ G := by
    rw [HodgeAtoms.complexTypeEigenspace_eq_wedge_span]
    refine congrArg (Submodule.span ℂ) (Set.ext fun ξ => ⟨?_, ?_⟩)
    · rintro ⟨α, β, h1, h2, rfl⟩
      refine ⟨α, β, fun r => h1 r, fun s => h2 s, ?_⟩
      refine congrArg wedge (funext fun i => ?_)
      cases finSumFinEquiv.symm i <;> rfl
    · rintro ⟨α, β, h1, h2, rfl⟩
      refine ⟨α, β, fun r => h1 r, fun s => h2 s, ?_⟩
      refine congrArg wedge (funext fun i => ?_)
      cases finSumFinEquiv.symm i <;> rfl
  have hmem : η ∈ (letI : IsManifold 𝓘(ℝ, E) ∞ Y := (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.1; ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms p q).comap (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap) ↔
      ∀ y : Y, (η.1 y).toAlternatingMap ∈ complexTypeEigenspace(E, p, q) :=
    (HodgeAtoms.mem_smoothFormsOfTypePQ_iff (E := E) Y p q η).trans Iff.rfl
  -- evaluation of a wedge product
  have hw : ∀ (f : Fin (p + q) → E →ₗ[ℝ] ℂ) (v : Fin (p + q) → E),
      wedge f v = ∑ σ : Equiv.Perm (Fin (p + q)), Equiv.Perm.sign σ • ∏ i, f i (v (σ i)) := by
    intro f v
    simp [wedge, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply]
  have hcomp : ∀ (f : Fin (p + q) → E →ₗ[ℝ] ℂ) (g : E →ₗ[ℝ] E),
      P g (wedge f) = wedge fun i => (f i).comp g := by
    intro f g
    ext v
    change wedge f (fun i => g (v i)) = _
    rw [hw, hw]
    rfl
  have hsum : ∀ (t : Finset (Fin (p + q) → Fin n))
      (s : (Fin (p + q) → Fin n) → E [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) (v : Fin (p + q) → E),
      (∑ K ∈ t, s K) v = ∑ K ∈ t, s K v := by
    intro t s v
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AlternatingMap.add_apply, ih]
  -- complex-linear and complex-antilinear one-forms
  have hsplit : ∀ (z : ℂ) (v : E), z • v = z.re • v + z.im • (Complex.I • v) := by
    intro z v
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hlin : ∀ f : E →ₗ[ℝ] ℂ, (∀ v, f (Complex.I • v) = Complex.I * f v) →
      ∀ (z : ℂ) (v : E), f (z • v) = z * f v := by
    intro f hf z v
    rw [hsplit z v, map_add, map_smul, map_smul, hf, Complex.real_smul, Complex.real_smul]
    linear_combination (f v) * Complex.re_add_im z
  have hanti : ∀ f : E →ₗ[ℝ] ℂ, (∀ v, f (Complex.I • v) = -Complex.I * f v) →
      ∀ (z : ℂ) (v : E), f (z • v) = (starRingEnd ℂ) z * f v := by
    intro f hf z v
    have hc : (starRingEnd ℂ) z = z.re - z.im * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsplit z v, map_add, map_smul, map_smul, hf, Complex.real_smul, Complex.real_smul, hc]
    ring
  have hα : ∀ f : E →ₗ[ℝ] ℂ, (∀ v, f (Complex.I • v) = Complex.I * f v) →
      f = ∑ j, f (b j) • Z j := by
    intro f hf
    ext v
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, hlin f hf, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Z,
      LinearMap.coe_restrictScalars, Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hβ : ∀ f : E →ₗ[ℝ] ℂ, (∀ v, f (Complex.I • v) = -Complex.I * f v) →
      f = ∑ j, f (b j) • Zb j := by
    intro f hf
    ext v
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, hanti f hf, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Z, Zb,
      LinearMap.comp_apply, LinearMap.coe_restrictScalars, Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- multilinear expansion of a wedge product of one-forms
  have hexp : ∀ (f : Fin (p + q) → E →ₗ[ℝ] ℂ) (cf : Fin (p + q) → Fin n → ℂ)
      (t : Fin (p + q) → Fin n → E →ₗ[ℝ] ℂ), (∀ i, f i = ∑ j, cf i j • t i j) →
      wedge f = ∑ K : Fin (p + q) → Fin n, (∏ i, cf i (K i)) • wedge fun i => t i (K i) := by
    intro f cf t hf
    ext v
    rw [hsum, hw]
    simp only [AlternatingMap.smul_apply, hw, smul_eq_mul]
    have hprod : ∀ σ : Equiv.Perm (Fin (p + q)), ∏ i, f i (v (σ i)) =
        ∑ K : Fin (p + q) → Fin n, (∏ i, cf i (K i)) * ∏ i, t i (K i) (v (σ i)) := by
      intro σ
      have hi : ∀ i, f i (v (σ i)) = ∑ j, cf i j * t i j (v (σ i)) := by
        intro i
        rw [hf i]
        simp [LinearMap.sum_apply]
      simp only [hi]
      rw [Finset.prod_univ_sum]
      simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
    simp only [hprod, Finset.smul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun σ _ =>
      (mul_smul_comm _ _ _).symm
  -- coefficient functionals for a finite spanning family
  have hsec : ∃ L : (Fin (p + q) → Fin n) → (E [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) →ₗ[ℂ] ℂ,
      ∀ ξ ∈ Submodule.span ℂ (Set.range Θ), ξ = ∑ K, L K ξ • Θ K := by
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective
      (Fintype.linearCombination ℂ Θ).rangeRestrict (LinearMap.range_rangeRestrict _)
    obtain ⟨g, hg⟩ := LinearMap.exists_extend s
    refine ⟨fun K => (LinearMap.proj K).comp g, fun ξ hξ => ?_⟩
    rw [← Fintype.range_linearCombination] at hξ
    have h1 : g ξ = s ⟨ξ, hξ⟩ := LinearMap.congr_fun hg ⟨ξ, hξ⟩
    have h2 : Fintype.linearCombination ℂ Θ (s ⟨ξ, hξ⟩) = ξ :=
      congrArg Subtype.val (LinearMap.congr_fun hs ⟨ξ, hξ⟩)
    calc ξ = Fintype.linearCombination ℂ Θ (g ξ) := by rw [h1, h2]
      _ = ∑ K, ((LinearMap.proj K).comp g) ξ • Θ K := by
        simp [Fintype.linearCombination_apply]
  -- the derivative of a chart and the tangent trivialisation over it, read in the model space
  let D : OpenPartialHomeomorph Y E → Y → E →L[ℝ] E := fun c y =>
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c y
  let T : ∀ c : OpenPartialHomeomorph Y E, c ∈ atlas E Y → Y → E →L[ℝ] E := fun c hc y =>
    ((tangentBundleCore 𝓘(ℝ, E) Y).localTriv ⟨c, hc⟩).symmL ℝ y
  -- the derivative of a holomorphic chart is complex-linear
  have hdlin : ∀ c ∈ atlas E Y, ∀ y ∈ c.source, ∀ v : E,
      D c y (Complex.I • v) = Complex.I • D c y v := by
    intro c hc y hy v
    exact ((HodgeAtoms.underlyingRealTangent (Module.finrank ℂ E) rfl Y).2.2.2 y).2.2.2.2.2.2.2 c
      (IsManifold.subset_maximalAtlas hc) hy Complex.I v
  -- the tangent trivialisation over a chart inverts the derivative of the chart
  have hgd : ∀ (c : OpenPartialHomeomorph Y E) (hc : c ∈ atlas E Y), ∀ y ∈ c.source, ∀ v : E,
      T c hc y (D c y v) = v := by
    intro c hc y hy v
    have hsymm : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c y) =
        fderiv ℝ ((chartAt E y) ∘ c.symm) (c y) := by
      rw [(mdifferentiableAt_atlas_symm hc (c.map_source hy)).mfderiv_abuse]
      simp [writtenInExtChartAt, chartAt_self_eq, c.left_inv hy, Function.comp_def]
      rfl
    have h1 : (tangentBundleCore 𝓘(ℝ, E) Y).coordChange ⟨c, hc⟩
        ((tangentBundleCore 𝓘(ℝ, E) Y).indexAt y) y =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c y) := by
      rw [hsymm]
      simp [tangentBundleCore_coordChange, Function.comp_def]
    have hid := (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) hc).symm_comp_deriv hy
    have hyb : y ∈ ((tangentBundleCore 𝓘(ℝ, E) Y).localTriv ⟨c, hc⟩).baseSet := hy
    have h2 := ((tangentBundleCore 𝓘(ℝ, E) Y).localTriv_symmL hyb).trans h1
    exact (DFunLike.congr_fun h2 (D c y v)).trans (DFunLike.congr_fun hid v)
  constructor
  · intro hη c hc
    have hηy := hmem.mp hη
    have hcA : c ∈ atlas E Y := hS hc
    let e : Bundle.Trivialization E
        (Bundle.TotalSpace.proj : Bundle.TotalSpace E (TangentSpace 𝓘(ℝ, E) : Y → Type u) → Y) :=
      (tangentBundleCore 𝓘(ℝ, E) Y).localTriv ⟨c, hcA⟩
    have : MemTrivializationAtlas e := ⟨Set.mem_range_self _⟩
    obtain ⟨_, hA⟩ := (HodgeAtoms.smoothKForms (E := E) Y).2.2.2.2.1
    have hηA : η.1 ∈ (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) Y).1 (p + q) := by
      rw [← hA]
      exact η.2
    have hsm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E [⋀^Fin (p + q)]→L[ℝ] ℂ) ∞
        (fun y => (η.1 y).compContinuousLinearMap (e.symmL ℝ y)) c.source :=
      ((HodgeAtoms.complexValuedForms 𝓘(ℝ, E) Y).2.1 (p + q) η.1).mp hηA e
    -- the inverse of the derivative of the chart is complex-linear
    have hglin : ∀ y ∈ c.source, ∀ w : E,
        T c hcA y (Complex.I • w) = Complex.I • T c hcA y w := by
      intro y hy w
      have hinj : Function.Injective (D c y) :=
        Function.LeftInverse.injective (g := T c hcA y) (hgd c hcA y hy)
      obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective (f := (D c y).toLinearMap)).mp hinj w
      exact ((congrArg (T c hcA y) (hdlin c hcA y hy v).symm).trans
        (hgd c hcA y hy (Complex.I • v))).trans
        (congrArg (fun x : E => Complex.I • x) (hgd c hcA y hy v).symm)
    -- the chart expression of `η` lies in the span of the coordinate wedge products
    have hζ : ∀ y ∈ c.source,
        ((η.1 y).compContinuousLinearMap (e.symmL ℝ y)).toAlternatingMap ∈
          Submodule.span ℂ (Set.range Θ) := by
      intro y hy
      let g : E →L[ℝ] E := T c hcA y
      have hle : Submodule.span ℂ G ≤ (Submodule.span ℂ (Set.range Θ)).comap (P g.toLinearMap) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨α, β, hα', hβ', rfl⟩
        have hfi : ∀ i : Fin (p + q), (Sum.elim α β (finSumFinEquiv.symm i)).comp g.toLinearMap =
            ∑ j, (Sum.elim α β (finSumFinEquiv.symm i)) (g (b j)) • θ i j := by
          intro i
          induction i using Fin.addCases with
          | left r =>
            simp only [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, θ, Fin.val_castAdd,
              r.isLt, ite_true]
            exact hα ((α r).comp g.toLinearMap) fun v =>
              (congrArg (α r) (hglin y hy v)).trans (hα' r _)
          | right s =>
            simp only [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, θ, Fin.val_natAdd,
              Nat.not_lt.mpr (Nat.le_add_right p s), ite_false]
            exact hβ ((β s).comp g.toLinearMap) fun v =>
              (congrArg (β s) (hglin y hy v)).trans (hβ' s _)
        rw [SetLike.mem_coe, Submodule.mem_comap, hcomp, hexp _ _ θ hfi]
        exact Submodule.sum_mem _ fun K _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨K, rfl⟩)
      have hyG := hηy y
      rw [hpieces] at hyG
      exact hle hyG
    refine hsec.elim fun L hL => ?_
    have : FiniteDimensional ℂ (E →L[ℝ] ℂ) := (HodgeAtoms.complexifiedCotangent E).2.2.1
    have : Module.Finite ℂ (E [⋀^Fin (p + q)]→L[ℝ] ℂ) :=
      Module.Finite.equiv ((HodgeAtoms.exteriorCovectors).1 (p + q) E)
    refine ⟨fun K y => L K ((η.1 y).compContinuousLinearMap (e.symmL ℝ y)).toAlternatingMap,
      fun K => ?_, fun y hy => ?_⟩
    · let Lc : (E [⋀^Fin (p + q)]→L[ℝ] ℂ) →ₗ[ℂ] ℂ :=
        (L K).comp ContinuousAlternatingMap.toAlternatingMapLinear
      let LcC : (E [⋀^Fin (p + q)]→L[ℝ] ℂ) →L[ℂ] ℂ := ⟨Lc, Lc.continuous_of_finiteDimensional⟩
      have hLc : ContDiff ℝ ∞ (fun ζ : E [⋀^Fin (p + q)]→L[ℝ] ℂ => Lc ζ) :=
        (LcC.restrictScalars ℝ).contDiff
      exact hLc.contMDiff.comp_contMDiffOn hsm
    · let d : E →L[ℝ] E := D c y
      have hback : ((η.1 y).toAlternatingMap : E [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) =
          P d.toLinearMap ((η.1 y).compContinuousLinearMap (e.symmL ℝ y)).toAlternatingMap := by
        ext v
        exact congrArg (η.1 y) (funext fun i => (hgd c hcA y hy (v i)).symm)
      have hfin : ((η.1 y).toAlternatingMap : E [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) =
          ∑ K : Fin (p + q) → Fin n,
            L K ((η.1 y).compContinuousLinearMap (e.symmL ℝ y)).toAlternatingMap •
              wedge fun i => (θ i (K i)).comp d.toLinearMap := by
        refine hback.trans ((congrArg (P d.toLinearMap) (hL _ (hζ y hy))).trans ?_)
        refine (map_sum (P d.toLinearMap) _ _).trans (Finset.sum_congr rfl fun K _ => ?_)
        exact ((P d.toLinearMap).map_smul _ _).trans (congrArg _ (hcomp _ _))
      exact hfin
  · intro h
    refine hmem.mpr fun y => ?_
    refine (hcover y).elim fun c hcy => ?_
    have hc : c ∈ S := hcy.1
    have hy : y ∈ c.source := hcy.2
    have hcA : c ∈ atlas E Y := hS hc
    refine (h c hc).elim fun a haa => ?_
    have ha := haa.2
    let d : E →L[ℝ] E := D c y
    have hy' : (η.1 y).toAlternatingMap =
        ∑ K : Fin (p + q) → Fin n, a K y • wedge fun i => (θ i (K i)).comp d.toLinearMap :=
      ha y hy
    refine (congrArg (fun ξ : E [⋀^Fin (p + q)]→ₗ[ℝ] ℂ =>
      ξ ∈ complexTypeEigenspace(E, p, q)) hy').mpr ?_
    rw [hpieces]
    refine Submodule.sum_mem _ fun K _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨fun r => (Z (K (Fin.castAdd q r))).comp d.toLinearMap,
      fun s => (Zb (K (Fin.natAdd p s))).comp d.toLinearMap, fun r v => ?_, fun s v => ?_,
      congrArg wedge (funext fun i => ?_)⟩
    · change b.coord (K (Fin.castAdd q r)) (d (Complex.I • v)) =
        Complex.I * b.coord (K (Fin.castAdd q r)) (d v)
      rw [hdlin c hcA y hy v, map_smul, smul_eq_mul]
    · change (starRingEnd ℂ) (b.coord (K (Fin.natAdd p s)) (d (Complex.I • v))) =
        -Complex.I * (starRingEnd ℂ) (b.coord (K (Fin.natAdd p s)) (d v))
      rw [hdlin c hcA y hy v, map_smul, smul_eq_mul, map_mul, Complex.conj_I]
    · induction i using Fin.addCases with
      | left r =>
        simp only [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, θ, Fin.val_castAdd,
          r.isLt, ite_true]
      | right s =>
        simp only [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, θ, Fin.val_natAdd,
          Nat.not_lt.mpr (Nat.le_add_right p s), ite_false]
