module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.kirwan_exceptional_points_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.ordinary_trivial_borel_stages
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_inclusion
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.NormalCoordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.normal_euler_class.evaluate_derivative
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.RingEquiv
import Hironaka.Scheme.IdealSheaf.Order.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import Other.AlgebraicGeometry.Smooth.RegularLocal

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory Manifold
open scoped AlgebraicGeometry MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "D̂[" X "," I "]" =>
  Over.mk (((masterBlowupCentre X I).exceptionalDivisor).subschemeι ≫
    (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

/-- Bijectivity of a quotient map `mapQ` in terms of kernel and cokernel conditions. -/
private theorem bijective_mapQ_iff {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (A : V →L[ℂ] W) (p : Submodule ℂ V)
    (q : Submodule ℂ W) (h : p ≤ q.comap A.toLinearMap) :
    Function.Bijective (p.mapQ q A.toLinearMap h) ↔
      (∀ v : V, A v ∈ q → v ∈ p) ∧ (∀ w : W, ∃ v : V, A v - w ∈ q) := by
  have hmk : ∀ v : V, (p.mapQ q A.toLinearMap h) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (A v) := by
    intro v
    have hh := LinearMap.congr_fun (Submodule.mapQ_mkQ (p := p) (q := q) (f := A.toLinearMap) (h := h)) v
    simpa [Submodule.mkQ_apply] using hh
  constructor
  · intro hb
    refine ⟨fun v hv => ?_, fun w => ?_⟩
    · have h0 : (p.mapQ q A.toLinearMap h) (Submodule.Quotient.mk v) = 0 := by
        rw [hmk, Submodule.Quotient.mk_eq_zero]
        exact hv
      have := hb.1 (a₁ := Submodule.Quotient.mk v) (a₂ := 0) (by rw [h0, map_zero])
      rwa [Submodule.Quotient.mk_eq_zero] at this
    · obtain ⟨c, hc⟩ := hb.2 (Submodule.Quotient.mk w)
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      refine ⟨v, ?_⟩
      rw [hmk] at hc
      exact (Submodule.Quotient.eq q).mp hc
  · rintro ⟨hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · apply (injective_iff_map_eq_zero _).mpr
      intro t ht
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      rw [hmk, Submodule.Quotient.mk_eq_zero] at ht
      rw [Submodule.Quotient.mk_eq_zero]
      exact hinj v ht
    · intro w
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      obtain ⟨v, hv⟩ := hsurj w
      refine ⟨Submodule.Quotient.mk v, ?_⟩
      rw [hmk]
      exact (Submodule.Quotient.eq q).mpr hv

/-- Every finite Borel stage point lies in a normalized homogeneous-coordinate chart. -/
private theorem exists_affineSection_eq (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (x : borelApproximation Y s) :
    ∃ i p, affineSection Y s i p = x := by
  change ∃ i p, affineSection Y s i p = x
  refine Quotient.inductionOn x ?_
  rintro ⟨v, y⟩
  have hv : v.1 ≠ (0 : Fin (s + 1) → ℂ) := v.2
  obtain ⟨i, hi⟩ : ∃ i : Fin (s + 1), v.1 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  let u : ℂˣ := Units.mk0 (v.1 i) hi
  let t : ℂˣ := u⁻¹
  let v' : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) := t • v
  let w : Fin (s + 1) → ℂ := v'.1
  let c : Fin s → ℂ := fun j => w (i.succAbove j)
  let ins : Fin (s + 1) → ℂ :=
    Fin.insertNth (α := fun _ : Fin (s + 1) => ℂ) i 1 c
  have hwi : w i = 1 := by
    change (v.1 i)⁻¹ * v.1 i = 1
    exact inv_mul_cancel₀ hi
  have hvec : ins = w := by
    funext j
    have hi' : ins i = w i := by
      simp [ins, hwi]
    have hsucc : ∀ j, ins (i.succAbove j) = w (i.succAbove j) := by
      intro j
      simp [ins, c]
    exact Fin.succAboveCases i hi' hsucc j
  have hv' : (⟨ins, by
      change ins ≠ 0
      intro h
      have hi0 := congrFun h i
      simp [ins] at hi0⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) = v' := by
    apply Subtype.ext
    exact hvec
  refine ⟨i, (c, t • y), ?_⟩
  change TauCeti.BalancedProduct.mk ℂˣ
      (⟨ins, by
        change ins ≠ 0
        intro h
        have hi0 := congrFun h i
        simp [ins] at hi0⟩ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (t • y) =
    TauCeti.BalancedProduct.mk ℂˣ v y
  rw [hv']
  calc
    _ = TauCeti.BalancedProduct.mk ℂˣ v (t⁻¹ • (t • y)) :=
      TauCeti.BalancedProduct.mk_smul_left t v (t • y)
    _ = _ := by simp

/-- The finite Borel stage map induced by a holomorphic equivariant map is holomorphic
in normalized product charts. -/
private theorem contMDiff_borelApproximationMap_of_contMDiff
    {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction ℂˣ Y] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Y] [ContinuousSMul ℂˣ Z]
    {d e a b : ℕ} [ChartedSpace (Fin d → ℂ) Y] [ChartedSpace (Fin e → ℂ) Z]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω Z]
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (hfol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f) (s : ℕ)
    [ChartedSpace (Fin a → ℂ) (borelApproximation Y s)]
    [ChartedSpace (Fin b → ℂ) (borelApproximation Z s)]
    [IsManifold 𝓘(ℂ, Fin a → ℂ) ω (borelApproximation Y s)]
    [IsManifold 𝓘(ℂ, Fin b → ℂ) ω (borelApproximation Z s)]
    (hY : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation Y s)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin a → ℂ) ω (affineSection Y s i))
    (hZ : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation Z s)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        𝓘(ℂ, Fin b → ℂ) ω (affineSection Z s i)) :
    ContMDiff 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω (borelApproximationMap f hf s) := by
  have hsection (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) :
      borelApproximationMap f hf s (affineSection Y s i p) =
        affineSection Z s i (p.1, f p.2) := by
    dsimp only
    exact borelApproximationMap_mk f hf s _ p.2
  have hqCont (x : borelApproximation Y s) :
      ContMDiffAt 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω
        (borelApproximationMap f hf s) x := by
    obtain ⟨i, p, hp⟩ := exists_affineSection_eq Y s x
    let sy : (Fin s → ℂ) × Y → borelApproximation Y s := affineSection Y s i
    let sz : (Fin s → ℂ) × Z → borelApproximation Z s := affineSection Z s i
    let hy := hY i p
    let x0 := sy p
    let inv := hy.localInverse
    have hsec : (fun x => borelApproximationMap f hf s x) ∘ sy =
        sz ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f := by
      funext r
      change borelApproximationMap f hf s (affineSection Y s i r) =
        affineSection Z s i (r.1, f r.2)
      exact hsection i r
    have hinvSmooth : ContMDiffAt 𝓘(ℂ, Fin a → ℂ)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) ω inv x0 :=
      hy.contMDiffAt_localInverse
    have hcompSmooth : ContMDiffAt 𝓘(ℂ, Fin a → ℂ)
        𝓘(ℂ, Fin b → ℂ) ω
        (((fun x => borelApproximationMap f hf s x) ∘ sy) ∘ inv) x0 := by
      have hsecAt : ContMDiffAt
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          𝓘(ℂ, Fin b → ℂ) ω
          ((fun x => borelApproximationMap f hf s x) ∘ sy) (inv x0) := by
        have h1 : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) ω
            (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) :=
          ContMDiff.prodMap contMDiff_id hfol
        have h2 : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
            𝓘(ℂ, Fin b → ℂ) ω sz := (hZ i).contMDiff
        simpa [sy, hsec] using (h2.comp h1).contMDiffAt
      exact ContMDiffAt.comp x0 hsecAt hinvSmooth
    have heqInv : (((fun x => borelApproximationMap f hf s x) ∘ sy) ∘ inv) =ᶠ[nhds x0]
        (fun x => borelApproximationMap f hf s x) := by
      filter_upwards [hy.localInverse_eventuallyEq_right] with z hz
      change borelApproximationMap f hf s (sy (inv z)) =
        borelApproximationMap f hf s z
      exact congrArg _ hz
    have hqAt := hcompSmooth.congr_of_eventuallyEq heqInv.symm
    simpa [x0, sy, hp] using hqAt
  intro x
  exact hqCont x

/-- The finite model projection of a trivial action is holomorphic in normalized charts. -/
private theorem contMDiff_finiteModelProjection_of_affine
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {d : ℕ} [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y) (s : ℕ)
    [ChartedSpace (Fin (d + s) → ℂ) (borelApproximation Y s)]
    [IsManifold 𝓘(ℂ, Fin (d + s) → ℂ) ω (borelApproximation Y s)]
    (hY : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := borelApproximation Y s)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin (d + s) → ℂ) ω (affineSection Y s i)) :
    ContMDiff 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (finiteModelProjection Y htriv s) := by
  have hsection (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) :
      finiteModelProjection Y htriv s (affineSection Y s i p) = p.2 := by
    dsimp only
    exact finiteModelProjection_mk Y htriv s _ p.2
  have hqCont (x : borelApproximation Y s) :
      ContMDiffAt 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (finiteModelProjection Y htriv s) x := by
    obtain ⟨i, p, hp⟩ := exists_affineSection_eq Y s x
    let sy : (Fin s → ℂ) × Y → borelApproximation Y s := affineSection Y s i
    let hy := hY i p
    let x0 := sy p
    let inv := hy.localInverse
    have hsec : (fun x => finiteModelProjection Y htriv s x) ∘ sy = Prod.snd := by
      funext r
      change finiteModelProjection Y htriv s (affineSection Y s i r) = r.2
      exact hsection i r
    have hinvSmooth : ContMDiffAt 𝓘(ℂ, Fin (d + s) → ℂ)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) ω inv x0 :=
      hy.contMDiffAt_localInverse
    have hcompSmooth : ContMDiffAt 𝓘(ℂ, Fin (d + s) → ℂ)
        𝓘(ℂ, Fin d → ℂ) ω
        (((fun x => finiteModelProjection Y htriv s x) ∘ sy) ∘ inv) x0 := by
      have hsecAt : ContMDiffAt
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          𝓘(ℂ, Fin d → ℂ) ω
          ((fun x => finiteModelProjection Y htriv s x) ∘ sy) (inv x0) := by
        simpa [sy, hsec] using contMDiff_snd.contMDiffAt
      exact ContMDiffAt.comp x0 hsecAt hinvSmooth
    have heqInv : (((fun x => finiteModelProjection Y htriv s x) ∘ sy) ∘ inv) =ᶠ[nhds x0]
        (fun x => finiteModelProjection Y htriv s x) := by
      filter_upwards [hy.localInverse_eventuallyEq_right] with z hz
      change finiteModelProjection Y htriv s (sy (inv z)) =
        finiteModelProjection Y htriv s z
      exact congrArg _ hz
    have hqAt := hcompSmooth.congr_of_eventuallyEq heqInv.symm
    simpa [x0, sy, hp] using hqAt
  intro x
  exact hqCont x

/-- Conjugating a commuting square of tangent maps by linear equivalences preserves
bijectivity of the induced quotient map, and produces the carried-range proof. -/
private theorem bijective_mapQ_conj {P₁ P₂ Q₁ Q₂ M₁ M₂ N₁ N₂ : Type*}
    [NormedAddCommGroup P₁] [NormedSpace ℂ P₁] [NormedAddCommGroup P₂] [NormedSpace ℂ P₂]
    [NormedAddCommGroup Q₁] [NormedSpace ℂ Q₁] [NormedAddCommGroup Q₂] [NormedSpace ℂ Q₂]
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁] [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    [NormedAddCommGroup N₁] [NormedSpace ℂ N₁] [NormedAddCommGroup N₂] [NormedSpace ℂ N₂]
    (A : P₁ →L[ℂ] P₂) (B : P₂ →L[ℂ] Q₂) (C : Q₁ →L[ℂ] Q₂)
    (A' : M₁ →L[ℂ] M₂) (B' : M₂ →L[ℂ] N₂) (C' : N₁ →L[ℂ] N₂)
    (α : P₁ ≃L[ℂ] M₁) (β : P₂ ≃L[ℂ] M₂) (gE : Q₂ ≃L[ℂ] N₂) (dE : Q₁ ≃L[ℂ] N₁)
    (h1 : β.toContinuousLinearMap.comp A = A'.comp α.toContinuousLinearMap)
    (h2 : gE.toContinuousLinearMap.comp B = B'.comp β.toContinuousLinearMap)
    (h3 : gE.toContinuousLinearMap.comp C = C'.comp dE.toContinuousLinearMap)
    (h : LinearMap.range A.toLinearMap ≤
      (LinearMap.range C.toLinearMap).comap B.toLinearMap) :
    ∃ h' : LinearMap.range A'.toLinearMap ≤
        (LinearMap.range C'.toLinearMap).comap B'.toLinearMap,
      Function.Bijective ((LinearMap.range A'.toLinearMap).mapQ
        (LinearMap.range C'.toLinearMap) B'.toLinearMap h') ↔
      Function.Bijective ((LinearMap.range A.toLinearMap).mapQ
        (LinearMap.range C.toLinearMap) B.toLinearMap h) := by
  have h1' : ∀ v : P₁, β (A v) = A' (α v) := by
    intro v
    have hh := DFunLike.congr_fun h1 v
    simpa [ContinuousLinearMap.comp_apply] using hh
  have h2' : ∀ v : P₂, gE (B v) = B' (β v) := by
    intro v
    have hh := DFunLike.congr_fun h2 v
    simpa [ContinuousLinearMap.comp_apply] using hh
  have h3' : ∀ v : Q₁, gE (C v) = C' (dE v) := by
    intro v
    have hh := DFunLike.congr_fun h3 v
    simpa [ContinuousLinearMap.comp_apply] using hh
  have hrA : LinearMap.range A'.toLinearMap =
      (LinearMap.range A.toLinearMap).map β.toContinuousLinearMap.toLinearMap := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨A (α.symm u), ⟨α.symm u, rfl⟩, ?_⟩
      show β (A (α.symm u)) = A' u
      rw [h1']
      simp
    · rintro ⟨p, ⟨v, rfl⟩, rfl⟩
      exact ⟨α v, (h1' v).symm⟩
  have hrC : LinearMap.range C'.toLinearMap =
      (LinearMap.range C.toLinearMap).map gE.toContinuousLinearMap.toLinearMap := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨C (dE.symm u), ⟨dE.symm u, rfl⟩, ?_⟩
      show gE (C (dE.symm u)) = C' u
      rw [h3']
      simp
    · rintro ⟨p, ⟨v, rfl⟩, rfl⟩
      exact ⟨dE v, (h3' v).symm⟩
  have h' : LinearMap.range A'.toLinearMap ≤
      (LinearMap.range C'.toLinearMap).comap B'.toLinearMap := by
    intro m hm
    rw [hrA] at hm
    obtain ⟨p, ⟨v, rfl⟩, rfl⟩ := hm
    show B' (β (A v)) ∈ LinearMap.range C'.toLinearMap
    rw [← h2', hrC]
    exact ⟨B (A v), h ⟨v, rfl⟩, rfl⟩
  refine ⟨h', ?_⟩
  rw [bijective_mapQ_iff, bijective_mapQ_iff]
  constructor
  · rintro ⟨hinj', hsurj'⟩
    constructor
    · intro q hq
      have hmem := hinj' (β q) (by
        rw [← h2', hrC]
        exact ⟨B q, hq, rfl⟩)
      rw [hrA] at hmem
      obtain ⟨p, hp, hpp⟩ := hmem
      obtain ⟨v, hv⟩ := hp
      refine ⟨v, ?_⟩
      apply β.injective
      exact (congrArg (fun t => β t) hv).trans hpp
    · intro w
      obtain ⟨m, hm⟩ := hsurj' (gE w)
      refine ⟨β.symm m, ?_⟩
      have hm2 : gE (B (β.symm m)) - gE w ∈ LinearMap.range C'.toLinearMap := by
        rw [h2']
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        exact hm
      rw [hrC] at hm2
      obtain ⟨c, hc, hcc⟩ := hm2
      obtain ⟨t, ht⟩ := hc
      refine ⟨t, ?_⟩
      apply gE.injective
      show gE (C t) = gE (B (β.symm m) - w)
      rw [map_sub]
      exact (congrArg (fun t => gE t) ht).trans hcc
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro m hm
      have hB : B (β.symm m) ∈ LinearMap.range C.toLinearMap := by
        have hm2 : gE (B (β.symm m)) ∈ LinearMap.range C'.toLinearMap := by
          rw [h2']
          simp only [ContinuousLinearEquiv.apply_symm_apply]
          exact hm
        rw [hrC] at hm2
        obtain ⟨c, hc, hcc⟩ := hm2
        have hbc : B (β.symm m) = c := gE.injective hcc.symm
        rw [hbc]
        exact hc
      have hmem := hinj (β.symm m) hB
      rw [hrA]
      exact ⟨β.symm m, hmem, by simp⟩
    · intro w'
      obtain ⟨w, rfl⟩ := gE.surjective w'
      obtain ⟨p₂, hp₂⟩ := hsurj w
      refine ⟨β p₂, ?_⟩
      rw [hrC]
      refine ⟨B p₂ - w, hp₂, ?_⟩
      show gE (B p₂ - w) = B' (β p₂) - gE w
      rw [← h2']
      simp [map_sub]

/-- Product with the identity on the first factor preserves bijectivity of the induced
quotient map. -/
private theorem bijective_mapQ_prodMap_id {E F G H D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    (A : F →L[ℂ] G) (B : G →L[ℂ] H) (C : D →L[ℂ] H)
    (h : LinearMap.range A.toLinearMap ≤
      (LinearMap.range C.toLinearMap).comap B.toLinearMap) :
    ∃ h' : LinearMap.range ((ContinuousLinearMap.id ℂ E).prodMap A).toLinearMap ≤
        (LinearMap.range ((ContinuousLinearMap.id ℂ E).prodMap C).toLinearMap).comap
          ((ContinuousLinearMap.id ℂ E).prodMap B).toLinearMap,
      Function.Bijective ((LinearMap.range
        ((ContinuousLinearMap.id ℂ E).prodMap A).toLinearMap).mapQ
        (LinearMap.range ((ContinuousLinearMap.id ℂ E).prodMap C).toLinearMap)
        (((ContinuousLinearMap.id ℂ E).prodMap B).toLinearMap) h') ↔
      Function.Bijective ((LinearMap.range A.toLinearMap).mapQ
        (LinearMap.range C.toLinearMap) B.toLinearMap h) := by
  have hprodA : ∀ (u : E) (v : F),
      ((ContinuousLinearMap.id ℂ E).prodMap A) (u, v) = (u, A v) := fun u v => rfl
  have hprodB : ∀ (u : E) (v : G),
      ((ContinuousLinearMap.id ℂ E).prodMap B) (u, v) = (u, B v) := fun u v => rfl
  have hprodC : ∀ (u : E) (v : D),
      ((ContinuousLinearMap.id ℂ E).prodMap C) (u, v) = (u, C v) := fun u v => rfl
  have h' : LinearMap.range ((ContinuousLinearMap.id ℂ E).prodMap A).toLinearMap ≤
      (LinearMap.range ((ContinuousLinearMap.id ℂ E).prodMap C).toLinearMap).comap
        ((ContinuousLinearMap.id ℂ E).prodMap B).toLinearMap := by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    show ((ContinuousLinearMap.id ℂ E).prodMap B)
        (((ContinuousLinearMap.id ℂ E).prodMap A) (u, v)) ∈
      LinearMap.range ((ContinuousLinearMap.id ℂ E).prodMap C).toLinearMap
    rw [hprodA, hprodB]
    obtain ⟨w, hw⟩ := h ⟨v, rfl⟩
    exact ⟨(u, w), Prod.ext rfl hw⟩
  refine ⟨h', ?_⟩
  rw [bijective_mapQ_iff, bijective_mapQ_iff]
  constructor
  · rintro ⟨hinj', hsurj'⟩
    constructor
    · intro v hv
      have hmem := hinj' (0, v) (by
        rw [hprodB]
        obtain ⟨w, hw⟩ := hv
        exact ⟨(0, w), Prod.ext rfl hw⟩)
      obtain ⟨⟨u, w⟩, hw⟩ := hmem
      exact ⟨w, (Prod.ext_iff.mp hw).2⟩
    · intro w
      obtain ⟨x, hx⟩ := hsurj' (0, w)
      refine ⟨x.2, ?_⟩
      obtain ⟨⟨u, t⟩, ht⟩ := hx
      refine ⟨t, ?_⟩
      have ht2 : C t = B x.2 - w := (Prod.ext_iff.mp ht).2
      exact ht2
  · rintro ⟨hinj, hsurj⟩
    constructor
    · rintro ⟨u, v⟩ hv
      obtain ⟨⟨u', w⟩, hw⟩ := hv
      have hw2 : C w = B v := (Prod.ext_iff.mp hw).2
      have hBv : B v ∈ LinearMap.range C.toLinearMap :=
        ⟨w, hw2⟩
      obtain ⟨t, ht⟩ := hinj v hBv
      exact ⟨(u, t), Prod.ext rfl ht⟩
    · rintro ⟨u, w⟩
      obtain ⟨v, hv⟩ := hsurj w
      obtain ⟨t, ht⟩ := hv
      refine ⟨(u, v), ⟨(0, t), ?_⟩⟩
      exact Prod.ext (by simp) ht

/-- Differentiating a commuting square of holomorphic maps carries the tangent range
of the lower map into the comap of the tangent range of the upper right map. -/
private theorem range_mfderiv_le_comap_of_comp_eq
    {P D X Y : Type} [TopologicalSpace P] [TopologicalSpace D] [TopologicalSpace X]
    [TopologicalSpace Y]
    {p d x y : ℕ} [ChartedSpace (Fin p → ℂ) P] [ChartedSpace (Fin d → ℂ) D]
    [ChartedSpace (Fin x → ℂ) X] [ChartedSpace (Fin y → ℂ) Y]
    {a : P → D} {b : P → X} {j : D → Y} {f : X → Y}
    (ha : ContMDiff 𝓘(ℂ, Fin p → ℂ) 𝓘(ℂ, Fin d → ℂ) ω a)
    (hb : ContMDiff 𝓘(ℂ, Fin p → ℂ) 𝓘(ℂ, Fin x → ℂ) ω b)
    (hj : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin y → ℂ) ω j)
    (hf : ContMDiff 𝓘(ℂ, Fin x → ℂ) 𝓘(ℂ, Fin y → ℂ) ω f)
    (hfun : f ∘ b = j ∘ a) (z : P) :
    LinearMap.range (mfderiv 𝓘(ℂ, Fin p → ℂ) 𝓘(ℂ, Fin x → ℂ) b z).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin y → ℂ) j (a z)).toLinearMap).comap
        (mfderiv 𝓘(ℂ, Fin x → ℂ) 𝓘(ℂ, Fin y → ℂ) f (b z)).toLinearMap := by
  have hn0 : ω ≠ 0 := by simp
  rintro _ ⟨v, rfl⟩
  have e1 := mfderiv_comp z (hf.mdifferentiableAt hn0) (hb.mdifferentiableAt hn0)
  have e2 := mfderiv_comp z (hj.mdifferentiableAt hn0) (ha.mdifferentiableAt hn0)
  rw [hfun] at e1
  have hh2 : mfderiv 𝓘(ℂ, Fin x → ℂ) 𝓘(ℂ, Fin y → ℂ) f (b z)
        (mfderiv 𝓘(ℂ, Fin p → ℂ) 𝓘(ℂ, Fin x → ℂ) b z v) =
      mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin y → ℂ) j (a z)
        (mfderiv 𝓘(ℂ, Fin p → ℂ) 𝓘(ℂ, Fin d → ℂ) a z v) :=
    DFunLike.congr_fun (e1.symm.trans e2) v
  exact ⟨mfderiv _ _ a z v, hh2.symm⟩

/-- Conjugating differentials by a commuting square of holomorphic maps over a
product chart: if `stage ∘ sy = sz ∘ (id × f)`, then the differential of `sz`
composed with `id × df` equals the differential of `stage` composed with `dsy`. -/
private theorem mfderiv_comp_conj_of_comp_eq
    {Y Zf Sf Sg : Type}
    [TopologicalSpace Y] [TopologicalSpace Zf] [TopologicalSpace Sf] [TopologicalSpace Sg]
    {s d e a c : ℕ}
    [ChartedSpace (Fin d → ℂ) Y] [ChartedSpace (Fin e → ℂ) Zf]
    [ChartedSpace (Fin a → ℂ) Sf] [ChartedSpace (Fin c → ℂ) Sg]
    {sy : (Fin s → ℂ) × Y → Sf} {sz : (Fin s → ℂ) × Zf → Sg} {stage : Sf → Sg}
    {f : Y → Zf}
    (hsy : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin a → ℂ) ω sy)
    (hsz : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin c → ℂ) ω sz)
    (hstage : ContMDiff 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin c → ℂ) ω stage)
    (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (hfun : stage ∘ sy = sz ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f)
    (w : Fin s → ℂ) (y : Y) :
    (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin c → ℂ) sz (w, f y)).comp
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)) =
    (mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin c → ℂ) stage (sy (w, y))).comp
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin a → ℂ) sy (w, y)) := by
  have hn0 : ω ≠ 0 := by simp
  have e1 := mfderiv_comp (w, y) (hstage.mdifferentiableAt hn0) (hsy.mdifferentiableAt hn0)
  have e2 := mfderiv_comp (w, y) (hsz.mdifferentiableAt hn0)
    (MDifferentiableAt.prodMap mdifferentiableAt_id (hf.mdifferentiableAt hn0))
  rw [hfun] at e1
  simp only [Prod.map_apply] at e2
  exact e2.symm.trans e1

/-- The product-with-identity tangent range condition follows from the fibre-level
range condition, by the product formula for differentials. -/
private theorem range_mfderiv_prodMap_le_comap
    {Y₁ Y₂ Z₁ Z₂ : Type}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {s d₁ d₂ e₁ e₂ : ℕ}
    [ChartedSpace (Fin d₁ → ℂ) Y₁] [ChartedSpace (Fin d₂ → ℂ) Y₂]
    [ChartedSpace (Fin e₁ → ℂ) Z₁] [ChartedSpace (Fin e₂ → ℂ) Z₂]
    {jOrd : Y₁ → Y₂} {spec : Y₂ → Z₂} {jhat : Z₁ → Z₂}
    (hjOrd : ContMDiff 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) ω jOrd)
    (hspec : ContMDiff 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) ω spec)
    (hjhat : ContMDiff 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) ω jhat)
    (w : Fin s → ℂ) (y : Y₁) (bTop : Y₁ → Z₁)
    (hcPt : LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y).toLinearMap ≤
        (LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
          jhat (bTop y)).toLinearMap).comap
          (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap) :
    LinearMap.range
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y)).toLinearMap ≤
      (LinearMap.range
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y)).toLinearMap).comap
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y)).toLinearMap := by
  have hn0 : ω ≠ 0 := by simp
  have e1 : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y) =
      (ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin s → ℂ) w)).prodMap
        (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y) := by
    rw [mfderiv_prodMap mdifferentiableAt_id (hjOrd.mdifferentiableAt hn0), mfderiv_id]
  have e2 : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y) =
      (ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin s → ℂ) w)).prodMap
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)) := by
    rw [mfderiv_prodMap mdifferentiableAt_id (hspec.mdifferentiableAt hn0), mfderiv_id]
  have e3 : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y) =
      (ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin s → ℂ) w)).prodMap
        (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) jhat (bTop y)) := by
    rw [mfderiv_prodMap mdifferentiableAt_id (hjhat.mdifferentiableAt hn0), mfderiv_id]
  rw [e1, e2, e3]
  rintro _ ⟨⟨u, v⟩, rfl⟩
  obtain ⟨t, ht⟩ := hcPt ⟨v, rfl⟩
  exact ⟨(u, t), Prod.ext rfl ht⟩

/-- Criterion conditions for the product-chart quotient map, from the fibre-level
isomorphism via the product formula for differentials. -/
private theorem prodMapCLM_criterion_of_hpoint
    {Y₁ Y₂ Z₁ Z₂ : Type}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {s d₁ d₂ e₁ e₂ : ℕ}
    [ChartedSpace (Fin d₁ → ℂ) Y₁] [ChartedSpace (Fin d₂ → ℂ) Y₂]
    [ChartedSpace (Fin e₁ → ℂ) Z₁] [ChartedSpace (Fin e₂ → ℂ) Z₂]
    {jOrd : Y₁ → Y₂} {spec : Y₂ → Z₂} {jhat : Z₁ → Z₂}
    (hjOrd : ContMDiff 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) ω jOrd)
    (hspec : ContMDiff 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) ω spec)
    (hjhat : ContMDiff 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) ω jhat)
    (w : Fin s → ℂ) (y : Y₁) (bTop : Y₁ → Z₁)
    (hcPt : LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
        jOrd y).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
        jhat (bTop y)).toLinearMap).comap
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap)
    (hpoint : Function.Bijective ((LinearMap.range
        (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y).toLinearMap).mapQ
        (LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
          jhat (bTop y)).toLinearMap)
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap hcPt)) :
    (∀ v : (Fin s → ℂ) × TangentSpace 𝓘(ℂ, Fin d₂ → ℂ) (jOrd y),
      ((ContinuousLinearMap.id ℂ (Fin s → ℂ)).prodMap
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y))) v ∈
        LinearMap.range ((ContinuousLinearMap.id ℂ (Fin s → ℂ)).prodMap
          (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) jhat (bTop y))).toLinearMap →
      v ∈ LinearMap.range ((ContinuousLinearMap.id ℂ (Fin s → ℂ)).prodMap
        (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y)).toLinearMap) ∧
    (∀ w : (Fin s → ℂ) × TangentSpace 𝓘(ℂ, Fin e₂ → ℂ) (spec (jOrd y)),
      ∃ v : (Fin s → ℂ) × TangentSpace 𝓘(ℂ, Fin d₂ → ℂ) (jOrd y),
      ((ContinuousLinearMap.id ℂ (Fin s → ℂ)).prodMap
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y))) v - w ∈
        LinearMap.range ((ContinuousLinearMap.id ℂ (Fin s → ℂ)).prodMap
          (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) jhat (bTop y))).toLinearMap) := by
  have hinj : ∀ v : TangentSpace 𝓘(ℂ, Fin d₂ → ℂ) (jOrd y),
      mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y) v ∈
        LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
          jhat (bTop y)).toLinearMap →
      v ∈ LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
        jOrd y).toLinearMap := by
    intro v hv
    have h0 : ((LinearMap.range
        (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y).toLinearMap).mapQ
        (LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
          jhat (bTop y)).toLinearMap)
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap hcPt)
        (Submodule.Quotient.mk v) = 0 := by
      have hh := DFunLike.congr_fun (Submodule.mapQ_mkQ
        (p := LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
          jOrd y).toLinearMap)
        (q := LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
          jhat (bTop y)).toLinearMap)
        (f := (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap)
        (h := hcPt)) v
      have hmk : Submodule.Quotient.mk
          ((mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap v) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hv
      exact hh.trans hmk
    have h00 := hpoint.1 (a₁ := Submodule.Quotient.mk v) (a₂ := 0) (by rw [h0, map_zero])
    rwa [Submodule.Quotient.mk_eq_zero] at h00
  have hsurj : ∀ w : TangentSpace 𝓘(ℂ, Fin e₂ → ℂ) (spec (jOrd y)),
      ∃ v : TangentSpace 𝓘(ℂ, Fin d₂ → ℂ) (jOrd y),
        mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y) v - w ∈
          LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
            jhat (bTop y)).toLinearMap := by
    intro w
    obtain ⟨c, hc⟩ := hpoint.2 (Submodule.Quotient.mk w)
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine ⟨v, ?_⟩
    have hh := DFunLike.congr_fun (Submodule.mapQ_mkQ
      (p := LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
        jOrd y).toLinearMap)
      (q := LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
        jhat (bTop y)).toLinearMap)
      (f := (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap)
      (h := hcPt)) v
    exact (Submodule.Quotient.eq _).mp (hh.symm.trans hc)
  constructor
  · rintro ⟨u, v₂⟩ hv
    obtain ⟨⟨u', t⟩, ht⟩ := hv
    have ht2 : mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) jhat (bTop y) t =
        mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y) v₂ :=
      congrArg Prod.snd ht
    obtain ⟨t₂, ht₂⟩ := hinj v₂ ⟨t, ht2⟩
    exact ⟨(u, t₂), Prod.ext rfl ht₂⟩
  · rintro ⟨u, w₂⟩
    obtain ⟨v₂, hv₂⟩ := hsurj w₂
    obtain ⟨t, ht⟩ := hv₂
    refine ⟨(u, v₂), ⟨(0, t), ?_⟩⟩
    exact Prod.ext (by simp) ht

/-- Transport of the fibre-level quotient isomorphism to product charts via the
product formula for differentials, in criterion form. -/
private theorem bijective_mapQ_prodMap_mfderiv
    {Y₁ Y₂ Z₁ Z₂ : Type}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    {s d₁ d₂ e₁ e₂ : ℕ}
    [ChartedSpace (Fin d₁ → ℂ) Y₁] [ChartedSpace (Fin d₂ → ℂ) Y₂]
    [ChartedSpace (Fin e₁ → ℂ) Z₁] [ChartedSpace (Fin e₂ → ℂ) Z₂]
    {jOrd : Y₁ → Y₂} {spec : Y₂ → Z₂} {jhat : Z₁ → Z₂}
    (hjOrd : ContMDiff 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) ω jOrd)
    (hspec : ContMDiff 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) ω spec)
    (hjhat : ContMDiff 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) ω jhat)
    (w : Fin s → ℂ) (y : Y₁) (bTop : Y₁ → Z₁)
    (hcPt : LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
        jOrd y).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
        jhat (bTop y)).toLinearMap).comap
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap)
    (hcoord : LinearMap.range
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y)).toLinearMap ≤
      (LinearMap.range
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y)).toLinearMap).comap
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y)).toLinearMap)
    (hpoint : Function.Bijective ((LinearMap.range
        (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y).toLinearMap).mapQ
        (LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
          jhat (bTop y)).toLinearMap)
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap hcPt)) :
    Function.Bijective ((LinearMap.range
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y)).toLinearMap).mapQ
        (LinearMap.range
          (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
            (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y)).toLinearMap)
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y)).toLinearMap
        hcoord) := by
  have hn0 : ω ≠ 0 := by simp
  have e1 : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y) =
      (ContinuousLinearMap.id ℂ (Fin s → ℂ)).prodMap
        (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y) :=
    (mfderiv_prodMap mdifferentiableAt_id (hjOrd.mdifferentiableAt hn0)).trans
      (congrArg (fun g : TangentSpace 𝓘(ℂ, Fin s → ℂ) w →L[ℂ] TangentSpace 𝓘(ℂ, Fin s → ℂ) w =>
        g.prodMap (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y)) mfderiv_id)
  have e2 : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, (jOrd y)) =
      (ContinuousLinearMap.id ℂ (Fin s → ℂ)).prodMap
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)) :=
    (mfderiv_prodMap mdifferentiableAt_id (hspec.mdifferentiableAt hn0)).trans
      (congrArg (fun g : TangentSpace 𝓘(ℂ, Fin s → ℂ) w →L[ℂ] TangentSpace 𝓘(ℂ, Fin s → ℂ) w =>
        g.prodMap (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y))) mfderiv_id)
  have e3 : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, (bTop y)) =
      (ContinuousLinearMap.id ℂ (Fin s → ℂ)).prodMap
        (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) jhat (bTop y)) :=
    (mfderiv_prodMap mdifferentiableAt_id (hjhat.mdifferentiableAt hn0)).trans
      (congrArg (fun g : TangentSpace 𝓘(ℂ, Fin s → ℂ) w →L[ℂ] TangentSpace 𝓘(ℂ, Fin s → ℂ) w =>
        g.prodMap (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) jhat (bTop y))) mfderiv_id)
  have hcrit := prodMapCLM_criterion_of_hpoint hjOrd hspec hjhat w y bTop hcPt hpoint
  refine ⟨?_, ?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    have hh := DFunLike.congr_fun (Submodule.mapQ_mkQ
      (p := LinearMap.range (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y)).toLinearMap)
      (q := LinearMap.range (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y)).toLinearMap)
      (f := (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y)).toLinearMap)
      (h := hcoord)) v
    have ht2 : Submodule.Quotient.mk
        ((mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y)).toLinearMap v) = 0 :=
      hh.symm.trans ht
    have ht2 := (Submodule.Quotient.mk_eq_zero _).mp ht2
    rw [e2, e3] at ht2
    have hv := hcrit.1 v ht2
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [e1]
    exact hv
  · intro w
    obtain ⟨w', rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨v, hv⟩ := hcrit.2 w'
    refine ⟨Submodule.Quotient.mk v, ?_⟩
    have hh := DFunLike.congr_fun (Submodule.mapQ_mkQ
      (p := LinearMap.range (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y)).toLinearMap)
      (q := LinearMap.range (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y)).toLinearMap)
      (f := (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y)).toLinearMap)
      (h := hcoord)) v
    refine hh.trans ?_
    apply (Submodule.Quotient.eq _).mpr
    rw [e2, e3]
    exact hv

/-- Assembly of the stage normal-line isomorphism. The product-with-identity range
condition is derived from the fibre-level range condition by the product formula for
differentials; transporting the fibre-level normal-line isomorphism along the
conjugated square then gives the stage range condition and bijectivity of the stage
normal-line map. -/
private theorem bijective_mapQ_stage_conj
    {Y₁ Y₂ Z₁ Z₂ S₁ S₂ T₁ T₂ : Type}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace T₁] [TopologicalSpace T₂]
    {s d₁ d₂ e₁ e₂ a₁ a₂ b₁ b₂ : ℕ}
    [ChartedSpace (Fin d₁ → ℂ) Y₁] [ChartedSpace (Fin d₂ → ℂ) Y₂]
    [ChartedSpace (Fin e₁ → ℂ) Z₁] [ChartedSpace (Fin e₂ → ℂ) Z₂]
    [ChartedSpace (Fin a₁ → ℂ) S₁] [ChartedSpace (Fin a₂ → ℂ) S₂]
    [ChartedSpace (Fin b₁ → ℂ) T₁] [ChartedSpace (Fin b₂ → ℂ) T₂]
    {jOrd : Y₁ → Y₂} {spec : Y₂ → Z₂} {jhat : Z₁ → Z₂} {bTop : Y₁ → Z₁}
    {jStage : S₁ → S₂} {bStage : S₁ → T₁} {specStage : S₂ → T₂} {jhatStage : T₁ → T₂}
    (hjOrd : ContMDiff 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) ω jOrd)
    (hspec : ContMDiff 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) ω spec)
    (hjhat : ContMDiff 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) ω jhat)
    (w : Fin s → ℂ) (y : Y₁) (p : S₁)
    (α : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ)) (w, y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin a₁ → ℂ) p)
    (β : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (w, jOrd y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin a₂ → ℂ) (jStage p))
    (gE : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ)) (w, spec (jOrd y)) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin b₂ → ℂ) (jhatStage (bStage p)))
    (dE : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ)) (w, bTop y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin b₁ → ℂ) (bStage p))
    (h1eq : β.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y)) =
      (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).comp
        α.toContinuousLinearMap)
    (h2eq : gE.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y)) =
      (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage (jStage p)).comp
        β.toContinuousLinearMap)
    (h3eq : gE.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y)) =
      (mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) jhatStage (bStage p)).comp
        dE.toContinuousLinearMap)
    (hcPt : LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
        jOrd y).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
        jhat (bTop y)).toLinearMap).comap
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap)
    (hpoint : Function.Bijective ((LinearMap.range
        (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y).toLinearMap).mapQ
        (LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
          jhat (bTop y)).toLinearMap)
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap hcPt)) :
    ∃ hcarry : LinearMap.range
        (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ)
        jhatStage (bStage p)).toLinearMap).comap
        (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage (jStage p)).toLinearMap,
      Function.Bijective ((LinearMap.range
          (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).toLinearMap).mapQ
          (LinearMap.range (mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ)
            jhatStage (bStage p)).toLinearMap)
          (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage
            (jStage p)).toLinearMap hcarry) := by
  have hn0 : ω ≠ 0 := by simp
  letI : ChartedSpace (ModelProd (Fin s → ℂ) (Fin d₁ → ℂ)) ((Fin s → ℂ) × Y₁) :=
    prodChartedSpace (Fin s → ℂ) (Fin s → ℂ) (Fin d₁ → ℂ) Y₁
  letI : ChartedSpace (ModelProd (Fin s → ℂ) (Fin d₂ → ℂ)) ((Fin s → ℂ) × Y₂) :=
    prodChartedSpace (Fin s → ℂ) (Fin s → ℂ) (Fin d₂ → ℂ) Y₂
  letI : ChartedSpace (ModelProd (Fin s → ℂ) (Fin e₁ → ℂ)) ((Fin s → ℂ) × Z₁) :=
    prodChartedSpace (Fin s → ℂ) (Fin s → ℂ) (Fin e₁ → ℂ) Z₁
  letI : ChartedSpace (ModelProd (Fin s → ℂ) (Fin e₂ → ℂ)) ((Fin s → ℂ) × Z₂) :=
    prodChartedSpace (Fin s → ℂ) (Fin s → ℂ) (Fin e₂ → ℂ) Z₂
  have hcoord : LinearMap.range
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y)).toLinearMap ≤
      (LinearMap.range
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y)).toLinearMap).comap
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y)).toLinearMap :=
    range_mfderiv_prodMap_le_comap hjOrd hspec hjhat w y bTop hcPt
  have hconj := @bijective_mapQ_conj
    (TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ)) (w, y))
    (TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (w, jOrd y))
    (TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ)) (w, bTop y))
    (TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ)) (w, spec (jOrd y)))
    (TangentSpace 𝓘(ℂ, Fin a₁ → ℂ) p)
    (TangentSpace 𝓘(ℂ, Fin a₂ → ℂ) (jStage p))
    (TangentSpace 𝓘(ℂ, Fin b₁ → ℂ) (bStage p))
    (TangentSpace 𝓘(ℂ, Fin b₂ → ℂ) (jhatStage (bStage p)))
    (@Prod.normedAddCommGroup (Fin s → ℂ) (Fin d₁ → ℂ) _ _)
    (@Prod.normedSpace ℂ (Fin s → ℂ) (Fin d₁ → ℂ) _ _ _ _ _)
    (@Prod.normedAddCommGroup (Fin s → ℂ) (Fin d₂ → ℂ) _ _)
    (@Prod.normedSpace ℂ (Fin s → ℂ) (Fin d₂ → ℂ) _ _ _ _ _)
    (@Prod.normedAddCommGroup (Fin s → ℂ) (Fin e₁ → ℂ) _ _)
    (@Prod.normedSpace ℂ (Fin s → ℂ) (Fin e₁ → ℂ) _ _ _ _ _)
    (@Prod.normedAddCommGroup (Fin s → ℂ) (Fin e₂ → ℂ) _ _)
    (@Prod.normedSpace ℂ (Fin s → ℂ) (Fin e₂ → ℂ) _ _ _ _ _)
    (@Pi.normedAddCommGroup (Fin a₁) (fun _ => ℂ) _ _)
    (@Pi.normedSpace ℂ _ (Fin a₁) (fun _ => ℂ) _ _ _)
    (@Pi.normedAddCommGroup (Fin a₂) (fun _ => ℂ) _ _)
    (@Pi.normedSpace ℂ _ (Fin a₂) (fun _ => ℂ) _ _ _)
    (@Pi.normedAddCommGroup (Fin b₁) (fun _ => ℂ) _ _)
    (@Pi.normedSpace ℂ _ (Fin b₁) (fun _ => ℂ) _ _ _)
    (@Pi.normedAddCommGroup (Fin b₂) (fun _ => ℂ) _ _)
    (@Pi.normedSpace ℂ _ (Fin b₂) (fun _ => ℂ) _ _ _)
    (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
      (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y))
    (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
      (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y))
    (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
      (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y))
    (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p)
    (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage (jStage p))
    (mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) jhatStage (bStage p))
    α β gE dE h1eq h2eq h3eq hcoord
  obtain ⟨hcarry', hiff⟩ := hconj
  refine ⟨hcarry', hiff.mpr ?_⟩
  exact bijective_mapQ_prodMap_mfderiv hjOrd hspec hjhat w y bTop hcPt hcoord hpoint

/-- Transfer of the special-square normal-line isomorphism from the fibre square to
finite Borel stages in normalized product charts. -/
private theorem bijective_mapQ_stage_special
    {Y₁ Y₂ Z₁ Z₂ S₁ S₂ T₁ T₂ : Type}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace T₁] [TopologicalSpace T₂]
    {s d₁ d₂ e₁ e₂ a₁ a₂ b₁ b₂ : ℕ}
    [ChartedSpace (Fin d₁ → ℂ) Y₁] [ChartedSpace (Fin d₂ → ℂ) Y₂]
    [ChartedSpace (Fin e₁ → ℂ) Z₁] [ChartedSpace (Fin e₂ → ℂ) Z₂]
    [ChartedSpace (Fin a₁ → ℂ) S₁] [ChartedSpace (Fin a₂ → ℂ) S₂]
    [ChartedSpace (Fin b₁ → ℂ) T₁] [ChartedSpace (Fin b₂ → ℂ) T₂]
    {sy : (Fin s → ℂ) × Y₁ → S₁} {sB : (Fin s → ℂ) × Y₂ → S₂}
    {sDhat : (Fin s → ℂ) × Z₁ → T₁} {sW : (Fin s → ℂ) × Z₂ → T₂}
    {jOrd : Y₁ → Y₂} {spec : Y₂ → Z₂} {jhat : Z₁ → Z₂} {bTop : Y₁ → Z₁}
    {jStage : S₁ → S₂} {bStage : S₁ → T₁} {specStage : S₂ → T₂} {jhatStage : T₁ → T₂}
    (hsy : IsLocalDiffeomorph (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
      𝓘(ℂ, Fin a₁ → ℂ) ω sy)
    (hsB : IsLocalDiffeomorph (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
      𝓘(ℂ, Fin a₂ → ℂ) ω sB)
    (hsDhat : IsLocalDiffeomorph (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
      𝓘(ℂ, Fin b₁ → ℂ) ω sDhat)
    (hsW : IsLocalDiffeomorph (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
      𝓘(ℂ, Fin b₂ → ℂ) ω sW)
    (hjOrd : ContMDiff 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) ω jOrd)
    (hspec : ContMDiff 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) ω spec)
    (hjhat : ContMDiff 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) ω jhat)
    (hbTop : ContMDiff 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin e₁ → ℂ) ω bTop)
    (hjStage : ContMDiff 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) ω jStage)
    (hbStage : ContMDiff 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin b₁ → ℂ) ω bStage)
    (hspecStage : ContMDiff 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) ω specStage)
    (hjhatStage : ContMDiff 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) ω jhatStage)
    (hfun1 : jStage ∘ sy = sB ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd)
    (hfun0 : bStage ∘ sy = sDhat ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) bTop)
    (hfun2 : specStage ∘ sB = sW ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec)
    (hfun3 : jhatStage ∘ sDhat = sW ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat)
    (hfunPt : spec ∘ jOrd = jhat ∘ bTop)
    (w : Fin s → ℂ) (y : Y₁) (p : S₁) (hp : sy (w, y) = p)
    (hpt2 : sB (w, jOrd y) = jStage p)
    (hpt0 : sDhat (w, bTop y) = bStage p)
    (hgEx : sW (w, spec (jOrd y)) = jhatStage (bStage p))
    (hpoint : Function.Bijective ((LinearMap.range
        (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y).toLinearMap).mapQ
        (LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
          jhat (bTop y)).toLinearMap)
        (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap
        (range_mfderiv_le_comap_of_comp_eq hbTop hjOrd hjhat hspec hfunPt y))) :
    ∃ hcarry : LinearMap.range
        (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ)
        jhatStage (bStage p)).toLinearMap).comap
        (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage (jStage p)).toLinearMap,
      Function.Bijective ((LinearMap.range
          (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).toLinearMap).mapQ
          (LinearMap.range (mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ)
            jhatStage (bStage p)).toLinearMap)
          (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage
            (jStage p)).toLinearMap hcarry) := by
  have hn0 : ω ≠ 0 := by simp
  obtain ⟨α, hα⟩ : ∃ e : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ)) (w, y) ≃L[ℂ]
        TangentSpace 𝓘(ℂ, Fin a₁ → ℂ) (p),
      e.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ)) 𝓘(ℂ, Fin a₁ → ℂ) sy (w, y) := by
    subst hp
    exact hsy.isInvertible_mfderiv (by simp) _
  obtain ⟨β, hβ⟩ : ∃ e : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (w, jOrd y) ≃L[ℂ]
        TangentSpace 𝓘(ℂ, Fin a₂ → ℂ) (jStage p),
      e.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) 𝓘(ℂ, Fin a₂ → ℂ) sB (w, jOrd y) := by
    rw [← hpt2]
    exact hsB.isInvertible_mfderiv (by simp) _
  obtain ⟨gE, hgE⟩ : ∃ e : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ)) (w, spec (jOrd y)) ≃L[ℂ]
        TangentSpace 𝓘(ℂ, Fin b₂ → ℂ) (jhatStage (bStage p)),
      e.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ)) 𝓘(ℂ, Fin b₂ → ℂ) sW (w, spec (jOrd y)) := by
    rw [← hgEx]
    exact hsW.isInvertible_mfderiv (by simp) _
  obtain ⟨dE, hdE⟩ : ∃ e : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ)) (w, bTop y) ≃L[ℂ]
        TangentSpace 𝓘(ℂ, Fin b₁ → ℂ) (bStage p),
      e.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ)) 𝓘(ℂ, Fin b₁ → ℂ) sDhat (w, bTop y) := by
    rw [← hpt0]
    exact hsDhat.isInvertible_mfderiv (by simp) _
  have h1eq : β.toContinuousLinearMap.comp
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y)) =
      (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).comp
        α.toContinuousLinearMap := by
    have e := mfderiv_comp_conj_of_comp_eq hsy.contMDiff hsB.contMDiff
      hjStage hjOrd hfun1 w y
    rw [hp] at e
    ext v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      DFunLike.congr_fun hβ _, DFunLike.congr_fun hα v]
    exact DFunLike.congr_fun e v
  have h2eq : gE.toContinuousLinearMap.comp
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y)) =
      (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage (jStage p)).comp
        β.toContinuousLinearMap := by
    have e := mfderiv_comp_conj_of_comp_eq hsB.contMDiff hsW.contMDiff
      hspecStage hspec hfun2 w (jOrd y)
    rw [hpt2] at e
    ext v
    change gE.toContinuousLinearMap
        ((mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) spec) (w, jOrd y)) v) =
      mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage (jStage p)
        (β.toContinuousLinearMap v)
    rw [DFunLike.congr_fun hgE _, DFunLike.congr_fun hβ v]
    exact DFunLike.congr_fun e v
  have h3eq : gE.toContinuousLinearMap.comp
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y)) =
      (mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) jhatStage (bStage p)).comp
        dE.toContinuousLinearMap := by
    have e := mfderiv_comp_conj_of_comp_eq hsDhat.contMDiff hsW.contMDiff
      hjhatStage hjhat hfun3 w (bTop y)
    have hptS : sW (w, jhat (bTop y)) = jhatStage (bStage p) :=
      (congrArg (fun z => sW (w, z)) (congrFun hfunPt y).symm).trans hgEx
    rw [hpt0] at e
    ext v
    have hmf : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
        𝓘(ℂ, Fin b₂ → ℂ) sW (w, jhat (bTop y)) =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
          𝓘(ℂ, Fin b₂ → ℂ) sW (w, spec (jOrd y)) := by
      rw [show spec (jOrd y) = jhat (bTop y) from congrFun hfunPt y]
    have step1 : gE.toContinuousLinearMap
        ((mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y)) v) =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ)) 𝓘(ℂ, Fin b₂ → ℂ) sW
          (w, spec (jOrd y))
          ((mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
            (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y)) v) :=
      DFunLike.congr_fun hgE _
    have step2 : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
          𝓘(ℂ, Fin b₂ → ℂ) sW (w, spec (jOrd y))
          ((mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₁ → ℂ))
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e₂ → ℂ))
            (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jhat) (w, bTop y)) v) =
        mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) jhatStage (bStage p)
          (dE.toContinuousLinearMap v) := by
      rw [DFunLike.congr_fun hdE v, ← hmf]
      exact DFunLike.congr_fun e v
    exact step1.trans step2
  have hcPt : LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
      jOrd y).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin e₁ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ)
        jhat (bTop y)).toLinearMap).comap
      (mfderiv 𝓘(ℂ, Fin d₂ → ℂ) 𝓘(ℂ, Fin e₂ → ℂ) spec (jOrd y)).toLinearMap :=
    range_mfderiv_le_comap_of_comp_eq hbTop hjOrd hjhat hspec hfunPt y
  exact bijective_mapQ_stage_conj hjOrd hspec hjhat w y p α β gE dE h1eq h2eq h3eq
    hcPt hpoint

/-- Transfer of the projection-square normal-line isomorphism from the fibre square
(where it is the identity on the normal quotient) to finite Borel stages, in
normalized product charts where the projections are the second projections. -/
private theorem bijective_mapQ_stage_projection
    {Y Z S₁ S₂ : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace S₁] [TopologicalSpace S₂]
    {s d₁ d₂ a₁ a₂ : ℕ}
    [ChartedSpace (Fin d₁ → ℂ) Y] [ChartedSpace (Fin d₂ → ℂ) Z]
    [ChartedSpace (Fin a₁ → ℂ) S₁] [ChartedSpace (Fin a₂ → ℂ) S₂]
    {sy : (Fin s → ℂ) × Y → S₁} {sB : (Fin s → ℂ) × Z → S₂}
    {jOrd : Y → Z} {jStage : S₁ → S₂} {proj₁ : S₁ → Y} {proj₂ : S₂ → Z}
    (hsy : IsLocalDiffeomorph (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
      𝓘(ℂ, Fin a₁ → ℂ) ω sy)
    (hsB : IsLocalDiffeomorph (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
      𝓘(ℂ, Fin a₂ → ℂ) ω sB)
    (hjOrd : ContMDiff 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) ω jOrd)
    (hjStage : ContMDiff 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) ω jStage)
    (hproj₁ : ContMDiff 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin d₁ → ℂ) ω proj₁)
    (hproj₂ : ContMDiff 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) ω proj₂)
    (hfun1 : jStage ∘ sy = sB ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd)
    (hproj₁fun : proj₁ ∘ sy = Prod.snd)
    (hproj₂fun : proj₂ ∘ sB = Prod.snd)
    (hcommP : proj₂ ∘ jStage = jOrd ∘ proj₁)
    (w : Fin s → ℂ) (y : Y) (p : S₁) (hp : sy (w, y) = p) :
    ∃ hcarry : LinearMap.range
        (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
        jOrd (proj₁ p)).toLinearMap).comap
        (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) proj₂ (jStage p)).toLinearMap,
      Function.Bijective ((LinearMap.range
          (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).toLinearMap).mapQ
          (LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
            jOrd (proj₁ p)).toLinearMap)
          (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) proj₂ (jStage p)).toLinearMap
          hcarry) := by
  have hn0 : ω ≠ 0 := by simp
  have hpt2 : sB (w, jOrd y) = jStage p := by
    rw [← hp]
    exact (congrFun hfun1 (w, y)).symm
  have hptD : proj₁ p = y := by
    rw [← hp]
    exact congrFun hproj₁fun (w, y)
  have hcStage : LinearMap.range
      (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).toLinearMap ≤
    (LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
      jOrd (proj₁ p)).toLinearMap).comap
      (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) proj₂ (jStage p)).toLinearMap :=
    range_mfderiv_le_comap_of_comp_eq hproj₁ hjStage hjOrd hproj₂ hcommP p
  obtain ⟨α, hα⟩ : ∃ e : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ)) (w, y) ≃L[ℂ]
        TangentSpace 𝓘(ℂ, Fin a₁ → ℂ) (p),
      e.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ)) 𝓘(ℂ, Fin a₁ → ℂ) sy (w, y) := by
    subst hp
    exact hsy.isInvertible_mfderiv (by simp) _
  obtain ⟨β, hβ⟩ : ∃ e : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (w, jOrd y) ≃L[ℂ]
        TangentSpace 𝓘(ℂ, Fin a₂ → ℂ) (jStage p),
      e.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) 𝓘(ℂ, Fin a₂ → ℂ) sB (w, jOrd y) := by
    rw [← hpt2]
    exact hsB.isInvertible_mfderiv (by simp) _
  have h1eq : β.toContinuousLinearMap.comp
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y)) =
    (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).comp
      α.toContinuousLinearMap := by
    have e := mfderiv_comp_conj_of_comp_eq hsy.contMDiff hsB.contMDiff
      hjStage hjOrd hfun1 w y
    rw [hp] at e
    ext v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      DFunLike.congr_fun hβ _, DFunLike.congr_fun hα v]
    exact DFunLike.congr_fun e v
  have hDproj₂ : ∀ v : TangentSpace
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (w, jOrd y),
      mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) proj₂ (jStage p) (β v) = v.2 := by
    intro v
    have e := mfderiv_comp (w, jOrd y) (hproj₂.mdifferentiableAt hn0)
      (hsB.contMDiff.mdifferentiableAt hn0)
    rw [hproj₂fun] at e
    have step := DFunLike.congr_fun e v
    rw [TauCeti.mfderiv_snd_apply] at step
    show mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) proj₂ (jStage p)
        (β.toContinuousLinearMap v) = v.2
    rw [DFunLike.congr_fun hβ v, ← hpt2]
    exact step.symm
  refine ⟨hcStage, ⟨?_, ?_⟩⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ t
    have hh := DFunLike.congr_fun (Submodule.mapQ_mkQ
      (p := LinearMap.range
        (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).toLinearMap)
      (q := LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
        jOrd (proj₁ p)).toLinearMap)
      (f := (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) proj₂ (jStage p)).toLinearMap)
      (h := hcStage)) v
    have ht2 : Submodule.Quotient.mk
        ((mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) proj₂ (jStage p)).toLinearMap v) = 0 :=
      hh.symm.trans ht
    obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp ht2
    rw [hptD] at ht
    have hDv : mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) proj₂ (jStage p) v =
        (β.symm v).2 := by
      have h1 := hDproj₂ (β.symm v)
      rwa [ContinuousLinearEquiv.apply_symm_apply] at h1
    have ht' : mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y t =
        mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) proj₂ (jStage p) v := ht
    rw [hDv] at ht'
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨α ((β.symm v).1, t), ?_⟩
    have hstep : β ((mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y)) ((β.symm v).1, t)) =
        mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p (α ((β.symm v).1, t)) :=
      DFunLike.congr_fun h1eq ((β.symm v).1, t)
    have e1 : mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) jOrd) (w, y) =
      (ContinuousLinearMap.id ℂ (Fin s → ℂ)).prodMap
        (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y) :=
      (mfderiv_prodMap mdifferentiableAt_id (hjOrd.mdifferentiableAt hn0)).trans
        (congrArg (fun g : TangentSpace 𝓘(ℂ, Fin s → ℂ) w →L[ℂ] TangentSpace 𝓘(ℂ, Fin s → ℂ) w =>
          g.prodMap (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y)) mfderiv_id)
    rw [e1] at hstep
    have hpair : ((ContinuousLinearMap.id ℂ (Fin s → ℂ)).prodMap
        (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) jOrd y)) ((β.symm v).1, t) = β.symm v :=
      Prod.ext rfl ht'
    calc mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p (α ((β.symm v).1, t))
        = β (β.symm v) := hstep.symm.trans (congrArg β hpair)
      _ = v := ContinuousLinearEquiv.apply_symm_apply β v
  · intro wq
    obtain ⟨wvec, rfl⟩ := Submodule.Quotient.mk_surjective _ wq
    refine ⟨Submodule.Quotient.mk (β (0, wvec)), ?_⟩
    have hh := DFunLike.congr_fun (Submodule.mapQ_mkQ
      (p := LinearMap.range
        (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).toLinearMap)
      (q := LinearMap.range (mfderiv 𝓘(ℂ, Fin d₁ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ)
        jOrd (proj₁ p)).toLinearMap)
      (f := (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) proj₂ (jStage p)).toLinearMap)
      (h := hcStage)) (β (0, wvec))
    refine hh.trans ?_
    apply (Submodule.Quotient.eq _).mpr
    have h0 : (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin d₂ → ℂ) proj₂ (jStage p)).toLinearMap
        (β (0, wvec)) = wvec := hDproj₂ (0, wvec)
    exact (sub_eq_zero.mpr h0).symm ▸ Submodule.zero_mem _

/-- On complex points, the special inclusion lands in the deformation exceptional
divisor exactly along the ordinary exceptional divisor: the cartesian scheme square
of `kirwanExceptionalZeroDivisorSquare` on points. -/
private theorem special_mem_range_iff
    (X : Over S) (I : X.left.IdealSheafData)
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    (x : ComplexPoint (Bl[X,I])) :
    (∃ z : ComplexPoint (D̂[X,I]),
      Point.map (masterBlowupExceptionalι X I) z = Point.map g.special x) ↔
    ∃ y : ComplexPoint (D[X,I]),
      Point.map (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) y =
        x := by
  obtain ⟨b, hb1, -, hpb⟩ := kirwanExceptionalZeroDivisorSquare X I g
  constructor
  · rintro ⟨z, hz⟩
    have hcomp : x.left ≫ (g.special.left ≫ eqToHom (masterBlowup_left X I)) =
        z.left ≫ (masterBlowupCentre X I).exceptionalDivisor.subschemeι := by
      have h1 : x.left ≫ g.special.left =
          z.left ≫ (masterBlowupExceptionalι X I).left := by
        have hh : (z ≫ masterBlowupExceptionalι X I).left = (x ≫ g.special).left :=
          congrArg Over.Hom.left hz
        simp only [Over.comp_left] at hh
        exact hh.symm
      have hE : (masterBlowupExceptionalι X I).left ≫
            eqToHom (masterBlowup_left X I) =
          (masterBlowupCentre X I).exceptionalDivisor.subschemeι := by
        rw [masterBlowupExceptionalι_left]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      calc x.left ≫ (g.special.left ≫ eqToHom (masterBlowup_left X I))
          = (x.left ≫ g.special.left) ≫ eqToHom (masterBlowup_left X I) := by
            rw [Category.assoc]
        _ = (z.left ≫ (masterBlowupExceptionalι X I).left) ≫
            eqToHom (masterBlowup_left X I) := by rw [h1]
        _ = z.left ≫ (masterBlowupCentre X I).exceptionalDivisor.subschemeι := by
            rw [Category.assoc, hE]
    let l := hpb.lift x.left z.left hcomp
    have hl1 : l ≫ I.exceptionalDivisor.subschemeι = x.left := hpb.lift_fst ..
    refine ⟨Over.homMk l ?_, ?_⟩
    · change l ≫ (I.exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom) = 𝟙 _
      calc l ≫ (I.exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
          = (l ≫ I.exceptionalDivisor.subschemeι) ≫ (Bl[X,I]).hom :=
            (Category.assoc _ _ _).symm
        _ = x.left ≫ (Bl[X,I]).hom := congrArg (· ≫ (Bl[X,I]).hom) hl1
        _ = 𝟙 _ := x.w
    · apply Over.OverMorphism.ext
      change l ≫ I.exceptionalDivisor.subschemeι = x.left
      exact hl1
  · rintro ⟨y, rfl⟩
    obtain ⟨bTop, -, -, -, -, hjb, -, -⟩ := kirwanExceptionalPointsSquare X I g h
    exact ⟨bTop y, hjb y⟩

/-- Point-level normal injectivity for the special square: the differential of the
special inclusion maps a tangent vector of the ordinary blowup into the tangent space
of the deformation exceptional divisor only when the vector is tangent to the ordinary
exceptional divisor. -/
private theorem special_normal_injective
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    (hDim : h.ordinaryAmbientDimension = h.ordinaryDivisorDimension + 1)
    (nd : ℕ) [SmoothOfRelativeDimension nd (D̂[X,I]).hom]
    [SmoothOfRelativeDimension (nd + 1) (W[X,I]).hom]
    [SmoothOfRelativeDimension h.ordinaryDivisorDimension (D[X,I]).hom]
    [SmoothOfRelativeDimension h.ordinaryAmbientDimension (Bl[X,I]).hom]
    (Bp : C(ComplexPoint (D[X,I]), ComplexPoint (D̂[X,I])))
    (hBp : ContMDiff 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
      𝓘(ℂ, Fin nd → ℂ) ω Bp)
    (hjb : ∀ y : ComplexPoint (D[X,I]),
      Point.map (masterBlowupExceptionalι X I) (Bp y) =
        Point.map g.special
          (Point.map (Over.homMk I.exceptionalDivisor.subschemeι rfl :
            D[X,I] ⟶ Bl[X,I]) y))
    (y : ComplexPoint (D[X,I]))
    (v : TangentSpace 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
      (Point.map (Over.homMk I.exceptionalDivisor.subschemeι rfl :
        D[X,I] ⟶ Bl[X,I]) y))
    (hv : mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
        𝓘(ℂ, Fin (nd + 1) → ℂ) (Point.map g.special)
        (Point.map (Over.homMk I.exceptionalDivisor.subschemeι rfl :
          D[X,I] ⟶ Bl[X,I]) y) v ∈
      LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ)
        𝓘(ℂ, Fin (nd + 1) → ℂ) (Point.map (masterBlowupExceptionalι X I))
        (Bp y)).toLinearMap) :
    v ∈ LinearMap.range (mfderiv
      𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
      𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
      (Point.map (Over.homMk I.exceptionalDivisor.subschemeι rfl :
        D[X,I] ⟶ Bl[X,I])) y).toLinearMap := by
  let jOrd : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
  let yb : ComplexPoint (Bl[X,I]) := Point.map jOrd y
  let wb : ComplexPoint (W[X,I]) := Point.map g.special yb
  have hjb_y : Point.map (masterBlowupExceptionalι X I) (Bp y) = wb := hjb y
  let E : (W[X,I]).left.IdealSheafData :=
    ((masterBlowupCentre X I).exceptionalDivisor).comap (eqToHom (masterBlowup_left X I))
  have hEcart : E.IsEffectiveCartier :=
    g.deformationCartier.comap (eqToHom (masterBlowup_left X I))
  have hcomap : E.comap g.special.left = I.exceptionalDivisor := by
    show (((masterBlowupCentre X I).exceptionalDivisor).comap
      (eqToHom (masterBlowup_left X I))).comap g.special.left = _
    rw [← Scheme.IdealSheafData.comap_comp]
    exact g.special_exceptional
  obtain ⟨U, hwU, s, -, hsE⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff E).mp hEcart wb.underlying
  have hybU : yb.underlying ∈ g.special.left ⁻¹ᵁ U.1 := hwU
  let φ₀ : Γ((Bl[X,I]).left, g.special.left ⁻¹ᵁ U.1) := g.special.left.app U.1 s
  have hφgerm : (Bl[X,I]).left.presheaf.germ (g.special.left ⁻¹ᵁ U.1) yb.underlying hybU φ₀ =
      (g.special.left.stalkMap yb.underlying).hom
        ((W[X,I]).left.presheaf.germ U.1 (g.special.left yb.underlying) hwU s) :=
    (g.special.left.germ_stalkMap_apply U.1 yb.underlying hwU s).symm
  have hπspan : (Scheme.IdealSheafData.stalkIdeal E) (g.special.left yb.underlying) =
      Ideal.span {((W[X,I]).left.presheaf.germ U.1 (g.special.left yb.underlying) hwU s)} := by
    rw [Scheme.IdealSheafData.stalkIdeal_eq_map E U (g.special.left yb.underlying) hwU, hsE,
      Ideal.map_span, Set.image_singleton]
  have hφspan : Ideal.span {((Bl[X,I]).left.presheaf.germ (g.special.left ⁻¹ᵁ U.1) yb.underlying hybU φ₀)} =
      (Scheme.IdealSheafData.stalkIdeal I.exceptionalDivisor) yb.underlying := by
    have h1 := Scheme.IdealSheafData.stalkIdeal_comap E g.special.left yb.underlying
    rw [hcomap] at h1
    rw [h1, hπspan, Ideal.map_span, Set.image_singleton, ← hφgerm]
  haveI : IsRegularLocalRing (I.blowUp.presheaf.stalk yb.underlying) :=
    SmoothOfRelativeDimension.isRegularLocalRing_stalk_complex (d := h.ordinaryAmbientDimension) (f := (Bl[X,I]).hom) yb.underlying
  obtain ⟨ρ₀, hρ₀reg, hρ₀span⟩ :=
    Scheme.IdealSheafData.IsEffectiveCartier.exists_stalkIdeal_eq_span_singleton
      g.ordinaryCartier yb.underlying
  have hρ₀0 : ρ₀ ≠ 0 := by
    intro h0
    have h1 := hρ₀reg (a₁ := (1 : (Bl[X,I]).left.presheaf.stalk yb.underlying)) (a₂ := 0) (by rw [h0]; simp)
    exact one_ne_zero h1
  have hDdne : (Scheme.IdealSheafData.stalkIdeal I.exceptionalDivisor) yb.underlying ≠ ⊥ := by
    rw [hρ₀span]
    exact fun h => hρ₀0 (Ideal.span_singleton_eq_bot.mp h)
  haveI : IsRegularLocalRing (I.exceptionalDivisor.subscheme.presheaf.stalk y.underlying) :=
    SmoothOfRelativeDimension.isRegularLocalRing_stalk_complex (d := h.ordinaryDivisorDimension) (f := (D[X,I]).hom) y.underlying
  haveI : IsRegularLocalRing ((Bl[X,I]).left.presheaf.stalk yb.underlying ⧸
      (Scheme.IdealSheafData.stalkIdeal I.exceptionalDivisor) yb.underlying) :=
    (RingEquiv.isRegularLocalRing_iff
      (I.exceptionalDivisor.stalkQuotientStalkIdealEquiv y.underlying)).mpr inferInstance
  obtain ⟨ρ, hρmem, hρnotmem⟩ := Ideal.exists_mem_notMem_maximalIdeal_sq_of_quotient
    ((Scheme.IdealSheafData.stalkIdeal I.exceptionalDivisor) yb.underlying) hDdne
  have hφnotmem : (Bl[X,I]).left.presheaf.germ (g.special.left ⁻¹ᵁ U.1) yb.underlying hybU φ₀ ∉
      (IsLocalRing.maximalIdeal ((Bl[X,I]).left.presheaf.stalk yb.underlying)) ^ 2 := by
    intro hmem
    apply hρnotmem
    rw [← hφspan] at hρmem
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hρmem
    obtain ⟨a, rfl⟩ := ha
    exact Ideal.mul_mem_right _ _ hmem
  set F : ComplexPoint (Bl[X,I]) → ℂ :=
    fun x => Point.evaluate (g.special.left ⁻¹ᵁ U.1) φ₀ x with hF_def
  set G : ComplexPoint (W[X,I]) → ℂ := fun x => Point.evaluate U.1 s x with hG_def
  have hFG : F =ᶠ[nhds yb] G ∘ Point.map g.special := by
    filter_upwards [(Point.isOpen_overOpen (g.special.left ⁻¹ᵁ U.1)).mem_nhds hybU] with x hx
    exact (Point.evaluate_map g.special U.1 s x).symm
  have hevalE : ∀ p : ComplexPoint (W[X,I]), p.underlying ∈ U.1 →
      (Point.evaluate U.1 s p = 0 ↔ p.underlying ∈ E.support) := by
    intro p hpU
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hpU, hsE,
      (W[X,I]).left.zeroLocus_span, (W[X,I]).left.zeroLocus_singleton]
    change Point.evaluate U.1 s p = 0 ↔ ¬p ∈ Point.overOpen ((W[X,I]).left.basicOpen s)
    rw [Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero s p hpU]
    exact (not_not).symm
  have hsuppE : ∀ z : ComplexPoint (D̂[X,I]),
      (Point.map (masterBlowupExceptionalι X I) z).underlying ∈ E.support := by
    intro z
    have hmem : ((masterBlowupCentre X I).exceptionalDivisor).subschemeι z.underlying ∈
        ((masterBlowupCentre X I).exceptionalDivisor).support := by
      have hrange : ((masterBlowupCentre X I).exceptionalDivisor).subschemeι z.underlying ∈
          Set.range ((masterBlowupCentre X I).exceptionalDivisor).subschemeι :=
        ⟨z.underlying, rfl⟩
      rw [Scheme.IdealSheafData.range_subschemeι] at hrange
      exact hrange
    have hpt : (Point.map (masterBlowupExceptionalι X I) z).underlying =
        eqToHom (masterBlowup_left X I).symm
          (((masterBlowupCentre X I).exceptionalDivisor).subschemeι z.underlying) := by
      rw [Point.underlying_map, masterBlowupExceptionalι_left]
      rfl
    rw [show E = ((masterBlowupCentre X I).exceptionalDivisor).comap
        (eqToHom (masterBlowup_left X I)) from rfl,
      Scheme.IdealSheafData.support_comap, hpt]
    show eqToHom (masterBlowup_left X I)
        (eqToHom (masterBlowup_left X I).symm
          (((masterBlowupCentre X I).exceptionalDivisor).subschemeι z.underlying)) ∈
      ((masterBlowupCentre X I).exceptionalDivisor).support
    have hcancel : eqToHom (masterBlowup_left X I)
        (eqToHom (masterBlowup_left X I).symm
          (((masterBlowupCentre X I).exceptionalDivisor).subschemeι z.underlying)) =
        ((masterBlowupCentre X I).exceptionalDivisor).subschemeι z.underlying := by
      have hh : (eqToHom (masterBlowup_left X I).symm ≫
            eqToHom (masterBlowup_left X I)) =
          𝟙 ((masterBlowupCentre X I).blowUp) := by simp
      exact congrArg
        (fun f => f (((masterBlowupCentre X I).exceptionalDivisor).subschemeι z.underlying)) hh
    rw [hcancel]
    exact hmem
  have hGjhat : G ∘ Point.map (masterBlowupExceptionalι X I) =ᶠ[nhds (Bp y)] fun _ => 0 := by
    have hcont : ContinuousAt (Point.map (masterBlowupExceptionalι X I)) (Bp y) :=
      (Point.continuous_map _).continuousAt
    have hmemU : Point.map (masterBlowupExceptionalι X I) (Bp y) ∈
        Point.overOpen U.1 := by
      rw [hjb_y]
      exact hwU
    filter_upwards [hcont ((Point.isOpen_overOpen _).mem_nhds hmemU)] with z hz
    exact (hevalE _ hz).mpr (hsuppE z)
  have hFjOrd : F ∘ Point.map jOrd =ᶠ[nhds y] fun _ => 0 := by
    have hcont : ContinuousAt (Point.map jOrd) y := (Point.continuous_map _).continuousAt
    filter_upwards [hcont ((Point.isOpen_overOpen (g.special.left ⁻¹ᵁ U.1)).mem_nhds hybU)] with x hx
    show F (Point.map jOrd x) = 0
    have h1 : F (Point.map jOrd x) = G (Point.map g.special (Point.map jOrd x)) :=
      (Point.evaluate_map g.special U.1 s (Point.map jOrd x)).symm
    rw [h1, ← hjb x]
    refine (hevalE _ ?_).mpr (hsuppE (Bp x))
    rw [hjb x]
    exact hx
  have hybsupp : yb.underlying ∈ I.exceptionalDivisor.support := by
    have hrange : I.exceptionalDivisor.subschemeι y.underlying ∈
        Set.range I.exceptionalDivisor.subschemeι :=
      ⟨y.underlying, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι] at hrange
    exact hrange
  have hφmem : (Bl[X,I]).left.presheaf.germ (g.special.left ⁻¹ᵁ U.1) yb.underlying hybU φ₀ ∈
      IsLocalRing.maximalIdeal ((Bl[X,I]).left.presheaf.stalk yb.underlying) := by
    have hgerm_mem : (Bl[X,I]).left.presheaf.germ (g.special.left ⁻¹ᵁ U.1) yb.underlying
        hybU φ₀ ∈ (Scheme.IdealSheafData.stalkIdeal I.exceptionalDivisor) yb.underlying := by
      rw [← hφspan]
      exact Ideal.mem_span_singleton_self _
    exact (Scheme.IdealSheafData.mem_support_iff_stalkIdeal_le_maximalIdeal
      I.exceptionalDivisor yb.underlying).mp hybsupp hgerm_mem
  have hFzero : Point.evaluate (g.special.left ⁻¹ᵁ U.1) φ₀ yb = 0 := by
    by_contra hne
    have hu : IsUnit ((Bl[X,I]).left.presheaf.germ (g.special.left ⁻¹ᵁ U.1) yb.underlying
        hybU φ₀) := by
      rw [← (Bl[X,I]).left.mem_basicOpen' φ₀ ⟨yb.underlying, hybU⟩]
      exact (Point.mem_overOpen_basicOpen_iff_isUnit_evaluate φ₀ yb hybU).mpr
        (isUnit_iff_ne_zero.mpr hne)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hφmem
    exact hφmem hu
  have hℓ : mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb ≠ 0 :=
    mfderiv_evaluate_ne_zero_of_germ_notMem_sq yb _ hybU φ₀ hFzero hφnotmem
  have hn0 : ω ≠ 0 := by simp
  have hFmd : MDifferentiableAt 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb :=
    mdifferentiableAt_evaluate (n := h.ordinaryAmbientDimension) yb _ hybU φ₀
  have hGmd : MDifferentiableAt 𝓘(ℂ, Fin (nd + 1) → ℂ) 𝓘(ℂ) G wb :=
    mdifferentiableAt_evaluate (n := nd + 1) wb _ hwU s
  have hspecmd : MDifferentiableAt 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
      𝓘(ℂ, Fin (nd + 1) → ℂ) (Point.map g.special) yb :=
    (complexPoint_map_contMDiff _ _ g.special _ _).mdifferentiableAt hn0
  have hjOrdmd : MDifferentiableAt 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
      𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y :=
    (complexPoint_map_contMDiff _ _ jOrd _ _).mdifferentiableAt hn0
  have hjhatmd : MDifferentiableAt 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
      (Point.map (masterBlowupExceptionalι X I)) (Bp y) :=
    (complexPoint_map_contMDiff _ _ (masterBlowupExceptionalι X I) _ _).mdifferentiableAt hn0
  have hFG_deriv : mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb =
      (mfderiv 𝓘(ℂ, Fin (nd + 1) → ℂ) 𝓘(ℂ) G wb).comp
        (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
          𝓘(ℂ, Fin (nd + 1) → ℂ) (Point.map g.special) yb) := by
    have hGcomp : HasMFDerivAt 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ)
        (G ∘ Point.map g.special) yb
        ((mfderiv 𝓘(ℂ, Fin (nd + 1) → ℂ) 𝓘(ℂ) G wb).comp
          (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
            𝓘(ℂ, Fin (nd + 1) → ℂ) (Point.map g.special) yb)) :=
      hGmd.hasMFDerivAt.comp yb hspecmd.hasMFDerivAt
    rw [← hGcomp.mfderiv]
    exact (hGcomp.congr_of_eventuallyEq_abuse hFG).mfderiv.trans hGcomp.mfderiv.symm
  have hℓker : LinearMap.range
        (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
          𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap ≤
      LinearMap.ker (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb).toLinearMap := by
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    show (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb)
      ((mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
        𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y) t) = 0
    have e1 : (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb)
        ((mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
          𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y) t) =
        (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ) 𝓘(ℂ)
          (F ∘ Point.map jOrd) y) t := by
      have e := mfderiv_comp y hFmd hjOrdmd
      exact (DFunLike.congr_fun e t).symm
    rw [e1]
    have e0 : mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ) 𝓘(ℂ)
        (F ∘ Point.map jOrd) y = 0 :=
      ((hasMFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq_abuse hFjOrd).mfderiv
    rw [e0]
    exact ContinuousLinearMap.zero_apply t
  haveI : IsClosedImmersion jOrd.left := by
    change IsClosedImmersion I.exceptionalDivisor.subschemeι
    infer_instance
  have hjEmb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
      𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) ω (Point.map jOrd) :=
    closedImmersion_complexPoint_isSmoothEmbedding jOrd h.ordinaryAmbientDimension
      h.ordinaryDivisorDimension
  have hfin_range : Module.finrank ℂ (LinearMap.range
      (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
        𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap) =
      h.ordinaryDivisorDimension := by
    have hinj : Function.Injective (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
        𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y) :=
      (hjEmb.isImmersion.isDiffImmersionAt hn0 y).mfderiv_injective
    have hker : LinearMap.ker (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
        𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
        𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap
    rw [hker] at hrn
    simp at hrn
    rw [hrn]
    show Module.finrank ℂ (Fin h.ordinaryDivisorDimension → ℂ) = _
    simp [Module.finrank_pi]
  have hfin_ker : Module.finrank ℂ (LinearMap.ker
      (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb).toLinearMap) =
      h.ordinaryDivisorDimension := by
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb).toLinearMap
    have hdom : Module.finrank ℂ
        (TangentSpace 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) yb) =
        h.ordinaryAmbientDimension := by
      show Module.finrank ℂ (Fin h.ordinaryAmbientDimension → ℂ) = _
      simp [Module.finrank_pi]
    have hrange1 : Module.finrank ℂ (LinearMap.range
        (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb).toLinearMap) = 1 := by
      obtain ⟨w, hw⟩ : ∃ w, (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
          𝓘(ℂ) F yb) w ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hℓ (ContinuousLinearMap.ext hcon)
      have hfinle : Module.finrank ℂ (LinearMap.range
          (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb).toLinearMap) ≤ 1 := by
        calc Module.finrank ℂ (LinearMap.range
              (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb).toLinearMap)
            ≤ Module.finrank ℂ (⊤ : Submodule ℂ (TangentSpace 𝓘(ℂ) (F yb))) :=
              Submodule.finrank_mono le_top
          _ = 1 := by
              rw [finrank_top]
              show Module.finrank ℂ ℂ = 1
              exact Module.finrank_self ℂ
      have hfinpos : 0 < Module.finrank ℂ (LinearMap.range
          (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb).toLinearMap) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨(mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb) w,
          ⟨w, rfl⟩⟩, ?_⟩
        intro hcon
        exact hw (congrArg Subtype.val hcon)
      omega
    rw [hdom] at h1
    omega
  have heq : LinearMap.range
        (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
          𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb).toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hℓker (by rw [hfin_range, hfin_ker])
  obtain ⟨t, ht⟩ := hv
  have hvker : v ∈ LinearMap.ker
      (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb).toLinearMap := by
    rw [LinearMap.mem_ker]
    show (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb) v = 0
    have step1 : (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ) F yb) v =
        (mfderiv 𝓘(ℂ, Fin (nd + 1) → ℂ) 𝓘(ℂ) G wb)
          ((mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
            𝓘(ℂ, Fin (nd + 1) → ℂ) (Point.map g.special) yb) v) :=
      DFunLike.congr_fun hFG_deriv v
    have step2 : (mfderiv 𝓘(ℂ, Fin (nd + 1) → ℂ) 𝓘(ℂ) G wb)
          ((mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
            𝓘(ℂ, Fin (nd + 1) → ℂ) (Point.map g.special) yb) v) =
        (mfderiv 𝓘(ℂ, Fin (nd + 1) → ℂ) 𝓘(ℂ) G wb)
          ((mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map (masterBlowupExceptionalι X I)) (Bp y)) t) :=
      congrArg (mfderiv 𝓘(ℂ, Fin (nd + 1) → ℂ) 𝓘(ℂ) G wb) ht.symm
    have step3 : (mfderiv 𝓘(ℂ, Fin (nd + 1) → ℂ) 𝓘(ℂ) G wb)
          ((mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map (masterBlowupExceptionalι X I)) (Bp y)) t) = 0 := by
      rw [← hjb_y]
      have hGmd' : MDifferentiableAt 𝓘(ℂ, Fin (nd + 1) → ℂ) 𝓘(ℂ) G
          (Point.map (masterBlowupExceptionalι X I) (Bp y)) := hjb_y.symm ▸ hGmd
      have e2 := mfderiv_comp (Bp y) hGmd' hjhatmd
      have e0 : mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ)
          (G ∘ Point.map (masterBlowupExceptionalι X I)) (Bp y) = 0 :=
        ((hasMFDerivAt_const (0 : ℂ) (Bp y)).congr_of_eventuallyEq_abuse hGjhat).mfderiv
      exact (DFunLike.congr_fun e2 t).symm.trans (DFunLike.congr_fun e0 t)
    exact step1.trans (step2.trans step3)
  rw [← heq] at hvker
  exact hvker

/-- The ordinary finite Borel stage pair for the exceptional divisor and the blowup, in
one package serving both the special and the projection squares: given the normalized
stage charts on the deformation exceptional divisor and the deformation blowup at stage
`s`, and the lift of the ordinary exceptional divisor to the deformation one over the
special inclusion, there are complex manifold structures on the ordinary stage models
(for the trivial actions) of complex dimensions `d + s` and `n + s`, in which the stage
inclusion is a smooth embedding, the projections to the ordinary divisor and blowup are
holomorphic, the deformation stage inclusion is a smooth embedding, and the geometric
hypotheses of `holomorphicDivisorTransverseCap` (commutation, exact inverse image and
the normal-line isomorphism) hold for both the special square (stage maps induced by the
lift, the ordinary inclusion, the deformation inclusion and the special inclusion) and
the projection square (finite model projections and the ordinary inclusion). The
homogeneous-coordinate trivializations on the ordinary stages are local biholomorphisms
for these charts. -/
@[blueprint "kirwan_exceptional_ordinary_stage_pair"]
theorem kirwanExceptionalOrdinaryStagePair
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    (hDim : h.ordinaryAmbientDimension = h.ordinaryDivisorDimension + 1)
    (s nd : ℕ) :
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint D[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint D[X,I]) := ⟨continuous_snd⟩
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) := ⟨continuous_snd⟩
    ∀ (t2Hat : T2Space (borelApproximation (ComplexPoint D̂[X,I]) s))
      (cptHat : CompactSpace (borelApproximation (ComplexPoint D̂[X,I]) s))
      (t2W : T2Space (borelApproximation (ComplexPoint W[X,I]) s))
      (cptW : CompactSpace (borelApproximation (ComplexPoint W[X,I]) s))
      (cHat : ChartedSpace (Fin (nd + s) → ℂ) (borelApproximation (ComplexPoint D̂[X,I]) s))
      (cW : ChartedSpace (Fin (nd + s + 1) → ℂ)
        (borelApproximation (ComplexPoint W[X,I]) s)),
    letI := t2Hat
    letI := cptHat
    letI := t2W
    letI := cptW
    letI := cHat
    letI := cW
    ∀ (hd : SmoothOfRelativeDimension nd (D̂[X,I]).hom)
      (hw : SmoothOfRelativeDimension (nd + 1) (W[X,I]).hom),
    letI := hd
    letI := hw
    ∀ (hManHat : IsManifold 𝓘(ℂ, Fin (nd + s) → ℂ) ω
        (borelApproximation (ComplexPoint D̂[X,I]) s))
      (hManW : IsManifold 𝓘(ℂ, Fin (nd + s + 1) → ℂ) ω
        (borelApproximation (ComplexPoint W[X,I]) s))
      (hClosedHat : Topology.IsClosedEmbedding
        (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
          h.analyticInclusion_equivariant s))
      (hImmHat : Manifold.IsImmersion 𝓘(ℂ, Fin (nd + s) → ℂ) 𝓘(ℂ, Fin (nd + s + 1) → ℂ) ω
        (borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
          h.analyticInclusion_equivariant s))
      (hAff : ∀ i : Fin (s + 1),
        IsLocalDiffeomorph (N := borelApproximation (ComplexPoint D̂[X,I]) s)
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin nd → ℂ)) 𝓘(ℂ, Fin (nd + s) → ℂ) ω
          (affineSection (ComplexPoint D̂[X,I]) s i) ∧
        IsLocalDiffeomorph (N := borelApproximation (ComplexPoint W[X,I]) s)
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin (nd + 1) → ℂ)) 𝓘(ℂ, Fin (nd + s + 1) → ℂ) ω
          (affineSection (ComplexPoint W[X,I]) s i))
      (bTop : C(ComplexPoint D[X,I], ComplexPoint D̂[X,I]))
      (hbTop : ∀ (t : ℂˣ) (y : ComplexPoint D[X,I]), bTop (t • y) = t • bTop y)
      (hfSpec : ∀ (t : ℂˣ) (x : ComplexPoint Bl[X,I]),
        Point.continuousMap g.special (t • x) = t • Point.continuousMap g.special x)
      (hjb : ∀ y : ComplexPoint D[X,I],
        Point.continuousMap (masterBlowupExceptionalι X I) (bTop y) =
          Point.continuousMap g.special
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) y)),
    ∃ (t2D : T2Space (borelApproximation (ComplexPoint D[X,I]) s))
      (cptD : CompactSpace (borelApproximation (ComplexPoint D[X,I]) s))
      (t2B : T2Space (borelApproximation (ComplexPoint Bl[X,I]) s))
      (cptB : CompactSpace (borelApproximation (ComplexPoint Bl[X,I]) s))
      (cD : ChartedSpace (Fin (h.ordinaryDivisorDimension + s) → ℂ)
        (borelApproximation (ComplexPoint D[X,I]) s))
      (cB : ChartedSpace (Fin (h.ordinaryAmbientDimension + s) → ℂ)
        (borelApproximation (ComplexPoint Bl[X,I]) s)),
    letI := t2D
    letI := cptD
    letI := t2B
    letI := cptB
    letI := cD
    letI := cB
    letI := h.ordinaryDivisorSmooth
    letI := h.ordinaryDivisorHausdorff
    letI := h.ordinaryDivisorSecondCountable
    letI := h.ordinaryAmbientSmooth
    letI := h.ordinaryAmbientHausdorff
    letI := h.ordinaryAmbientSecondCountable
    ∃ (hbEmb : IsSmoothEmbedding 𝓘(ℂ, Fin (h.ordinaryDivisorDimension + s) → ℂ)
        𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ) ω
        (⇑(borelApproximationMap
          (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
          (fun _ _ => rfl) s)))
      (hjEmbS : IsSmoothEmbedding 𝓘(ℂ, Fin (nd + s) → ℂ) 𝓘(ℂ, Fin (nd + s + 1) → ℂ) ω
        (⇑(borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
          h.analyticInclusion_equivariant s)))
      (hjEmbP : IsSmoothEmbedding 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
        𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) ω
        (Point.continuousMap
          (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))),
    IsManifold 𝓘(ℂ, Fin (h.ordinaryDivisorDimension + s) → ℂ) ω
        (borelApproximation (ComplexPoint D[X,I]) s) ∧
      IsManifold 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ) ω
        (borelApproximation (ComplexPoint Bl[X,I]) s) ∧
      (∀ i : Fin (s + 1),
        IsLocalDiffeomorph (N := borelApproximation (ComplexPoint D[X,I]) s)
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ))
          𝓘(ℂ, Fin (h.ordinaryDivisorDimension + s) → ℂ) ω
          (affineSection (ComplexPoint D[X,I]) s i) ∧
        IsLocalDiffeomorph (N := borelApproximation (ComplexPoint Bl[X,I]) s)
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ))
          𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ) ω
          (affineSection (ComplexPoint Bl[X,I]) s i)) ∧
      ContMDiff 𝓘(ℂ, Fin (h.ordinaryDivisorDimension + s) → ℂ)
        𝓘(ℂ, Fin (nd + s) → ℂ) ω (⇑(borelApproximationMap bTop hbTop s)) ∧
      ContMDiff 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ)
        𝓘(ℂ, Fin (nd + s + 1) → ℂ) ω
        (⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec s)) ∧
      (⇑(borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
          h.analyticInclusion_equivariant s) ∘ ⇑(borelApproximationMap bTop hbTop s) =
        ⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec s) ∘
          ⇑(borelApproximationMap
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
            (fun _ _ => rfl) s)) ∧
      (Set.range (⇑(borelApproximationMap
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
            (fun _ _ => rfl) s)) =
        ⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec s) ⁻¹'
          Set.range (⇑(borelApproximationMap
            (Point.continuousMap (masterBlowupExceptionalι X I))
            h.analyticInclusion_equivariant s))) ∧
      (∀ p : borelApproximation (ComplexPoint D[X,I]) s, ∃ hcarry :
          hbEmb.isImmersion.tangentRange p (by decide) ≤
            (hjEmbS.isImmersion.tangentRange
              (⇑(borelApproximationMap bTop hbTop s) p) (by decide)).comap
              (mfderiv 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ)
                𝓘(ℂ, Fin (nd + s + 1) → ℂ)
                (⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec s))
                (⇑(borelApproximationMap
                  (Point.continuousMap
                    (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
                  (fun _ _ => rfl) s) p)).toLinearMap,
        Function.Bijective
          ((hbEmb.isImmersion.tangentRange p (by decide)).mapQ
            (hjEmbS.isImmersion.tangentRange
              (⇑(borelApproximationMap bTop hbTop s) p) (by decide))
            ((mfderiv 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ)
                𝓘(ℂ, Fin (nd + s + 1) → ℂ)
                (⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec s))
                (⇑(borelApproximationMap
                  (Point.continuousMap
                    (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
                  (fun _ _ => rfl) s) p)).toLinearMap)
            hcarry)) ∧
      ContMDiff 𝓘(ℂ, Fin (h.ordinaryDivisorDimension + s) → ℂ)
        𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ) ω
        (⇑(finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) s)) ∧
      ContMDiff 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ)
        𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) ω
        (⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) s)) ∧
      (Point.continuousMap
          (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]) ∘
        ⇑(finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) s) =
        ⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) s) ∘
          ⇑(borelApproximationMap
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
            (fun _ _ => rfl) s)) ∧
      (Set.range (⇑(borelApproximationMap
            (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
            (fun _ _ => rfl) s)) =
        ⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) s) ⁻¹'
          Set.range (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))) ∧
      (∀ p : borelApproximation (ComplexPoint D[X,I]) s, ∃ hcarry :
          hbEmb.isImmersion.tangentRange p (by decide) ≤
            (hjEmbP.isImmersion.tangentRange
              (⇑(finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) s) p)
              (by decide)).comap
              (mfderiv 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ)
                𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
                (⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) s))
                (⇑(borelApproximationMap
                  (Point.continuousMap
                    (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
                  (fun _ _ => rfl) s) p)).toLinearMap,
        Function.Bijective
          ((hbEmb.isImmersion.tangentRange p (by decide)).mapQ
            (hjEmbP.isImmersion.tangentRange
              (⇑(finiteModelProjection (ComplexPoint D[X,I]) (fun _ _ => rfl) s) p)
              (by decide))
            ((mfderiv 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ)
                𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
                (⇑(finiteModelProjection (ComplexPoint Bl[X,I]) (fun _ _ => rfl) s))
                (⇑(borelApproximationMap
                  (Point.continuousMap
                    (Over.homMk I.exceptionalDivisor.subschemeι rfl : D[X,I] ⟶ Bl[X,I]))
                  (fun _ _ => rfl) s) p)).toLinearMap)
            hcarry)) := by
  dsimp only []
  intro t2Hat cptHat t2W cptW cHat cW hd hw hManHat hManW hClosedHat hImmHat hAff
    bTop hbTop hfSpec hjb
  letI := t2Hat
  letI := cptHat
  letI := t2W
  letI := cptW
  letI := cHat
  letI := cW
  letI := hd
  letI := hw
  letI := h.ordinaryDivisorSmooth
  letI := h.ordinaryAmbientSmooth
  letI := h.ordinaryDivisorHausdorff
  letI := h.ordinaryAmbientHausdorff
  letI := h.ordinaryDivisorSecondCountable
  letI := h.ordinaryAmbientSecondCountable
  have hn0 : ω ≠ 0 := by simp
  letI := g.exceptionalAction
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (D̂[X,I])) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (D̂[X,I])) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (D̂[X,I])
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (W[X,I])) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (W[X,I])) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (W[X,I])
  letI : MulAction ℂˣ (ComplexPoint (D[X,I])) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint (D[X,I])) := ⟨continuous_snd⟩
  letI : MulAction ℂˣ (ComplexPoint (Bl[X,I])) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint (Bl[X,I])) := ⟨continuous_snd⟩
  obtain ⟨hOrdD, hOrdB⟩ := ordinaryTrivialBorelStages X hX I g h (fun _ _ => rfl)
    (fun _ _ => rfl)
  obtain ⟨t2D, cptD, cD, hManD, hAffD⟩ := hOrdD s
  obtain ⟨t2B, cptB, cB, hManB, hAffB⟩ := hOrdB s
  letI := t2D
  letI := cptD
  letI := t2B
  letI := cptB
  letI := cD
  letI := cB
  letI := hManD
  letI := hManB
  letI : ChartedSpace (Fin (h.ordinaryDivisorDimension + s) → ℂ)
      (TauCeti.BalancedProduct ℂˣ {v : Fin (s + 1) → ℂ // v ≠ 0}
        (ComplexPoint (D[X,I]))) := cD
  letI : ChartedSpace (Fin (h.ordinaryAmbientDimension + s) → ℂ)
      (TauCeti.BalancedProduct ℂˣ {v : Fin (s + 1) → ℂ // v ≠ 0}
        (ComplexPoint (Bl[X,I]))) := cB
  letI : ChartedSpace (Fin (nd + s) → ℂ)
      (TauCeti.BalancedProduct ℂˣ {v : Fin (s + 1) → ℂ // v ≠ 0}
        (ComplexPoint (D̂[X,I]))) := cHat
  letI : ChartedSpace (Fin (nd + s + 1) → ℂ)
      (TauCeti.BalancedProduct ℂˣ {v : Fin (s + 1) → ℂ // v ≠ 0}
        (ComplexPoint (W[X,I]))) := cW
  letI : IsManifold 𝓘(ℂ, Fin (h.ordinaryDivisorDimension + s) → ℂ) ω
      (TauCeti.BalancedProduct ℂˣ {v : Fin (s + 1) → ℂ // v ≠ 0}
        (ComplexPoint (D[X,I]))) := hManD
  letI : IsManifold 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ) ω
      (TauCeti.BalancedProduct ℂˣ {v : Fin (s + 1) → ℂ // v ≠ 0}
        (ComplexPoint (Bl[X,I]))) := hManB
  letI : IsManifold 𝓘(ℂ, Fin (nd + s) → ℂ) ω
      (TauCeti.BalancedProduct ℂˣ {v : Fin (s + 1) → ℂ // v ≠ 0}
        (ComplexPoint (D̂[X,I]))) := hManHat
  letI : IsManifold 𝓘(ℂ, Fin (nd + s + 1) → ℂ) ω
      (TauCeti.BalancedProduct ℂˣ {v : Fin (s + 1) → ℂ // v ≠ 0}
        (ComplexPoint (W[X,I]))) := hManW
  let jOrd : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
  haveI : IsClosedImmersion jOrd.left := by
    change IsClosedImmersion I.exceptionalDivisor.subschemeι
    infer_instance
  have hjEmbP : Manifold.IsSmoothEmbedding
      𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
      𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) ω
      (Point.map jOrd) :=
    closedImmersion_complexPoint_isSmoothEmbedding jOrd
      h.ordinaryAmbientDimension h.ordinaryDivisorDimension
  have hjEmbS : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin (nd + s) → ℂ)
      𝓘(ℂ, Fin (nd + s + 1) → ℂ) ω
      (⇑(borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant s)) :=
    ⟨hImmHat, hClosedHat.isEmbedding⟩
  obtain ⟨hbClosed, hbImm⟩ := finiteBorelMapClosedImmersionInAffineCharts
    (Point.continuousMap jOrd) (fun _ _ => rfl) hjEmbP.isEmbedding.injective
    hjEmbP.isImmersion s hAffD hAffB
  have hbEmb : Manifold.IsSmoothEmbedding
      𝓘(ℂ, Fin (h.ordinaryDivisorDimension + s) → ℂ)
      𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ) ω
      (⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s)) :=
    ⟨hbImm, hbClosed.isEmbedding⟩
  obtain ⟨bSch, hbSch1, -, -⟩ := kirwanExceptionalZeroDivisorSquare X I g
  let bOver : D[X,I] ⟶ D̂[X,I] := Over.homMk bSch (by
    change bSch ≫ ((masterBlowupCentre X I).exceptionalDivisor.subschemeι ≫
        (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom) =
      I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.hom
    have hspec : g.special.left ≫ (masterBlowupBlowdown X I).left =
        I.blowUpπ ≫ (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left := by
      have hh := congrArg Over.Hom.left g.special_over
      simpa only [Over.comp_left, Over.homMk_left] using hh
    rw [← Category.assoc bSch (masterBlowupCentre X I).exceptionalDivisor.subschemeι
      ((masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom), hbSch1]
    simp only [Category.assoc]
    rw [← Category.assoc (eqToHom (masterBlowup_left X I))
      (masterBlowupCentre X I).blowUpπ (X ⊗ Pline).hom,
      ← masterBlowupBlowdown_left,
      ← Category.assoc g.special.left (masterBlowupBlowdown X I).left (X ⊗ Pline).hom,
      hspec,
      Category.assoc I.blowUpπ
        (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).left (X ⊗ Pline).hom,
      (lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))).w])
  have hsquare : bOver ≫ masterBlowupExceptionalι X I = jOrd ≫ g.special := by
    apply Over.OverMorphism.ext
    change bSch ≫ (masterBlowupExceptionalι X I).left =
      I.exceptionalDivisor.subschemeι ≫ g.special.left
    rw [masterBlowupExceptionalι_left, ← Category.assoc, hbSch1]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  haveI : IsClosedImmersion (masterBlowupExceptionalι X I).left := by
    rw [masterBlowupExceptionalι_left]
    infer_instance
  have hjHatEmb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin nd → ℂ)
      𝓘(ℂ, Fin (nd + 1) → ℂ) ω (Point.map (masterBlowupExceptionalι X I)) :=
    closedImmersion_complexPoint_isSmoothEmbedding _ (nd + 1) nd
  have hbTopEq : ∀ y : ComplexPoint (D[X,I]), bTop y = Point.map bOver y := by
    intro y
    apply hjHatEmb.isEmbedding.injective
    calc Point.map (masterBlowupExceptionalι X I) (bTop y)
        = Point.map g.special (Point.map jOrd y) := hjb y
      _ = Point.map (masterBlowupExceptionalι X I) (Point.map bOver y) := by
          rw [← Point.map_comp_apply jOrd g.special y,
            ← Point.map_comp_apply bOver (masterBlowupExceptionalι X I) y, hsquare]
  have hbTopHol : ContMDiff 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
      𝓘(ℂ, Fin nd → ℂ) ω bTop := by
    have h1 : ContMDiff 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
        𝓘(ℂ, Fin nd → ℂ) ω (Point.map bOver) :=
      complexPoint_map_contMDiff _ _ bOver _ _
    have heq : (⇑bTop : ComplexPoint (D[X,I]) → ComplexPoint (D̂[X,I])) =
        Point.map bOver := funext hbTopEq
    rw [heq]
    exact h1
  have hspecHol : ContMDiff 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
      𝓘(ℂ, Fin (nd + 1) → ℂ) ω (Point.map g.special) :=
    complexPoint_map_contMDiff _ _ g.special _ _
  have hjHol : ContMDiff 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
      𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) ω (Point.map jOrd) :=
    complexPoint_map_contMDiff _ _ jOrd _ _
  have hjhHol : ContMDiff 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ) ω
      (Point.map (masterBlowupExceptionalι X I)) :=
    complexPoint_map_contMDiff _ _ _ _ _
  have hStageBTop : ContMDiff 𝓘(ℂ, Fin (h.ordinaryDivisorDimension + s) → ℂ)
      𝓘(ℂ, Fin (nd + s) → ℂ) ω (⇑(borelApproximationMap bTop hbTop s)) :=
    contMDiff_borelApproximationMap_of_contMDiff bTop hbTop hbTopHol s hAffD
      (fun i => (hAff i).1)
  have hStageSpec : ContMDiff 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ)
      𝓘(ℂ, Fin (nd + s + 1) → ℂ) ω
      (⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec s)) :=
    contMDiff_borelApproximationMap_of_contMDiff (Point.continuousMap g.special)
      hfSpec hspecHol s hAffB (fun i => (hAff i).2)
  have hcommS : (⇑(borelApproximationMap (Point.continuousMap
        (masterBlowupExceptionalι X I)) h.analyticInclusion_equivariant s) ∘
        ⇑(borelApproximationMap bTop hbTop s)) =
      (⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec s) ∘
        ⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s)) := by
    funext q
    refine Quotient.inductionOn q fun ⟨e, y⟩ => ?_
    change ⇑(borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant s)
        (⇑(borelApproximationMap bTop hbTop s)
          (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      ⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec s)
        (⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s)
          (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [borelApproximationMap_mk, borelApproximationMap_mk, borelApproximationMap_mk,
      borelApproximationMap_mk, hjb y]
  refine ⟨t2D, cptD, t2B, cptB, cD, cB, hbEmb, hjEmbS, hjEmbP, hManD, hManB,
    fun i => ⟨hAffD i, hAffB i⟩, hStageBTop, hStageSpec, hcommS, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · -- rangeS
    ext q
    refine Quotient.inductionOn q fun ⟨e, x⟩ => ?_
    show (∃ p, ⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s) p =
        TauCeti.BalancedProduct.mk ℂˣ e x) ↔
      ⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec s)
          (TauCeti.BalancedProduct.mk ℂˣ e x) ∈
        Set.range (⇑(borelApproximationMap
          (Point.continuousMap (masterBlowupExceptionalι X I))
          h.analyticInclusion_equivariant s))
    rw [borelApproximationMap_mk]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨⇑(borelApproximationMap bTop hbTop s) p, ?_⟩
      have hc := congrFun hcommS p
      simp only [Function.comp_apply] at hc
      rw [hc, hp, borelApproximationMap_mk]
    · intro h
      obtain ⟨q', hq'⟩ := h
      obtain ⟨⟨e', z⟩, rfl⟩ := Quotient.exists_rep q'
      change ⇑(borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
          h.analyticInclusion_equivariant s) (TauCeti.BalancedProduct.mk ℂˣ e' z) =
        TauCeti.BalancedProduct.mk ℂˣ e (Point.continuousMap g.special x) at hq'
      rw [borelApproximationMap_mk] at hq'
      obtain ⟨t, -, htY⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hq'
      have hmem : ∃ z' : ComplexPoint (D̂[X,I]),
          Point.map (masterBlowupExceptionalι X I) z' = Point.map g.special x :=
        ⟨z, by
          change Point.continuousMap (masterBlowupExceptionalι X I) z =
            Point.continuousMap g.special x
          rw [← htY]
          exact (hfSpec t x).symm⟩
      obtain ⟨y', hy'⟩ := (special_mem_range_iff X I g h x).mp hmem
      refine ⟨TauCeti.BalancedProduct.mk ℂˣ e y', ?_⟩
      rw [borelApproximationMap_mk]
      exact congrArg (TauCeti.BalancedProduct.mk ℂˣ e) hy'
  · -- normalS
    intro p
    obtain ⟨i, ⟨w, y⟩, hp⟩ := exists_affineSection_eq (ComplexPoint (D[X,I])) s p
    have hfun1 : (⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s)) ∘
        affineSection (ComplexPoint (D[X,I])) s i =
      affineSection (ComplexPoint (Bl[X,I])) s i ∘
        Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) (Point.map jOrd) := by
      funext r
      dsimp only
      exact borelApproximationMap_mk _ _ s _ r.2
    have hfun0 : (⇑(borelApproximationMap bTop hbTop s)) ∘
        affineSection (ComplexPoint (D[X,I])) s i =
      affineSection (ComplexPoint (D̂[X,I])) s i ∘
        Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) (⇑bTop) := by
      funext r
      dsimp only
      exact borelApproximationMap_mk _ _ s _ r.2
    have hfun2 : (⇑(borelApproximationMap (Point.continuousMap g.special) hfSpec s)) ∘
        affineSection (ComplexPoint (Bl[X,I])) s i =
      affineSection (ComplexPoint (W[X,I])) s i ∘
        Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) (Point.map g.special) := by
      funext r
      dsimp only
      exact borelApproximationMap_mk _ _ s _ r.2
    have hfun3 : (⇑(borelApproximationMap
        (Point.continuousMap (masterBlowupExceptionalι X I))
        h.analyticInclusion_equivariant s)) ∘
        affineSection (ComplexPoint (D̂[X,I])) s i =
      affineSection (ComplexPoint (W[X,I])) s i ∘
        Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ))
          (Point.map (masterBlowupExceptionalι X I)) := by
      funext r
      dsimp only
      exact borelApproximationMap_mk _ _ s _ r.2
    have hpt2 : affineSection (ComplexPoint (Bl[X,I])) s i (w, Point.map jOrd y) =
        ⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s) p := by
      rw [← hp]
      exact (congrFun hfun1 (w, y)).symm
    have hpt0 : affineSection (ComplexPoint (D̂[X,I])) s i (w, bTop y) =
        ⇑(borelApproximationMap bTop hbTop s) p := by
      rw [← hp]
      exact (congrFun hfun0 (w, y)).symm
    have hjb' : Point.map (masterBlowupExceptionalι X I) (bTop y) =
        Point.map g.special (Point.map jOrd y) := hjb y
    have hgEx : affineSection (ComplexPoint (W[X,I])) s i
        (w, Point.map g.special (Point.map jOrd y)) =
        ⇑(borelApproximationMap (Point.continuousMap (masterBlowupExceptionalι X I))
          h.analyticInclusion_equivariant s)
          (⇑(borelApproximationMap bTop hbTop s) p) :=
      (congrFun hfun2 (w, Point.map jOrd y)).symm.trans
        ((congrArg _ hpt2).trans (congrFun hcommS p).symm)
    have hcPt : LinearMap.range (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
        𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
        (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap).comap
        (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
          (Point.map g.special) (Point.map jOrd y)).toLinearMap := by
      exact range_mfderiv_le_comap_of_comp_eq hbTopHol hjHol hjhHol hspecHol
        (funext fun y' => (hjb y').symm) y
    have hcoord : LinearMap.range
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) (Point.map jOrd)) (w, y)).toLinearMap ≤
      (LinearMap.range
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin nd → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin (nd + 1) → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ))
            (Point.map (masterBlowupExceptionalι X I))) (w, bTop y)).toLinearMap).comap
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin (nd + 1) → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) (Point.map g.special))
          (w, Point.map jOrd y)).toLinearMap := by
      rw [mfderiv_prodMap mdifferentiableAt_id (hjHol.mdifferentiableAt hn0), mfderiv_id,
        mfderiv_prodMap mdifferentiableAt_id (hspecHol.mdifferentiableAt hn0), mfderiv_id,
        mfderiv_prodMap mdifferentiableAt_id (hjhHol.mdifferentiableAt hn0), mfderiv_id]
      rintro _ ⟨⟨u, v⟩, rfl⟩
      obtain ⟨t, ht⟩ := hcPt ⟨v, rfl⟩
      exact ⟨(u, t), Prod.ext rfl ht⟩
    have hpointBij : Function.Bijective ((LinearMap.range
        (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
          𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap).mapQ
        (LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
          (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap)
        (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
          (Point.map g.special) (Point.map jOrd y)).toLinearMap hcPt) := by
      have hinj : Function.Injective ((LinearMap.range
          (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
            𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap).mapQ
          (LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap)
          (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map g.special) (Point.map jOrd y)).toLinearMap hcPt) := by
        apply (injective_iff_map_eq_zero _).mpr
        intro t ht
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ t
        have hmk2 : ((LinearMap.range
            (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
              𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap).mapQ
            (LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
              (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap)
            (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
              (Point.map g.special) (Point.map jOrd y)).toLinearMap hcPt)
            (Submodule.Quotient.mk v) =
          Submodule.Quotient.mk (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
            𝓘(ℂ, Fin (nd + 1) → ℂ) (Point.map g.special) (Point.map jOrd y) v) := by
          have hh := DFunLike.congr_fun (Submodule.mapQ_mkQ
            (p := LinearMap.range (mfderiv
              𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
              𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap)
            (q := LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ)
              𝓘(ℂ, Fin (nd + 1) → ℂ)
              (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap)
            (f := (mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
              𝓘(ℂ, Fin (nd + 1) → ℂ) (Point.map g.special)
              (Point.map jOrd y)).toLinearMap) (h := hcPt)) v
          exact hh
        rw [hmk2] at ht
        have ht' : mfderiv 𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
            𝓘(ℂ, Fin (nd + 1) → ℂ) (Point.map g.special) (Point.map jOrd y) v ∈
          LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap :=
          (Submodule.Quotient.mk_eq_zero _).mp ht
        exact (Submodule.Quotient.mk_eq_zero _).mpr
          (special_normal_injective X hX I g h hDim nd bTop hbTopHol
            (fun y' => hjb y') y v ht')
      have hfinJ : Module.finrank ℂ (LinearMap.range
          (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
            𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap) =
          h.ordinaryDivisorDimension := by
        have hinjJ : Function.Injective (mfderiv
            𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
            𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y) :=
          (hjEmbP.isImmersion.isDiffImmersionAt hn0 y).mfderiv_injective
        have hker : LinearMap.ker (mfderiv
            𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
            𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ)
            (Point.map jOrd) y).toLinearMap = ⊥ :=
          LinearMap.ker_eq_bot.mpr hinjJ
        have hrn := LinearMap.finrank_range_add_finrank_ker (mfderiv
          𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
          𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap
        rw [hker] at hrn
        simp at hrn
        rw [hrn]
        show Module.finrank ℂ (Fin h.ordinaryDivisorDimension → ℂ) = _
        simp [Module.finrank_pi]
      have hfinJh : Module.finrank ℂ (LinearMap.range
          (mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap) = nd := by
        have hinjJh : Function.Injective (mfderiv 𝓘(ℂ, Fin nd → ℂ)
            𝓘(ℂ, Fin (nd + 1) → ℂ) (Point.map (masterBlowupExceptionalι X I)) (bTop y)) :=
          (hjHatEmb.isImmersion.isDiffImmersionAt hn0 (bTop y)).mfderiv_injective
        have hker : LinearMap.ker (mfderiv 𝓘(ℂ, Fin nd → ℂ)
            𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap = ⊥ :=
          LinearMap.ker_eq_bot.mpr hinjJh
        have hrn := LinearMap.finrank_range_add_finrank_ker (mfderiv 𝓘(ℂ, Fin nd → ℂ)
          𝓘(ℂ, Fin (nd + 1) → ℂ)
          (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap
        rw [hker] at hrn
        simp at hrn
        rw [hrn]
        show Module.finrank ℂ (Fin nd → ℂ) = _
        simp [Module.finrank_pi]
      have e1 : Module.finrank ℂ (TangentSpace
          𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd y)) =
          h.ordinaryAmbientDimension := by
        show Module.finrank ℂ (Fin h.ordinaryAmbientDimension → ℂ) = _
        simp [Module.finrank_pi]
      have e2 : Module.finrank ℂ (TangentSpace 𝓘(ℂ, Fin (nd + 1) → ℂ)
          (Point.map g.special (Point.map jOrd y))) = nd + 1 := by
        show Module.finrank ℂ (Fin (nd + 1) → ℂ) = _
        simp [Module.finrank_pi]
      have hfin1 : Module.finrank ℂ (TangentSpace
            𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd y) ⧸
          LinearMap.range (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
            𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap) =
          h.ordinaryAmbientDimension - h.ordinaryDivisorDimension := by
        rw [Submodule.finrank_quotient, hfinJ, e1]
      have hfin2 : Module.finrank ℂ (TangentSpace 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map g.special (Point.map jOrd y)) ⧸
          LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap) =
          (nd + 1) - nd := by
        have hq := (LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ)
            𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap).restrictScalars ℂ |>.finrank_quotient_add_finrank
        have hr1 : Module.finrank ℂ (Fin (nd + 1) → ℂ) = nd + 1 := by
          simp [Module.finrank_pi]
        have hsum : Module.finrank ℂ (TangentSpace 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map g.special (Point.map jOrd y)) ⧸
          LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap) +
          Module.finrank ℂ ↥(LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ)
            𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap) = nd + 1 :=
          hq.trans hr1
        rw [hfinJh] at hsum
        exact Nat.eq_sub_of_add_eq hsum
      have hfin : Module.finrank ℂ (TangentSpace
            𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd y) ⧸
          LinearMap.range (mfderiv 𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ)
            𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) (Point.map jOrd) y).toLinearMap) =
          Module.finrank ℂ (TangentSpace 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map g.special (Point.map jOrd y)) ⧸
          LinearMap.range (mfderiv 𝓘(ℂ, Fin nd → ℂ) 𝓘(ℂ, Fin (nd + 1) → ℂ)
            (Point.map (masterBlowupExceptionalι X I)) (bTop y)).toLinearMap) := by
        rw [hfin1, hfin2]
        omega
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩
    obtain ⟨hcarry', hbij⟩ := bijective_mapQ_stage_special (hAffD i) (hAffB i)
      (hAff i).1 (hAff i).2 hjHol hspecHol hjhHol hbTopHol
      hbEmb.isImmersion.contMDiff hStageBTop hStageSpec
      hjEmbS.isImmersion.contMDiff hfun1 hfun0 hfun2 hfun3
      (funext fun y' => (hjb y').symm) w y p hp hpt2 hpt0 hgEx hpointBij
    refine ⟨hcarry', ?_⟩
    exact hbij
  · exact contMDiff_finiteModelProjection_of_affine (fun _ _ => rfl) s hAffD
  · exact contMDiff_finiteModelProjection_of_affine (fun _ _ => rfl) s hAffB
  · funext q
    refine Quotient.inductionOn q fun ⟨e, y⟩ => ?_
    change Point.continuousMap jOrd
        (⇑(finiteModelProjection (ComplexPoint (D[X,I])) (fun _ _ => rfl) s)
          (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      ⇑(finiteModelProjection (ComplexPoint (Bl[X,I])) (fun _ _ => rfl) s)
        (⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s)
          (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [finiteModelProjection_mk, borelApproximationMap_mk, finiteModelProjection_mk]
  · ext q
    refine Quotient.inductionOn q fun ⟨e, x⟩ => ?_
    show (∃ p, ⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s) p =
        TauCeti.BalancedProduct.mk ℂˣ e x) ↔
      ⇑(finiteModelProjection (ComplexPoint (Bl[X,I])) (fun _ _ => rfl) s)
          (TauCeti.BalancedProduct.mk ℂˣ e x) ∈ Set.range (Point.continuousMap jOrd)
    rw [finiteModelProjection_mk]
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨⟨e', y⟩, rfl⟩ := Quotient.exists_rep p
      change ⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s)
          (TauCeti.BalancedProduct.mk ℂˣ e' y) =
        TauCeti.BalancedProduct.mk ℂˣ e x at hp
      rw [borelApproximationMap_mk] at hp
      obtain ⟨t, -, htY⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hp
      exact ⟨y, htY.symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨TauCeti.BalancedProduct.mk ℂˣ e y, by rw [borelApproximationMap_mk]⟩
  · intro p
    obtain ⟨i, ⟨w, y⟩, hp⟩ := exists_affineSection_eq (ComplexPoint (D[X,I])) s p
    have hfun1 : (⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s)) ∘
        affineSection (ComplexPoint (D[X,I])) s i =
      affineSection (ComplexPoint (Bl[X,I])) s i ∘
        Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) (Point.map jOrd) := by
      funext r
      dsimp only
      exact borelApproximationMap_mk _ _ s _ r.2
    have hpt2 : affineSection (ComplexPoint (Bl[X,I])) s i (w, Point.map jOrd y) =
        ⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s) p := by
      rw [← hp]
      exact (congrFun hfun1 (w, y)).symm
    have hprojDhol : ContMDiff 𝓘(ℂ, Fin (h.ordinaryDivisorDimension + s) → ℂ)
        𝓘(ℂ, Fin h.ordinaryDivisorDimension → ℂ) ω
        (⇑(finiteModelProjection (ComplexPoint (D[X,I])) (fun _ _ => rfl) s)) :=
      contMDiff_finiteModelProjection_of_affine (fun _ _ => rfl) s hAffD
    have hprojBhol : ContMDiff 𝓘(ℂ, Fin (h.ordinaryAmbientDimension + s) → ℂ)
        𝓘(ℂ, Fin h.ordinaryAmbientDimension → ℂ) ω
        (⇑(finiteModelProjection (ComplexPoint (Bl[X,I])) (fun _ _ => rfl) s)) :=
      contMDiff_finiteModelProjection_of_affine (fun _ _ => rfl) s hAffB
    have hprojDfun : (⇑(finiteModelProjection (ComplexPoint (D[X,I]))
        (fun _ _ => rfl) s)) ∘ affineSection (ComplexPoint (D[X,I])) s i = Prod.snd := by
      funext r
      change finiteModelProjection (ComplexPoint (D[X,I])) (fun _ _ => rfl) s
          (affineSection (ComplexPoint (D[X,I])) s i r) = r.2
      dsimp only
      exact finiteModelProjection_mk _ _ s _ r.2
    have hprojBfun : (⇑(finiteModelProjection (ComplexPoint (Bl[X,I]))
        (fun _ _ => rfl) s)) ∘ affineSection (ComplexPoint (Bl[X,I])) s i = Prod.snd := by
      funext r
      change finiteModelProjection (ComplexPoint (Bl[X,I])) (fun _ _ => rfl) s
          (affineSection (ComplexPoint (Bl[X,I])) s i r) = r.2
      dsimp only
      exact finiteModelProjection_mk _ _ s _ r.2
    have hptD : ⇑(finiteModelProjection (ComplexPoint (D[X,I])) (fun _ _ => rfl) s) p = y := by
      rw [← hp]
      exact congrFun hprojDfun (w, y)
    have hcommP : (⇑(finiteModelProjection (ComplexPoint (Bl[X,I])) (fun _ _ => rfl) s)) ∘
        ⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s) =
      (Point.continuousMap jOrd) ∘
        ⇑(finiteModelProjection (ComplexPoint (D[X,I])) (fun _ _ => rfl) s) := by
      funext q
      refine Quotient.inductionOn q fun ⟨e, y⟩ => ?_
      change ⇑(finiteModelProjection (ComplexPoint (Bl[X,I])) (fun _ _ => rfl) s)
          (⇑(borelApproximationMap (Point.continuousMap jOrd) (fun _ _ => rfl) s)
            (TauCeti.BalancedProduct.mk ℂˣ e y)) =
        Point.continuousMap jOrd
          (⇑(finiteModelProjection (ComplexPoint (D[X,I])) (fun _ _ => rfl) s)
            (TauCeti.BalancedProduct.mk ℂˣ e y))
      rw [finiteModelProjection_mk, borelApproximationMap_mk, finiteModelProjection_mk]
    exact bijective_mapQ_stage_projection (hAffD i) (hAffB i) hjHol
      hbEmb.isImmersion.contMDiff hprojDhol hprojBhol hfun1 hprojDfun hprojBfun
      hcommP w y p hp

end HodgeAtoms
