module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.transverse_weight
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Topology.Algebra.Constructions

public section

open Bundle
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

/-- If a fibre map of a line bundle, between fibres over two equal points, multiplies one nonzero
vector by `a`, then it multiplies every vector by `a`. -/
theorem totalSpace_fibreMap_eq_smul_of_apply {Y : Type} (L : Y → Type)
    [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)] {y z : Y} (h : z = y)
    (hfin : Module.finrank ℂ (L y) = 1) (φ : L y →ₗ[ℂ] L z) (τ : L y) (hτ : τ ≠ 0) (a : ℂ)
    (hφ : (⟨z, φ τ⟩ : TotalSpace ℂ L) = ⟨y, a • τ⟩) (v : L y) :
    (⟨z, φ v⟩ : TotalSpace ℂ L) = ⟨y, a • v⟩ := by
  subst h
  have h1 : φ τ = a • τ := eq_of_heq (TotalSpace.mk.inj hφ).2
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' τ hτ).1 hfin v
  rw [map_smul, h1, smul_comm]

/-- **The weight of an equivariant line bundle along a transverse zero locus of weight `1`.** Let
`j : X → Y` be an immersion of a hypersurface into the fixed points, `σ` an invariant section of an
equivariant line bundle vanishing transversally along `j X`, and `w` a holomorphic function near
`j X`, vanishing on it, of weight `1`, with nonzero derivative at the points of a dense open set.
Then the torus acts on every fibre of the line bundle over `j X` through the identity character. -/
theorem equivariant_fibre_weight_one_of_transverse_zero {n : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    [TopologicalSpace Y] [ChartedSpace (Fin (n + 1) → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin (n + 1) → ℂ) ω Y] [MulAction ℂˣ Y]
    (j : X → Y) (hj : ∀ x, MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) j x)
    (hjinj : ∀ x, Function.Injective
      (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) j x))
    (hjc : Continuous j) (hfix : ∀ (t : ℂˣ) x, t • j x = j x)
    (V : TopologicalSpace.Opens X) (hV : Dense (V : Set X))
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)] [FiberBundle ℂ L]
    [VectorBundle ℂ ℂ L]
    (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)))
    (σ : ∀ y, L y)
    (hσ : ∀ y₀, ContMDiffOn 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) ω
      (fun z => (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) (trivializationAt ℂ L y₀).baseSet ∧
      ∀ z ∈ (trivializationAt ℂ L y₀).baseSet, σ z = 0 →
        mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ)
          (fun z => (trivializationAt ℂ L y₀ ⟨z, σ z⟩).2) z ≠ 0)
    (hσ0 : ∀ x, σ (j x) = 0)
    (hinv : ∀ (t : ℂˣ) (y : Y), ρ t y (σ y) = σ (t • y))
    (w : Y → ℂ) (U : Set Y) (hU : IsOpen U) (hjU : ∀ x, j x ∈ U)
    (hw : ContMDiffOn 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) ω w U)
    (hw0 : ∀ x, w (j x) = 0)
    (hwd : ∀ x ∈ V, mfderiv 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ) w (j x) ≠ 0)
    (hm : ∀ (t : ℂˣ) (y : Y), MDifferentiableAt 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
      (fun y => t • y) y)
    (hwt : ∀ (t : ℂˣ) (y : Y), y ∈ U → w (t • y) = (t : ℂ) * w y)
    (t : ℂˣ) (x : X) (v : L (j x)) :
    (⟨t • j x, ρ t (j x) v⟩ : TotalSpace ℂ L) = ⟨j x, (t : ℂ) • v⟩ := by
  have hfin : ∀ y : Y, Module.finrank ℂ (L y) = 1 := fun y => by
    have h := ((trivializationAt ℂ L y).continuousLinearEquivAt ℂ y
      (FiberBundle.mem_baseSet_trivializationAt' y)).toLinearEquiv.finrank_eq
    rw [h, Module.finrank_self]
  -- a section of weight `1` on the dense open set, obtained through the inverse action
  have hsec : ∃ τ : ∀ x : V, L (j x.1), (∀ x, τ x ≠ 0) ∧ ∀ (s : ℂˣ) (x : V),
      (⟨s⁻¹ • j x.1, ρ s⁻¹ (j x.1) (τ x)⟩ : TotalSpace ℂ L) =
        ⟨j x.1, ((s : ℂ)⁻¹) • τ x⟩ := by
    let act' : MulAction ℂˣ Y :=
      { smul := fun s y => s⁻¹ • y
        one_smul := fun y => by
          change (1 : ℂˣ)⁻¹ • y = y
          rw [inv_one, one_smul]
        mul_smul := fun a b y => by
          change (a * b)⁻¹ • y = a⁻¹ • b⁻¹ • y
          rw [mul_inv, mul_smul] }
    have hj' : ∀ x : V, MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
        (fun x : V => j x.1) x := fun x =>
      (hj x.1).comp x ((contMDiff_subtypeVal (I := 𝓘(ℂ, Fin n → ℂ)) (n := 1) (U := V)
        x).mdifferentiableAt one_ne_zero)
    have hjinj' : ∀ x : V, Function.Injective
        (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (fun x : V => j x.1) x) := by
      intro x
      have h := mfderiv_comp (I := 𝓘(ℂ, Fin n → ℂ)) (I' := 𝓘(ℂ, Fin n → ℂ))
        (I'' := 𝓘(ℂ, Fin (n + 1) → ℂ)) (g := j) (f := (Subtype.val : V → X)) x (hj x.1)
        ((contMDiff_subtypeVal (I := 𝓘(ℂ, Fin n → ℂ)) (n := 1) (U := V)
          x).mdifferentiableAt one_ne_zero)
      change mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) (j ∘ (Subtype.val : V → X)) x = _ at h
      change Function.Injective (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ)
        (j ∘ (Subtype.val : V → X)) x)
      rw [h]
      exact (hjinj x.1).comp (TauCeti.Manifold.mfderiv_subtype_val_injective x)
    have hinvU : Continuous (fun u : ℂˣ => u⁻¹) :=
      Units.continuous_iff.2 ⟨Units.continuous_coe_inv, by
        simp only [Function.comp_def, inv_inv]
        exact Units.continuous_val⟩
    have H := @exists_weight_neg_one_section_of_transverse_zero n V Y
    letI := act'
    obtain ⟨τ, -, hτ0, hτ⟩ := H
      (fun x : V => j x.1) hj' hjinj' L σ (fun y₀ => (hσ y₀).1)
      (fun x => (hσ (j x.1)).2 _ (FiberBundle.mem_baseSet_trivializationAt' _) (hσ0 x.1))
      (fun x => hσ0 x.1) w U hU (fun x => hjU x.1) hw (fun x => hw0 x.1)
      (fun x => hwd x.1 x.2) (fun s y => ρ s⁻¹ y)
      (hc.comp ((hinvU.comp continuous_fst).prodMk continuous_snd))
      (fun s x => hfix s⁻¹ x.1) (fun s x => hm s⁻¹ (j x.1))
      (fun s y hy => (hwt s⁻¹ y hy).trans (by rw [Units.val_inv_eq_inv_val]))
      (fun s y => hinv s⁻¹ y) (hjc.comp continuous_subtype_val)
    exact ⟨τ, hτ0, fun s x => hτ s x⟩
  have hopen : ∀ (x : V) (v : L (j x.1)),
      (⟨t • j x.1, ρ t (j x.1) v⟩ : TotalSpace ℂ L) = ⟨j x.1, (t : ℂ) • v⟩ := by
    obtain ⟨τ, hτ0, hτ⟩ := hsec
    intro x v
    have h1 : (⟨t • j x.1, ρ t (j x.1) (τ x)⟩ : TotalSpace ℂ L) = ⟨j x.1, (t : ℂ) • τ x⟩ := by
      have h3 := hτ t⁻¹ x
      rw [inv_inv, Units.val_inv_eq_inv_val, inv_inv] at h3
      exact h3
    exact totalSpace_fibreMap_eq_smul_of_apply L (hfix t x.1) (hfin _)
      (ρ t (j x.1)).toLinearMap (τ x) (hτ0 x) t h1 v
  -- extend to all of `X` by density, in a trivialization around `j x`
  let e := trivializationAt ℂ L (j x)
  let W : Set X := j ⁻¹' e.baseSet
  have hW : IsOpen W := e.open_baseSet.preimage hjc
  have hxW : x ∈ W := FiberBundle.mem_baseSet_trivializationAt' (j x)
  let s : X → TotalSpace ℂ L := fun x => ⟨j x, e.symm (j x) 1⟩
  have hs : ContinuousOn s W := by
    have h : ContinuousOn (fun p : Y × ℂ => (⟨p.1, e.symm p.1 p.2⟩ : TotalSpace ℂ L))
        (e.baseSet ×ˢ Set.univ) := by
      refine (e.continuousOn_symm).congr fun p _ => rfl
    exact h.comp ((hjc.prodMk continuous_const).continuousOn) fun x hx => ⟨hx, Set.mem_univ _⟩
  have hs2 : ∀ x ∈ W, (e (s x)).2 = 1 := by
    intro x hx
    have h := e.apply_mk_symm hx 1
    exact congrArg Prod.snd h
  let F : TotalSpace ℂ L → TotalSpace ℂ L := fun p => ⟨t • p.1, ρ t p.1 p.2⟩
  have hF : Continuous F := hc.comp (Continuous.prodMk_right t)
  have hFs : ∀ x ∈ W, F (s x) ∈ e.source := by
    intro x hx
    refine e.mem_source.2 ?_
    show t • j x ∈ e.baseSet
    rw [hfix]
    exact hx
  have hg : ContinuousOn (fun x => (e (F (s x))).2) W :=
    (e.continuousOn.comp (hF.comp_continuousOn hs) fun x hx => hFs x hx).snd
  have hval : ∀ x' ∈ (V : Set X) ∩ W, (e (F (s x'))).2 = (t : ℂ) := by
    rintro x' ⟨hxV, hxW'⟩
    have h : F (s x') = ⟨j x', (t : ℂ) • e.symm (j x') 1⟩ := hopen ⟨x', hxV⟩ _
    rw [h]
    refine ((e.linear ℂ hxW').map_smul (t : ℂ) (e.symm (j x') 1)).trans ?_
    have h2 := hs2 x' hxW'
    change (t : ℂ) • (e (s x')).2 = (t : ℂ)
    rw [h2, smul_eq_mul, mul_one]
  have hall : Set.EqOn (fun x => (e (F (s x))).2) (fun _ => (t : ℂ)) W :=
    Set.EqOn.of_subset_closure (s := (V : Set X) ∩ W) hval hg continuousOn_const
      Set.inter_subset_right
      (by
        rw [Set.inter_comm]
        exact hV.open_subset_closure_inter hW)
  have h1 : F (s x) = ⟨j x, (t : ℂ) • e.symm (j x) 1⟩ := by
    have hxb : j x ∈ e.baseSet := hxW
    have hsrc : (⟨j x, (t : ℂ) • e.symm (j x) 1⟩ : TotalSpace ℂ L) ∈ e.source :=
      e.mem_source.2 hxb
    refine e.toOpenPartialHomeomorph.injOn (hFs x hxW) hsrc ?_
    refine Prod.ext ?_ ?_
    · change (e (F (s x))).1 = (e ⟨j x, (t : ℂ) • e.symm (j x) 1⟩).1
      rw [e.coe_fst (hFs x hxW), e.coe_fst (e.mem_source.2 hxb)]
      exact hfix t x
    · refine (hall hxW).trans ?_
      refine Eq.symm (((e.linear ℂ hxW).map_smul (t : ℂ) (e.symm (j x) 1)).trans ?_)
      have h2 := hs2 x hxW
      change (t : ℂ) • (e (s x)).2 = (t : ℂ)
      rw [h2, smul_eq_mul, mul_one]
  have hne : e.symm (j x) 1 ≠ 0 := by
    intro h0
    have h2 := (e.continuousLinearEquivAt ℂ (j x) hxW).apply_symm_apply 1
    have h3 : (e.continuousLinearEquivAt ℂ (j x) hxW).symm 1 = e.symm (j x) 1 := rfl
    rw [h3, h0, map_zero] at h2
    exact zero_ne_one h2
  exact totalSpace_fibreMap_eq_smul_of_apply L (hfix t x) (hfin _)
    (ρ t (j x)).toLinearMap (e.symm (j x) 1) hne t h1 v

end HodgeAtoms
