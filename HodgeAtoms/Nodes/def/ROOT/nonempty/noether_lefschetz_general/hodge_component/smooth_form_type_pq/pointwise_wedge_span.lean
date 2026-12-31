module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_type_pieces
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.exterior_covectors
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_type_eigenspace
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_type_eigenspace.api

set_option quotPrecheck false in
/-- Transport the TauCeti derivation's eigenspace to algebraic alternating maps.
The source carries the real module topology, which in finite dimension agrees with any
Hausdorff real vector-space topology. -/
local notation "alternatingEigenspace(" V ", " J ", " k ", " c ")" =>
  (letI : TopologicalSpace V := moduleTopology ℝ V
   letI : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
   let Jc : V →L[ℝ] V := ⟨J, IsModuleTopology.continuous_of_linearMap J⟩
   (Module.End.eigenspace (Jc.alternatingDerivation (ι := Fin k) (F := ℂ)) c).map
     ContinuousAlternatingMap.toAlternatingMapLinear)

set_option quotPrecheck false in
/-- The degree-`p + q` eigenspace of the complex structure in algebraic alternating maps. -/
local notation "complexTypeEigenspace(" V ", " p ", " q ")" =>
  HodgeAtoms.complexTypeEigenspace V p q

/-!
# Wedge generators of the pointwise type eigenspace

The span computation uses the algebraic real covector decomposition. The resulting
characterization applies to TauCeti's continuous type predicate via the forgetful map.
-/

@[expose] public section

open scoped BigOperators

universe u

set_option quotPrecheck false in
local notation "wedgeSpanTerm(" V ", " p ", " q ")" =>
  Submodule.span ℂ {ω : V [⋀^Fin (p + q)]→ₗ[ℝ] ℂ |
    ∃ (α : Fin p → V →ₗ[ℝ] ℂ) (β : Fin q → V →ₗ[ℝ] ℂ),
      (∀ r v, α r (Complex.I • v) = Complex.I * α r v) ∧
      (∀ s v, β s (Complex.I • v) = -Complex.I * β s v) ∧
      ω = MultilinearMap.alternatization
        ((MultilinearMap.mkPiAlgebra ℝ (Fin (p + q)) ℂ).compLinearMap fun i =>
          match finSumFinEquiv.symm i with
          | Sum.inl r => α r
          | Sum.inr s => β s)}

@[blueprint "_private.HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_wedge_span.0.wedgeSpan"]
noncomputable def wedgeSpan (V : Type u) [AddCommGroup V] [Module ℂ V]
    (p q : ℕ) : Submodule ℂ (V [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) :=
  wedgeSpanTerm(V, p, q)

/-- The pieces of type `(p,q)` with `p + q = k` span the complex `k`-covectors. -/
private theorem wedgeSpan_iSup_eq_top
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (k : ℕ) :
    ⨆ pq : Finset.antidiagonal k,
      (wedgeSpan V pq.1.1 pq.1.2).map
        (AlternatingMap.domDomCongrₗ ℂ
          (finCongr (Finset.mem_antidiagonal.mp pq.2))).toLinearMap = ⊤ := by
  classical
  -- the wedge of a family of one-forms
  let wedge : ∀ m : ℕ, (Fin m → V →ₗ[ℝ] ℂ) → V [⋀^Fin m]→ₗ[ℝ] ℂ := fun m f =>
    MultilinearMap.alternatization ((MultilinearMap.mkPiAlgebra ℝ (Fin m) ℂ).compLinearMap f)
  have hwedge : ∀ (m : ℕ) (f : Fin m → V →ₗ[ℝ] ℂ) (v : Fin m → V),
      wedge m f v = ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i, f i (v (σ i)) := by
    intro m f v
    simp only [wedge, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  -- permuting the one-forms changes the wedge by the sign
  have hperm : ∀ (m : ℕ) (g : Fin m → V →ₗ[ℝ] ℂ) (τ : Equiv.Perm (Fin m)),
      wedge m (fun i => g (τ i)) = Equiv.Perm.sign τ • wedge m g := by
    intro m g τ
    ext v
    rw [AlternatingMap.smul_apply, hwedge, hwedge, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
    rw [smul_smul, Equiv.coe_mulRight, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, mul_left_comm,
      Int.units_mul_self, mul_one]
    congr 1
    rw [← Equiv.prod_comp τ (fun j => g j (v ((σ * τ⁻¹) j)))]
    simp
  -- a wedge whose factors are sorted by type along `e` lies in the span of the pieces
  have hsorted : ∀ (p q : ℕ) (h : p + q = k) (g : Fin k → V →ₗ[ℝ] ℂ) (e : Fin p ⊕ Fin q ≃ Fin k),
      (∀ r x, g (e (Sum.inl r)) (Complex.I • x) = Complex.I * g (e (Sum.inl r)) x) →
      (∀ s x, g (e (Sum.inr s)) (Complex.I • x) = -Complex.I * g (e (Sum.inr s)) x) →
      wedge k g ∈ ⨆ pq : Finset.antidiagonal k,
        (wedgeSpan V pq.1.1 pq.1.2).map
          (AlternatingMap.domDomCongrₗ ℂ
            (finCongr (Finset.mem_antidiagonal.mp pq.2))).toLinearMap := by
    intro p q h g e hα hβ
    subst h
    let τ : Equiv.Perm (Fin (p + q)) := finSumFinEquiv.symm.trans e
    have hmem : wedge (p + q) (fun i => g (τ i)) ∈ wedgeSpan V p q := by
      unfold wedgeSpan
      refine Submodule.subset_span
        ⟨fun r => g (e (Sum.inl r)), fun s => g (e (Sum.inr s)), hα, hβ, ?_⟩
      congr 2
      funext i
      simp only [τ, Equiv.trans_apply]
      split <;> simp_all
    have hT : wedge (p + q) (fun i => g (τ i)) ∈ ⨆ pq : Finset.antidiagonal (p + q),
        (wedgeSpan V pq.1.1 pq.1.2).map
          (AlternatingMap.domDomCongrₗ ℂ
            (finCongr (Finset.mem_antidiagonal.mp pq.2))).toLinearMap := by
      refine Submodule.mem_iSup_of_mem ⟨(p, q), Finset.mem_antidiagonal.mpr rfl⟩
        ⟨_, hmem, ?_⟩
      ext v
      simp
    have hg : wedge (p + q) g = Equiv.Perm.sign τ • wedge (p + q) (fun i => g (τ i)) := by
      rw [hperm, smul_smul, Int.units_mul_self, one_smul]
    rw [hg]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
    · rw [h1, one_smul]
      exact hT
    · rw [h1, Units.neg_smul, one_smul]
      exact Submodule.neg_mem _ hT
  -- the wedge is additive in each one-form
  have hadd : ∀ (f : Fin k → V →ₗ[ℝ] ℂ) (i : Fin k) (a b : V →ₗ[ℝ] ℂ),
      wedge k (Function.update f i (a + b)) =
        wedge k (Function.update f i a) + wedge k (Function.update f i b) := by
    intro f i a b
    ext v
    rw [AlternatingMap.add_apply, hwedge, hwedge, hwedge, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← smul_add]
    congr 1
    have hu : ∀ x : V →ₗ[ℝ] ℂ, (fun j => (Function.update f i x) j (v (σ j))) =
        Function.update (fun j => f j (v (σ j))) i (x (v (σ i))) := by
      intro x
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    rw [hu, hu, hu, Finset.prod_update_of_mem (Finset.mem_univ i),
      Finset.prod_update_of_mem (Finset.mem_univ i),
      Finset.prod_update_of_mem (Finset.mem_univ i), LinearMap.add_apply, add_mul]
  -- every wedge of one-forms lies in the span of the pieces: split the factors one at a time
  have hmix : ∀ (s : Finset (Fin k)) (f : Fin k → V →ₗ[ℝ] ℂ),
      (∀ i ∉ s, (∀ x, f i (Complex.I • x) = Complex.I * f i x) ∨
        (∀ x, f i (Complex.I • x) = -Complex.I * f i x)) →
      wedge k f ∈ ⨆ pq : Finset.antidiagonal k,
        (wedgeSpan V pq.1.1 pq.1.2).map
          (AlternatingMap.domDomCongrₗ ℂ
            (finCongr (Finset.mem_antidiagonal.mp pq.2))).toLinearMap := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f hf
      let A : Fin k → Prop := fun i => ∀ x, f i (Complex.I • x) = Complex.I * f i x
      let e : Fin (Fintype.card {i // A i}) ⊕ Fin (Fintype.card {i // ¬A i}) ≃ Fin k :=
        (Equiv.sumCongr (Fintype.equivFin {i // A i}).symm
          (Fintype.equivFin {i // ¬A i}).symm).trans (Equiv.sumCompl A)
      have h : Fintype.card {i // A i} + Fintype.card {i // ¬A i} = k := by
        have := Fintype.card_congr e
        simpa using this
      refine hsorted _ _ h f e (fun r => ?_) (fun s => ?_)
      · exact ((Fintype.equivFin {i // A i}).symm r).2
      · exact (hf _ (by simp)).resolve_left ((Fintype.equivFin {i // ¬A i}).symm s).2
    | insert i s his ih =>
      intro f hf
      obtain ⟨⟨⟨a, b⟩, ⟨ha, hb, hab⟩, -⟩, -⟩ :=
        HodgeAtoms.pointwiseCovectorTypeDecomposition V (f i)
      have hfi : f = Function.update f i (a + b) := by
        rw [hab, Function.update_eq_self]
      rw [hfi, hadd]
      refine Submodule.add_mem _ (ih _ fun j hj => ?_) (ih _ fun j hj => ?_)
      · by_cases hji : j = i
        · subst hji
          exact Or.inl (by simpa using ha)
        · simpa [hji] using hf j (by simp [hji, hj])
      · by_cases hji : j = i
        · subst hji
          exact Or.inr (by simpa using hb)
        · simpa [hji] using hf j (by simp [hji, hj])
  have hall : ∀ f : Fin k → V →ₗ[ℝ] ℂ, wedge k f ∈ ⨆ pq : Finset.antidiagonal k,
      (wedgeSpan V pq.1.1 pq.1.2).map
        (AlternatingMap.domDomCongrₗ ℂ
          (finCongr (Finset.mem_antidiagonal.mp pq.2))).toLinearMap := fun f =>
    hmix Finset.univ f fun i hi => absurd (Finset.mem_univ i) hi
  -- every covector is a combination of wedges of one-forms: transport to the normed space of
  -- coordinates, where the exterior power of the one-forms is all of the covectors
  rw [eq_top_iff]
  intro ω _
  let e : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFun
  let Φ : ⋀[ℂ]^k ((Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] ℂ) ≃ₗ[ℂ]
      ((Fin (Module.finrank ℝ V) → ℝ) [⋀^Fin k]→L[ℝ] ℂ) :=
    HodgeAtoms.exteriorCovectors.{0}.1 k (Fin (Module.finrank ℝ V) → ℝ)
  have hΦ : ∀ (α : Fin k → ((Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] ℂ))
      (v : Fin k → (Fin (Module.finrank ℝ V) → ℝ)),
      Φ (exteriorPower.ιMulti ℂ k α) v = Matrix.det (Matrix.of fun i j => α i (v j)) :=
    fun α v => HodgeAtoms.exteriorCovectors.{0}.2.1 k (Fin (Module.finrank ℝ V) → ℝ) α v
  let Ψ : ⋀[ℂ]^k ((Fin (Module.finrank ℝ V) → ℝ) →L[ℝ] ℂ) →ₗ[ℂ] V [⋀^Fin k]→ₗ[ℝ] ℂ :=
    { toFun := fun u => (Φ u).toAlternatingMap.compLinearMap e.toLinearMap
      map_add' := by
        intro x y
        ext v
        simp
      map_smul' := by
        intro c x
        ext v
        simp }
  have hΨ : ∀ u v, Ψ u v = Φ u (fun i => e (v i)) := fun _ _ => rfl
  have hrange : ∀ u, Ψ u ∈ ⨆ pq : Finset.antidiagonal k,
      (wedgeSpan V pq.1.1 pq.1.2).map
        (AlternatingMap.domDomCongrₗ ℂ
          (finCongr (Finset.mem_antidiagonal.mp pq.2))).toLinearMap := by
    intro u
    have hu : u ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ k)) := by
      rw [exteriorPower.ιMulti_span]
      trivial
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, rfl⟩ := hx
      have hα : Ψ (exteriorPower.ιMulti ℂ k α) =
          wedge k (fun i => (α i).toLinearMap ∘ₗ e.toLinearMap) := by
        ext v
        rw [hΨ, hΦ, hwedge, ← Matrix.det_transpose, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp
      rw [hα]
      exact hall _
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ a hx
  -- automatic continuity in finite dimension
  let ω' : (Fin (Module.finrank ℝ V) → ℝ) [⋀^Fin k]→ₗ[ℝ] ℂ :=
    ω.compLinearMap e.symm.toLinearMap
  have hexp : ∀ w : Fin k → (Fin (Module.finrank ℝ V) → ℝ),
      ω' w = ∑ r : Fin k → Fin (Module.finrank ℝ V),
        (∏ i, w i (r i)) • ω' (fun i => Pi.single (r i) (1 : ℝ)) := by
    intro w
    have hw : w = fun i => ∑ j, w i j • (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ V) → ℝ) := by
      funext i j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw]
    rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ => MultilinearMap.map_smul_univ _ _ _
  have hcont : Continuous ω' := by
    rw [show (ω' : (Fin k → (Fin (Module.finrank ℝ V) → ℝ)) → ℂ) = _ from funext hexp]
    refine continuous_finsetSum _ fun r _ =>
      Continuous.smul (f := fun x : Fin k → (Fin (Module.finrank ℝ V) → ℝ) => ∏ i, x i (r i))
        (g := fun _ => ω' (fun i => Pi.single (r i) (1 : ℝ))) ?_ continuous_const
    exact continuous_finsetProd _ fun i _ =>
      (continuous_apply (r i)).comp (continuous_apply i)
  let ωc : (Fin (Module.finrank ℝ V) → ℝ) [⋀^Fin k]→L[ℝ] ℂ :=
    { toMultilinearMap := ω'.toMultilinearMap
      cont := hcont
      map_eq_zero_of_eq' := ω'.map_eq_zero_of_eq' }
  have hω : ω = Ψ (Φ.symm ωc) := by
    ext v
    rw [hΨ, LinearEquiv.apply_symm_apply]
    change ω v = ω (fun i => e.symm (e (v i)))
    simp
  rw [hω]
  exact hrange _

/-- The derivation induced by multiplication by `i` acts on a wedge of covectors that are
eigenvectors for multiplication by `i` by the sum of their eigenvalues. -/
@[blueprint "pointwise_wedge_span.alternatingDerivation_wedge_eigenforms"]
theorem alternatingDerivation_wedge_eigenforms
    (V : Type u) [AddCommGroup V] [Module ℂ V]
    (m : ℕ) (f : Fin m → V →ₗ[ℝ] ℂ) (c : Fin m → ℂ)
    (hfc : ∀ i x, f i (Complex.I • x) = c i * f i x) :
    ((LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ).alternatingDerivation
        (MultilinearMap.alternatization
          ((MultilinearMap.mkPiAlgebra ℝ (Fin m) ℂ).compLinearMap f)) =
      (∑ i, c i) • MultilinearMap.alternatization
        ((MultilinearMap.mkPiAlgebra ℝ (Fin m) ℂ).compLinearMap f) := by
  classical
  let J : V →ₗ[ℝ] V := (LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ
  let wedge : ∀ (n : ℕ), (Fin n → V →ₗ[ℝ] ℂ) → V [⋀^Fin n]→ₗ[ℝ] ℂ := fun n g =>
    MultilinearMap.alternatization ((MultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).compLinearMap g)
  have hw : ∀ (n : ℕ) (g : Fin n → V →ₗ[ℝ] ℂ) (v : Fin n → V),
      wedge n g v = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i, g i (v (σ i)) := by
    intro n g v
    simp [wedge, MultilinearMap.alternatization_apply, MultilinearMap.domDomCongr_apply]
  have hσ : ∀ (i : Fin m) (σ : Equiv.Perm (Fin m)) (v : Fin m → V),
      ∏ j, f j ((Function.update v i (Complex.I • v i)) (σ j)) =
        c (σ.symm i) * ∏ j, f j (v (σ j)) := by
    intro i σ v
    have h1 : ∀ j, f j ((Function.update v i (Complex.I • v i)) (σ j)) =
        (if σ j = i then c j else 1) * f j (v (σ j)) := by
      intro j
      rw [Function.update_apply]
      by_cases hji : σ j = i
      · rw [hji]
        simp [hfc]
      · simp [hji]
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib]
    have h2 : ∏ j, (if σ j = i then c j else 1) = c (σ.symm i) := by
      refine (Finset.prod_eq_single (s := Finset.univ)
        (f := fun j : Fin m => if σ j = i then c j else 1) (σ.symm i)
        (fun j _ hj => ?_) (fun h => absurd (Finset.mem_univ (σ.symm i)) h)).trans ?_
      · rw [if_neg fun hji => hj ((Equiv.apply_eq_iff_eq_symm_apply σ).mp hji)]
      · rw [if_pos (Equiv.apply_symm_apply σ i)]
    rw [h2]
  ext v
  rw [LinearMap.alternatingDerivation_apply]
  show ∑ i, wedge m f (Function.update v i (Complex.I • v i)) = _
  calc ∑ i, wedge m f (Function.update v i (Complex.I • v i))
      = ∑ i, ∑ σ : Equiv.Perm (Fin m),
          Equiv.Perm.sign σ • ∏ j, f j ((Function.update v i (Complex.I • v i)) (σ j)) :=
        Finset.sum_congr rfl fun i _ => hw m f _
    _ = ∑ i, ∑ σ : Equiv.Perm (Fin m),
          Equiv.Perm.sign σ • (c (σ.symm i) * ∏ j, f j (v (σ j))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => congrArg _ (hσ i σ v)
    _ = ∑ σ : Equiv.Perm (Fin m), ∑ i,
          Equiv.Perm.sign σ • (c (σ.symm i) * ∏ j, f j (v (σ j))) := Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin m),
          (∑ i, c i) * (Equiv.Perm.sign σ • ∏ j, f j (v (σ j))) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        calc ∑ i, Equiv.Perm.sign σ • (c (σ.symm i) * ∏ j, f j (v (σ j)))
            = Equiv.Perm.sign σ • ∑ i, c (σ.symm i) * ∏ j, f j (v (σ j)) := by rw [Finset.smul_sum]
          _ = Equiv.Perm.sign σ • ((∑ i, c (σ.symm i)) * ∏ j, f j (v (σ j))) := by rw [Finset.sum_mul]
          _ = Equiv.Perm.sign σ • ((∑ i, c i) * ∏ j, f j (v (σ j))) := by rw [Equiv.sum_comp]
          _ = (∑ i, c i) * (Equiv.Perm.sign σ • ∏ j, f j (v (σ j))) := by rw [mul_smul_comm]
    _ = (∑ i, c i) * ∑ σ : Equiv.Perm (Fin m),
          Equiv.Perm.sign σ • ∏ j, f j (v (σ j)) :=
        (Finset.mul_sum Finset.univ
          (fun σ : Equiv.Perm (Fin m) => Equiv.Perm.sign σ • ∏ j, f j (v (σ j)))
          (∑ i, c i)).symm
    _ = (∑ i, c i) * wedge m f v := congrArg _ (hw m f v).symm
    _ = ((∑ i, c i) • wedge m f) v := by rw [AlternatingMap.smul_apply, smul_eq_mul]

/-- The algebraic realization of the pointwise eigenspace is the span of the sorted wedges. -/
theorem HodgeAtoms.complexTypeEigenspace_eq_wedge_span
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (p q : ℕ) :
    complexTypeEigenspace(V, p, q) = wedgeSpan V p q := by
  ext ξ
  rw [HodgeAtoms.mem_complexTypeEigenspace_iff]
  symm
  classical
  let J : V →ₗ[ℝ] V := (LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ
  -- every member of the pointwise piece is an eigenvector, with the eigenvalue of its type
  have hle : ∀ (a b : ℕ) (η : V [⋀^Fin (a + b)]→ₗ[ℝ] ℂ),
      η ∈ wedgeSpan V a b →
        J.alternatingDerivation η = (((a : ℂ) - b) * Complex.I) • η := by
    intro a b η hη
    unfold wedgeSpan at hη
    induction hη using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, β, hα, hβ, rfl⟩ := hx
      have hfc : ∀ i x,
          (match finSumFinEquiv.symm i with
            | Sum.inl r => α r
            | Sum.inr s => β s) (Complex.I • x) =
            (match finSumFinEquiv.symm i with
              | Sum.inl _ => Complex.I
              | Sum.inr _ => -Complex.I) *
            (match finSumFinEquiv.symm i with
              | Sum.inl r => α r
              | Sum.inr s => β s) x := by
        intro i x
        cases finSumFinEquiv.symm i with
        | inl r => exact hα r x
        | inr s => exact hβ s x
      have hsumc : (∑ i : Fin (a + b),
          (match finSumFinEquiv.symm i with
            | Sum.inl _ => Complex.I
            | Sum.inr _ => -Complex.I)) = ((a : ℂ) - b) * Complex.I := by
        have hsum : (∑ i : Fin (a + b),
            (match finSumFinEquiv.symm i with
              | Sum.inl _ => Complex.I
              | Sum.inr _ => -Complex.I)) =
            (∑ x : Fin a ⊕ Fin b,
              (match x with
                | Sum.inl _ => Complex.I
                | Sum.inr _ => -Complex.I)) :=
          Equiv.sum_comp finSumFinEquiv.symm (fun x : Fin a ⊕ Fin b =>
            match x with
            | Sum.inl _ => Complex.I
            | Sum.inr _ => -Complex.I)
        rw [hsum, Fintype.sum_sum_type]
        let fl : Fin a ⊕ Fin b → ℂ := fun z =>
          match z with
          | Sum.inl _ => Complex.I
          | Sum.inr _ => -Complex.I
        have hL : (∑ x : Fin a, fl (Sum.inl x)) = ∑ _i : Fin a, (Complex.I : ℂ) :=
          Finset.sum_congr rfl fun _ _ => rfl
        have hR : (∑ x : Fin b, fl (Sum.inr x)) = ∑ _i : Fin b, (-Complex.I : ℂ) :=
          Finset.sum_congr rfl fun _ _ => rfl
        have hA : (∑ _i : Fin a, (Complex.I : ℂ)) = (a : ℂ) * Complex.I := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hB : (∑ _i : Fin b, (-Complex.I : ℂ)) = (b : ℂ) * -Complex.I := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        refine (congrArg₂ (· + ·) hL hR).trans ?_
        rw [hA, hB]
        push_cast
        ring
      have this := alternatingDerivation_wedge_eigenforms V (a + b)
        (fun i => match finSumFinEquiv.symm i with
          | Sum.inl r => α r
          | Sum.inr s => β s)
        (fun i => match finSumFinEquiv.symm i with
          | Sum.inl _ => Complex.I
          | Sum.inr _ => -Complex.I) hfc
      exact this.trans (congrArg (fun z : ℂ => z • _) hsumc)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, smul_add, hx, hy]
    | smul t x _ hx =>
      have hmap : J.alternatingDerivation (t • x) = t • J.alternatingDerivation x := by
        ext v
        simp only [LinearMap.alternatingDerivation_apply, AlternatingMap.smul_apply,
          Finset.smul_sum]
      rw [hmap, hx, smul_comm]
  constructor
  · exact hle p q ξ
  · intro hξ
    -- the transported pointwise pieces of all types in degree `p + q`
    let P : ↥(Finset.antidiagonal (p + q)) → Submodule ℂ (V [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) :=
      fun pq => (wedgeSpan V pq.1.1 pq.1.2).map
        (AlternatingMap.domDomCongrₗ ℂ (finCongr (Finset.mem_antidiagonal.mp pq.2))).toLinearMap
    -- the derivation commutes with re-indexing the arguments
    have hconj : ∀ (m : ℕ) (e : Fin m ≃ Fin (p + q)) (η : V [⋀^Fin m]→ₗ[ℝ] ℂ),
        J.alternatingDerivation (AlternatingMap.domDomCongr e η) =
          AlternatingMap.domDomCongr e (J.alternatingDerivation η) := by
      intro m e η
      ext v
      simp only [LinearMap.alternatingDerivation_apply, AlternatingMap.domDomCongr_apply]
      refine Fintype.sum_equiv e.symm _ _ fun i => ?_
      refine congrArg η (funext fun j => ?_)
      simp [Function.update_apply, Equiv.apply_eq_iff_eq_symm_apply]
    -- every piece is an eigenspace of the derivation with the eigenvalue of its type
    have hderP : ∀ (pq : ↥(Finset.antidiagonal (p + q))) (x : V [⋀^Fin (p + q)]→ₗ[ℝ] ℂ),
        x ∈ P pq →
          J.alternatingDerivation x = (((pq.1.1 : ℂ) - pq.1.2) * Complex.I) • x := by
      rintro ⟨⟨a, b⟩, hi⟩ x hx
      obtain ⟨η, hη, rfl⟩ := hx
      have hconj' : J.alternatingDerivation
          ((AlternatingMap.domDomCongrₗ ℂ (finCongr (Finset.mem_antidiagonal.mp hi))).toLinearMap η)
          = (AlternatingMap.domDomCongrₗ ℂ
              (finCongr (Finset.mem_antidiagonal.mp hi))).toLinearMap
            (J.alternatingDerivation η) :=
        hconj (a + b) (finCongr (Finset.mem_antidiagonal.mp hi)) η
      rw [hconj', hle a b η hη]
      exact ((AlternatingMap.domDomCongrₗ ℂ
        (finCongr (Finset.mem_antidiagonal.mp hi))).map_smul _ _).symm
    let μ : Finset.antidiagonal (p + q) → ℂ :=
      fun pq => ((pq.1.1 : ℂ) - pq.1.2) * Complex.I
    have hμ : Function.Injective μ := by
      rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
      have hd : (a : ℤ) - b = c - d := by
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h
      have hab' := Finset.mem_antidiagonal.mp hab
      have hcd' := Finset.mem_antidiagonal.mp hcd
      have hac : a = c := by omega
      have hbd : b = d := by omega
      exact Subtype.ext (Prod.ext hac hbd)
    have hIndep : iSupIndep P := by
      letI : TopologicalSpace V := moduleTopology ℝ V
      letI : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
      let Jc : V →L[ℝ] V := ⟨J, IsModuleTopology.continuous_of_linearMap J⟩
      let D : Module.End ℂ (V [⋀^Fin (p + q)]→L[ℝ] ℂ) := Jc.alternatingDerivation
      have hE := (Module.End.eigenspaces_iSupIndep D).comp hμ
      have hMap := LinearMap.iSupIndep_map ContinuousAlternatingMap.toAlternatingMapLinear
        ContinuousAlternatingMap.toAlternatingMap_injective hE
      refine hMap.mono fun i x hx => ?_
      exact (HodgeAtoms.mem_alternatingEigenspace_iff V J (p + q) (μ i) x).mpr (hderP i x hx)
    have hSup : ⨆ i, P i = ⊤ := wedgeSpan_iSup_eq_top V (p + q)
    -- decompose along the pieces
    have hmem : ξ ∈ ⨆ i, P i := by
      rw [hSup]
      trivial
    obtain ⟨f, hf, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp P ξ).mp hmem
    have hsum : (∑ i : ↥(Finset.antidiagonal (p + q)), f i) = ξ := by
      rw [← hfsum]
      exact (Finsupp.sum_fintype f (fun _ x => x) (fun _ => rfl)).symm
    have h1 : J.alternatingDerivation ξ =
        ∑ i : ↥(Finset.antidiagonal (p + q)),
          (((i.1.1 : ℂ) - i.1.2) * Complex.I) • f i := by
      rw [← hsum, map_sum]
      exact Finset.sum_congr rfl fun i _ => hderP i (f i) (hf i)
    have h2 : (((p : ℂ) - q) * Complex.I) • ξ =
        ∑ i : ↥(Finset.antidiagonal (p + q)), (((p : ℂ) - q) * Complex.I) • f i := by
      rw [← hsum, Finset.smul_sum]
    -- comparing eigenvalues along the eigenvector equation kills every off-diagonal component
    have h3 : (∑ i : ↥(Finset.antidiagonal (p + q)),
        (((((i.1.1 : ℂ) - i.1.2) * Complex.I) - (((p : ℂ) - q) * Complex.I))) • f i) = 0 := by
      simp only [sub_smul]
      rw [Finset.sum_sub_distrib, ← h1, ← h2, hξ, sub_self]
    have hindep := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
      (R := ℂ) (N := V [⋀^Fin (p + q)]→ₗ[ℝ] ℂ) P).mp hIndep
    have hzero : ∀ i : ↥(Finset.antidiagonal (p + q)),
        (((((i.1.1 : ℂ) - i.1.2) * Complex.I) - (((p : ℂ) - q) * Complex.I))) • f i = 0 := by
      intro i
      refine hindep Finset.univ _ (fun j _ => Submodule.smul_mem _ _ (hf j))
        h3 i (Finset.mem_univ i)
    -- only the `(p,q)` component survives
    let i0 : ↥(Finset.antidiagonal (p + q)) :=
      ⟨(p, q), by simp only [Finset.mem_antidiagonal]⟩
    have hrest : ∀ i : ↥(Finset.antidiagonal (p + q)), i ≠ i0 → f i = 0 := by
      intro i hi
      have hne : μ i - μ i0 ≠ 0 := sub_ne_zero.mpr (hμ.ne hi)
      exact (smul_eq_zero.mp (hzero i)).resolve_left hne
    have hξi : ξ = f i0 := by
      rw [← hsum]
      exact Finset.sum_eq_single i0
        (fun i _ hi => hrest i hi) (fun h => absurd (Finset.mem_univ i0) h)
    -- the surviving component lies in the `(p,q)` piece, which is its own transport
    have hi0 : f i0 ∈ wedgeSpan V p q := by
      have hx : f i0 ∈ P i0 := hf i0
      obtain ⟨η, hη, hηx⟩ := Submodule.mem_map.mp hx
      have htr : (AlternatingMap.domDomCongrₗ ℂ
          (finCongr (Finset.mem_antidiagonal.mp i0.2))).toLinearMap η = η := rfl
      rw [← hηx, htr]
      exact hη
    rw [hξi]
    exact hi0

/-- A finite-dimensional continuous alternating form has TauCeti type `(p,q)` exactly when its
underlying algebraic form is in the complex span of wedges of `p` complex-linear and `q`
complex-antilinear covectors. -/
@[blueprint "pointwise_type_wedge_span"]
theorem HodgeAtoms.isOfType_iff_mem_wedge_span
    (V : Type u) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (p q : ℕ) (ξ : V [⋀^Fin (p + q)]→L[ℝ] ℂ) :
    ξ.IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p q ↔
      ξ.toAlternatingMap ∈ wedgeSpan V p q := by
  rw [← HodgeAtoms.complexTypeEigenspace_eq_wedge_span]
  exact HodgeAtoms.isOfType_iff_mem_complexTypeEigenspace V p q ξ

/-- The pieces of type `(p,q)` with `p + q = k` span the complex `k`-covectors. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_direct_sum.type_pieces_span"]
theorem HodgeAtoms.pointwiseTypePieces_iSup_eq_top
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (k : ℕ) :
    ⨆ pq : Finset.antidiagonal k,
      (complexTypeEigenspace(V, pq.1.1, pq.1.2)).map
        (AlternatingMap.domDomCongrₗ ℂ
          (finCongr (Finset.mem_antidiagonal.mp pq.2))).toLinearMap = ⊤ := by
  classical
  let _ : TopologicalSpace V := moduleTopology ℝ V
  let _ : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  let _ : IsTopologicalAddGroup V := { continuous_neg := IsModuleTopology.continuous_neg ℝ V }
  let _ : T2Space V :=
    T2Space.of_injective_continuous (Module.finBasis ℝ V).equivFun.injective
      (IsModuleTopology.continuous_of_linearMap (Module.finBasis ℝ V).equivFun.toLinearMap)
  let J : V →L[ℝ] V :=
    ⟨(LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ,
      IsModuleTopology.continuous_of_linearMap _⟩
  have hJ (v : V) : J (J v) = -v := by
    change Complex.I • (Complex.I • v) = -v
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  apply top_unique
  intro ξ _
  let ω := AlternatingMap.toContinuousAlternatingMap ξ
  have hnative : (∑ pq : Finset.antidiagonal k, J.typeProjection pq.1.1 pq.1.2 ω) = ω := by
    change (∑ pq ∈ (Finset.antidiagonal k).attach, J.typeProjection pq.1.1 pq.1.2 ω) = ω
    exact (Finset.sum_attach (Finset.antidiagonal k)
      (fun pq : ℕ × ℕ => J.typeProjection pq.1 pq.2 ω)).trans (J.sum_typeProjection ω)
  have hsum :
      (∑ pq : Finset.antidiagonal k, (J.typeProjection pq.1.1 pq.1.2 ω).toAlternatingMap) =
        ξ := by
    calc
      _ = (∑ pq : Finset.antidiagonal k, J.typeProjection pq.1.1 pq.1.2 ω).toAlternatingMap :=
        (map_sum (ContinuousAlternatingMap.toAlternatingMapLinear (R := ℂ))
          (fun pq : Finset.antidiagonal k => J.typeProjection pq.1.1 pq.1.2 ω) Finset.univ).symm
      _ = ω.toAlternatingMap := congrArg ContinuousAlternatingMap.toAlternatingMap hnative
      _ = ξ := by
        rw [← AlternatingMap.toContinuousAlternatingMap_symm_apply]
        exact LinearEquiv.symm_apply_apply _ _
  rw [← hsum]
  refine Submodule.sum_mem _ fun pq _ => Submodule.mem_iSup_of_mem pq ?_
  obtain ⟨⟨p, q⟩, hpq⟩ := pq
  have he := Finset.mem_antidiagonal.mp hpq
  subst k
  refine Submodule.mem_map.mpr ⟨(J.typeProjection p q ω).toAlternatingMap, ?_, ?_⟩
  · rw [HodgeAtoms.complexTypeEigenspace_mem_iff]
    have hderiv := congrArg ContinuousAlternatingMap.toAlternatingMap
      (ContinuousAlternatingMap.isOfType_iff.mp (J.isOfType_typeProjection hJ rfl ω)).2
    simpa [ContinuousLinearMap.toAlternatingMap_alternatingDerivation, J] using hderiv
  · rfl
