module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.cone_le_of_dual
import HodgeAtoms.Nodes.over_tensor_is_pullback
import Hironaka.Algebra.Local.Regular
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Unramified.LocalRing
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.EtaleAt
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.Permanence
import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.Etale
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibre.FibreGeneralization
import StacksFrontier.RingTheory.RegularLocalRing.MaximalCohenMacaulay
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents
import TauCeti.Geometry.Convex.Cone.Alternative
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Scheme

/-!
# Face compatibility of local subdivision fans

When a closed point of a face `d ≤ c` lies inside a chart-local subdivision model for `c`, the
local subdivision fan at `d` is obtained by restricting the fan at `c` to the face orthant of `d`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Multiplicative

open scoped TensorProduct

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The hull of the standard basis vectors `Pi.single j 1` in `ι → ℝ` is the positive orthant. -/
theorem hull_range_basisFun_eq_positive {ι : Type*} [Fintype ι] :
    PointedCone.hull ℝ (Set.range fun j : ι =>
      ((Int.castAddHom ℝ).compLeft ι) (Pi.basisFun ℤ ι j)) =
      PointedCone.positive ℝ (ι → ℝ) := by
  classical
  apply le_antisymm
  · rw [PointedCone.hull, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, PointedCone.mem_positive]
    intro k
    by_cases hjk : k = j <;> simp [hjk]
  · intro v hv
    have hv' : ∀ j : ι, 0 ≤ v j := (PointedCone.mem_positive ℝ (ι → ℝ)).mp hv
    have hsum : v = ∑ j : ι, v j • ((Int.castAddHom ℝ).compLeft ι) (Pi.basisFun ℤ ι j) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ =>
      PointedCone.smul_mem _ (hv' j) (PointedCone.subset_hull ⟨j, rfl⟩)

/-- Membership in the basic open of `ΓSpecIso.inv a` on `Spec R` is `a ∉ y.asIdeal`. -/
theorem mem_basicOpen_spec_ΓSpecIso_inv_iff {R : Type} [CommRing R]
    (y : Spec (CommRingCat.of R)) (a : R) :
    y ∈ (Spec (CommRingCat.of R)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) ↔
      a ∉ y.asIdeal := by
  have : y.asIdeal.IsPrime := y.isPrime
  refine (Scheme.mem_basicOpen (Spec (CommRingCat.of R)) _ y trivial).trans ?_
  have hst := congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of R) y)
  have hger : (Spec (CommRingCat.of R)).presheaf.germ ⊤ y trivial
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) =
      (Spec.stalkIso (CommRingCat.of R) y).inv.hom
        (algebraMap R (Localization.AtPrime y.asIdeal) a) := by
    have := RingHom.congr_fun hst a
    simpa [RingHom.comp_apply] using this.symm
  rw [hger]
  constructor
  · intro hu
    have hu' := hu.map (Spec.stalkIso (CommRingCat.of R) y).hom.hom
    have hcancel : (Spec.stalkIso (CommRingCat.of R) y).hom.hom
        ((Spec.stalkIso (CommRingCat.of R) y).inv.hom
          (algebraMap R (Localization.AtPrime y.asIdeal) a)) =
        algebraMap R (Localization.AtPrime y.asIdeal) a :=
      ConcreteCategory.congr_hom (Spec.stalkIso (CommRingCat.of R) y).inv_hom_id _
    rw [hcancel, IsLocalization.AtPrime.isUnit_to_map_iff _ y.asIdeal] at hu'
    exact Ideal.mem_primeCompl_iff.mp hu'
  · intro hnot
    have hu : IsUnit (algebraMap R (Localization.AtPrime y.asIdeal) a) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff _ y.asIdeal _).mpr
        (Ideal.mem_primeCompl_iff.mpr hnot)
    exact hu.map (Spec.stalkIso (CommRingCat.of R) y).inv.hom

/-- A maximal cone of a finite fan whose support is the positive orthant `ℝ_{≥ 0}^ι` has full
dimension (so its orthogonal complement in the character lattice is trivial). -/
private theorem maximal_cone_dual_orth_eq_zero {ι : Type} [Fintype ι]
    (Φ : TauCeti.Toric.Fan ((Int.castAddHom ℝ).compLeft ι))
    (hsupp : Φ.support = (PointedCone.positive ℝ (ι → ℝ) : Set (ι → ℝ)))
    {σ : PointedCone ℝ (ι → ℝ)} (hσ : Maximal (· ∈ Φ.cones) σ)
    (m : (ι → ℤ) →+ ℤ)
    (hm : m ∈ TauCeti.Toric.dualSemigroup Φ.lattice σ)
    (hneg : -m ∈ TauCeti.Toric.dualSemigroup Φ.lattice σ) :
    m = 0 := by
  classical
  have hm0 : ∀ v ∈ σ, Φ.lattice.realCharacter m v = 0 := fun v hv => by
    have h1 := (TauCeti.Toric.mem_dualSemigroup Φ.lattice m).1 hm hv
    have h2 := (TauCeti.Toric.mem_dualSemigroup Φ.lattice (-m)).1 hneg hv
    rw [map_neg, LinearMap.neg_apply, neg_nonneg] at h2
    exact le_antisymm h2 h1
  apply Φ.lattice.realCharacter_injective
  rw [map_zero]
  by_contra hne
  obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, Φ.lattice.realCharacter m w ≠ 0 := by
    by_contra! hall
    exact hne (LinearMap.ext hall)
  let ones : ι → ℝ := fun _ => 1
  obtain ⟨u, hu_pos, hmu⟩ : ∃ u : ι → ℝ, (∀ j, 0 < u j) ∧ Φ.lattice.realCharacter m u ≠ 0 := by
    by_cases h1 : Φ.lattice.realCharacter m ones ≠ 0
    · exact ⟨ones, fun _ => zero_lt_one, h1⟩
    · push Not at h1
      let M : ℝ := (∑ j : ι, |w j|) + 1
      have hM : 0 < M := by positivity
      refine ⟨ones + M⁻¹ • w, fun j => ?_, ?_⟩
      · simp only [ones, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have habs : |w j| < M := by
          have hle : |w j| ≤ ∑ k : ι, |w k| :=
            Finset.single_le_sum (fun k _ => abs_nonneg (w k)) (Finset.mem_univ j)
          linarith
        have hlt : -(1 : ℝ) < M⁻¹ * w j := by
          have h1' : -M < w j := by linarith [neg_abs_le (w j)]
          calc -(1 : ℝ) = M⁻¹ * (-M) := by field_simp
            _ < M⁻¹ * w j := mul_lt_mul_of_pos_left h1' (inv_pos.mpr hM)
        linarith
      · rw [map_add, map_smul, h1, zero_add]
        exact smul_ne_zero (inv_ne_zero hM.ne') hw
  obtain ⟨S, hS⟩ := (Φ.isToricCone hσ.1).fg
  let x : ι → ℝ := ∑ g ∈ S, g
  have hxσ : x ∈ σ := Submodule.sum_mem _ fun g hg => hS ▸ Submodule.subset_span hg
  have hx_nonneg : ∀ j, 0 ≤ x j := by
    have hxsupp : x ∈ (PointedCone.positive ℝ (ι → ℝ) : Set (ι → ℝ)) :=
      hsupp ▸ Φ.subset_support hσ.1 hxσ
    exact (PointedCone.mem_positive ℝ (ι → ℝ)).mp hxsupp
  let seq : ℕ → ι → ℝ := fun n => x + ((n + 1 : ℝ)⁻¹) • u
  have hseq_mem : ∀ n : ℕ, ∃ τ ∈ Φ.cones, seq n ∈ τ := fun n => by
    have hpos_seq : seq n ∈ (PointedCone.positive ℝ (ι → ℝ) : Set (ι → ℝ)) := by
      rw [SetLike.mem_coe, PointedCone.mem_positive]
      intro j
      show 0 ≤ x j + ((n + 1 : ℝ)⁻¹) * u j
      have h1 : 0 ≤ x j := hx_nonneg j
      have h2 : 0 < (n + 1 : ℝ)⁻¹ * u j := mul_pos (inv_pos.mpr (by positivity)) (hu_pos j)
      linarith
    exact Φ.mem_support.1 (hsupp.symm ▸ hpos_seq)
  choose τf hτf_mem hτf_in using hseq_mem
  obtain ⟨τ, hτ_mem, hτ_inf⟩ : ∃ τ ∈ Φ.cones, Set.Infinite {n : ℕ | τf n = τ} := by
    by_contra! hfin
    have huni : (Set.univ : Set ℕ) = ⋃ τ ∈ Φ.cones, {n : ℕ | τf n = τ} := by
      ext n
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
      exact ⟨τf n, hτf_mem n, rfl⟩
    have hfin_univ : (Set.univ : Set ℕ).Finite := by
      rw [huni]
      exact Φ.finite_cones.biUnion fun τ hτ => hfin τ hτ
    exact Set.infinite_univ hfin_univ
  have hτ_closed : IsClosed (τ : Set (ι → ℝ)) := by
    have hfg := (Φ.isToricCone hτ_mem).fg
    have hbip := hfg.cone_dual_dual_flip_id
    have hset : (τ : Set (ι → ℝ)) =
        ⋂ f ∈ PointedCone.dual (LinearMap.id : Module.Dual ℝ (ι → ℝ) →ₗ[ℝ] _).flip τ,
          {v : ι → ℝ | 0 ≤ f v} := by
      ext v
      conv_lhs => rw [← hbip]
      simp only [SetLike.mem_coe, PointedCone.mem_dual, LinearMap.id_apply, Set.mem_iInter,
        Set.mem_ofPred_eq]
    rw [hset]
    exact isClosed_biInter fun f _ =>
      isClosed_le continuous_const (LinearMap.continuous_of_finiteDimensional f)
  have hxτ : x ∈ τ := by
    have htend : Filter.Tendsto seq Filter.atTop (nhds x) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have h0 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • u) Filter.atTop (nhds ((0 : ℝ) • u)) :=
        h1.smul_const u
      rw [zero_smul] at h0
      simpa only [seq, add_zero] using h0.const_add x
    have hfreq : ∃ᶠ n in Filter.atTop, seq n ∈ (τ : Set (ι → ℝ)) := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hN⟩ := hτ_inf.exists_gt N
      exact ⟨n, hN.le, hn ▸ hτf_in n⟩
    exact hτ_closed.mem_of_frequently_of_tendsto hfreq htend
  have hσleτ : σ ≤ τ := by
    have hface : (σ ⊓ τ).IsFaceOf σ := Φ.inf_isFaceOf_left hσ.1 hτ_mem
    have hxface : (∑ g : S, (1 : ℝ) • (g : ι → ℝ)) ∈ σ ⊓ τ := by
      simp only [one_smul, Finset.univ_eq_attach]
      rw [Finset.sum_attach S (fun g => g)]
      exact ⟨hxσ, hxτ⟩
    rw [← hS, Submodule.span_le]
    intro g hg
    have hgmem : g ∈ σ ⊓ τ := hface.mem_of_sum_smul_mem
      (fun a : S => hS ▸ Submodule.subset_span a.2) (fun _ => zero_le_one) hxface ⟨g, hg⟩ zero_lt_one
    exact hgmem.2
  have hστ : τ = σ := le_antisymm (hσ.2 hτ_mem hσleτ) hσleτ
  obtain ⟨n, hn⟩ := hτ_inf.nonempty
  have hseqσ : seq n ∈ σ := hστ ▸ (hn ▸ hτf_in n)
  have hval : Φ.lattice.realCharacter m (seq n) = 0 := hm0 _ hseqσ
  simp only [seq, map_add, map_smul, hm0 x hxσ, zero_add, smul_eq_mul, mul_eq_zero,
    inv_eq_zero] at hval
  rcases hval with h0 | h0
  · exact (by positivity : (n + 1 : ℝ) ≠ 0) h0
  · exact hmu h0

/-- In the localization of `MvPolynomial ι ℂ ⊗[ℂ] T` at any prime ideal `P` containing `X r ⊗ₜ 1`,
the element `X r ⊗ₜ 1` does not lie in the square of the maximal ideal. -/
private theorem not_mem_maximalIdeal_sq_tensor_X {ι : Type} (T : Type) [CommRing T] [Algebra ℂ T]
    (r : ι) (P : Ideal (MvPolynomial ι ℂ ⊗[ℂ] T)) [P.IsPrime]
    (hrP : MvPolynomial.X r ⊗ₜ[ℂ] (1 : T) ∈ P) :
    algebraMap (MvPolynomial ι ℂ ⊗[ℂ] T) (Localization.AtPrime P)
        (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T)) ∉
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ 2 := by
  classical
  let R := MvPolynomial ι ℂ ⊗[ℂ] T
  let x : R := MvPolynomial.X r ⊗ₜ[ℂ] (1 : T)
  let D : R →ₗ[ℂ] R := LinearMap.rTensor T (MvPolynomial.pderiv r).toLinearMap
  have hD_tmul : ∀ (p : MvPolynomial ι ℂ) (t : T), D (p ⊗ₜ[ℂ] t) = MvPolynomial.pderiv r p ⊗ₜ[ℂ] t :=
    fun _ _ => rfl
  have hD_mul : ∀ a b : R, D (a * b) = a * D b + b * D a := by
    intro a b
    induction a using TensorProduct.inductionOn with
    | tmul p₁ t₁ =>
      induction b using TensorProduct.inductionOn with
      | tmul p₂ t₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hD_tmul, hD_tmul, hD_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          Derivation.leibniz, smul_eq_mul, smul_eq_mul, TensorProduct.add_tmul, mul_comm t₂ t₁]
      | add b₁ b₂ ih₁ ih₂ =>
        simp only [mul_add, map_add, ih₁, ih₂]
        ring
    | add a₁ a₂ ih₁ ih₂ =>
      simp only [add_mul, map_add, ih₁, ih₂]
      ring
  have hDx : D x = 1 := by
    show D (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T)) = (1 : MvPolynomial ι ℂ) ⊗ₜ[ℂ] (1 : T)
    rw [hD_tmul, MvPolynomial.pderiv_X_self]
  have hDP2 : ∀ f ∈ P ^ 2, D f ∈ P := by
    intro f hf
    rw [pow_two] at hf
    exact Submodule.mul_induction_on hf
      (fun a ha b hb => by
        rw [hD_mul]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb))
      (fun a b iha ihb => by
        rw [map_add]
        exact Ideal.add_mem _ iha ihb)
  intro hx2
  have hmLoc : IsLocalRing.maximalIdeal (Localization.AtPrime P) =
      P.map (algebraMap R (Localization.AtPrime P)) :=
    Localization.AtPrime.map_eq_maximalIdeal.symm
  rw [hmLoc, ← Ideal.map_pow] at hx2
  obtain ⟨t, htC, htx⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl
      (Localization.AtPrime P) (P ^ 2) x).mp hx2
  have ht : t ∉ P := Ideal.mem_primeCompl_iff.mp htC
  have hDtx : D (t * x) ∈ P := hDP2 (t * x) htx
  rw [hD_mul, hDx, mul_one] at hDtx
  have hxt : x * D t ∈ P := Ideal.mul_mem_right _ _ hrP
  have htP : t ∈ P := by
    have hsub := Ideal.sub_mem _ hDtx hxt
    simpa using hsub
  exact ht htP

/-- Along an étale local homomorphism `f : A →+* B` of regular local rings, an element
`x ∈ m_A \ m_A^2` maps into `m_B \ m_B^2`, so `Ideal.span {f x}` is prime in `B`. -/
private theorem isPrime_span_of_etaleLocalHom_param
    {A B : Type*} [CommRing A] [CommRing B]
    [IsRegularLocalRing A] [IsRegularLocalRing B]
    {f : A →+* B} [IsLocalHom f] (hf : Stacks.RingHom.IsEtaleLocalHom f)
    {x : A} (hx : x ∈ IsLocalRing.maximalIdeal A)
    (hx2 : x ∉ (IsLocalRing.maximalIdeal A) ^ 2) :
    (Ideal.span {f x}).IsPrime := by
  classical
  open IsLocalRing in
  let := f.toAlgebra
  have : Algebra.FormallyUnramified A B := hf.2.1
  have : Algebra.EssFiniteType A B := hf.2.2
  have : Module.Flat A B := hf.1
  have : IsLocalHom (algebraMap A B) := by rwa [RingHom.algebraMap_toAlgebra]
  have hmapm : Ideal.map f (maximalIdeal A) = maximalIdeal B :=
    Algebra.FormallyUnramified.map_maximalIdeal (R := A) (S := B)
  have hdim : ringKrullDim A = ringKrullDim B :=
    Stacks.RingHom.ringKrullDim_eq_of_isEtaleLocalHom f hf
  have hfxm : f x ∈ maximalIdeal B :=
    IsLocalRing.map_maximalIdeal_le f (Ideal.mem_map_of_mem f hx)
  have hfx2 : f x ∉ (maximalIdeal B) ^ 2 := by
    by_contra hfx2
    let v : CotangentSpace A := (maximalIdeal A).toCotangent ⟨x, hx⟩
    have hv : v ≠ 0 := by simpa [v, Ideal.toCotangent_eq_zero] using hx2
    let W : Submodule (ResidueField A) (CotangentSpace A) := Submodule.span _ {v}
    let b := Module.finBasis (ResidueField A) (CotangentSpace A ⧸ W)
    have hfin : Module.finrank (ResidueField A) (CotangentSpace A ⧸ W) + 1 =
        (maximalIdeal A).spanFinrank := by
      rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg
            (maximalIdeal A).fg_of_isNoetherianRing,
        ← Submodule.finrank_quotient_add_finrank W, finrank_span_singleton hv]
    have hsurj : Function.Surjective
        (fun y : maximalIdeal A => W.mkQ ((maximalIdeal A).toCotangent y)) :=
      W.mkQ_surjective.comp (Ideal.toCotangent_surjective _)
    choose y hy using fun i => hsurj (b i)
    let s : Set (maximalIdeal A) := insert ⟨x, hx⟩ (Set.range y)
    have hs : Submodule.span A s = ⊤ := by
      rw [← CotangentSpace.span_image_eq_top_iff]
      set T := Submodule.span (ResidueField A) ((maximalIdeal A).toCotangent '' s)
      have hvT : W ≤ T := by
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
      have hmap : T.map W.mkQ = ⊤ := by
        rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨y i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩, hy i⟩
      rwa [Submodule.map_mkQ_eq_top, sup_eq_right.mpr hvT] at hmap
    have hm : maximalIdeal A = Ideal.span (insert x (Set.range fun i => (y i : A))) := by
      have h := congrArg (Submodule.map (maximalIdeal A).subtype) hs
      rw [Submodule.map_span, Submodule.map_subtype_top] at h
      refine h.symm.trans (congrArg _ ?_)
      simp [s, Set.image_insert_eq, ← Set.range_comp]
      rfl
    have hfym : ∀ i, f (y i : A) ∈ maximalIdeal B := fun i =>
      IsLocalRing.map_maximalIdeal_le f (Ideal.mem_map_of_mem f (y i).2)
    have hmB : maximalIdeal B =
        Ideal.span (insert (f x) (Set.range fun i => f (y i : A))) := by
      conv_lhs => rw [← hmapm, hm]
      rw [Ideal.map_span, Set.image_insert_eq, ← Set.range_comp]
      rfl
    have hsB : Submodule.span B
        (insert (⟨f x, hfxm⟩ : ↥(maximalIdeal B))
          (Set.range fun i => (⟨f (y i : A), hfym i⟩ : ↥(maximalIdeal B)))) = ⊤ := by
      apply Submodule.map_injective_of_injective (maximalIdeal B).injective_subtype
      rw [Submodule.map_span, Submodule.map_subtype_top]
      have hset : (maximalIdeal B).subtype ''
            (insert ⟨f x, hfxm⟩ (Set.range fun i => ⟨f (y i : A), hfym i⟩)) =
          insert (f x) (Set.range fun i => f (y i : A)) := by
        simp [Set.image_insert_eq, ← Set.range_comp, Function.comp_def]
      rw [hset, hmB]
    have hzero : (maximalIdeal B).toCotangent ⟨f x, hfxm⟩ = 0 :=
      (Ideal.toCotangent_eq_zero _ _).mpr hfx2
    have hcot : Submodule.span (ResidueField B) (Set.range fun i =>
        (maximalIdeal B).toCotangent ⟨f (y i : A), hfym i⟩) = ⊤ := by
      have htop := (CotangentSpace.span_image_eq_top_iff).mpr hsB
      rw [Set.image_insert_eq, ← Set.range_comp, hzero] at htop
      rwa [Submodule.span_insert_zero] at htop
    have hle := finrank_le_of_span_eq_top hcot
    rw [Fintype.card_fin] at hle
    have hfinB : Module.finrank (ResidueField B) ((maximalIdeal B).Cotangent) =
        (maximalIdeal A).spanFinrank := by
      show Module.finrank (ResidueField B) (CotangentSpace B) = _
      rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg
            (maximalIdeal B).fg_of_isNoetherianRing]
      have eA := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
      have eB := IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)
      rw [hdim] at eA
      exact_mod_cast (eA.trans eB.symm).symm
    omega
  have hreg : IsRegularLocalRing (B ⧸ Ideal.span {f x}) :=
    (Stacks.quotient_isRegularLocalRing B (f x) hfxm hfx2).1
  have : IsDomain (B ⧸ Ideal.span {f x}) := IsLocalRing.isDomain_of_isRegularLocalRing _
  exact (Ideal.Quotient.isDomain_iff_prime (Ideal.span {f x})).mp inferInstance

/-- Given a toric cone `σ_tilde` in `ι → ℝ` supported on a subset `S ⊆ ι` whose orthogonal
complement consists precisely of characters vanishing on `S`, and a prime ideal `P₀` of
`MvPolynomial ι ℂ` containing `X j` for `j ∈ S` and avoiding `X j` for `j ∉ S`, there is a prime
ideal `Q` of `affineCoordinateRing hi σ_tilde` lying over `P₀` at which divisibility of monomials
in `Localization.AtPrime Q` characterizes membership in `dualSemigroup hi σ_tilde`. -/
private theorem exists_prime_over_and_dvd_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (hi : TauCeti.Toric.IsIntegralLattice ((Int.castAddHom ℝ).compLeft ι))
    {σ_tilde : PointedCone ℝ (ι → ℝ)}
    (hσ_pos : σ_tilde ≤ PointedCone.positive ℝ (ι → ℝ))
    (S : Set ι)
    (hσ_supp : ∀ v ∈ σ_tilde, ∀ j : ι, j ∉ S → v j = 0)
    (hσ_orth : ∀ m : (ι → ℤ) →+ ℤ,
      m ∈ TauCeti.Toric.dualSemigroup hi σ_tilde → -m ∈ TauCeti.Toric.dualSemigroup hi σ_tilde →
      ∀ j ∈ S, m (Pi.single j 1) = 0)
    (P₀ : Ideal (MvPolynomial ι ℂ)) [P₀.IsPrime]
    (hP₀_in : ∀ j ∈ S, MvPolynomial.X j ∈ P₀)
    (hP₀_out : ∀ j, j ∉ S → MvPolynomial.X j ∉ P₀) :
    let R := TauCeti.Toric.affineCoordinateRing hi σ_tilde
    let b := Pi.basisFun ℤ ι
    let α : MvPolynomial ι ℂ →ₐ[ℂ] R :=
      (TauCeti.Toric.affineCoordinateRingMap hi hi (AddMonoidHom.id (ι → ℤ))
        (LinearMap.id (R := ℝ) (M := ι → ℝ))
        (fun _ => rfl) (show Set.MapsTo (LinearMap.id (R := ℝ) (M := ι → ℝ)) (σ_tilde : Set (ι → ℝ))
          (TauCeti.Toric.projectiveSpaceCone b ((Int.castAddHom ℝ).compLeft ι) {none}ᶜ : Set (ι → ℝ)) from by
            intro v hv
            have hvpos : v ∈ PointedCone.positive ℝ (ι → ℝ) := hσ_pos hv
            rw [SetLike.mem_coe, TauCeti.Toric.projectiveSpaceCone_compl_none,
              hull_range_basisFun_eq_positive]
            exact hvpos)).comp
        (TauCeti.Toric.Fan.affineSpaceCoordinateRingEquiv b hi).symm.toAlgHom
    ∃ Q : PrimeSpectrum R,
      Q.asIdeal.comap α.toRingHom = P₀ ∧
      ∀ (u v : TauCeti.Toric.dualSemigroup hi σ_tilde),
        algebraMap R (Localization.AtPrime Q.asIdeal) (MonoidAlgebra.single (ofAdd v) 1) ∣
          algebraMap R (Localization.AtPrime Q.asIdeal) (MonoidAlgebra.single (ofAdd u) 1) →
        u.val - v.val ∈ TauCeti.Toric.dualSemigroup hi σ_tilde := by
  classical
  intro R b α
  let K := FractionRing (MvPolynomial ι ℂ ⧸ P₀)
  let qK : MvPolynomial ι ℂ →ₐ[ℂ] K :=
    (IsScalarTower.toAlgHom ℂ (MvPolynomial ι ℂ ⧸ P₀) K).comp (Ideal.Quotient.mkₐ ℂ P₀)
  have hqK_eq_zero : ∀ p : MvPolynomial ι ℂ, qK p = 0 ↔ p ∈ P₀ := fun p => by
    simp only [qK, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
    rw [map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial ι ℂ ⧸ P₀) K),
      Ideal.Quotient.eq_zero_iff_mem]
  have hneg_iff : ∀ m : TauCeti.Toric.dualSemigroup hi σ_tilde,
      -m.val ∈ TauCeti.Toric.dualSemigroup hi σ_tilde ↔ ∀ j ∈ S, m.val (Pi.single j 1) = 0 := by
    intro m
    constructor
    · exact fun hneg => hσ_orth m.val m.2 hneg
    · intro hzero
      rw [TauCeti.Toric.mem_dualSemigroup]
      intro v hv
      have hsum : v = ∑ j : ι, v j • ((Int.castAddHom ℝ).compLeft ι) (Pi.single j 1) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum, map_sum]
      have h0 : ∑ j : ι, hi.realCharacter (-m.val)
          (v j • ((Int.castAddHom ℝ).compLeft ι) (Pi.single j 1)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, hi.realCharacter_apply, AddMonoidHom.neg_apply, Int.cast_neg, smul_eq_mul]
        by_cases hj : j ∈ S
        · simp [hzero j hj]
        · simp [hσ_supp v hv j hj]
      rw [h0]
  let evMon : Multiplicative (TauCeti.Toric.dualSemigroup hi σ_tilde) →* K :=
    { toFun := fun m =>
        if ∀ j ∈ S, (toAdd m).val (Pi.single j 1) = 0 then
          ∏ j : ι, (qK (MvPolynomial.X j)) ^ ((toAdd m).val (Pi.single j 1))
        else 0
      map_one' := by
        simp
      map_mul' := fun m₁ m₂ => by
        have hsat : (∀ j ∈ S, (toAdd (m₁ * m₂)).val (Pi.single j 1) = 0) ↔
            (∀ j ∈ S, (toAdd m₁).val (Pi.single j 1) = 0) ∧
            (∀ j ∈ S, (toAdd m₂).val (Pi.single j 1) = 0) := by
          rw [← hneg_iff, ← hneg_iff, ← hneg_iff]
          constructor
          · intro h12
            have hadd : -((toAdd m₁).val + (toAdd m₂).val) ∈ TauCeti.Toric.dualSemigroup hi σ_tilde := by
              simpa [toAdd_mul] using h12
            constructor
            · have heq : -(toAdd m₁).val = (toAdd m₂).val + -((toAdd m₁).val + (toAdd m₂).val) := by
                abel
              rw [heq]
              exact AddSubmonoid.add_mem _ (toAdd m₂).2 hadd
            · have heq : -(toAdd m₂).val = (toAdd m₁).val + -((toAdd m₁).val + (toAdd m₂).val) := by
                abel
              rw [heq]
              exact AddSubmonoid.add_mem _ (toAdd m₁).2 hadd
          · rintro ⟨h1, h2⟩
            have heq : -(toAdd (m₁ * m₂)).val = -(toAdd m₁).val + -(toAdd m₂).val := by
              ext x; simp [toAdd_mul, add_comm]
            rw [heq]
            exact AddSubmonoid.add_mem _ h1 h2
        by_cases h1 : ∀ j ∈ S, (toAdd m₁).val (Pi.single j 1) = 0
        · by_cases h2 : ∀ j ∈ S, (toAdd m₂).val (Pi.single j 1) = 0
          · have h12 := hsat.mpr ⟨h1, h2⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
              ite_eq_left_of_eq_true _ _ (eq_true h12), ← Finset.prod_mul_distrib]
            apply Finset.prod_congr rfl
            intro j _
            by_cases hj : j ∈ S
            · simp [h1 j hj, h2 j hj, toAdd_mul]
            · have hne : qK (MvPolynomial.X j) ≠ 0 := by
                rw [ne_eq, hqK_eq_zero]
                exact hP₀_out j hj
              rw [← zpow_add₀ hne]
              simp [toAdd_mul]
          · have h12 : ¬ ∀ j ∈ S, (toAdd (m₁ * m₂)).val (Pi.single j 1) = 0 :=
              fun h => h2 (hsat.mp h).2
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2),
              ite_eq_right_of_eq_false _ _ (eq_false h12), mul_zero]
        · have h12 : ¬ ∀ j ∈ S, (toAdd (m₁ * m₂)).val (Pi.single j 1) = 0 :=
            fun h => h1 (hsat.mp h).1
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h12), zero_mul] }
  let ev : R →ₐ[ℂ] K := MonoidAlgebra.lift ℂ K _ evMon
  have hcomp : ev.comp α = qK := by
    apply MvPolynomial.algHom_ext
    intro j
    have hmaps : Set.MapsTo (LinearMap.id (R := ℝ) (M := ι → ℝ)) (σ_tilde : Set (ι → ℝ))
        (TauCeti.Toric.projectiveSpaceCone b ((Int.castAddHom ℝ).compLeft ι) {none}ᶜ : Set (ι → ℝ)) := by
      intro v hv
      have hvpos : v ∈ PointedCone.positive ℝ (ι → ℝ) := hσ_pos hv
      rw [SetLike.mem_coe, TauCeti.Toric.projectiveSpaceCone_compl_none,
        hull_range_basisFun_eq_positive]
      exact hvpos
    have hX : α (MvPolynomial.X j) =
        TauCeti.Toric.affineCoordinateRingMap hi hi (AddMonoidHom.id (ι → ℤ))
          (LinearMap.id (R := ℝ) (M := ι → ℝ)) (fun _ => rfl) hmaps
          ((TauCeti.Toric.Fan.affineSpaceCoordinateRingEquiv b hi).symm (MvPolynomial.X j)) := rfl
    rw [AlgHom.comp_apply, hX, TauCeti.Toric.Fan.affineSpaceCoordinateRingEquiv_symm_X,
      TauCeti.Toric.affineCoordinateRingMap_single]
    dsimp only [ev]
    rw [MonoidAlgebra.lift_single, one_smul]
    dsimp only [evMon, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    suffices hmain : ∀ (m : TauCeti.Toric.dualSemigroup hi σ_tilde),
        m.val = (b.coord j).toAddMonoidHom →
        (if ∀ k ∈ S, m.val (Pi.single k 1) = 0 then
          ∏ k : ι, (qK (MvPolynomial.X k)) ^ (m.val (Pi.single k 1)) else 0) =
        qK (MvPolynomial.X j) by
      exact hmain _ (TauCeti.Toric.coe_dualSemigroupMap_id hi hmaps _)
    intro m hm
    have hcoord : ∀ k : ι, m.val (Pi.single k 1) = if k = j then 1 else 0 := by
      intro k
      rw [hm]
      simp [b, LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply, Pi.basisFun_repr,
        Pi.single_apply, eq_comm]
    by_cases hj : j ∈ S
    · have hnot : ¬ ∀ k ∈ S, m.val (Pi.single k 1) = 0 := by
        intro hall
        have := hall j hj
        rw [hcoord j, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at this
        exact one_ne_zero this
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), (hqK_eq_zero _).mpr (hP₀_in j hj)]
    · have hok : ∀ k ∈ S, m.val (Pi.single k 1) = 0 := by
        intro k hk
        rw [hcoord k, ite_eq_right_of_eq_false _ _ (eq_false (fun (h : k = j) => hj (h ▸ hk)))]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
      rw [Finset.prod_eq_single j]
      · rw [hcoord j, ite_eq_left_of_eq_true _ _ (eq_true rfl), zpow_one]
      · intro k _ hkj
        rw [hcoord k, ite_eq_right_of_eq_false _ _ (eq_false hkj), zpow_zero]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
  let Q : PrimeSpectrum R := ⟨RingHom.ker ev.toRingHom, RingHom.ker_isPrime ev.toRingHom⟩
  have : Q.asIdeal.IsPrime := Q.isPrime
  refine ⟨Q, ?_, ?_⟩
  · ext p
    change ev (α p) = 0 ↔ p ∈ P₀
    have heq : ev (α p) = qK p := AlgHom.congr_fun hcomp p
    rw [heq, hqK_eq_zero]
  · intro u v hdvd
    obtain ⟨q, hq⟩ := hdvd
    obtain ⟨⟨f, ⟨s, hs⟩⟩, hfs⟩ := IsLocalization.surj Q.asIdeal.primeCompl q
    have hmul : algebraMap R (Localization.AtPrime Q.asIdeal)
        (s * MonoidAlgebra.single (ofAdd u) 1) =
        algebraMap R (Localization.AtPrime Q.asIdeal)
        (f * MonoidAlgebra.single (ofAdd v) 1) := by
      calc algebraMap R (Localization.AtPrime Q.asIdeal) (s * MonoidAlgebra.single (ofAdd u) 1)
          = algebraMap R _ s * (algebraMap R _ (MonoidAlgebra.single (ofAdd v) 1) * q) := by
            rw [map_mul, hq]
        _ = (q * algebraMap R _ s) * algebraMap R _ (MonoidAlgebra.single (ofAdd v) 1) := by ring
        _ = algebraMap R _ f * algebraMap R _ (MonoidAlgebra.single (ofAdd v) 1) := by rw [hfs]
        _ = algebraMap R _ (f * MonoidAlgebra.single (ofAdd v) 1) := (map_mul _ _ _).symm
    obtain ⟨⟨t, ht⟩, hring0⟩ := (IsLocalization.eq_iff_exists Q.asIdeal.primeCompl
      (Localization.AtPrime Q.asIdeal)).mp hmul
    let s' : MonoidAlgebra ℂ (Multiplicative (TauCeti.Toric.dualSemigroup hi σ_tilde)) := t * s
    let f' : MonoidAlgebra ℂ (Multiplicative (TauCeti.Toric.dualSemigroup hi σ_tilde)) := t * f
    have hring : s' * MonoidAlgebra.single (ofAdd u) 1 = f' * MonoidAlgebra.single (ofAdd v) 1 := by
      simpa only [s', f', mul_assoc] using hring0
    have hsQ : ev s' ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero (Ideal.mem_primeCompl_iff.mp ht) (Ideal.mem_primeCompl_iff.mp hs)
    obtain ⟨w, hsw, hw_ev⟩ : ∃ w : TauCeti.Toric.dualSemigroup hi σ_tilde,
        s'.coeff (ofAdd w) ≠ 0 ∧ evMon (ofAdd w) ≠ 0 := by
      by_contra! hall
      apply hsQ
      dsimp only [ev]
      rw [MonoidAlgebra.lift_apply, Finsupp.sum]
      apply Finset.sum_eq_zero
      intro m hm
      have hzero := hall (toAdd m) (by simpa [Finsupp.mem_support_iff] using hm)
      rw [ofAdd_toAdd] at hzero
      simp [hzero]
    have hw_neg : -w.val ∈ TauCeti.Toric.dualSemigroup hi σ_tilde := by
      rw [hneg_iff]
      by_contra hnot
      apply hw_ev
      simp [evMon, hnot]
    have hcoeff_eq := congrArg
      (fun g : MonoidAlgebra ℂ (Multiplicative (TauCeti.Toric.dualSemigroup hi σ_tilde)) =>
        g.coeff (ofAdd (w + u))) hring
    have hcoeff_lhs : (s' * MonoidAlgebra.single (ofAdd u) 1).coeff (ofAdd (w + u)) =
        s'.coeff (ofAdd w) := by
      rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul (ofAdd w) (fun m' _ => by
        constructor
        · intro h
          exact mul_right_cancel (b := ofAdd u) (by simpa [ofAdd_add] using h)
        · intro h
          rw [h, ofAdd_add])]
      simp
    rw [hcoeff_lhs] at hcoeff_eq
    have hcoeff_rhs_ne : (f' * MonoidAlgebra.single (ofAdd v) 1).coeff (ofAdd (w + u)) ≠ 0 :=
      hcoeff_eq ▸ hsw
    have hcoeff_rhs : ∃ a : TauCeti.Toric.dualSemigroup hi σ_tilde, ofAdd a * ofAdd v = ofAdd (w + u) := by
      by_contra! hnone
      apply hcoeff_rhs_ne
      rw [MonoidAlgebra.coeff_mul, Finsupp.sum]
      apply Finset.sum_eq_zero
      intro a _
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b' hb'
      have hbv : b' = ofAdd v := by
        rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_single] at hb'
        by_contra hne
        exact hb' (by simp [hne])
      rw [hbv, ite_eq_right_of_eq_false _ _ (eq_false (by simpa [ofAdd_toAdd] using hnone (toAdd a)))]
    obtain ⟨a, ha⟩ := hcoeff_rhs
    have hav : a.val + v.val = w.val + u.val := by
      have h1 : a + v = w + u := by
        apply ofAdd.injective
        simpa [ofAdd_add] using ha
      exact congrArg Subtype.val h1
    have huv : u.val - v.val = a.val + (-w.val) := by
      have : u.val = a.val + v.val - w.val := by
        have := congrArg (fun z => z - w.val) hav
        simpa [add_sub_cancel_left] using this.symm
      rw [this]
      abel
    rw [huv]
    exact AddSubmonoid.add_mem _ a.2 hw_neg

/-- In a `LocalSubdivisionChart`, the stalk germ at `p_d` of the pullback of an affine coordinate
`coord r` vanishing at `p_d` generates a nonzero prime ideal whose zero locus in `Spec O_{W₂, p_d}`
consists of the generalizations of `p_d` lying in `component r.1`. -/
private theorem localSubdivisionChart_coord_prime_and_zeroLocus {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    {U₂ : W₂.left.Opens}
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (f : W₁ ⟶ W₂)
    {c' : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Cell}
    [Fintype ((ConeComplex.mk _ hK).rays c')] {p' p_d : W₂.left}
    {Φ' : TauCeti.Toric.Fan ((ConeComplex.mk _ hK).cellLattice c')}
    (M : LocalSubdivisionChart W₂ W₁ U₂ hK c' p' Φ' f)
    (hp_in : p_d ∈ M.η.chart.V)
    (r : (ConeComplex.mk _ hK).rays c')
    (hr_mem : p_d ∈ toroidalBoundaryComplex.component r.1) :
    let pV : M.η.chart.V.toScheme := ⟨p_d, hp_in⟩
    let φ : M.η.chart.V.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c'; 𝐒) :=
      M.η.chart.eta ≫ (M.e.hom ≫ fst _ _).left
    let gV : M.η.chart.V.toScheme.presheaf.stalk pV :=
      M.η.chart.V.toScheme.presheaf.germ ⊤ pV trivial (φ.appTop (AffineSpace.coord 𝐒 r))
    let gW : W₂.left.presheaf.stalk p_d :=
      (asIso (M.η.chart.V.ι.stalkMap pV)).inv.hom gV
    gW ≠ 0 ∧ (Ideal.span {gW}).IsPrime ∧
      ∀ q : PrimeSpectrum (W₂.left.presheaf.stalk p_d),
        gW ∈ q.asIdeal ↔ W₂.left.fromSpecStalk p_d q ∈ toroidalBoundaryComplex.component r.1 := by
  classical
  let K : ConeComplex.{0} := ConeComplex.mk _ hK
  intro pV φ gV gW
  have : Etale M.η.chart.eta := M.η.chart.eta_etale
  have : IsIso M.e.hom.left := Functor.map_isIso (Over.forget _) M.e.hom
  let ψ : M.η.chart.V.toScheme ⟶
      (𝔸(K.rays c'; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin M.m)).X).left :=
    M.η.chart.eta ≫ M.e.hom.left
  have : Etale ψ := by dsimp only [ψ]; infer_instance
  have : IsLocallyNoetherian W₂.left := LocallyOfFiniteType.isLocallyNoetherian W₂.hom
  have : IsLocallyNoetherian M.η.chart.V.toScheme :=
    isLocallyNoetherian_of_isOpenImmersion M.η.chart.V.ι
  have : LocallyOfFiniteType (𝔸(K.rays c'; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin M.m)).X).hom := by
    have := M.η.chart.X.locallyOfFiniteType
    have heq : (𝔸(K.rays c'; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin M.m)).X).hom =
        M.e.inv.left ≫ M.η.chart.X.X.hom := M.e.inv.w.symm
    rw [heq]
    have : IsIso M.e.inv.left := Functor.map_isIso (Over.forget _) M.e.inv
    infer_instance
  have : IsLocallyNoetherian (𝔸(K.rays c'; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin M.m)).X).left :=
    LocallyOfFiniteType.isLocallyNoetherian
      (𝔸(K.rays c'; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin M.m)).X).hom
  have : IsRegularLocalRing (W₂.left.presheaf.stalk (M.η.chart.V.ι pV)) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth W₂.hom (M.η.chart.V.ι pV)
  have : IsRegularLocalRing (M.η.chart.V.toScheme.presheaf.stalk pV) :=
    IsRegularLocalRing.of_ringEquiv
      (RingEquiv.ofBijective (M.η.chart.V.ι.stalkMap pV).hom
        (ConcreteCategory.bijective_of_isIso _))
  let T_sch := (splitTorusOver 𝐒 (Fin M.m)).X.left
  have : IsAffine T_sch := isAffine_of_isAffineHom (splitTorusOver 𝐒 (Fin M.m)).X.hom
  let T_ring : Type := Γ(T_sch, ⊤)
  let : Algebra ℂ T_ring :=
    (((splitTorusOver 𝐒 (Fin M.m)).X.hom.appTop.hom).comp
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra
  let prodObj := (𝔸(K.rays c'; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin M.m)).X).left
  have hiso_spec : ∃ (eP : prodObj ≅ Spec (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring))),
      (eP.inv ≫ (fst (𝔸(K.rays c'; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin M.m)).X).left).appTop
        (AffineSpace.coord 𝐒 r) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring))).inv
        (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_ring)) := by
    let isoA : (𝔸(K.rays c'; 𝐒).asOver 𝐒).left ≅ Spec (CommRingCat.of (MvPolynomial (K.rays c') ℂ)) :=
      AffineSpace.SpecIso (K.rays c') (CommRingCat.of ℂ)
    let isoT : T_sch ≅ Spec (CommRingCat.of T_ring) := T_sch.isoSpec
    have hA_w : isoA.inv ≫ (𝔸(K.rays c'; 𝐒).asOver 𝐒).hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (K.rays c') ℂ))) :=
      AffineSpace.SpecIso_inv_over (CommRingCat.of ℂ)
    have hT_w : isoT.inv ≫ (splitTorusOver 𝐒 (Fin M.m)).X.hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ T_ring)) := by
      have hnat : T_sch.toSpecΓ ≫ Spec.map (splitTorusOver 𝐒 (Fin M.m)).X.hom.appTop =
          (splitTorusOver 𝐒 (Fin M.m)).X.hom ≫ 𝐒.toSpecΓ :=
        (Scheme.toSpecΓ_naturality (splitTorusOver 𝐒 (Fin M.m)).X.hom).symm
      have halg : CommRingCat.ofHom (algebraMap ℂ T_ring) =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (splitTorusOver 𝐒 (Fin M.m)).X.hom.appTop := rfl
      have hspec_S : 𝐒.toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv = 𝟙 𝐒 := by
        rw [← Scheme.isoSpec_Spec_inv]
        exact 𝐒.isoSpec.hom_inv_id
      rw [halg, Spec.map_comp]
      calc isoT.inv ≫ (splitTorusOver 𝐒 (Fin M.m)).X.hom
          = isoT.inv ≫ ((splitTorusOver 𝐒 (Fin M.m)).X.hom ≫ 𝐒.toSpecΓ) ≫
              Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
            rw [Category.assoc, hspec_S, Category.comp_id]
        _ = (isoT.inv ≫ T_sch.toSpecΓ) ≫ Spec.map (splitTorusOver 𝐒 (Fin M.m)).X.hom.appTop ≫
              Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
            rw [← hnat]; simp only [Category.assoc]
        _ = Spec.map (splitTorusOver 𝐒 (Fin M.m)).X.hom.appTop ≫
              Spec.map (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
            have hinv : isoT.inv ≫ T_sch.toSpecΓ = 𝟙 _ := isoT.inv_hom_id
            rw [hinv, Category.id_comp]
    have hpb := isPullback_overTensor (𝔸(K.rays c'; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin M.m)).X
    let e1 : prodObj ≅ pullback (𝔸(K.rays c'; 𝐒).asOver 𝐒).hom (splitTorusOver 𝐒 (Fin M.m)).X.hom :=
      hpb.isoPullback
    let pbIso : pullback (𝔸(K.rays c'; 𝐒).asOver 𝐒).hom (splitTorusOver 𝐒 (Fin M.m)).X.hom ≅
        pullback (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (K.rays c') ℂ))))
          (Spec.map (CommRingCat.ofHom (algebraMap ℂ T_ring))) :=
      { hom := pullback.lift (pullback.fst _ _ ≫ isoA.hom) (pullback.snd _ _ ≫ isoT.hom) (by
          rw [Category.assoc, Category.assoc, ← hA_w, ← hT_w, Iso.hom_inv_id_assoc,
            Iso.hom_inv_id_assoc, pullback.condition])
        inv := pullback.lift (pullback.fst _ _ ≫ isoA.inv) (pullback.snd _ _ ≫ isoT.inv) (by
          rw [Category.assoc, Category.assoc, hA_w, hT_w, pullback.condition])
        hom_inv_id := by
          apply pullback.hom_ext <;>
            simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.hom_inv_id,
              Category.comp_id, Category.id_comp]
        inv_hom_id := by
          apply pullback.hom_ext <;>
            simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd,
              pullback.lift_fst_assoc, pullback.lift_snd_assoc, Iso.inv_hom_id,
              Category.comp_id, Category.id_comp] }
    let eP : prodObj ≅ Spec (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring)) :=
      e1 ≪≫ pbIso ≪≫ pullbackSpecIso ℂ (MvPolynomial (K.rays c') ℂ) T_ring
    refine ⟨eP, ?_⟩
    have hcomp : eP.inv ≫ (fst (𝔸(K.rays c'; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin M.m)).X).left =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          MvPolynomial (K.rays c') ℂ →+* MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring)) ≫ isoA.inv := by
      simp only [eP, Iso.trans_inv, Category.assoc]
      have h1 : e1.inv ≫ (fst (𝔸(K.rays c'; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin M.m)).X).left =
          pullback.fst _ _ := by
        rw [Iso.inv_comp_eq, IsPullback.isoPullback_hom_fst]
      rw [h1]
      have h2 : pbIso.inv ≫ pullback.fst _ _ = pullback.fst _ _ ≫ isoA.inv := pullback.lift_fst _ _ _
      rw [h2, ← Category.assoc, pullbackSpecIso_inv_fst]
    rw [hcomp]
    change (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        MvPolynomial (K.rays c') ℂ →+* MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring))).appTop
      ((AffineSpace.SpecIso (K.rays c') (CommRingCat.of ℂ)).inv.appTop (AffineSpace.coord 𝐒 r)) = _
    have hspec_coord : (AffineSpace.SpecIso (K.rays c') (CommRingCat.of ℂ)).inv.appTop (AffineSpace.coord 𝐒 r) =
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (K.rays c') ℂ))).inv (MvPolynomial.X r) :=
      AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of ℂ) r
    rw [hspec_coord]
    have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        MvPolynomial (K.rays c') ℂ →+* MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring)))
      (MvPolynomial.X r)
    exact hnat.symm
  obtain ⟨eP, heP⟩ := hiso_spec
  let ψ' : M.η.chart.V.toScheme ⟶
      Spec (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring)) := ψ ≫ eP.hom
  let y : Spec (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring)) := ψ' pV
  have : y.asIdeal.IsPrime := y.isPrime
  have : Etale ψ' := by dsimp only [ψ']; infer_instance
  have hcoord_mem : (M.e.hom ≫ fst _ _).left (M.η.chart.eta pV) ∈
      (𝔸(K.rays c'; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} :=
    (M.coord_iff r pV).mpr hr_mem
  have hgV_eq : gV = (ψ'.stalkMap pV).hom
      ((Spec (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring))).presheaf.germ ⊤ y trivial
        ((Scheme.ΓSpecIso _).inv (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_ring)))) := by
    have hger := Scheme.Hom.germ_stalkMap_apply ψ' ⊤ pV trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring))).inv
        (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_ring)))
    refine Eq.trans ?_ hger.symm
    have hcomp : ψ' ≫ eP.inv ≫ (fst (𝔸(K.rays c'; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin M.m)).X).left = φ := by
      simp only [ψ', ψ, φ, Category.assoc, Iso.hom_inv_id_assoc]
      rfl
    change M.η.chart.V.toScheme.presheaf.germ ⊤ pV trivial (φ.appTop (AffineSpace.coord 𝐒 r)) = _
    rw [← heP, ← hcomp]
    rfl
  have hzl : ∀ x : M.η.chart.V.toScheme,
      φ x ∈ (𝔸(K.rays c'; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
      x ∉ M.η.chart.V.toScheme.basicOpen (φ.appTop (AffineSpace.coord 𝐒 r)) := by
    intro x
    rw [Scheme.mem_zeroLocus_iff]
    simp only [Set.mem_singleton_iff, forall_eq, not_iff_not]
    rw [Scheme.mem_basicOpen (𝔸(K.rays c'; 𝐒)) _ (φ x) trivial,
      Scheme.mem_basicOpen M.η.chart.V.toScheme _ x trivial]
    have hg : M.η.chart.V.toScheme.presheaf.germ ⊤ x trivial (φ.appTop (AffineSpace.coord 𝐒 r)) =
        (φ.stalkMap x).hom ((𝔸(K.rays c'; 𝐒)).presheaf.germ ⊤ (φ x) trivial (AffineSpace.coord 𝐒 r)) :=
      (Scheme.Hom.germ_stalkMap_apply φ ⊤ x trivial (AffineSpace.coord 𝐒 r)).symm
    rw [hg]
    exact (isUnit_map_iff (φ.stalkMap x).hom _).symm
  let x_loc : (Spec (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring))).presheaf.stalk y :=
    (Spec (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring))).presheaf.germ ⊤ y trivial
      ((Scheme.ΓSpecIso _).inv (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_ring)))
  have hx_mem : MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_ring) ∈ y.asIdeal := by
    have hnot : pV ∉ M.η.chart.V.toScheme.basicOpen (φ.appTop (AffineSpace.coord 𝐒 r)) :=
      (hzl pV).mp hcoord_mem
    have h2 : ¬ IsUnit gV := by
      intro hu
      exact hnot ((Scheme.mem_basicOpen M.η.chart.V.toScheme _ pV trivial).mpr hu)
    have h3 : ¬ IsUnit x_loc := fun hu => h2 (hgV_eq ▸ hu.map (ψ'.stalkMap pV).hom)
    by_contra hnotmem
    apply h3
    exact (Scheme.mem_basicOpen (Spec _) _ y trivial).mp
      ((mem_basicOpen_spec_ΓSpecIso_inv_iff y _).mpr hnotmem)
  have hx_m : x_loc ∈ IsLocalRing.maximalIdeal _ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact ((mem_basicOpen_spec_ΓSpecIso_inv_iff y _).mp
      ((Scheme.mem_basicOpen (Spec _) _ y trivial).mpr hu)) hx_mem
  have hx_not_m2 : x_loc ∉ (IsLocalRing.maximalIdeal _) ^ 2 := by
    intro h2
    have hnot2 := not_mem_maximalIdeal_sq_tensor_X T_ring r y.asIdeal hx_mem
    apply hnot2
    let eSt : (Spec (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring))).presheaf.stalk y ≃+*
        Localization.AtPrime y.asIdeal :=
      RingEquiv.ofBijective
        (Spec.stalkIso (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring)) y).hom.hom
        (ConcreteCategory.bijective_of_isIso _)
    have heSt_x : eSt x_loc =
        algebraMap (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring) (Localization.AtPrime y.asIdeal)
          (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_ring)) := by
      have hst := congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv
        (R := CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring)) y)
      have hger : (Spec.stalkIso (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring)) y).inv.hom
          (algebraMap (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring) (Localization.AtPrime y.asIdeal)
            (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_ring))) = x_loc := by
        have := RingHom.congr_fun hst (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_ring))
        simpa [x_loc, RingHom.comp_apply] using this
      change (Spec.stalkIso (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring)) y).hom.hom x_loc = _
      rw [← hger]
      exact ConcreteCategory.congr_hom
        (Spec.stalkIso (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring)) y).inv_hom_id _
    rw [← heSt_x]
    have hmap : Ideal.map eSt.toRingHom ((IsLocalRing.maximalIdeal _) ^ 2) ≤
        (IsLocalRing.maximalIdeal (Localization.AtPrime y.asIdeal)) ^ 2 := by
      rw [pow_two, pow_two, Ideal.map_mul]
      have hle : Ideal.map eSt.toRingHom (IsLocalRing.maximalIdeal _) ≤
          IsLocalRing.maximalIdeal _ := by
        rw [Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact ((IsLocalRing.mem_maximalIdeal _).mp ha) (by simpa using hu.map eSt.symm.toRingHom)
      exact Ideal.mul_mono hle hle
    exact hmap (Ideal.mem_map_of_mem eSt.toRingHom h2)
  have : IsLocallyNoetherian (Spec (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring))) :=
    isLocallyNoetherian_of_isOpenImmersion eP.inv
  have : Flat ψ' := Stacks.AlgebraicGeometry.flat_of_etale ψ'
  have : IsRegularLocalRing ((Spec (CommRingCat.of (MvPolynomial (K.rays c') ℂ ⊗[ℂ] T_ring))).presheaf.stalk y) :=
    ψ'.isRegularLocalRing_stalk_of_flat pV
  have hetale : Stacks.RingHom.IsEtaleLocalHom (ψ'.stalkMap pV).hom :=
    (Stacks.AlgebraicGeometry.etale_iff_forall_isEtaleAt ψ').mp inferInstance pV
  have hgV_prime : (Ideal.span {gV}).IsPrime := by
    rw [hgV_eq]
    exact isPrime_span_of_etaleLocalHom_param hetale hx_m hx_not_m2
  let eV : W₂.left.presheaf.stalk p_d ≃+* M.η.chart.V.toScheme.presheaf.stalk pV :=
    RingEquiv.ofBijective (M.η.chart.V.ι.stalkMap pV).hom
      (ConcreteCategory.bijective_of_isIso _)
  have heVgW : eV gW = gV := by
    change (M.η.chart.V.ι.stalkMap pV).hom ((asIso (M.η.chart.V.ι.stalkMap pV)).inv.hom gV) = gV
    exact ConcreteCategory.congr_hom (asIso (M.η.chart.V.ι.stalkMap pV)).inv_hom_id gV
  have hgW_prime : (Ideal.span {gW}).IsPrime := by
    have hcomap : Ideal.span {gW} = Ideal.comap eV.toRingHom (Ideal.span {gV}) := by
      ext z
      simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨eV a, by simp [heVgW]⟩
      · rintro ⟨a, ha⟩
        refine ⟨eV.symm a, eV.injective ?_⟩
        rw [map_mul, heVgW, eV.apply_symm_apply]
        exact ha
    rw [hcomap]
    exact hgV_prime.comap eV.toRingHom
  have hgW_ne : gW ≠ 0 := by
    intro hg0
    have hgV0 : gV = 0 := by rw [← heVgW, hg0, map_zero]
    have hgen_mem : genericPoint W₂.left ∈ M.η.chart.V :=
      (genericPoint_specializes p_d).mem_open M.η.chart.V.isOpen hp_in
    let ηV : M.η.chart.V.toScheme := ⟨genericPoint W₂.left, hgen_mem⟩
    have hspec : ηV ⤳ pV := by
      rw [specializes_iff_forall_open]
      intro s hs hps
      have hopenW : IsOpen (Subtype.val '' s) :=
        M.η.chart.V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap s hs
      obtain ⟨z, hzs, hzval⟩ := (genericPoint_specializes p_d).mem_open hopenW ⟨pV, hps, rfl⟩
      exact (show z = ηV from Subtype.ext hzval) ▸ hzs
    have hzero_η : M.η.chart.V.toScheme.presheaf.germ ⊤ ηV trivial (φ.appTop (AffineSpace.coord 𝐒 r)) = 0 := by
      have h1 := TopCat.Presheaf.germ_stalkSpecializes_apply M.η.chart.V.toScheme.presheaf
        trivial hspec (φ.appTop (AffineSpace.coord 𝐒 r))
      rw [← h1]
      change (M.η.chart.V.toScheme.presheaf.stalkSpecializes hspec).hom gV = 0
      rw [hgV0, map_zero]
    have hη_zero : φ ηV ∈ (𝔸(K.rays c'; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
      apply (hzl ηV).mpr
      rw [Scheme.mem_basicOpen M.η.chart.V.toScheme _ ηV trivial, hzero_η]
      exact not_isUnit_zero
    have hη_comp : genericPoint W₂.left ∈ toroidalBoundaryComplex.component r.1 :=
      (M.coord_iff r ηV).mp hη_zero
    obtain ⟨u, huU⟩ : (U₂ : Set W₂.left).Nonempty := by
      obtain ⟨t, ht⟩ := M.η.chart.X.embedding_dense.exists_mem_open
        (Stacks.AlgebraicGeometry.isOpenMap_of_etale M.η.chart.eta M.η.chart.eta_etale).isOpen_range
        ⟨M.η.chart.eta pV, pV, rfl⟩
      obtain ⟨y, hy⟩ := ht
      have hyU : M.η.chart.V.ι y ∈ U₂ := (M.η.torus_preimage y).mpr ⟨t, hy.symm⟩
      exact ⟨M.η.chart.V.ι y, hyU⟩
    have hgenU : genericPoint W₂.left ∈ U₂ :=
      (genericPoint_specializes u).mem_open U₂.isOpen huU
    exact toroidalBoundaryComplex.component_subset_compl r.1 hη_comp hgenU
  refine ⟨hgW_ne, hgW_prime, fun q => ?_⟩
  let qV : Spec (M.η.chart.V.toScheme.presheaf.stalk pV) :=
    PrimeSpectrum.comap eV.symm.toRingHom q
  have hq_iff : gW ∈ q.asIdeal ↔ gV ∈ qV.asIdeal := by
    change gW ∈ q.asIdeal ↔ gV ∈ q.asIdeal.comap eV.symm.toRingHom
    rw [Ideal.mem_comap]
    have hinv : eV.symm.toRingHom gV = gW := by rw [← heVgW]; exact eV.symm_apply_apply gW
    rw [hinv]
  have hspec_eq : W₂.left.fromSpecStalk p_d q = M.η.chart.V.ι (M.η.chart.V.toScheme.fromSpecStalk pV qV) := by
    have hcomm := Scheme.SpecMap_stalkMap_fromSpecStalk M.η.chart.V.ι (x := pV)
    have h1 := congrArg (fun m => m.base qV) hcomm
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp] at h1
    have h2 : (Spec.map (M.η.chart.V.ι.stalkMap pV)).base qV = q := by
      apply PrimeSpectrum.ext
      change (q.asIdeal.comap eV.symm.toRingHom).comap eV.toRingHom = q.asIdeal
      rw [Ideal.comap_comap]
      have : eV.symm.toRingHom.comp eV.toRingHom = RingHom.id _ := by ext z; simp
      rw [this, Ideal.comap_id]
    exact (congrArg (W₂.left.fromSpecStalk p_d) h2).symm.trans h1
  rw [hq_iff, hspec_eq, ← M.coord_iff r]
  have hzero_iff : (M.e.hom ≫ fst _ _).left (M.η.chart.eta (M.η.chart.V.toScheme.fromSpecStalk pV qV)) ∈
      (𝔸(K.rays c'; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
      M.η.chart.V.toScheme.fromSpecStalk pV qV ∉
        M.η.chart.V.toScheme.basicOpen (φ.appTop (AffineSpace.coord 𝐒 r)) :=
    hzl (M.η.chart.V.toScheme.fromSpecStalk pV qV)
  rw [hzero_iff, TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_mem_basicOpen_iff trivial]
  simp [gV]

/-- Extract from a `LocalSubdivisionChart` the flat projection `u : f⁻¹(V) ⟶ Φ.algebraicRealization`
commuting with the toric subdivision morphism and lifting any compatible point over `V`. -/
private theorem localSubdivisionChart_flat_proj {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    {U₂ : W₂.left.Opens}
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (f : W₁ ⟶ W₂)
    {c' : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Cell}
    [Fintype ((ConeComplex.mk _ hK).rays c')] {p' : W₂.left}
    {Φ' : TauCeti.Toric.Fan ((ConeComplex.mk _ hK).cellLattice c')}
    (M : LocalSubdivisionChart W₂ W₁ U₂ hK c' p' Φ' f) :
    let π_Φ : Φ'.algebraicRealization ⟶ 𝔸((ConeComplex.mk _ hK).rays c'; 𝐒) :=
      M.isSubdivision.toFanHom.algebraicMap ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso
          (Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c')) Φ'.lattice).hom
    let φ : M.η.chart.V.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c'; 𝐒) :=
      M.η.chart.eta ≫ (M.e.hom ≫ fst _ _).left
    ∃ u : (f.left ⁻¹ᵁ M.η.chart.V).toScheme ⟶ Φ'.algebraicRealization,
      Flat u ∧
      u ≫ π_Φ = (f.left ∣_ M.η.chart.V) ≫ φ ∧
      ∀ (xV : M.η.chart.V.toScheme) (y : Φ'.algebraicRealization),
        π_Φ y = φ xV →
        ∃ zV : (f.left ⁻¹ᵁ M.η.chart.V).toScheme,
          (f.left ∣_ M.η.chart.V) zV = xV ∧ u zV = y := by
  let K : ConeComplex.{0} := ConeComplex.mk _ hK
  intro π_Φ φ
  let T_m := (splitTorusOver 𝐒 (Fin M.m)).X
  let q_map : (Φ'.algebraicRealization.asOver 𝐒 ⊗ T_m).left ⟶
      (𝔸(K.rays c'; 𝐒).asOver 𝐒 ⊗ T_m).left :=
    ((M.isSubdivision.toFanHom.algebraicMap.asOver 𝐒 ≫
      (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c'))
        Φ'.lattice).hom.asOver 𝐒) ▷ T_m).left
  let pX : (Φ'.algebraicRealization.asOver 𝐒 ⊗ T_m).left ⟶ Φ'.algebraicRealization :=
    (fst (Φ'.algebraicRealization.asOver 𝐒) T_m).left
  let pA : (𝔸(K.rays c'; 𝐒).asOver 𝐒 ⊗ T_m).left ⟶ 𝔸(K.rays c'; 𝐒) :=
    (fst (𝔸(K.rays c'; 𝐒).asOver 𝐒) T_m).left
  have hsq_comm : q_map ≫ pA = pX ≫ π_Φ := by
    have h1 := CartesianMonoidalCategory.whiskerRight_fst
      (M.isSubdivision.toFanHom.algebraicMap.asOver 𝐒 ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c'))
          Φ'.lattice).hom.asOver 𝐒) T_m
    exact congrArg Over.Hom.left h1
  have htop : IsPullback pX (snd (Φ'.algebraicRealization.asOver 𝐒) T_m).left
      (Φ'.algebraicRealization.asOver 𝐒).hom T_m.hom :=
    isPullback_overTensor (Φ'.algebraicRealization.asOver 𝐒) T_m
  have hbot : IsPullback pA (snd (𝔸(K.rays c'; 𝐒).asOver 𝐒) T_m).left
      (𝔸(K.rays c'; 𝐒).asOver 𝐒).hom T_m.hom :=
    isPullback_overTensor (𝔸(K.rays c'; 𝐒).asOver 𝐒) T_m
  have hpb_prod : IsPullback pX q_map π_Φ pA := by
    have hcomp_snd : q_map ≫ (snd (𝔸(K.rays c'; 𝐒).asOver 𝐒) T_m).left =
        (snd (Φ'.algebraicRealization.asOver 𝐒) T_m).left := by
      have h1 := CartesianMonoidalCategory.whiskerRight_snd
        (M.isSubdivision.toFanHom.algebraicMap.asOver 𝐒 ≫
          (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c'))
            Φ'.lattice).hom.asOver 𝐒) T_m
      exact congrArg Over.Hom.left h1
    have hπ_over : π_Φ ≫ (𝔸(K.rays c'; 𝐒).asOver 𝐒).hom =
        (Φ'.algebraicRealization.asOver 𝐒).hom :=
      (M.isSubdivision.toFanHom.algebraicMap.asOver 𝐒 ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c'))
          Φ'.lattice).hom.asOver 𝐒).w
    have houter : IsPullback pX (q_map ≫ (snd (𝔸(K.rays c'; 𝐒).asOver 𝐒) T_m).left)
        (π_Φ ≫ (𝔸(K.rays c'; 𝐒).asOver 𝐒).hom) T_m.hom := by
      rw [hcomp_snd, hπ_over]
      exact htop
    exact (IsPullback.of_right houter.flip hsq_comm hbot.flip).flip
  have hpX_flat : Flat pX :=
    Flat.isStableUnderBaseChange.of_isPullback htop.flip inferInstance
  obtain ⟨ψ_iso⟩ := M.pullback_iso
  let ηe : M.η.chart.V.toScheme ⟶ (𝔸(K.rays c'; 𝐒).asOver 𝐒 ⊗ T_m).left :=
    M.η.chart.eta ≫ M.e.hom.left
  let u : (f.left ⁻¹ᵁ M.η.chart.V).toScheme ⟶ Φ'.algebraicRealization :=
    ψ_iso.hom.left ≫ pullback.snd ηe q_map ≫ pX
  have : Etale M.η.chart.eta := M.η.chart.eta_etale
  have : IsIso M.e.hom.left := Functor.map_isIso (Over.forget _) M.e.hom
  have : Etale ηe := by dsimp only [ηe]; infer_instance
  have hηe_flat : Flat ηe := Stacks.AlgebraicGeometry.flat_of_etale ηe
  have hsnd_flat : Flat (pullback.snd ηe q_map) :=
    Flat.isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback ηe q_map) hηe_flat
  have : IsIso ψ_iso.hom.left := Functor.map_isIso (Over.forget _) ψ_iso.hom
  have hψ_flat : Flat ψ_iso.hom.left := inferInstance
  have : Flat (pullback.snd ηe q_map) := hsnd_flat
  have : Flat pX := hpX_flat
  have : Flat ψ_iso.hom.left := hψ_flat
  refine ⟨u, show Flat (ψ_iso.hom.left ≫ pullback.snd ηe q_map ≫ pX) from inferInstance, ?_, ?_⟩
  · calc u ≫ π_Φ
        = ψ_iso.hom.left ≫ pullback.snd ηe q_map ≫ (pX ≫ π_Φ) := by simp only [u, Category.assoc]
      _ = ψ_iso.hom.left ≫ (pullback.snd ηe q_map ≫ q_map) ≫ pA := by rw [← hsq_comm, Category.assoc]
      _ = (ψ_iso.hom.left ≫ pullback.fst ηe q_map) ≫ ηe ≫ pA := by
          rw [← pullback.condition]; simp only [Category.assoc]
      _ = (f.left ∣_ M.η.chart.V) ≫ φ := by
          have hw : ψ_iso.hom.left ≫ pullback.fst ηe q_map = f.left ∣_ M.η.chart.V := Over.w ψ_iso.hom
          rw [hw]
          rfl
  · intro xV y hy
    have hxy : π_Φ y = pA (ηe xV) := hy
    obtain ⟨w₀, hw₀₁, hw₀₂⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := π_Φ) (g := pA) y (ηe xV) hxy
    let w : (Φ'.algebraicRealization.asOver 𝐒 ⊗ T_m).left := hpb_prod.isoPullback.inv w₀
    have hw_pX : pX w = y := by
      have h1 : hpb_prod.isoPullback.inv ≫ pX = pullback.fst π_Φ pA := by
        rw [Iso.inv_comp_eq, IsPullback.isoPullback_hom_fst]
      calc pX w = (hpb_prod.isoPullback.inv ≫ pX) w₀ := rfl
        _ = pullback.fst π_Φ pA w₀ := by rw [h1]
        _ = y := hw₀₁
    have hw_q : q_map w = ηe xV := by
      have h1 : hpb_prod.isoPullback.inv ≫ q_map = pullback.snd π_Φ pA := by
        rw [Iso.inv_comp_eq, IsPullback.isoPullback_hom_snd]
      calc q_map w = (hpb_prod.isoPullback.inv ≫ q_map) w₀ := rfl
        _ = pullback.snd π_Φ pA w₀ := by rw [h1]
        _ = ηe xV := hw₀₂
    obtain ⟨z₀, hz₀₁, hz₀₂⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := ηe) (g := q_map) xV w hw_q.symm
    let zV : (f.left ⁻¹ᵁ M.η.chart.V).toScheme := ψ_iso.inv.left z₀
    refine ⟨zV, ?_, ?_⟩
    · have hw_inv : ψ_iso.inv.left ≫ (f.left ∣_ M.η.chart.V) = pullback.fst ηe q_map :=
        Over.w ψ_iso.inv
      calc (f.left ∣_ M.η.chart.V) zV = (ψ_iso.inv.left ≫ (f.left ∣_ M.η.chart.V)) z₀ := rfl
        _ = pullback.fst ηe q_map z₀ := by rw [hw_inv]
        _ = xV := hz₀₁
    · have hcancel : ψ_iso.inv.left ≫ ψ_iso.hom.left = 𝟙 _ :=
        congrArg Over.Hom.left ψ_iso.inv_hom_id
      calc u zV = ((ψ_iso.inv.left ≫ ψ_iso.hom.left) ≫ pullback.snd ηe q_map ≫ pX) z₀ := rfl
        _ = pX (pullback.snd ηe q_map z₀) := by rw [hcancel, Category.id_comp]; rfl
        _ = pX w := by rw [hz₀₂]
        _ = y := hw_pX

/-- Under the chart projection `u : f⁻¹(V) ⟶ Φ'.algebraicRealization`, each coordinate monomial
of the affine toric chart at `y'` maps to the pullback of the corresponding boundary coordinate germ
`g r` in `O_{W₁, z}`. -/
private theorem localSubdivisionChart_coord_img {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    {U₂ : W₂.left.Opens}
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (f : W₁ ⟶ W₂)
    {c' d : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Cell}
    [Fintype ((ConeComplex.mk _ hK).rays c')]
    {p' p_d : W₂.left}
    {Φ' : TauCeti.Toric.Fan ((ConeComplex.mk _ hK).cellLattice c')}
    (M : LocalSubdivisionChart W₂ W₁ U₂ hK c' p' Φ' f)
    (hp_in : p_d ∈ M.η.chart.V)
    (h' : (ConeComplex.mk _ hK).rays d ⊆ (ConeComplex.mk _ hK).rays c')
    (u : (f.left ⁻¹ᵁ M.η.chart.V).toScheme ⟶ Φ'.algebraicRealization)
    (hu_comm : u ≫ (M.isSubdivision.toFanHom.algebraicMap ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso
          (Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c')) Φ'.lattice).hom) =
      (f.left ∣_ M.η.chart.V) ≫ (M.η.chart.eta ≫ (M.e.hom ≫ fst _ _).left))
    (z : W₁.left) (hz : f.left z = p_d)
    (σ' : Φ'.cones) (y' : Φ'.affineToricChart σ')
    (hy' : Φ'.affineToricChartι σ' y' = u ⟨z, show f.left z ∈ M.η.chart.V from hz ▸ hp_in⟩)
    (r : (ConeComplex.mk _ hK).rays d)
    (cr : TauCeti.Toric.dualSemigroup Φ'.lattice σ'.val)
    (hcr : cr.val = ((Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c')).coord ⟨r.1, h' r.2⟩).toAddMonoidHom) :
    haveI := y'.isPrime
    let pV : M.η.chart.V.toScheme := ⟨p_d, hp_in⟩
    let zV : (f.left ⁻¹ᵁ M.η.chart.V).toScheme := ⟨z, show f.left z ∈ M.η.chart.V from hz ▸ hp_in⟩
    let φ : M.η.chart.V.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c'; 𝐒) :=
      M.η.chart.eta ≫ (M.e.hom ≫ fst _ _).left
    let g : W₂.left.presheaf.stalk p_d :=
      (asIso (M.η.chart.V.ι.stalkMap pV)).inv.hom
        (M.η.chart.V.toScheme.presheaf.germ ⊤ pV trivial
          (φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩)))
    let hfz : W₂.left.presheaf.stalk p_d ⟶ W₁.left.presheaf.stalk z :=
      (W₂.left.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom ≫ f.left.stalkMap z
    let R' := TauCeti.Toric.affineCoordinateRing Φ'.lattice σ'.val
    let eChart : Φ'.algebraicRealization.presheaf.stalk (u zV) ≃+*
        (Φ'.affineToricChart σ').presheaf.stalk y' :=
      (RingEquiv.ofBijective ((Φ'.algebraicRealization.presheaf.stalkCongr (Inseparable.of_eq hy')).inv.hom)
        (ConcreteCategory.bijective_of_isIso _)).trans
      (RingEquiv.ofBijective ((Φ'.affineToricChartι σ').stalkMap y').hom
        (ConcreteCategory.bijective_of_isIso _))
    let eSpec : (Φ'.affineToricChart σ').presheaf.stalk y' ≃+* Localization.AtPrime y'.asIdeal :=
      RingEquiv.ofBijective (Spec.stalkIso (CommRingCat.of R') y').hom.hom
        (ConcreteCategory.bijective_of_isIso _)
    let eX : Localization.AtPrime y'.asIdeal ≃+* Φ'.algebraicRealization.presheaf.stalk (u zV) :=
      (eChart.trans eSpec).symm
    let eW₁ : W₁.left.presheaf.stalk z ≃+* (f.left ⁻¹ᵁ M.η.chart.V).toScheme.presheaf.stalk zV :=
      RingEquiv.ofBijective ((f.left ⁻¹ᵁ M.η.chart.V).ι.stalkMap zV).hom
        (ConcreteCategory.bijective_of_isIso _)
    (u.stalkMap zV).hom (eX (algebraMap R' (Localization.AtPrime y'.asIdeal)
      (MonoidAlgebra.single (ofAdd cr) 1))) = eW₁ (hfz.hom g) := by
  let K : ConeComplex.{0} := ConeComplex.mk _ hK
  intro pV zV φ g hfz R' eChart eSpec eX eW₁
  have : y'.asIdeal.IsPrime := y'.isPrime
  let π_Φ : Φ'.algebraicRealization ⟶ 𝔸(K.rays c'; 𝐒) :=
    M.isSubdivision.toFanHom.algebraicMap ≫
      (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c')) Φ'.lattice).hom
  have hπ_app : (Φ'.affineToricChartι σ' ≫ π_Φ).appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩) =
      (Scheme.ΓSpecIso (CommRingCat.of R')).inv (MonoidAlgebra.single (ofAdd cr) 1) := by
    have h1 := TauCeti.Toric.Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom_appTop_coord
      (Pi.basisFun ℤ (K.rays c')) Φ'.lattice ⟨r.1, h' r.2⟩
    have hmaps : Set.MapsTo M.isSubdivision.toFanHom.realMap (σ'.val : Set _)
        ((TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c')) Φ'.lattice).val : Set _) := by
      intro v hv
      simp only [TauCeti.Toric.Fan.IsSubdivision.toFanHom_realMap, LinearMap.id_apply]
      have hm := Φ'.subset_support σ'.2 hv
      rw [M.isSubdivision.support_eq, TauCeti.Toric.Fan.support_affineSpace] at hm
      rw [SetLike.mem_coe, TauCeti.Toric.projectiveSpaceCone_compl_none]
      exact hm
    have hchart_comp := TauCeti.Toric.FanHom.affineToricChartι_comp_algebraicMap_of_mapsTo
      M.isSubdivision.toFanHom σ'
      (TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c')) Φ'.lattice) hmaps
    rw [show Φ'.affineToricChartι σ' ≫ π_Φ =
        (Φ'.affineToricChartι σ' ≫ M.isSubdivision.toFanHom.algebraicMap) ≫
          (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c')) Φ'.lattice).hom by
      simp only [π_Φ, Category.assoc]]
    rw [hchart_comp, Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h1]
    have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (TauCeti.Toric.affineCoordinateRingMap Φ'.lattice Φ'.lattice
        M.isSubdivision.toFanHom.latticeMap M.isSubdivision.toFanHom.realMap
        M.isSubdivision.toFanHom.map_lattice hmaps).toRingHom))
      (MonoidAlgebra.single (ofAdd ⟨((Pi.basisFun ℤ (K.rays c')).coord ⟨r.1, h' r.2⟩).toAddMonoidHom,
        TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace (Pi.basisFun ℤ (K.rays c')) Φ'.lattice
          ⟨r.1, h' r.2⟩ (TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c')) Φ'.lattice)⟩) 1)
    change (Scheme.ΓSpecIso (CommRingCat.of R')).inv
        ((TauCeti.Toric.affineCoordinateRingMap Φ'.lattice Φ'.lattice
          M.isSubdivision.toFanHom.latticeMap M.isSubdivision.toFanHom.realMap
          M.isSubdivision.toFanHom.map_lattice hmaps)
          (MonoidAlgebra.single (ofAdd ⟨((Pi.basisFun ℤ (K.rays c')).coord ⟨r.1, h' r.2⟩).toAddMonoidHom,
            TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace (Pi.basisFun ℤ (K.rays c')) Φ'.lattice
              ⟨r.1, h' r.2⟩ (TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c')) Φ'.lattice)⟩) 1)) =
      (Spec.map (CommRingCat.ofHom (TauCeti.Toric.affineCoordinateRingMap Φ'.lattice Φ'.lattice
        M.isSubdivision.toFanHom.latticeMap M.isSubdivision.toFanHom.realMap
        M.isSubdivision.toFanHom.map_lattice hmaps).toRingHom)).appTop
        ((Scheme.ΓSpecIso _).inv (MonoidAlgebra.single
          (ofAdd ⟨((Pi.basisFun ℤ (K.rays c')).coord ⟨r.1, h' r.2⟩).toAddMonoidHom,
            TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace (Pi.basisFun ℤ (K.rays c')) Φ'.lattice
              ⟨r.1, h' r.2⟩ (TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c')) Φ'.lattice)⟩) 1)) at hnat
    rw [TauCeti.Toric.affineToricSchemeMap_def, ← hnat]
    congr 1
    rw [TauCeti.Toric.affineCoordinateRingMap_single]
    congr 2
    apply Subtype.ext
    rw [hcr, TauCeti.Toric.coe_dualSemigroupMap, TauCeti.Toric.Fan.IsSubdivision.toFanHom_latticeMap,
      AddMonoidHom.comp_id]
  have hlhs : eX (algebraMap R' (Localization.AtPrime y'.asIdeal)
      (MonoidAlgebra.single (ofAdd cr) 1)) =
      Φ'.algebraicRealization.presheaf.germ ⊤ (u zV) trivial (π_Φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩)) := by
    apply eX.symm.injective
    rw [eX.symm_apply_apply]
    symm
    change eSpec (eChart (Φ'.algebraicRealization.presheaf.germ ⊤ (u zV) trivial
      (π_Φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩)))) = _
    have hger1 : eChart (Φ'.algebraicRealization.presheaf.germ ⊤ (u zV) trivial
        (π_Φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩))) =
        (Φ'.affineToricChart σ').presheaf.germ ⊤ y' trivial
          ((Φ'.affineToricChartι σ' ≫ π_Φ).appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩)) := by
      simp only [eChart, RingEquiv.trans_apply, RingEquiv.ofBijective_apply,
        TopCat.Presheaf.stalkCongr_inv]
      have hsp := TopCat.Presheaf.germ_stalkSpecializes_apply Φ'.algebraicRealization.presheaf
        (U := ⊤) (y := u zV) trivial (x := Φ'.affineToricChartι σ' y')
        (Inseparable.of_eq hy').specializes
        (π_Φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩))
      rw [hsp]
      exact Scheme.Hom.germ_stalkMap_apply (Φ'.affineToricChartι σ') ⊤ y' trivial
        (π_Φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩))
    rw [hger1, hπ_app]
    change (Spec.stalkIso (CommRingCat.of R') y').hom.hom
      ((Spec (CommRingCat.of R')).presheaf.germ ⊤ y' trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R')).inv (MonoidAlgebra.single (ofAdd cr) 1))) = _
    have hst := congrArg CommRingCat.Hom.hom (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of R') y')
    have hger2 : (Spec (CommRingCat.of R')).presheaf.germ ⊤ y' trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R')).inv (MonoidAlgebra.single (ofAdd cr) 1)) =
        (Spec.stalkIso (CommRingCat.of R') y').inv.hom
          (algebraMap R' (Localization.AtPrime y'.asIdeal) (MonoidAlgebra.single (ofAdd cr) 1)) := by
      have := RingHom.congr_fun hst (MonoidAlgebra.single (ofAdd cr) 1)
      simpa [RingHom.comp_apply] using this.symm
    rw [hger2]
    exact ConcreteCategory.congr_hom (Spec.stalkIso (CommRingCat.of R') y').inv_hom_id _
  rw [hlhs]
  have hger_u : (u.stalkMap zV).hom (Φ'.algebraicRealization.presheaf.germ ⊤ (u zV) trivial
      (π_Φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩))) =
      (f.left ⁻¹ᵁ M.η.chart.V).toScheme.presheaf.germ ⊤ zV trivial
        ((u ≫ π_Φ).appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩)) :=
    Scheme.Hom.germ_stalkMap_apply u ⊤ zV trivial (π_Φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩))
  rw [hger_u, hu_comm]
  have hres_comm : (f.left ∣_ M.η.chart.V) ≫ M.η.chart.V.ι =
      (f.left ⁻¹ᵁ M.η.chart.V).ι ≫ f.left := morphismRestrict_ι f.left M.η.chart.V
  have hfv : (f.left ∣_ M.η.chart.V) zV = pV :=
    Subtype.ext ((congrArg (fun m => m.base zV) hres_comm).trans hz)
  have hstalk_sq : M.η.chart.V.ι.stalkMap pV ≫
      (M.η.chart.V.toScheme.presheaf.stalkCongr (Inseparable.of_eq hfv)).inv ≫
      (f.left ∣_ M.η.chart.V).stalkMap zV =
      (W₂.left.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom ≫ f.left.stalkMap z ≫
        (f.left ⁻¹ᵁ M.η.chart.V).ι.stalkMap zV := by
    have h1 := Scheme.Hom.stalkMap_comp (f.left ∣_ M.η.chart.V) M.η.chart.V.ι zV
    have h2 := Scheme.Hom.stalkMap_comp (f.left ⁻¹ᵁ M.η.chart.V).ι f.left zV
    have hpt_eq : M.η.chart.V.ι ((f.left ∣_ M.η.chart.V) zV) =
        f.left ((f.left ⁻¹ᵁ M.η.chart.V).ι zV) :=
      congrArg (fun m => m.base zV) hres_comm
    have h3 : ((f.left ∣_ M.η.chart.V) ≫ M.η.chart.V.ι).stalkMap zV =
        (W₂.left.presheaf.stalkCongr (Inseparable.of_eq hpt_eq)).hom ≫
          ((f.left ⁻¹ᵁ M.η.chart.V).ι ≫ f.left).stalkMap zV :=
      Scheme.Hom.stalkMap_congr_hom _ _ hres_comm zV
    rw [h1, h2] at h3
    have hst_pV : M.η.chart.V.ι.stalkMap ((f.left ∣_ M.η.chart.V) zV) =
        (W₂.left.presheaf.stalkCongr (Inseparable.of_eq (congrArg M.η.chart.V.ι hfv))).hom ≫
          M.η.chart.V.ι.stalkMap pV ≫
          (M.η.chart.V.toScheme.presheaf.stalkCongr (Inseparable.of_eq hfv)).inv := by
      rw [← Category.assoc]
      exact (Iso.eq_comp_inv _).mpr (Scheme.Hom.stalkMap_congr_point M.η.chart.V.ι
        ((f.left ∣_ M.η.chart.V) zV) pV hfv)
    rw [hst_pV] at h3
    have hcongr : (W₂.left.presheaf.stalkCongr (Inseparable.of_eq (congrArg M.η.chart.V.ι hfv))).inv ≫
        (W₂.left.presheaf.stalkCongr (Inseparable.of_eq hpt_eq)).hom =
        (W₂.left.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom := by
      simp only [TopCat.Presheaf.stalkCongr_inv, TopCat.Presheaf.stalkCongr_hom]
      exact TopCat.Presheaf.stalkSpecializes_comp _ _ _
    have h4 := congrArg ((W₂.left.presheaf.stalkCongr
      (Inseparable.of_eq (congrArg M.η.chart.V.ι hfv))).inv ≫ ·) h3
    simp only [Iso.inv_hom_id_assoc, Category.assoc] at h4
    rw [← Category.assoc (W₂.left.presheaf.stalkCongr
      (Inseparable.of_eq (congrArg M.η.chart.V.ι hfv))).inv, hcongr] at h4
    exact h4
  have hrhs : eW₁ (hfz.hom g) =
      ((f.left ∣_ M.η.chart.V).stalkMap zV).hom
        ((M.η.chart.V.toScheme.presheaf.stalkCongr (Inseparable.of_eq hfv)).inv.hom
          (M.η.chart.V.toScheme.presheaf.germ ⊤ pV trivial
            (φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩)))) := by
    have h1 := ConcreteCategory.congr_hom hstalk_sq g
    change ((f.left ∣_ M.η.chart.V).stalkMap zV).hom
      ((M.η.chart.V.toScheme.presheaf.stalkCongr (Inseparable.of_eq hfv)).inv.hom
        ((M.η.chart.V.ι.stalkMap pV).hom g)) = eW₁ (hfz.hom g) at h1
    have hcancel : (M.η.chart.V.ι.stalkMap pV).hom g =
        M.η.chart.V.toScheme.presheaf.germ ⊤ pV trivial
          (φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩)) :=
      ConcreteCategory.congr_hom (asIso (M.η.chart.V.ι.stalkMap pV)).inv_hom_id _
    rw [hcancel] at h1
    exact h1.symm
  rw [hrhs]
  simp only [TopCat.Presheaf.stalkCongr_inv]
  have hsp := TopCat.Presheaf.germ_stalkSpecializes_apply M.η.chart.V.toScheme.presheaf
    (U := ⊤) (y := pV) trivial (x := (f.left ∣_ M.η.chart.V) zV)
    (Inseparable.of_eq hfv).specializes
    (φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩))
  rw [hsp]
  exact (Scheme.Hom.germ_stalkMap_apply (f.left ∣_ M.η.chart.V) ⊤ zV trivial
    (φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩))).symm

/-- Divisibility of a character's positive and negative coordinate monomials in the local ring of an
affine toric chart of `Φ'` is equivalent to divisibility of the corresponding products of boundary
coordinate germs in `O_{W₁, z}`, by faithful flatness of `u`. -/
private theorem localSubdivisionChart_dvd_iff_stalk {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    {U₂ : W₂.left.Opens}
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (f : W₁ ⟶ W₂)
    {c' d : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Cell}
    [Fintype ((ConeComplex.mk _ hK).rays c')]
    [Fintype ((ConeComplex.mk _ hK).rays d)]
    [DecidableEq ((ConeComplex.mk _ hK).rays d)]
    {p' p_d : W₂.left}
    {Φ' : TauCeti.Toric.Fan ((ConeComplex.mk _ hK).cellLattice c')}
    (M : LocalSubdivisionChart W₂ W₁ U₂ hK c' p' Φ' f)
    (hp_in : p_d ∈ M.η.chart.V)
    (h' : (ConeComplex.mk _ hK).rays d ⊆ (ConeComplex.mk _ hK).rays c')
    (u : (f.left ⁻¹ᵁ M.η.chart.V).toScheme ⟶ Φ'.algebraicRealization)
    (hu_flat : Flat u)
    (hu_comm : u ≫ (M.isSubdivision.toFanHom.algebraicMap ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso
          (Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c')) Φ'.lattice).hom) =
      (f.left ∣_ M.η.chart.V) ≫ (M.η.chart.eta ≫ (M.e.hom ≫ fst _ _).left))
    (z : W₁.left) (hz : f.left z = p_d)
    (σ' : Φ'.cones) (y' : Φ'.affineToricChart σ')
    (hy' : Φ'.affineToricChartι σ' y' = u ⟨z, show f.left z ∈ M.η.chart.V from hz ▸ hp_in⟩)
    (m : ((ConeComplex.mk _ hK).rays d → ℤ) →+ ℤ)
    (m_pos m_neg : TauCeti.Toric.dualSemigroup Φ'.lattice σ'.val)
    (hm_pos : m_pos.val = ∑ r : (ConeComplex.mk _ hK).rays d, (m (Pi.single r 1)).toNat •
        ((Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c')).coord ⟨r.1, h' r.2⟩).toAddMonoidHom)
    (hm_neg : m_neg.val = ∑ r : (ConeComplex.mk _ hK).rays d, (-m (Pi.single r 1)).toNat •
        ((Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c')).coord ⟨r.1, h' r.2⟩).toAddMonoidHom) :
    haveI := y'.isPrime
    let pV : M.η.chart.V.toScheme := ⟨p_d, hp_in⟩
    let φ : M.η.chart.V.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c'; 𝐒) :=
      M.η.chart.eta ≫ (M.e.hom ≫ fst _ _).left
    let g : (ConeComplex.mk _ hK).rays d → W₂.left.presheaf.stalk p_d := fun r =>
      (asIso (M.η.chart.V.ι.stalkMap pV)).inv.hom
        (M.η.chart.V.toScheme.presheaf.germ ⊤ pV trivial
          (φ.appTop (AffineSpace.coord 𝐒 ⟨r.1, h' r.2⟩)))
    let hfz : W₂.left.presheaf.stalk p_d ⟶ W₁.left.presheaf.stalk z :=
      (W₂.left.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom ≫ f.left.stalkMap z
    (algebraMap (TauCeti.Toric.affineCoordinateRing Φ'.lattice σ'.val)
        (Localization.AtPrime y'.asIdeal) (MonoidAlgebra.single (ofAdd m_neg) 1) ∣
      algebraMap (TauCeti.Toric.affineCoordinateRing Φ'.lattice σ'.val)
        (Localization.AtPrime y'.asIdeal) (MonoidAlgebra.single (ofAdd m_pos) 1)) ↔
    (∏ r : (ConeComplex.mk _ hK).rays d, (hfz.hom (g r)) ^ (-m (Pi.single r 1)).toNat) ∣
      (∏ r : (ConeComplex.mk _ hK).rays d, (hfz.hom (g r)) ^ (m (Pi.single r 1)).toNat) := by
  intro pV φ g hfz
  have : y'.asIdeal.IsPrime := y'.isPrime
  let zV : (f.left ⁻¹ᵁ M.η.chart.V).toScheme := ⟨z, show f.left z ∈ M.η.chart.V from hz ▸ hp_in⟩
  let R' := TauCeti.Toric.affineCoordinateRing Φ'.lattice σ'.val
  have : Flat u := hu_flat
  let : Algebra (Φ'.algebraicRealization.presheaf.stalk (u zV))
      ((f.left ⁻¹ᵁ M.η.chart.V).toScheme.presheaf.stalk zV) := (u.stalkMap zV).hom.toAlgebra
  have : Module.Flat (Φ'.algebraicRealization.presheaf.stalk (u zV))
      ((f.left ⁻¹ᵁ M.η.chart.V).toScheme.presheaf.stalk zV) :=
    RingHom.flat_algebraMap_iff.mp (Flat.stalkMap u zV)
  have : IsLocalHom (algebraMap (Φ'.algebraicRealization.presheaf.stalk (u zV))
      ((f.left ⁻¹ᵁ M.η.chart.V).toScheme.presheaf.stalk zV)) := by
    rw [RingHom.algebraMap_toAlgebra]; infer_instance
  have hff : Module.FaithfullyFlat
      (Φ'.algebraicRealization.presheaf.stalk (u zV))
      ((f.left ⁻¹ᵁ M.η.chart.V).toScheme.presheaf.stalk zV) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let eChart : Φ'.algebraicRealization.presheaf.stalk (u zV) ≃+*
      (Φ'.affineToricChart σ').presheaf.stalk y' :=
    (RingEquiv.ofBijective ((Φ'.algebraicRealization.presheaf.stalkCongr (Inseparable.of_eq hy')).inv.hom)
      (ConcreteCategory.bijective_of_isIso _)).trans
    (RingEquiv.ofBijective ((Φ'.affineToricChartι σ').stalkMap y').hom
      (ConcreteCategory.bijective_of_isIso _))
  let eSpec : (Φ'.affineToricChart σ').presheaf.stalk y' ≃+* Localization.AtPrime y'.asIdeal :=
    RingEquiv.ofBijective (Spec.stalkIso (CommRingCat.of R') y').hom.hom
      (ConcreteCategory.bijective_of_isIso _)
  let eX : Localization.AtPrime y'.asIdeal ≃+* Φ'.algebraicRealization.presheaf.stalk (u zV) :=
    (eChart.trans eSpec).symm
  let eW₁ : W₁.left.presheaf.stalk z ≃+* (f.left ⁻¹ᵁ M.η.chart.V).toScheme.presheaf.stalk zV :=
    RingEquiv.ofBijective ((f.left ⁻¹ᵁ M.η.chart.V).ι.stalkMap zV).hom
      (ConcreteCategory.bijective_of_isIso _)
  let cr : (ConeComplex.mk _ hK).rays d → TauCeti.Toric.dualSemigroup Φ'.lattice σ'.val := fun r =>
    ⟨((Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c')).coord ⟨r.1, h' r.2⟩).toAddMonoidHom, by
      classical
      rw [TauCeti.Toric.mem_dualSemigroup]
      intro v hv
      have hvpos : v ∈ PointedCone.positive ℝ ((ConeComplex.mk _ hK).rays c' → ℝ) := by
        have hm := Φ'.subset_support σ'.2 hv
        rw [M.isSubdivision.support_eq, TauCeti.Toric.Fan.support_affineSpace,
          hull_range_basisFun_eq_positive] at hm
        exact hm
      have hsum_v : v = ∑ s : (ConeComplex.mk _ hK).rays c',
          v s • (ConeComplex.mk _ hK).cellLattice c' (Pi.single s 1) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum_v, map_sum, Finset.sum_eq_single ⟨r.1, h' r.2⟩]
      · rw [map_smul, Φ'.lattice.realCharacter_apply]
        have hvr : 0 ≤ v ⟨r.1, h' r.2⟩ :=
          (PointedCone.mem_positive ℝ ((ConeComplex.mk _ hK).rays c' → ℝ)).mp hvpos ⟨r.1, h' r.2⟩
        simpa [Pi.basisFun_repr] using hvr
      · intro s _ hs; rw [map_smul, Φ'.lattice.realCharacter_apply]
        simp [Pi.basisFun_repr, hs.symm]
      · intro hr; exact absurd (Finset.mem_univ _) hr⟩
  have hcoord_img : ∀ r : (ConeComplex.mk _ hK).rays d,
      (u.stalkMap zV).hom (eX (algebraMap R' (Localization.AtPrime y'.asIdeal)
        (MonoidAlgebra.single (ofAdd (cr r)) 1))) = eW₁ (hfz.hom (g r)) := fun r =>
    localSubdivisionChart_coord_img hK f M hp_in h' u hu_comm z hz σ' y' hy' r (cr r) rfl
  have hmon_prod : ∀ (exp : (ConeComplex.mk _ hK).rays d → ℕ)
      (m_e : TauCeti.Toric.dualSemigroup Φ'.lattice σ'.val),
      m_e.val = ∑ r : (ConeComplex.mk _ hK).rays d, exp r •
        ((Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c')).coord ⟨r.1, h' r.2⟩).toAddMonoidHom →
      (u.stalkMap zV).hom (eX (algebraMap R' (Localization.AtPrime y'.asIdeal)
        (MonoidAlgebra.single (ofAdd m_e) 1))) =
      eW₁ (∏ r : (ConeComplex.mk _ hK).rays d, (hfz.hom (g r)) ^ exp r) := by
    intro exp m_e hm_e
    have hm_eq : m_e = ∑ r : (ConeComplex.mk _ hK).rays d, exp r • cr r := by
      apply Subtype.ext
      rw [hm_e, AddSubmonoidClass.coe_finsetSum]
      apply Finset.sum_congr rfl
      intro r _
      simp [cr]
    have hsingle_prod : MonoidAlgebra.single (ofAdd m_e) (1 : ℂ) =
        ∏ r : (ConeComplex.mk _ hK).rays d, (MonoidAlgebra.single (ofAdd (cr r)) (1 : ℂ)) ^ exp r := by
      rw [hm_eq]
      have hind : ∀ s : Finset ((ConeComplex.mk _ hK).rays d),
          MonoidAlgebra.single (ofAdd (∑ r ∈ s, exp r • cr r)) (1 : ℂ) =
          ∏ r ∈ s, (MonoidAlgebra.single (ofAdd (cr r)) (1 : ℂ)) ^ exp r := by
        intro s
        induction s using Finset.induction with
        | empty => simp [MonoidAlgebra.one_def]
        | insert r s hrs ih =>
          rw [Finset.sum_insert hrs, Finset.prod_insert hrs, ← ih, ofAdd_add,
            ofAdd_nsmul, MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.single_mul_single, one_mul]
      exact hind Finset.univ
    rw [hsingle_prod, map_prod, map_prod, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro r _
    rw [map_pow, map_pow, map_pow, map_pow, hcoord_img r]
  let aX : Φ'.algebraicRealization.presheaf.stalk (u zV) :=
    eX (algebraMap R' (Localization.AtPrime y'.asIdeal) (MonoidAlgebra.single (ofAdd m_pos) 1))
  let bX : Φ'.algebraicRealization.presheaf.stalk (u zV) :=
    eX (algebraMap R' (Localization.AtPrime y'.asIdeal) (MonoidAlgebra.single (ofAdd m_neg) 1))
  have hpos_img : (u.stalkMap zV).hom aX =
      eW₁ (∏ r : (ConeComplex.mk _ hK).rays d, (hfz.hom (g r)) ^ (m (Pi.single r 1)).toNat) :=
    hmon_prod (fun r => (m (Pi.single r 1)).toNat) m_pos hm_pos
  have hneg_img : (u.stalkMap zV).hom bX =
      eW₁ (∏ r : (ConeComplex.mk _ hK).rays d, (hfz.hom (g r)) ^ (-m (Pi.single r 1)).toNat) :=
    hmon_prod (fun r => (-m (Pi.single r 1)).toNat) m_neg hm_neg
  constructor
  · intro hdvd
    obtain ⟨q, hq⟩ := exists_eq_mul_right_of_dvd hdvd
    have h1 : (u.stalkMap zV).hom aX = (u.stalkMap zV).hom bX * (u.stalkMap zV).hom (eX q) := by
      dsimp only [aX, bX]
      rw [← map_mul, ← map_mul, ← hq]
    rw [hpos_img, hneg_img] at h1
    exact dvd_of_mul_right_eq (eW₁.symm ((u.stalkMap zV).hom (eX q))) (eW₁.injective (by
      rw [map_mul, eW₁.apply_symm_apply, h1]))
  · intro hdvd
    obtain ⟨q, hq⟩ := exists_eq_mul_right_of_dvd hdvd
    have h1 : (u.stalkMap zV).hom bX ∣ (u.stalkMap zV).hom aX := by
      rw [hpos_img, hneg_img]
      exact dvd_of_mul_right_eq (eW₁ q) (by rw [← map_mul, ← hq])
    have hbX_dvd : bX ∣ aX := by
      have hmem_map : algebraMap (Φ'.algebraicRealization.presheaf.stalk (u zV))
          ((f.left ⁻¹ᵁ M.η.chart.V).toScheme.presheaf.stalk zV) aX ∈
          (Ideal.span {bX}).map (algebraMap _ _) := by
        rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
        exact h1
      have hmem : aX ∈ Ideal.span {bX} := by
        rw [← Ideal.comap_map_eq_self_of_faithfullyFlat
          (B := ((f.left ⁻¹ᵁ M.η.chart.V).toScheme.presheaf.stalk zV)) (Ideal.span {bX})]
        exact hmem_map
      exact Ideal.mem_span_singleton.mp hmem
    obtain ⟨qX, hqX⟩ := exists_eq_mul_right_of_dvd hbX_dvd
    exact dvd_of_mul_right_eq (eX.symm qX) (eX.injective (by
      rw [map_mul, eX.apply_symm_apply]
      exact hqX.symm))

/-- If `d` is a face of `c` and a closed point `p_d` of `d` lies in the chart neighborhood of a
local subdivision model `M_c` at a closed point `p_c` of `c`, then the local subdivision fan at
`p_d` agrees with the restriction of the fan at `p_c` to the face orthant of `d`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_face_compat"]
theorem localSubdivisionFan_face_compat {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    {U₂ : W₂.left.Opens}
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (f : W₁ ⟶ W₂) [IsProper f.left]
    (c d : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Cell)
    [Fintype ((ConeComplex.mk _ hK).rays c)]
    [Fintype ((ConeComplex.mk _ hK).rays d)]
    (h : (ConeComplex.mk _ hK).rays d ⊆ (ConeComplex.mk _ hK).rays c)
    (_hdc : (ConeComplex.mk _ hK).faceLE d c)
    {p_c p_d : W₂.left}
    (_hpc : IsClosed ({p_c} : Set W₂.left)) (_hpd : IsClosed ({p_d} : Set W₂.left))
    (_hpc_mem : p_c ∈ toroidalBoundaryComplex.carrier c)
    (_hpd_mem : p_d ∈ toroidalBoundaryComplex.carrier d)
    {Φ_c : TauCeti.Toric.Fan ((ConeComplex.mk _ hK).cellLattice c)}
    {Φ_d : TauCeti.Toric.Fan ((ConeComplex.mk _ hK).cellLattice d)}
    (M_c : LocalSubdivisionChart W₂ W₁ U₂ hK c p_c Φ_c f)
    (_M_d : LocalSubdivisionChart W₂ W₁ U₂ hK d p_d Φ_d f)
    (_hpd_in : p_d ∈ M_c.η.chart.V) :
    Φ_d.cones =
      (fun σ => σ.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h))) ''
        {σ | σ ∈ Φ_c.cones ∧ ∀ v ∈ σ, ∀ r : (ConeComplex.mk _ hK).rays c,
          r.1 ∉ (ConeComplex.mk _ hK).rays d → v r = 0} := by
  classical
  let K : ConeComplex.{0} := ConeComplex.mk _ hK
  let M_d := _M_d
  let π_d : (K.rays c → ℝ) →ₗ[ℝ] (K.rays d → ℝ) := LinearMap.funLeft ℝ ℝ (Set.inclusion h)
  let ι_d : (K.rays d → ℝ) →ₗ[ℝ] (K.rays c → ℝ) :=
    { toFun := fun w r => if hr : r.1 ∈ K.rays d then w ⟨r.1, hr⟩ else 0
      map_add' := fun w₁ w₂ => by ext r; by_cases hr : r.1 ∈ K.rays d <;> simp [hr]
      map_smul' := fun a w => by ext r; by_cases hr : r.1 ∈ K.rays d <;> simp [hr] }
  let π_dℤ : (K.rays c → ℤ) →+ (K.rays d → ℤ) :=
    { toFun := fun w r => w ⟨r.1, h r.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ι_dℤ : (K.rays d → ℤ) →+ (K.rays c → ℤ) :=
    { toFun := fun w r => if hr : r.1 ∈ K.rays d then w ⟨r.1, hr⟩ else 0
      map_zero' := by ext r; by_cases hr : r.1 ∈ K.rays d <;> simp [hr]
      map_add' := fun w₁ w₂ => by ext r; by_cases hr : r.1 ∈ K.rays d <;> simp [hr] }
  have hπι : ∀ w : K.rays d → ℝ, π_d (ι_d w) = w := fun w => by
    ext r; simp [π_d, ι_d, r.2]
  have hιπ : ∀ v : K.rays c → ℝ, (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) → ι_d (π_d v) = v := by
    intro v hv
    ext r
    by_cases hr : r.1 ∈ K.rays d
    · simp [π_d, ι_d, hr]
    · simp [ι_d, hr, hv r hr]
  have hι_inj : Function.Injective ι_d := Function.LeftInverse.injective hπι
  have hι_lat : ∀ n : K.rays d → ℤ, ι_d (K.cellLattice d n) = K.cellLattice c (ι_dℤ n) := by
    intro n; ext r; by_cases hr : r.1 ∈ K.rays d <;> simp [ι_d, ι_dℤ, hr]
  have hπ_lat : ∀ n : K.rays c → ℤ, π_d (K.cellLattice c n) = K.cellLattice d (π_dℤ n) := by
    intro n; ext r; rfl
  let F_d : PointedCone ℝ (K.rays c → ℝ) :=
    (PointedCone.positive ℝ (K.rays c → ℝ)) ⊓
      PointedCone.ofSubmodule (LinearMap.ker (Φ_c.lattice.realCharacter
        (∑ r : K.rays c, if r.1 ∉ K.rays d then ((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom else 0)))
  have hFd_mem : ∀ v : K.rays c → ℝ, v ∈ F_d ↔
      (∀ r : K.rays c, 0 ≤ v r) ∧ (∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0) := by
    intro v
    constructor
    · rintro ⟨hvpos, hvker⟩
      have hvpos' : ∀ r : K.rays c, 0 ≤ v r := (PointedCone.mem_positive ℝ (K.rays c → ℝ)).mp hvpos
      refine ⟨hvpos', fun r hr => ?_⟩
      have hker : Φ_c.lattice.realCharacter
          (∑ s : K.rays c, if s.1 ∉ K.rays d then ((Pi.basisFun ℤ (K.rays c)).coord s).toAddMonoidHom else 0) v = 0 :=
        hvker
      have hsum_v : v = ∑ s : K.rays c, v s • K.cellLattice c (Pi.single s 1) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum_v, map_sum] at hker
      have hterm : ∀ s : K.rays c,
          Φ_c.lattice.realCharacter
            (∑ t : K.rays c, if t.1 ∉ K.rays d then ((Pi.basisFun ℤ (K.rays c)).coord t).toAddMonoidHom else 0)
            (v s • K.cellLattice c (Pi.single s 1)) = if s.1 ∉ K.rays d then v s else 0 := by
        intro s
        rw [map_smul, Φ_c.lattice.realCharacter_apply, AddMonoidHom.finsetSum_apply]
        have hval : (∑ t : K.rays c,
            (if t.1 ∉ K.rays d then ((Pi.basisFun ℤ (K.rays c)).coord t).toAddMonoidHom else 0)
              (Pi.single s 1)) = if s.1 ∉ K.rays d then 1 else 0 := by
          rw [Finset.sum_eq_single s]
          · by_cases hs : s.1 ∉ K.rays d <;> simp [hs, Pi.basisFun_repr]
          · intro t _ hts
            by_cases ht : t.1 ∉ K.rays d <;> simp [ht, Pi.basisFun_repr, hts]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        rw [hval]
        by_cases hs : s.1 ∉ K.rays d <;> simp [hs]
      simp only [hterm] at hker
      have hnonneg : ∀ s ∈ Finset.univ, 0 ≤ (if s.1 ∉ K.rays d then v s else 0) := fun s _ => by
        by_cases hs : s.1 ∉ K.rays d
        · simp [hs, hvpos' s]
        · simp [hs]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hker r (Finset.mem_univ r)
      simpa [hr] using hzero
    · rintro ⟨hvpos, hvzero⟩
      refine ⟨(PointedCone.mem_positive ℝ (K.rays c → ℝ)).mpr hvpos, ?_⟩
      show Φ_c.lattice.realCharacter _ v = 0
      have hsum_v : v = ∑ s : K.rays c, v s • K.cellLattice c (Pi.single s 1) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum_v, map_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [map_smul, Φ_c.lattice.realCharacter_apply, AddMonoidHom.finsetSum_apply]
      by_cases hs : s.1 ∉ K.rays d
      · simp [hvzero s hs]
      · have hval : (∑ t : K.rays c,
            (if t.1 ∉ K.rays d then ((Pi.basisFun ℤ (K.rays c)).coord t).toAddMonoidHom else 0)
              (Pi.single s 1)) = 0 := by
          refine Finset.sum_eq_zero fun t _ => ?_
          by_cases ht : t.1 ∉ K.rays d
          · have hts : t ≠ s := fun h => hs (h ▸ ht)
            simp [ht, Pi.basisFun_repr, hts]
          · simp [ht]
        rw [hval]; simp
  have hΦ_c_pos : ∀ σ ∈ Φ_c.cones, σ ≤ PointedCone.positive ℝ (K.rays c → ℝ) := by
    intro σ hσ v hv
    have hmem : v ∈ Φ_c.support := Φ_c.subset_support hσ hv
    rw [M_c.isSubdivision.support_eq, TauCeti.Toric.Fan.support_affineSpace,
      hull_range_basisFun_eq_positive] at hmem
    exact hmem
  have hΦ_d_supp : Φ_d.support = (PointedCone.positive ℝ (K.rays d → ℝ) : Set (K.rays d → ℝ)) := by
    rw [M_d.isSubdivision.support_eq, TauCeti.Toric.Fan.support_affineSpace,
      hull_range_basisFun_eq_positive]
  -- Step A: Build the restricted fan `Φ_res` on `K.rays d → ℝ`.
  let S_cones : Set (PointedCone ℝ (K.rays c → ℝ)) :=
    {σ | σ ∈ Φ_c.cones ∧ ∀ v ∈ σ, ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0}
  have hmap_ιπ : ∀ σ ∈ S_cones, (σ.map π_d).map ι_d = σ := by
    intro σ hσ
    ext v
    simp only [PointedCone.mem_map]
    constructor
    · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
      rwa [hιπ u (hσ.2 u hu)]
    · intro hv
      exact ⟨π_d v, ⟨v, hv, rfl⟩, hιπ v (hσ.2 v hv)⟩
  let Φ_res : TauCeti.Toric.Fan (K.cellLattice d) :=
    { cones := (fun σ => σ.map π_d) '' S_cones
      finite_cones := (Φ_c.finite_cones.subset fun _ (hσ : _ ∈ S_cones) => hσ.1).image _
      lattice := Φ_d.lattice
      isToricCone := by
        rintro _ ⟨σ, hσ, rfl⟩
        have htor := Φ_c.isToricCone hσ.1
        refine ⟨?_, ?_⟩
        · obtain ⟨s, hs⟩ := TauCeti.Toric.isLatticeRational_iff.1 htor.rational
          refine TauCeti.Toric.isLatticeRational_iff.2 ⟨s.image π_dℤ, ?_⟩
          dsimp only
          rw [hs, PointedCone.hull, PointedCone.map, Submodule.map_span]
          congr 1
          ext v
          simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            exact ⟨π_dℤ a, ⟨a, ha, rfl⟩, (hπ_lat a).symm⟩
          · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
            exact ⟨K.cellLattice c a, ⟨a, ha, rfl⟩, hπ_lat a⟩
        · intro x hx hx0 hneg
          have hιx : ι_d x ∈ σ := by
            rw [← hmap_ιπ σ hσ]
            exact PointedCone.mem_map.mpr ⟨x, hx, rfl⟩
          have hιneg : -(ι_d x) ∈ σ := by
            rw [← map_neg, ← hmap_ιπ σ hσ]
            exact PointedCone.mem_map.mpr ⟨-x, hneg, rfl⟩
          exact htor.salient (ι_d x) hιx (fun h0 => hx0 (hι_inj (h0.trans (map_zero ι_d).symm))) hιneg
      mem_of_isFaceOf := by
        rintro _ τ' ⟨σ, hσ, rfl⟩ hface
        have hτ_face : (τ'.map ι_d).IsFaceOf σ := by
          rw [← hmap_ιπ σ hσ]
          exact hface.map ι_d hι_inj
        refine ⟨τ'.map ι_d, ⟨Φ_c.mem_of_isFaceOf hσ.1 hτ_face, fun v hv =>
          hσ.2 v (hτ_face.le hv)⟩, ?_⟩
        ext w
        simp only [PointedCone.mem_map]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          rwa [hπι u]
        · intro hw
          exact ⟨ι_d w, ⟨w, hw, rfl⟩, hπι w⟩
      inf_isFaceOf_left := by
        rintro _ _ ⟨σ₁, hσ₁, rfl⟩ ⟨σ₂, hσ₂, rfl⟩
        have hinf : σ₁.map π_d ⊓ σ₂.map π_d = (σ₁ ⊓ σ₂).map π_d := by
          ext w
          simp only [Submodule.mem_inf, PointedCone.mem_map]
          constructor
          · rintro ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, h12⟩⟩
            have heq : u₁ = u₂ := by
              rw [← hιπ u₁ (hσ₁.2 u₁ hu₁), ← hιπ u₂ (hσ₂.2 u₂ hu₂), h12]
            exact ⟨u₁, ⟨hu₁, heq ▸ hu₂⟩, rfl⟩
          · rintro ⟨u, ⟨hu₁, hu₂⟩, rfl⟩
            exact ⟨⟨u, hu₁, rfl⟩, ⟨u, hu₂, rfl⟩⟩
        rw [hinf]
        have hf := Φ_c.inf_isFaceOf_left hσ₁.1 hσ₂.1
        refine ⟨Submodule.map_mono inf_le_left, ?_⟩
        rintro x y a ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ ha hsum
        rw [PointedCone.mem_map] at hsum ⊢
        obtain ⟨w, hw, hweq⟩ := hsum
        have huv : a • u + v ∈ σ₁ ⊓ σ₂ := by
          have heq : a • u + v = w := by
            have h1 : π_d (a • u + v) = π_d w := by rw [map_add, map_smul]; exact hweq.symm
            have h2 : ∀ r : K.rays c, r.1 ∉ K.rays d → (a • u + v) r = 0 := fun r hr => by
              simp [hσ₁.2 u hu r hr, hσ₁.2 v hv r hr]
            rw [← hιπ (a • u + v) h2, ← hιπ w (hσ₁.2 w hw.1), h1]
          exact heq ▸ hw
        exact ⟨u, hf.mem_of_smul_add_mem hu hv ha huv, rfl⟩ }
  have hΦ_res_supp : Φ_res.support = (PointedCone.positive ℝ (K.rays d → ℝ) : Set (K.rays d → ℝ)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨_, ⟨σ, hσ, rfl⟩, hmem⟩ := Φ_res.mem_support.1 hw
      obtain ⟨v, hv, rfl⟩ := PointedCone.mem_map.mp hmem
      rw [SetLike.mem_coe, PointedCone.mem_positive]
      intro r
      exact (PointedCone.mem_positive ℝ (K.rays c → ℝ)).mp (hΦ_c_pos σ hσ.1 hv) ⟨r.1, h r.2⟩
    · intro hw
      have hw' : ∀ r : K.rays d, 0 ≤ w r := (PointedCone.mem_positive ℝ (K.rays d → ℝ)).mp hw
      have hιw_mem : ι_d w ∈ F_d := (hFd_mem _).mpr
        ⟨fun r => by
          by_cases hr : r.1 ∈ K.rays d
          · simp [ι_d, hr, hw' ⟨r.1, hr⟩]
          · simp [ι_d, hr],
         fun r hr => by simp [ι_d, hr]⟩
      have hFd_cone : F_d ∈
          (TauCeti.Toric.Fan.affineSpace (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice).cones := by
        rw [TauCeti.Toric.Fan.mem_affineSpace_cones, hull_range_basisFun_eq_positive]
        refine PointedCone.isFaceOf_inf_ker ?_
        intro v hv
        have hv' : ∀ s : K.rays c, 0 ≤ v s := (PointedCone.mem_positive ℝ (K.rays c → ℝ)).mp hv
        have hsum_v : v = ∑ s : K.rays c, v s • K.cellLattice c (Pi.single s 1) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hsum_v, map_sum]
        refine Finset.sum_nonneg fun s _ => ?_
        rw [map_smul, Φ_c.lattice.realCharacter_apply, AddMonoidHom.finsetSum_apply]
        have hval : (∑ t : K.rays c,
            (if t.1 ∉ K.rays d then ((Pi.basisFun ℤ (K.rays c)).coord t).toAddMonoidHom else 0)
              (Pi.single s 1)) = if s.1 ∉ K.rays d then 1 else 0 := by
          rw [Finset.sum_eq_single s]
          · by_cases hs : s.1 ∉ K.rays d <;> simp [hs, Pi.basisFun_repr]
          · intro t _ hts
            by_cases ht : t.1 ∉ K.rays d <;> simp [ht, Pi.basisFun_repr, hts]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        rw [hval]
        by_cases hs : s.1 ∉ K.rays d
        · simp [hs, hv' s]
        · simp [hs]
      obtain ⟨σ, hσ, hσFd, hιwσ⟩ := M_c.isSubdivision.exists_mem_cone hFd_cone hιw_mem
      have hσS : σ ∈ S_cones := ⟨hσ, fun v hv => ((hFd_mem v).mp (hσFd hv)).2⟩
      exact Φ_res.subset_support ⟨σ, hσS, rfl⟩ (PointedCone.mem_map.mpr ⟨ι_d w, hιwσ, hπι w⟩)
  -- Step B: Compare coordinate germs `g_c r` and `g_d r` in `O_{W₂, p_d}`.
  let p_dc : M_c.η.chart.V.toScheme := ⟨p_d, _hpd_in⟩
  let p_dd : M_d.η.chart.V.toScheme := ⟨p_d, M_d.η.chart.p_mem_V⟩
  let φ_c : M_c.η.chart.V.toScheme ⟶ 𝔸(K.rays c; 𝐒) :=
    M_c.η.chart.eta ≫ (M_c.e.hom ≫ fst _ _).left
  let φ_d : M_d.η.chart.V.toScheme ⟶ 𝔸(K.rays d; 𝐒) :=
    M_d.η.chart.eta ≫ (M_d.e.hom ≫ fst _ _).left
  let g_c : K.rays d → W₂.left.presheaf.stalk p_d := fun r =>
    (asIso (M_c.η.chart.V.ι.stalkMap p_dc)).inv.hom
      (M_c.η.chart.V.toScheme.presheaf.germ ⊤ p_dc trivial
        (φ_c.appTop (AffineSpace.coord 𝐒 ⟨r.1, h r.2⟩)))
  let g_d : K.rays d → W₂.left.presheaf.stalk p_d := fun r =>
    (asIso (M_d.η.chart.V.ι.stalkMap p_dd)).inv.hom
      (M_d.η.chart.V.toScheme.presheaf.germ ⊤ p_dd trivial
        (φ_d.appTop (AffineSpace.coord 𝐒 r)))
  have hassoc : ∀ r : K.rays d, ∃ u : (W₂.left.presheaf.stalk p_d)ˣ,
      g_d r = (u : W₂.left.presheaf.stalk p_d) * g_c r := by
    intro r
    have hr_mem : p_d ∈ toroidalBoundaryComplex.component r.1 :=
      (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d _hpd_mem r.1).mp r.2
    obtain ⟨hgc_ne, hgc_prime, hgc_zl⟩ :=
      localSubdivisionChart_coord_prime_and_zeroLocus hK f M_c _hpd_in ⟨r.1, h r.2⟩ hr_mem
    obtain ⟨hgd_ne, hgd_prime, hgd_zl⟩ :=
      localSubdivisionChart_coord_prime_and_zeroLocus hK f M_d M_d.η.chart.p_mem_V r hr_mem
    have hspan_eq : Ideal.span {g_c r} = Ideal.span {g_d r} := by
      have hzl_eq : PrimeSpectrum.zeroLocus (Ideal.span {g_c r} : Set (W₂.left.presheaf.stalk p_d)) =
          PrimeSpectrum.zeroLocus (Ideal.span {g_d r} : Set (W₂.left.presheaf.stalk p_d)) := by
        ext q
        simp only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
        exact (hgc_zl q).trans (hgd_zl q).symm
      have hrad := congrArg PrimeSpectrum.vanishingIdeal hzl_eq
      rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
        PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
        hgc_prime.radical, hgd_prime.radical] at hrad
      exact hrad
    have hdvd1 : g_c r ∣ g_d r := by
      rw [← Ideal.mem_span_singleton, hspan_eq]; exact Ideal.mem_span_singleton_self _
    have hdvd2 : g_d r ∣ g_c r := by
      rw [← Ideal.mem_span_singleton, ← hspan_eq]; exact Ideal.mem_span_singleton_self _
    obtain ⟨a, ha⟩ := hdvd1
    obtain ⟨b, hb⟩ := hdvd2
    have hab : a * b = 1 := by
      have h1 : g_c r * (a * b) = g_c r * 1 := by
        calc g_c r * (a * b) = (g_c r * a) * b := (mul_assoc _ _ _).symm
          _ = g_d r * b := by rw [← ha]
          _ = g_c r := hb.symm
          _ = g_c r * 1 := (mul_one _).symm
      exact mul_left_cancel₀ hgc_ne h1
    exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, by rw [ha, mul_comm]⟩
  -- Step C: Extract flat chart projections and divisibility transfer.
  obtain ⟨u_c, hu_c_flat, hu_c_comm, hu_c_lift⟩ := localSubdivisionChart_flat_proj hK f M_c
  obtain ⟨u_d, hu_d_flat, hu_d_comm, hu_d_lift⟩ := localSubdivisionChart_flat_proj hK f M_d
  have hdvd_transfer :
      ∀ (z : W₁.left) (hz : f.left z = p_d)
        (σ_c : Φ_c.cones) (y_c : Φ_c.affineToricChart σ_c)
        (hy_c : Φ_c.affineToricChartι σ_c y_c = u_c ⟨z, show f.left z ∈ M_c.η.chart.V from hz ▸ _hpd_in⟩)
        (σ_d : Φ_d.cones) (y_d : Φ_d.affineToricChart σ_d)
        (hy_d : Φ_d.affineToricChartι σ_d y_d = u_d ⟨z, show f.left z ∈ M_d.η.chart.V from hz ▸ M_d.η.chart.p_mem_V⟩)
        (m : (K.rays d → ℤ) →+ ℤ)
        (m_c_pos m_c_neg : TauCeti.Toric.dualSemigroup Φ_c.lattice σ_c.val)
        (hm_c_pos : m_c_pos.val = ∑ r : K.rays d, (m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays c)).coord ⟨r.1, h r.2⟩).toAddMonoidHom)
        (hm_c_neg : m_c_neg.val = ∑ r : K.rays d, (-m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays c)).coord ⟨r.1, h r.2⟩).toAddMonoidHom)
        (m_d_pos m_d_neg : TauCeti.Toric.dualSemigroup Φ_d.lattice σ_d.val)
        (hm_d_pos : m_d_pos.val = ∑ r : K.rays d, (m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays d)).coord r).toAddMonoidHom)
        (hm_d_neg : m_d_neg.val = ∑ r : K.rays d, (-m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays d)).coord r).toAddMonoidHom),
        haveI := y_c.isPrime
        haveI := y_d.isPrime
        (algebraMap (TauCeti.Toric.affineCoordinateRing Φ_c.lattice σ_c.val)
            (Localization.AtPrime y_c.asIdeal) (MonoidAlgebra.single (ofAdd m_c_neg) 1) ∣
          algebraMap (TauCeti.Toric.affineCoordinateRing Φ_c.lattice σ_c.val)
            (Localization.AtPrime y_c.asIdeal) (MonoidAlgebra.single (ofAdd m_c_pos) 1)) ↔
        (algebraMap (TauCeti.Toric.affineCoordinateRing Φ_d.lattice σ_d.val)
            (Localization.AtPrime y_d.asIdeal) (MonoidAlgebra.single (ofAdd m_d_neg) 1) ∣
          algebraMap (TauCeti.Toric.affineCoordinateRing Φ_d.lattice σ_d.val)
            (Localization.AtPrime y_d.asIdeal) (MonoidAlgebra.single (ofAdd m_d_pos) 1)) := by
    intro z hz σ_c y_c hy_c σ_d y_d hy_d m m_c_pos m_c_neg hm_c_pos hm_c_neg m_d_pos m_d_neg hm_d_pos hm_d_neg
    have hdvd_c := localSubdivisionChart_dvd_iff_stalk hK f M_c _hpd_in h u_c hu_c_flat hu_c_comm
      z hz σ_c y_c hy_c m m_c_pos m_c_neg hm_c_pos hm_c_neg
    have hdvd_d := localSubdivisionChart_dvd_iff_stalk hK f M_d M_d.η.chart.p_mem_V Set.Subset.rfl u_d
      hu_d_flat hu_d_comm z hz σ_d y_d hy_d m m_d_pos m_d_neg hm_d_pos hm_d_neg
    dsimp only at hdvd_c hdvd_d
    refine hdvd_c.trans (Iff.trans ?_ hdvd_d.symm)
    obtain ⟨u, hu⟩ := Classical.axiomOfChoice hassoc
    let hfz : W₂.left.presheaf.stalk p_d ⟶ W₁.left.presheaf.stalk z :=
      (W₂.left.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom ≫ f.left.stalkMap z
    have hprod_eq : ∀ exp : K.rays d → ℕ,
        (∏ r : K.rays d, (hfz.hom (g_d r)) ^ exp r) =
        (∏ r : K.rays d, (hfz.hom (u r : W₂.left.presheaf.stalk p_d)) ^ exp r) *
        (∏ r : K.rays d, (hfz.hom (g_c r)) ^ exp r) := fun exp => by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro r _
      rw [hu r, map_mul, mul_pow]
    have hunit : ∀ exp : K.rays d → ℕ,
        IsUnit (∏ r : K.rays d, (hfz.hom (u r : W₂.left.presheaf.stalk p_d)) ^ exp r) := fun exp =>
      IsUnit.prod_univ_iff.mpr fun r => ((u r).isUnit.map hfz.hom).pow (exp r)
    change ((∏ r : K.rays d, (hfz.hom (g_c r)) ^ (-m (Pi.single r 1)).toNat) ∣
        (∏ r : K.rays d, (hfz.hom (g_c r)) ^ (m (Pi.single r 1)).toNat)) ↔
      ((∏ r : K.rays d, (hfz.hom (g_d r)) ^ (-m (Pi.single r 1)).toNat) ∣
        (∏ r : K.rays d, (hfz.hom (g_d r)) ^ (m (Pi.single r 1)).toNat))
    rw [hprod_eq (fun r => (-m (Pi.single r 1)).toNat), hprod_eq (fun r => (m (Pi.single r 1)).toNat)]
    exact ((hunit _).dvd_mul_left).symm.trans ((hunit _).mul_left_dvd).symm
  -- Helper: membership of `MvPolynomial.X r` in `((AffineSpace.SpecIso ι ℂ).hom q).asIdeal` iff
  -- `q ∈ (𝔸(ι; 𝐒)).zeroLocus {AffineSpace.coord 𝐒 r}`.
  have hX_mem_specIso_iff : ∀ {ι : Type} (q : 𝔸(ι; 𝐒)) (r : ι),
      MvPolynomial.X r ∈ ((AffineSpace.SpecIso ι (CommRingCat.of ℂ)).hom q).asIdeal ↔
        q ∈ (𝔸(ι; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
    intro ι q r
    let P := (AffineSpace.SpecIso ι (CommRingCat.of ℂ)).hom q
    have hinvP : (AffineSpace.SpecIso ι (CommRingCat.of ℂ)).inv P = q := by
      show ((AffineSpace.SpecIso ι (CommRingCat.of ℂ)).hom ≫
        (AffineSpace.SpecIso ι (CommRingCat.of ℂ)).inv) q = q
      simp
    have h1 : MvPolynomial.X r ∈ P.asIdeal ↔
        P ∉ (Spec (CommRingCat.of (MvPolynomial ι ℂ))).basicOpen
          ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι ℂ))).inv (MvPolynomial.X r)) := by
      rw [mem_basicOpen_spec_ΓSpecIso_inv_iff, not_not]
    have hcoord : (AffineSpace.SpecIso ι (CommRingCat.of ℂ)).inv.appTop (AffineSpace.coord 𝐒 r) =
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι ℂ))).inv (MvPolynomial.X r) :=
      AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of ℂ) r
    rw [h1, ← hcoord, Scheme.mem_zeroLocus_iff]
    simp only [Set.mem_singleton_iff, forall_eq, not_iff_not]
    rw [← hinvP,
      Scheme.mem_basicOpen (Spec (CommRingCat.of (MvPolynomial ι ℂ))) _ P trivial,
      Scheme.mem_basicOpen (𝔸(ι; 𝐒)) _ ((AffineSpace.SpecIso ι (CommRingCat.of ℂ)).inv P) trivial]
    have hg : (Spec (CommRingCat.of (MvPolynomial ι ℂ))).presheaf.germ ⊤ P trivial
          ((AffineSpace.SpecIso ι (CommRingCat.of ℂ)).inv.appTop (AffineSpace.coord 𝐒 r)) =
        ((AffineSpace.SpecIso ι (CommRingCat.of ℂ)).inv.stalkMap P).hom
          ((𝔸(ι; 𝐒)).presheaf.germ ⊤ ((AffineSpace.SpecIso ι (CommRingCat.of ℂ)).inv P) trivial
            (AffineSpace.coord 𝐒 r)) :=
      (Scheme.Hom.germ_stalkMap_apply (AffineSpace.SpecIso ι (CommRingCat.of ℂ)).inv ⊤ P trivial
        (AffineSpace.coord 𝐒 r)).symm
    rw [hg]
    exact isUnit_map_iff ((AffineSpace.SpecIso ι (CommRingCat.of ℂ)).inv.stalkMap P).hom _
  -- Helper: building the positive/negative coordinate monomials in `dualSemigroup`.
  have hcoord_dual_c : ∀ (σ_c : Φ_c.cones) (r : K.rays c),
      ((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom ∈
        TauCeti.Toric.dualSemigroup Φ_c.lattice σ_c.val := by
    intro σ_c r
    rw [TauCeti.Toric.mem_dualSemigroup]
    intro v hv
    have hvpos : 0 ≤ v r :=
      (PointedCone.mem_positive ℝ (K.rays c → ℝ)).mp (hΦ_c_pos σ_c.val σ_c.2 hv) r
    have hsum_v : v = ∑ s : K.rays c, v s • K.cellLattice c (Pi.single s 1) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum_v, map_sum, Finset.sum_eq_single r]
    · rw [map_smul, Φ_c.lattice.realCharacter_apply]; simpa [Pi.basisFun_repr] using hvpos
    · intro s _ hs; rw [map_smul, Φ_c.lattice.realCharacter_apply]
      simp [Pi.basisFun_repr, hs.symm]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  have hcoord_dual_d : ∀ (σ_d : Φ_d.cones) (r : K.rays d),
      ((Pi.basisFun ℤ (K.rays d)).coord r).toAddMonoidHom ∈
        TauCeti.Toric.dualSemigroup Φ_d.lattice σ_d.val := by
    intro σ_d r
    rw [TauCeti.Toric.mem_dualSemigroup]
    intro v hv
    have hvmem : v ∈ PointedCone.positive ℝ (K.rays d → ℝ) := by
      have hm := Φ_d.subset_support σ_d.2 hv
      rwa [hΦ_d_supp, SetLike.mem_coe] at hm
    have hvpos : 0 ≤ v r := (PointedCone.mem_positive ℝ (K.rays d → ℝ)).mp hvmem r
    have hsum_v : v = ∑ s : K.rays d, v s • K.cellLattice d (Pi.single s 1) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum_v, map_sum, Finset.sum_eq_single r]
    · rw [map_smul, Φ_d.lattice.realCharacter_apply]; simpa [Pi.basisFun_repr] using hvpos
    · intro s _ hs; rw [map_smul, Φ_d.lattice.realCharacter_apply]
      simp [Pi.basisFun_repr, hs.symm]
    · intro hr; exact absurd (Finset.mem_univ _) hr
  -- Step D: Prove `Φ_res.IsSubdivision Φ_d`.
  have hsub_res_d : Φ_res.IsSubdivision Φ_d := by
    refine ⟨?_, hΦ_res_supp.trans hΦ_d_supp.symm⟩
    intro σ₀ hσ₀
    let above : Set (PointedCone ℝ (K.rays d → ℝ)) := {τ | τ ∈ Φ_res.cones ∧ σ₀ ≤ τ}
    obtain ⟨σ, hσ_max⟩ := (Φ_res.finite_cones.subset fun _ (hτ : _ ∈ above) => hτ.1).exists_maximal
      ⟨σ₀, hσ₀, le_rfl⟩
    have hσ_max_all : Maximal (· ∈ Φ_res.cones) σ :=
      ⟨hσ_max.1.1, fun τ hτ hle => hσ_max.2 ⟨hτ, hσ_max.1.2.trans hle⟩ hle⟩
    obtain ⟨σ_tilde, hσ_tildeS, hσ_tilde_eq⟩ := hσ_max.1.1
    dsimp only at hσ_tilde_eq
    let P₀_pt : Spec (CommRingCat.of (MvPolynomial (K.rays c) ℂ)) :=
      (AffineSpace.SpecIso (K.rays c) (CommRingCat.of ℂ)).hom (φ_c p_dc)
    have : P₀_pt.asIdeal.IsPrime := P₀_pt.isPrime
    have hP₀_in : ∀ r : K.rays c, r.1 ∈ K.rays d → MvPolynomial.X r ∈ P₀_pt.asIdeal := by
      intro r hr
      rw [hX_mem_specIso_iff]
      exact (M_c.coord_iff r p_dc).mpr
        ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d _hpd_mem r.1).mp hr)
    have hP₀_out : ∀ r : K.rays c, r.1 ∉ K.rays d → MvPolynomial.X r ∉ P₀_pt.asIdeal := by
      intro r hr
      rw [hX_mem_specIso_iff]
      change (M_c.e.hom ≫ fst _ _).left (M_c.η.chart.eta p_dc) ∉ _
      rw [M_c.coord_iff r p_dc]
      intro hcomp
      exact hr ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d _hpd_mem r.1).mpr hcomp)
    have hσ_orth : ∀ m : (K.rays c → ℤ) →+ ℤ,
        m ∈ TauCeti.Toric.dualSemigroup Φ_c.lattice σ_tilde →
        -m ∈ TauCeti.Toric.dualSemigroup Φ_c.lattice σ_tilde →
        ∀ r : K.rays c, r.1 ∈ K.rays d → m (Pi.single r 1) = 0 := by
      intro m hm hneg r hr
      let m_d : (K.rays d → ℤ) →+ ℤ := m.comp ι_dℤ
      have hm_d : m_d ∈ TauCeti.Toric.dualSemigroup Φ_res.lattice σ := by
        rw [TauCeti.Toric.mem_dualSemigroup]
        intro w hw
        have hιw : ι_d w ∈ σ_tilde := by
          rw [← hmap_ιπ σ_tilde hσ_tildeS, hσ_tilde_eq]
          exact PointedCone.mem_map.mpr ⟨w, hw, rfl⟩
        have h1 := (TauCeti.Toric.mem_dualSemigroup Φ_c.lattice m).1 hm hιw
        rwa [Φ_res.lattice.realCharacter_comp Φ_c.lattice ι_dℤ ι_d hι_lat]
      have hneg_d : -m_d ∈ TauCeti.Toric.dualSemigroup Φ_res.lattice σ := by
        rw [TauCeti.Toric.mem_dualSemigroup]
        intro w hw
        have hιw : ι_d w ∈ σ_tilde := by
          rw [← hmap_ιπ σ_tilde hσ_tildeS, hσ_tilde_eq]
          exact PointedCone.mem_map.mpr ⟨w, hw, rfl⟩
        have h1 := (TauCeti.Toric.mem_dualSemigroup Φ_c.lattice (-m)).1 hneg hιw
        have : -m_d = (-m).comp ι_dℤ := by ext x; simp [m_d]
        rw [this, Φ_res.lattice.realCharacter_comp Φ_c.lattice ι_dℤ ι_d hι_lat]
        exact h1
      have hm_d0 : m_d = 0 := maximal_cone_dual_orth_eq_zero Φ_res hΦ_res_supp hσ_max_all m_d hm_d hneg_d
      have h1 := DFunLike.congr_fun hm_d0 (Pi.single ⟨r.1, hr⟩ 1)
      have hι_single : ι_dℤ (Pi.single ⟨r.1, hr⟩ 1) = Pi.single r 1 := by
        ext s
        by_cases hs : s.1 ∈ K.rays d
        · by_cases hsr : s = r
          · subst hsr; simp [ι_dℤ, hr]
          · have : (⟨s.1, hs⟩ : K.rays d) ≠ ⟨r.1, hr⟩ :=
              fun heq => hsr (Subtype.ext (congrArg (fun x : K.rays d => x.1) heq))
            simp [ι_dℤ, hs, this, hsr]
        · have hsr : s ≠ r := fun heq => hs (heq ▸ hr)
          simp [ι_dℤ, hs, hsr]
      simpa [m_d, hι_single] using h1
    obtain ⟨Q, hQ_over, hQ_dvd⟩ := exists_prime_over_and_dvd_iff Φ_c.lattice
      (hΦ_c_pos σ_tilde hσ_tildeS.1) {r : K.rays c | r.1 ∈ K.rays d} hσ_tildeS.2 hσ_orth
      P₀_pt.asIdeal hP₀_in hP₀_out
    have : Q.asIdeal.IsPrime := Q.isPrime
    let y_c_pt : Φ_c.algebraicRealization := Φ_c.affineToricChartι ⟨σ_tilde, hσ_tildeS.1⟩ Q
    have hy_c_img : (M_c.isSubdivision.toFanHom.algebraicMap ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice).hom)
        y_c_pt = φ_c p_dc := by
      have hinj := (ConcreteCategory.bijective_of_isIso
        (AffineSpace.SpecIso (K.rays c) (CommRingCat.of ℂ)).hom.base).1
      apply hinj
      change _ = P₀_pt
      apply PrimeSpectrum.ext
      rw [← hQ_over]
      have hmaps_real : Set.MapsTo M_c.isSubdivision.toFanHom.realMap (σ_tilde : Set _)
          ((TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice).val : Set _) := by
        intro v hv
        simp only [TauCeti.Toric.Fan.IsSubdivision.toFanHom_realMap, LinearMap.id_apply]
        change v ∈ TauCeti.Toric.projectiveSpaceCone (Pi.basisFun ℤ (K.rays c)) (K.cellLattice c) {none}ᶜ
        rw [TauCeti.Toric.projectiveSpaceCone_compl_none, hull_range_basisFun_eq_positive]
        exact hΦ_c_pos σ_tilde hσ_tildeS.1 hv
      have hmaps_id : Set.MapsTo (LinearMap.id (R := ℝ) (M := K.rays c → ℝ)) (σ_tilde : Set _)
          ((TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice).val : Set _) := by
        intro v hv
        change v ∈ TauCeti.Toric.projectiveSpaceCone (Pi.basisFun ℤ (K.rays c)) (K.cellLattice c) {none}ᶜ
        rw [TauCeti.Toric.projectiveSpaceCone_compl_none, hull_range_basisFun_eq_positive]
        exact hΦ_c_pos σ_tilde hσ_tildeS.1 hv
      have hring_eq : TauCeti.Toric.affineCoordinateRingMap Φ_c.lattice Φ_c.lattice
          M_c.isSubdivision.toFanHom.latticeMap M_c.isSubdivision.toFanHom.realMap
          M_c.isSubdivision.toFanHom.map_lattice hmaps_real =
          TauCeti.Toric.affineCoordinateRingMap Φ_c.lattice Φ_c.lattice
          (AddMonoidHom.id (K.rays c → ℤ)) (LinearMap.id (R := ℝ) (M := K.rays c → ℝ))
          (fun _ => rfl) hmaps_id := by
        apply MonoidAlgebra.algHom_ext
        · intro m
          rw [← ofAdd_toAdd m, TauCeti.Toric.affineCoordinateRingMap_single,
            TauCeti.Toric.affineCoordinateRingMap_single]
          congr 2; apply Subtype.ext
          rw [TauCeti.Toric.coe_dualSemigroupMap, TauCeti.Toric.Fan.IsSubdivision.toFanHom_latticeMap,
            AddMonoidHom.comp_id, TauCeti.Toric.coe_dualSemigroupMap_id]
        · exact Subsingleton.elim _ _
      have hchart_comp := TauCeti.Toric.FanHom.affineToricChartι_comp_algebraicMap_of_mapsTo
        M_c.isSubdivision.toFanHom ⟨σ_tilde, hσ_tildeS.1⟩
        (TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice) hmaps_real
      have hmap_eq : Φ_c.affineToricChartι ⟨σ_tilde, hσ_tildeS.1⟩ ≫
          (M_c.isSubdivision.toFanHom.algebraicMap ≫
            (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice).hom) ≫
          (AffineSpace.SpecIso (K.rays c) (CommRingCat.of ℂ)).hom =
          Spec.map (CommRingCat.ofHom
            ((TauCeti.Toric.affineCoordinateRingMap Φ_c.lattice Φ_c.lattice
              (AddMonoidHom.id (K.rays c → ℤ)) (LinearMap.id (R := ℝ) (M := K.rays c → ℝ))
              (fun _ => rfl) hmaps_id).comp
              (TauCeti.Toric.Fan.affineSpaceCoordinateRingEquiv (Pi.basisFun ℤ (K.rays c))
                Φ_c.lattice).symm.toAlgHom).toRingHom) := by
        rw [← Category.assoc, ← Category.assoc, hchart_comp, Category.assoc, Category.assoc,
          TauCeti.Toric.Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom_assoc,
          Iso.inv_hom_id, Category.comp_id, TauCeti.Toric.affineToricSchemeMap_def,
          hring_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl
      have hpt := congrArg (fun m => m.base Q) hmap_eq
      exact congrArg PrimeSpectrum.asIdeal hpt
    obtain ⟨zV, hzV_f, hzV_u⟩ := hu_c_lift p_dc y_c_pt hy_c_img
    let z : W₁.left := zV.1
    have hz : f.left z = p_d :=
      ((congrArg (fun m => m.base zV) (morphismRestrict_ι f.left M_c.η.chart.V)).symm).trans
        (congrArg Subtype.val hzV_f)
    obtain ⟨τ, y_d, hy_d⟩ := Φ_d.exists_affineToricChartι_apply_eq
      (u_d ⟨z, show f.left z ∈ M_d.η.chart.V from hz ▸ M_d.η.chart.p_mem_V⟩)
    have : y_d.asIdeal.IsPrime := y_d.isPrime
    have hdual : TauCeti.Toric.dualSemigroup Φ_d.lattice τ.val ≤
        TauCeti.Toric.dualSemigroup Φ_res.lattice σ := by
      intro m hmτ
      let m_c_pos : TauCeti.Toric.dualSemigroup Φ_c.lattice σ_tilde :=
        ⟨∑ r : K.rays d, (m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays c)).coord ⟨r.1, h r.2⟩).toAddMonoidHom,
          AddSubmonoid.sum_mem _ fun r _ => AddSubmonoid.nsmul_mem _ (hcoord_dual_c ⟨σ_tilde, hσ_tildeS.1⟩ ⟨r.1, h r.2⟩) _⟩
      let m_c_neg : TauCeti.Toric.dualSemigroup Φ_c.lattice σ_tilde :=
        ⟨∑ r : K.rays d, (-m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays c)).coord ⟨r.1, h r.2⟩).toAddMonoidHom,
          AddSubmonoid.sum_mem _ fun r _ => AddSubmonoid.nsmul_mem _ (hcoord_dual_c ⟨σ_tilde, hσ_tildeS.1⟩ ⟨r.1, h r.2⟩) _⟩
      let m_d_pos : TauCeti.Toric.dualSemigroup Φ_d.lattice τ.val :=
        ⟨∑ r : K.rays d, (m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays d)).coord r).toAddMonoidHom,
          AddSubmonoid.sum_mem _ fun r _ => AddSubmonoid.nsmul_mem _ (hcoord_dual_d τ r) _⟩
      let m_d_neg : TauCeti.Toric.dualSemigroup Φ_d.lattice τ.val :=
        ⟨∑ r : K.rays d, (-m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays d)).coord r).toAddMonoidHom,
          AddSubmonoid.sum_mem _ fun r _ => AddSubmonoid.nsmul_mem _ (hcoord_dual_d τ r) _⟩
      have hm_split : m_d_pos.val = m_d_neg.val + m := by
        apply AddMonoidHom.ext
        intro n
        have hn : n = ∑ r : K.rays d, n r • Pi.single r (1 : ℤ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hn, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [map_zsmul, map_zsmul]
        simp only [AddMonoidHom.add_apply, m_d_pos, m_d_neg,
          AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, zsmul_eq_mul, nsmul_eq_mul]
        rw [Finset.sum_eq_single r, Finset.sum_eq_single r]
        · simp only [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
            Pi.basisFun_repr, Pi.single_eq_same, mul_one]
          have hsplit : ((m (Pi.single r 1)).toNat : ℤ) =
              ((-m (Pi.single r 1)).toNat : ℤ) + m (Pi.single r 1) := by omega
          rw [hsplit]
        · intro s _ hs; simp [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
            Pi.basisFun_repr, hs.symm]
        · intro hr; exact absurd (Finset.mem_univ _) hr
        · intro s _ hs; simp [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
            Pi.basisFun_repr, hs.symm]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      have hdvd_d : algebraMap (TauCeti.Toric.affineCoordinateRing Φ_d.lattice τ.val)
            (Localization.AtPrime y_d.asIdeal) (MonoidAlgebra.single (ofAdd m_d_neg) 1) ∣
          algebraMap (TauCeti.Toric.affineCoordinateRing Φ_d.lattice τ.val)
            (Localization.AtPrime y_d.asIdeal) (MonoidAlgebra.single (ofAdd m_d_pos) 1) := by
        refine ⟨algebraMap _ _ (MonoidAlgebra.single
          (ofAdd (⟨m, hmτ⟩ : TauCeti.Toric.dualSemigroup Φ_d.lattice τ.val)) (1 : ℂ)), ?_⟩
        rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
        congr 3
        exact Subtype.ext hm_split
      have hdvd_c := (hdvd_transfer z hz ⟨σ_tilde, hσ_tildeS.1⟩
        (Q : Φ_c.affineToricChart ⟨σ_tilde, hσ_tildeS.1⟩) hzV_u.symm τ y_d hy_d m
        m_c_pos m_c_neg rfl rfl m_d_pos m_d_neg rfl rfl).mpr hdvd_d
      have hmem_σ := hQ_dvd m_c_pos m_c_neg hdvd_c
      rw [TauCeti.Toric.mem_dualSemigroup]
      intro w hw
      have hιw : ι_d w ∈ σ_tilde := by
        rw [← hmap_ιπ σ_tilde hσ_tildeS, hσ_tilde_eq]
        exact PointedCone.mem_map.mpr ⟨w, hw, rfl⟩
      have h1 := (TauCeti.Toric.mem_dualSemigroup Φ_c.lattice _).1 hmem_σ hιw
      have hmatch : (m_c_pos.val - m_c_neg.val).comp ι_dℤ = m := by
        apply AddMonoidHom.ext
        intro n
        have hn : n = ∑ r : K.rays d, n r • Pi.single r (1 : ℤ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hn, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [map_zsmul, map_zsmul]
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, m_c_pos, m_c_neg,
          AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, zsmul_eq_mul, nsmul_eq_mul]
        have hι_single : ι_dℤ (Pi.single r 1) = Pi.single ⟨r.1, h r.2⟩ 1 := by
          ext s
          by_cases hs : s.1 ∈ K.rays d
          · by_cases hsr : s = ⟨r.1, h r.2⟩
            · subst hsr; simp [ι_dℤ, r.2]
            · have : (⟨s.1, hs⟩ : K.rays d) ≠ r :=
                fun heq => hsr (Subtype.ext (congrArg (fun x : K.rays d => x.1) heq))
              simp [ι_dℤ, hs, this, hsr]
          · have hsr : s ≠ ⟨r.1, h r.2⟩ := fun heq => hs (heq ▸ r.2)
            simp [ι_dℤ, hs, hsr]
        rw [hι_single, Finset.sum_eq_single r, Finset.sum_eq_single r]
        · simp only [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
            Pi.basisFun_repr, Pi.single_eq_same, mul_one]
          have hsplit : ((m (Pi.single r 1)).toNat : ℤ) - ((-m (Pi.single r 1)).toNat : ℤ) =
              m (Pi.single r 1) := by omega
          rw [hsplit]
        · intro s _ hs
          have hne : (⟨r.1, h r.2⟩ : K.rays c) ≠ ⟨s.1, h s.2⟩ :=
            fun heq => hs (Subtype.ext (congrArg (Subtype.val : K.rays c → _) heq.symm))
          simp [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply, Pi.basisFun_repr, hne]
        · intro hr; exact absurd (Finset.mem_univ _) hr
        · intro s _ hs
          have hne : (⟨r.1, h r.2⟩ : K.rays c) ≠ ⟨s.1, h s.2⟩ :=
            fun heq => hs (Subtype.ext (congrArg (Subtype.val : K.rays c → _) heq.symm))
          simp [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply, Pi.basisFun_repr, hne]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      rw [← hmatch, Φ_res.lattice.realCharacter_comp Φ_c.lattice ι_dℤ ι_d hι_lat]
      exact h1
    have hσ_le_τ : σ ≤ τ.val :=
      cone_le_of_dualSemigroup_le Φ_d.lattice
        (Φ_res.isToricCone hσ_max.1.1).rational (Φ_d.isToricCone τ.2).rational hdual
    exact ⟨τ.val, τ.2, hσ_max.1.2.trans hσ_le_τ⟩
  -- Step E: Prove `Φ_d.IsSubdivision Φ_res`.
  have hsub_d_res : Φ_d.IsSubdivision Φ_res := by
    refine ⟨?_, hΦ_d_supp.trans hΦ_res_supp.symm⟩
    intro τ₀ hτ₀
    let above : Set (PointedCone ℝ (K.rays d → ℝ)) := {τ | τ ∈ Φ_d.cones ∧ τ₀ ≤ τ}
    obtain ⟨τ, hτ_max⟩ := (Φ_d.finite_cones.subset fun _ (hτ : _ ∈ above) => hτ.1).exists_maximal
      ⟨τ₀, hτ₀, le_rfl⟩
    have hτ_max_all : Maximal (· ∈ Φ_d.cones) τ :=
      ⟨hτ_max.1.1, fun τ' hτ' hle => hτ_max.2 ⟨hτ', hτ_max.1.2.trans hle⟩ hle⟩
    let P₀_d : Spec (CommRingCat.of (MvPolynomial (K.rays d) ℂ)) :=
      (AffineSpace.SpecIso (K.rays d) (CommRingCat.of ℂ)).hom (φ_d p_dd)
    have : P₀_d.asIdeal.IsPrime := P₀_d.isPrime
    have hP₀_d_in : ∀ r : K.rays d, r ∈ (Set.univ : Set (K.rays d)) → MvPolynomial.X r ∈ P₀_d.asIdeal := by
      intro r _
      rw [hX_mem_specIso_iff]
      exact (M_d.coord_iff r p_dd).mpr
        ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d _hpd_mem r.1).mp r.2)
    obtain ⟨Q_d, hQ_d_over, hQ_d_dvd⟩ := exists_prime_over_and_dvd_iff Φ_d.lattice
      (fun v hv => by have hm := Φ_d.subset_support hτ_max.1.1 hv; rwa [hΦ_d_supp, SetLike.mem_coe] at hm)
      Set.univ (fun _ _ _ h => (h trivial).elim)
      (fun m hm hneg j _ => by
        rw [maximal_cone_dual_orth_eq_zero Φ_d hΦ_d_supp hτ_max_all m hm hneg]; simp)
      P₀_d.asIdeal hP₀_d_in (fun _ h => (h trivial).elim)
    have : Q_d.asIdeal.IsPrime := Q_d.isPrime
    let y_d_pt : Φ_d.algebraicRealization := Φ_d.affineToricChartι ⟨τ, hτ_max.1.1⟩ Q_d
    have hy_d_img : (M_d.isSubdivision.toFanHom.algebraicMap ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays d)) Φ_d.lattice).hom)
        y_d_pt = φ_d p_dd := by
      have hinj := (ConcreteCategory.bijective_of_isIso
        (AffineSpace.SpecIso (K.rays d) (CommRingCat.of ℂ)).hom.base).1
      apply hinj
      change _ = P₀_d
      apply PrimeSpectrum.ext
      rw [← hQ_d_over]
      have hmaps_real : Set.MapsTo M_d.isSubdivision.toFanHom.realMap (τ : Set _)
          ((TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays d)) Φ_d.lattice).val : Set _) := by
        intro v hv
        simp only [TauCeti.Toric.Fan.IsSubdivision.toFanHom_realMap, LinearMap.id_apply]
        change v ∈ TauCeti.Toric.projectiveSpaceCone (Pi.basisFun ℤ (K.rays d)) (K.cellLattice d) {none}ᶜ
        rw [TauCeti.Toric.projectiveSpaceCone_compl_none, hull_range_basisFun_eq_positive]
        have hm := Φ_d.subset_support hτ_max.1.1 hv
        rwa [hΦ_d_supp, SetLike.mem_coe] at hm
      have hmaps_id : Set.MapsTo (LinearMap.id (R := ℝ) (M := K.rays d → ℝ)) (τ : Set _)
          ((TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays d)) Φ_d.lattice).val : Set _) := by
        intro v hv
        change v ∈ TauCeti.Toric.projectiveSpaceCone (Pi.basisFun ℤ (K.rays d)) (K.cellLattice d) {none}ᶜ
        rw [TauCeti.Toric.projectiveSpaceCone_compl_none, hull_range_basisFun_eq_positive]
        have hm := Φ_d.subset_support hτ_max.1.1 hv
        rwa [hΦ_d_supp, SetLike.mem_coe] at hm
      have hring_eq : TauCeti.Toric.affineCoordinateRingMap Φ_d.lattice Φ_d.lattice
          M_d.isSubdivision.toFanHom.latticeMap M_d.isSubdivision.toFanHom.realMap
          M_d.isSubdivision.toFanHom.map_lattice hmaps_real =
          TauCeti.Toric.affineCoordinateRingMap Φ_d.lattice Φ_d.lattice
          (AddMonoidHom.id (K.rays d → ℤ)) (LinearMap.id (R := ℝ) (M := K.rays d → ℝ))
          (fun _ => rfl) hmaps_id := by
        apply MonoidAlgebra.algHom_ext
        · intro m
          rw [← ofAdd_toAdd m, TauCeti.Toric.affineCoordinateRingMap_single,
            TauCeti.Toric.affineCoordinateRingMap_single]
          congr 2; apply Subtype.ext
          rw [TauCeti.Toric.coe_dualSemigroupMap, TauCeti.Toric.Fan.IsSubdivision.toFanHom_latticeMap,
            AddMonoidHom.comp_id, TauCeti.Toric.coe_dualSemigroupMap_id]
        · exact Subsingleton.elim _ _
      have hchart_comp := TauCeti.Toric.FanHom.affineToricChartι_comp_algebraicMap_of_mapsTo
        M_d.isSubdivision.toFanHom ⟨τ, hτ_max.1.1⟩
        (TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays d)) Φ_d.lattice) hmaps_real
      have hmap_eq : Φ_d.affineToricChartι ⟨τ, hτ_max.1.1⟩ ≫
          (M_d.isSubdivision.toFanHom.algebraicMap ≫
            (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays d)) Φ_d.lattice).hom) ≫
          (AffineSpace.SpecIso (K.rays d) (CommRingCat.of ℂ)).hom =
          Spec.map (CommRingCat.ofHom
            ((TauCeti.Toric.affineCoordinateRingMap Φ_d.lattice Φ_d.lattice
              (AddMonoidHom.id (K.rays d → ℤ)) (LinearMap.id (R := ℝ) (M := K.rays d → ℝ))
              (fun _ => rfl) hmaps_id).comp
              (TauCeti.Toric.Fan.affineSpaceCoordinateRingEquiv (Pi.basisFun ℤ (K.rays d))
                Φ_d.lattice).symm.toAlgHom).toRingHom) := by
        rw [← Category.assoc, ← Category.assoc, hchart_comp, Category.assoc, Category.assoc,
          TauCeti.Toric.Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom_assoc,
          Iso.inv_hom_id, Category.comp_id, TauCeti.Toric.affineToricSchemeMap_def,
          hring_eq, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rfl
      have hpt := congrArg (fun m => m.base Q_d) hmap_eq
      exact congrArg PrimeSpectrum.asIdeal hpt
    obtain ⟨zV, hzV_f, hzV_u⟩ := hu_d_lift p_dd y_d_pt hy_d_img
    let z : W₁.left := zV.1
    have hz : f.left z = p_d :=
      ((congrArg (fun m => m.base zV) (morphismRestrict_ι f.left M_d.η.chart.V)).symm).trans
        (congrArg Subtype.val hzV_f)
    obtain ⟨σ₁, y₁, hy₁⟩ := Φ_c.exists_affineToricChartι_apply_eq
      (u_c ⟨z, show f.left z ∈ M_c.η.chart.V from hz ▸ _hpd_in⟩)
    let m₀ : TauCeti.Toric.dualSemigroup Φ_c.lattice σ₁.val :=
      ⟨∑ r : K.rays c, if r.1 ∉ K.rays d then ((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom else 0,
        AddSubmonoid.sum_mem _ fun r _ => by
          by_cases hr : r.1 ∉ K.rays d
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]; exact hcoord_dual_c σ₁ r
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]; exact AddSubmonoid.zero_mem _⟩
    have hface₀ : (σ₁.val ⊓ PointedCone.ofSubmodule (LinearMap.ker (Φ_c.lattice.realCharacter m₀.val))).IsFaceOf σ₁.val :=
      PointedCone.isFaceOf_inf_ker ((TauCeti.Toric.mem_dualSemigroup Φ_c.lattice m₀.val).1 m₀.2)
    let σ₀ : Φ_c.cones := ⟨_, Φ_c.mem_of_isFaceOf σ₁.2 hface₀⟩
    have hσ₀_S : σ₀.val ∈ S_cones := ⟨σ₀.2, fun v hv =>
      ((hFd_mem v).mp ⟨hΦ_c_pos σ₁.val σ₁.2 hv.1, hv.2⟩).2⟩
    have hy₁_in_range : y₁ ∈ Set.range (TauCeti.Toric.faceAffineToricSchemeMap Φ_c.lattice hface₀) := by
      rw [TauCeti.Toric.range_faceAffineToricSchemeMap Φ_c.lattice (Φ_c.isToricCone σ₁.2).fg m₀]
      change MonoidAlgebra.single (ofAdd m₀) (1 : ℂ) ∉ y₁.asIdeal
      let cr : K.rays c → TauCeti.Toric.dualSemigroup Φ_c.lattice σ₁.val := fun r =>
        ⟨((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom, hcoord_dual_c σ₁ r⟩
      have hm₀_eq : m₀ = ∑ r ∈ Finset.univ.filter (fun r : K.rays c => r.1 ∉ K.rays d), cr r := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_filter]
      have hsingle_prod : MonoidAlgebra.single (ofAdd m₀) (1 : ℂ) =
          ∏ r ∈ Finset.univ.filter (fun r : K.rays c => r.1 ∉ K.rays d),
            MonoidAlgebra.single (ofAdd (cr r)) (1 : ℂ) := by
        rw [hm₀_eq]
        have hind : ∀ s : Finset (K.rays c),
            MonoidAlgebra.single (ofAdd (∑ r ∈ s, cr r)) (1 : ℂ) =
            ∏ r ∈ s, MonoidAlgebra.single (ofAdd (cr r)) (1 : ℂ) := by
          intro s
          induction s using Finset.induction with
          | empty => simp [MonoidAlgebra.one_def]
          | insert r s hrs ih =>
            rw [Finset.sum_insert hrs, Finset.prod_insert hrs, ← ih, ofAdd_add,
              MonoidAlgebra.single_mul_single, one_mul]
        exact hind _
      rw [hsingle_prod]
      intro hmem_prod
      obtain ⟨r, hr_filt, hr_mem⟩ := y₁.isPrime.prod_mem_iff.mp hmem_prod
      have hr_not : r.1 ∉ K.rays d := (Finset.mem_filter.mp hr_filt).2
      have hπ_img : (M_c.isSubdivision.toFanHom.algebraicMap ≫
          (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice).hom)
          (Φ_c.affineToricChartι σ₁ y₁) = φ_c p_dc := by
        rw [hy₁]
        have h1 := congrArg (fun m => m.base ⟨z, show f.left z ∈ M_c.η.chart.V from hz ▸ _hpd_in⟩) hu_c_comm
        have hfz : (f.left ∣_ M_c.η.chart.V) ⟨z, show f.left z ∈ M_c.η.chart.V from hz ▸ _hpd_in⟩ = p_dc :=
          Subtype.ext ((congrArg (fun m => m.base ⟨z, show f.left z ∈ M_c.η.chart.V from hz ▸ _hpd_in⟩)
            (morphismRestrict_ι f.left M_c.η.chart.V)).trans hz)
        change (M_c.isSubdivision.toFanHom.algebraicMap ≫
            (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice).hom)
            (u_c ⟨z, show f.left z ∈ M_c.η.chart.V from hz ▸ _hpd_in⟩) =
            φ_c ((f.left ∣_ M_c.η.chart.V) ⟨z, show f.left z ∈ M_c.η.chart.V from hz ▸ _hpd_in⟩) at h1
        rwa [hfz] at h1
      have hnot_zl : φ_c p_dc ∉ (𝔸(K.rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := by
        change (M_c.e.hom ≫ fst _ _).left (M_c.η.chart.eta p_dc) ∉ _
        rw [M_c.coord_iff r p_dc]
        intro hcomp
        exact hr_not ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier d _hpd_mem r.1).mpr hcomp)
      apply hnot_zl
      rw [← hπ_img]
      have hpre := Scheme.preimage_zeroLocus
        (Φ_c.affineToricChartι σ₁ ≫ M_c.isSubdivision.toFanHom.algebraicMap ≫
          (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice).hom)
        (U := ⊤) {AffineSpace.coord 𝐒 r}
      refine (Set.ext_iff.mp hpre y₁).mpr ?_
      rw [Set.image_singleton, Scheme.mem_zeroLocus_iff]
      rintro _ rfl
      have hmaps : Set.MapsTo M_c.isSubdivision.toFanHom.realMap (σ₁.val : Set _)
          ((TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice).val : Set _) := by
        intro v hv
        simp only [TauCeti.Toric.Fan.IsSubdivision.toFanHom_realMap, LinearMap.id_apply]
        rw [SetLike.mem_coe, TauCeti.Toric.projectiveSpaceCone_compl_none,
          hull_range_basisFun_eq_positive]
        exact hΦ_c_pos σ₁.val σ₁.2 hv
      have hchart_comp := TauCeti.Toric.FanHom.affineToricChartι_comp_algebraicMap_of_mapsTo
        M_c.isSubdivision.toFanHom σ₁
        (TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice) hmaps
      have happ : (Φ_c.affineToricChartι σ₁ ≫ M_c.isSubdivision.toFanHom.algebraicMap ≫
            (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice).hom).appTop
          (AffineSpace.coord 𝐒 r) =
          (Scheme.ΓSpecIso _).inv (MonoidAlgebra.single (ofAdd (cr r)) 1) := by
        rw [← Category.assoc, hchart_comp, Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          TauCeti.Toric.Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom_appTop_coord]
        have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
          (CommRingCat.ofHom (TauCeti.Toric.affineCoordinateRingMap Φ_c.lattice Φ_c.lattice
            M_c.isSubdivision.toFanHom.latticeMap M_c.isSubdivision.toFanHom.realMap
            M_c.isSubdivision.toFanHom.map_lattice hmaps).toRingHom))
          (MonoidAlgebra.single (ofAdd ⟨((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom,
            TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace (Pi.basisFun ℤ (K.rays c))
              Φ_c.lattice r (TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c))
                Φ_c.lattice)⟩) 1)
        change (Scheme.ΓSpecIso _).inv
            ((TauCeti.Toric.affineCoordinateRingMap Φ_c.lattice Φ_c.lattice
              M_c.isSubdivision.toFanHom.latticeMap M_c.isSubdivision.toFanHom.realMap
              M_c.isSubdivision.toFanHom.map_lattice hmaps)
              (MonoidAlgebra.single (ofAdd ⟨((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom,
                TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace (Pi.basisFun ℤ (K.rays c))
                  Φ_c.lattice r (TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c))
                    Φ_c.lattice)⟩) 1)) =
          (Spec.map (CommRingCat.ofHom (TauCeti.Toric.affineCoordinateRingMap Φ_c.lattice Φ_c.lattice
            M_c.isSubdivision.toFanHom.latticeMap M_c.isSubdivision.toFanHom.realMap
            M_c.isSubdivision.toFanHom.map_lattice hmaps).toRingHom)).appTop
            ((Scheme.ΓSpecIso _).inv (MonoidAlgebra.single
              (ofAdd ⟨((Pi.basisFun ℤ (K.rays c)).coord r).toAddMonoidHom,
                TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace (Pi.basisFun ℤ (K.rays c))
                  Φ_c.lattice r (TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ (K.rays c))
                    Φ_c.lattice)⟩) 1)) at hnat
        rw [TauCeti.Toric.affineToricSchemeMap_def, ← hnat]
        congr 1
        rw [TauCeti.Toric.affineCoordinateRingMap_single]
        congr 2; apply Subtype.ext
        rw [TauCeti.Toric.coe_dualSemigroupMap, TauCeti.Toric.Fan.IsSubdivision.toFanHom_latticeMap,
          AddMonoidHom.comp_id]
      change y₁ ∉ (Φ_c.affineToricChart σ₁).basicOpen
        ((Φ_c.affineToricChartι σ₁ ≫ M_c.isSubdivision.toFanHom.algebraicMap ≫
          (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ (K.rays c)) Φ_c.lattice).hom).appTop
          (AffineSpace.coord 𝐒 r))
      rw [happ, mem_basicOpen_spec_ΓSpecIso_inv_iff]
      exact not_not.mpr hr_mem
    obtain ⟨y₀, hy₀⟩ := hy₁_in_range
    have : y₀.asIdeal.IsPrime := y₀.isPrime
    have hy₀_img : Φ_c.affineToricChartι σ₀ y₀ =
        u_c ⟨z, show f.left z ∈ M_c.η.chart.V from hz ▸ _hpd_in⟩ := by
      rw [← hy₁, ← hy₀, ← Scheme.Hom.comp_apply]
      exact congrArg (fun m => m.base y₀)
        (TauCeti.Toric.Fan.faceAffineToricSchemeMap_comp_affineToricChartι
          (Φ := Φ_c) (τ := σ₀) (σ := σ₁) hface₀).symm
    let σ_res : PointedCone ℝ (K.rays d → ℝ) := σ₀.val.map π_d
    have hσ_res_mem : σ_res ∈ Φ_res.cones := ⟨σ₀.val, hσ₀_S, rfl⟩
    have hdual : TauCeti.Toric.dualSemigroup Φ_res.lattice σ_res ≤
        TauCeti.Toric.dualSemigroup Φ_d.lattice τ := by
      intro m hmσ
      let m_c : (K.rays c → ℤ) →+ ℤ := m.comp π_dℤ
      have hm_c : m_c ∈ TauCeti.Toric.dualSemigroup Φ_c.lattice σ₀.val := by
        rw [TauCeti.Toric.mem_dualSemigroup]
        intro v hv
        rw [Φ_c.lattice.realCharacter_comp Φ_res.lattice π_dℤ π_d hπ_lat]
        exact (TauCeti.Toric.mem_dualSemigroup Φ_res.lattice m).1 hmσ (PointedCone.mem_map.mpr ⟨v, hv, rfl⟩)
      let m_c_pos : TauCeti.Toric.dualSemigroup Φ_c.lattice σ₀.val :=
        ⟨∑ r : K.rays d, (m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays c)).coord ⟨r.1, h r.2⟩).toAddMonoidHom,
          AddSubmonoid.sum_mem _ fun r _ => AddSubmonoid.nsmul_mem _ (hcoord_dual_c σ₀ ⟨r.1, h r.2⟩) _⟩
      let m_c_neg : TauCeti.Toric.dualSemigroup Φ_c.lattice σ₀.val :=
        ⟨∑ r : K.rays d, (-m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays c)).coord ⟨r.1, h r.2⟩).toAddMonoidHom,
          AddSubmonoid.sum_mem _ fun r _ => AddSubmonoid.nsmul_mem _ (hcoord_dual_c σ₀ ⟨r.1, h r.2⟩) _⟩
      let m_d_pos : TauCeti.Toric.dualSemigroup Φ_d.lattice τ :=
        ⟨∑ r : K.rays d, (m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays d)).coord r).toAddMonoidHom,
          AddSubmonoid.sum_mem _ fun r _ => AddSubmonoid.nsmul_mem _ (hcoord_dual_d ⟨τ, hτ_max.1.1⟩ r) _⟩
      let m_d_neg : TauCeti.Toric.dualSemigroup Φ_d.lattice τ :=
        ⟨∑ r : K.rays d, (-m (Pi.single r 1)).toNat •
            ((Pi.basisFun ℤ (K.rays d)).coord r).toAddMonoidHom,
          AddSubmonoid.sum_mem _ fun r _ => AddSubmonoid.nsmul_mem _ (hcoord_dual_d ⟨τ, hτ_max.1.1⟩ r) _⟩
      have hm_c_split : m_c_pos.val = m_c_neg.val + m_c := by
        apply AddMonoidHom.ext
        intro n
        have hn : n = ∑ s : K.rays c, n s • Pi.single s (1 : ℤ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hn, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro s _
        rw [map_zsmul, map_zsmul]
        simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, m_c_pos, m_c_neg,
          m_c, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, zsmul_eq_mul, nsmul_eq_mul]
        by_cases hs : s.1 ∈ K.rays d
        · let r : K.rays d := ⟨s.1, hs⟩
          have hrs : (⟨r.1, h r.2⟩ : K.rays c) = s := Subtype.ext rfl
          have hπ_single : π_dℤ (Pi.single s 1) = Pi.single r 1 := by
            ext t
            by_cases htr : t = r
            · subst htr; simp [π_dℤ, hrs]
            · have : (⟨t.1, h t.2⟩ : K.rays c) ≠ s := fun heq =>
                htr (Subtype.ext (congrArg (fun x : K.rays c => x.1) heq))
              simp [π_dℤ, htr, this]
          rw [hπ_single, Finset.sum_eq_single r, Finset.sum_eq_single r]
          · simp only [hrs, LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
              Pi.basisFun_repr, Pi.single_eq_same, mul_one]
            have hsplit : ((m (Pi.single r 1)).toNat : ℤ) =
                ((-m (Pi.single r 1)).toNat : ℤ) + m (Pi.single r 1) := by omega
            rw [hsplit]
          · intro t _ htr
            have hne : s ≠ ⟨t.1, h t.2⟩ :=
              fun heq => htr (Subtype.ext (congrArg (Subtype.val : K.rays c → _) heq.symm))
            simp [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply, Pi.basisFun_repr, hne]
          · intro hr; exact absurd (Finset.mem_univ _) hr
          · intro t _ htr
            have hne : s ≠ ⟨t.1, h t.2⟩ :=
              fun heq => htr (Subtype.ext (congrArg (Subtype.val : K.rays c → _) heq.symm))
            simp [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply, Pi.basisFun_repr, hne]
          · intro hr; exact absurd (Finset.mem_univ _) hr
        · have hπ_zero : π_dℤ (Pi.single s 1) = 0 := by
            ext t
            have : (⟨t.1, h t.2⟩ : K.rays c) ≠ s := fun heq => hs (heq ▸ t.2)
            simp [π_dℤ, this]
          rw [hπ_zero, map_zero, add_zero]
          have hsum0 : ∀ e : K.rays d → ℕ,
              (∑ r : K.rays d, (e r : ℤ) * ((Pi.basisFun ℤ (K.rays c)).coord ⟨r.1, h r.2⟩).toAddMonoidHom (Pi.single s 1)) = 0 := by
            intro e
            refine Finset.sum_eq_zero fun r _ => ?_
            have : s ≠ ⟨r.1, h r.2⟩ := fun heq => hs (heq ▸ r.2)
            simp [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply, Pi.basisFun_repr, this]
          rw [hsum0, hsum0]
      have hdvd_c : algebraMap (TauCeti.Toric.affineCoordinateRing Φ_c.lattice σ₀.val)
            (Localization.AtPrime y₀.asIdeal) (MonoidAlgebra.single (ofAdd m_c_neg) 1) ∣
          algebraMap (TauCeti.Toric.affineCoordinateRing Φ_c.lattice σ₀.val)
            (Localization.AtPrime y₀.asIdeal) (MonoidAlgebra.single (ofAdd m_c_pos) 1) := by
        refine ⟨algebraMap _ _ (MonoidAlgebra.single
          (ofAdd (⟨m_c, hm_c⟩ : TauCeti.Toric.dualSemigroup Φ_c.lattice σ₀.val)) (1 : ℂ)), ?_⟩
        rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
        congr 3
        exact Subtype.ext hm_c_split
      have hdvd_d := (hdvd_transfer z hz σ₀ y₀ hy₀_img ⟨τ, hτ_max.1.1⟩ Q_d hzV_u.symm m
        m_c_pos m_c_neg rfl rfl m_d_pos m_d_neg rfl rfl).mp hdvd_c
      have hmem_τ := hQ_d_dvd m_d_pos m_d_neg hdvd_d
      have hmatch : m_d_pos.val - m_d_neg.val = m := by
        apply AddMonoidHom.ext
        intro n
        have hn : n = ∑ r : K.rays d, n r • Pi.single r (1 : ℤ) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        rw [hn, map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [map_zsmul, map_zsmul]
        simp only [AddMonoidHom.sub_apply, m_d_pos, m_d_neg,
          AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, zsmul_eq_mul, nsmul_eq_mul]
        rw [Finset.sum_eq_single r, Finset.sum_eq_single r]
        · simp only [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
            Pi.basisFun_repr, Pi.single_eq_same, mul_one]
          have hsplit : ((m (Pi.single r 1)).toNat : ℤ) - ((-m (Pi.single r 1)).toNat : ℤ) =
              m (Pi.single r 1) := by omega
          rw [hsplit]
        · intro s _ hs; simp [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
            Pi.basisFun_repr, hs.symm]
        · intro hr; exact absurd (Finset.mem_univ _) hr
        · intro s _ hs; simp [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply,
            Pi.basisFun_repr, hs.symm]
        · intro hr; exact absurd (Finset.mem_univ _) hr
      exact hmatch ▸ hmem_τ
    have hτ_le_σ : τ ≤ σ_res :=
      cone_le_of_dualSemigroup_le Φ_d.lattice
        (Φ_d.isToricCone hτ_max.1.1).rational (Φ_res.isToricCone hσ_res_mem).rational hdual
    exact ⟨σ_res, hσ_res_mem, hτ_max.1.2.trans hτ_le_σ⟩
  -- Step F: Antisymmetry of mutual subdivisions yields `Φ_d = Φ_res`.
  have hanti : ∀ {A B : TauCeti.Toric.Fan (K.cellLattice d)},
      A.IsSubdivision B → B.IsSubdivision A → ∀ σ ∈ A.cones, σ ∈ B.cones := by
    intro A B hAB hBA σ hσ
    let S : Set (PointedCone ℝ (K.rays d → ℝ)) := {τ | τ ∈ A.cones ∧ σ ≤ τ}
    obtain ⟨μ, hμmax⟩ := (A.finite_cones.subset fun _ (hτ : _ ∈ S) => hτ.1).exists_maximal
      ⟨σ, hσ, le_rfl⟩
    obtain ⟨ν, hνB, hμν⟩ := hAB.exists_cone_le hμmax.1.1
    obtain ⟨μ', hμ'A, hνμ'⟩ := hBA.exists_cone_le hνB
    have hμ'le : μ' ≤ μ := hμmax.2 ⟨hμ'A, hμmax.1.2.trans (hμν.trans hνμ')⟩ (hμν.trans hνμ')
    have hνμ : ν = μ := le_antisymm (hνμ'.trans hμ'le) hμν
    have hμB : μ ∈ B.cones := hνμ ▸ hνB
    have hσface : (μ ⊓ σ).IsFaceOf μ := A.inf_isFaceOf_left hμmax.1.1 hσ
    rw [inf_eq_right.mpr hμmax.1.2] at hσface
    exact B.mem_of_isFaceOf hμB hσface
  ext σ
  exact ⟨fun hσ => hanti hsub_d_res hsub_res_d σ hσ, fun hσ => hanti hsub_res_d hsub_d_res σ hσ⟩

end HodgeAtoms
