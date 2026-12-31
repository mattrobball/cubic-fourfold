module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.RingHom.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.etale_multiple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_mark_polynomial

/-! # An equation of a mark is an étale coordinate -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open Polynomial (aeval)
namespace HodgeAtoms
universe u
/-- A ring map, in the category of rings. -/
local notation "of(" f ")" => CommRingCat.ofHom f

/-- **An equation of a mark is an étale coordinate.** Let `u` be a function near a mark of a family of prestable curves
whose zeros are exactly the points of the mark. Étale locally near the mark, `u` is an étale coordinate over an
étale chart of the base. -/
theorem exists_etale_mark_chart {C S N : Scheme.{u}} (p : C ⟶ S) [PrestableFamily p] {μ : S ⟶ C}
    (hμ : μ ≫ p = 𝟙 S) [IsClosedImmersion μ] (hsm : ∀ s, μ s ∈ p.smoothLocus) (j : N ⟶ C) [IsOpenImmersion j]
    (σ : S ⟶ N) (hσ : σ ≫ j = μ) (u : Γ(N, ⊤))
    (hu : ∀ {T : Scheme.{u}} (z : T ⟶ N), z.appTop u = 0 ↔ z ≫ j ≫ p ≫ σ = z) (s : S) :
    ∃ (A B : Type u) (_ : CommRing A) (_ : CommRing B) (_ : Algebra A B) (b : Spec (.of A) ⟶ S)
      (e : Spec (.of B) ⟶ N) (y : B), Etale b ∧ Etale e ∧
        (aeval y : Polynomial A →ₐ[A] B).toRingHom.Etale ∧
        e ≫ j ≫ p = Spec.map of(algebraMap A B) ≫ b ∧
        e.appTop u = (Scheme.ΓSpecIso (.of B)).inv.hom y ∧ σ s ∈ Set.range e := by
  obtain ⟨A, c, b, hb, -, -, U, t, g, -, m, ht, hg, hw, ⟨u₀, hu₀⟩, -, hm, -, pm, -, qm⟩ :=
    Stack.exists_etale_markedPolynomialChart_section hμ hμ inferInstance inferInstance s rfl (hsm s)
  have hu₁ : u₀ ∈ t ⁻¹ᵁ j.opensRange := by
    refine ⟨σ s, ?_⟩
    rw [← Scheme.Hom.comp_apply, hσ]
    exact hu₀.symm
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hu₁
  let B : Type u := Γ(U, W)
  let e₀ : Spec (.of B) ⟶ U := hW.fromSpec
  obtain ⟨y₁, hy₁⟩ : ∃ y₁, e₀ y₁ = u₀ := by
    have : u₀ ∈ Set.range hW.fromSpec := hW.range_fromSpec.ge hxW
    exact this
  let G : CommRingCat.of (Polynomial A) ⟶ CommRingCat.of B := Spec.preimage (e₀ ≫ g)
  have hG : Spec.map G = e₀ ≫ g := Spec.map_preimage _
  let : Algebra A B := (G.hom.comp Polynomial.C).toAlgebra
  let x : B := G.hom Polynomial.X
  have hx : (aeval x : Polynomial A →ₐ[A] B).toRingHom = G.hom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · exact (aeval x : Polynomial A →ₐ[A] B).commutes a
    · exact Polynomial.aeval_X x
  have hxe : (aeval x : Polynomial A →ₐ[A] B).toRingHom.Etale := by
    rw [hx]
    refine (HasRingHomProperty.Spec_iff (P := @Etale)).mp ?_
    rw [hG]
    infer_instance
  have hr : Set.range (e₀ ≫ t) ⊆ Set.range j := by
    rintro _ ⟨w, rfl⟩
    exact hWV (hW.range_fromSpec.le ⟨w, rfl⟩)
  let e₁ : Spec (.of B) ⟶ N := IsOpenImmersion.lift j (e₀ ≫ t) hr
  have he₁ : e₁ ≫ j = e₀ ≫ t := IsOpenImmersion.lift_fac _ _ _
  have : Etale (e₁ ≫ j) := by rw [he₁]; infer_instance
  have hee : Etale e₁ := Etale.of_comp e₁ j
  let y : B := (Scheme.ΓSpecIso (.of B)).hom.hom (e₁.appTop u)
  have hy : e₁.appTop u = (Scheme.ΓSpecIso (.of B)).inv.hom y :=
    (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of B)) (e₁.appTop u)).symm
  have d : Spec.map of(algebraMap A B) = e₀ ≫ g ≫ Spec.map of(algebraMap A (Polynomial A)) := by
    rw [← Category.assoc, ← hG, ← Spec.map_comp]
    rfl
  -- the points where `x` is zero and those where `u` is zero are the points of the mark
  have key {K : Type u} [CommRing K] (ψ : B →+* K) : ψ x = 0 ↔ ψ y = 0 := by
    let z : Spec (.of K) ⟶ Spec (.of B) := Spec.map of(ψ)
    have h₁ : ψ x = 0 ↔ ∃ r : Spec (.of K) ⟶ Spec (.of A), r ≫ m = z ≫ e₀ := by
      constructor
      · intro h
        have k : (z ≫ e₀) ≫ g = ((z ≫ e₀) ≫ g ≫ Spec.map of(algebraMap A (Polynomial A))) ≫
            Spec.map of(Polynomial.evalRingHom (0 : A)) := by
          have w {V : Scheme.{u}} (q : Spec (.of (Polynomial A)) ⟶ V) : e₀ ≫ g ≫ q = Spec.map G ≫ q := by
            rw [hG, Category.assoc]
          rw [Category.assoc, ← hG, Category.assoc, Category.assoc, Category.assoc, w]
          simp only [z, ← Spec.map_comp]
          refine congrArg Spec.map (CommRingCat.hom_ext (Polynomial.ringHom_ext (fun a => ?_) ?_))
          · change ψ (G.hom (Polynomial.C a)) = ψ (G.hom (Polynomial.C (Polynomial.eval 0 (Polynomial.C a))))
            rw [Polynomial.eval_C]
          · change ψ (G.hom Polynomial.X) = ψ (G.hom (Polynomial.C (Polynomial.eval 0 Polynomial.X)))
            rw [Polynomial.eval_X, map_zero, map_zero, map_zero]
            exact h
        exact ⟨qm.lift _ _ k, qm.lift_fst _ _ k⟩
      · rintro ⟨r, hr⟩
        have k : z ≫ Spec.map G = r ≫ Spec.map of(Polynomial.evalRingHom (0 : A)) := by
          rw [hG, ← Category.assoc, ← hr, Category.assoc, qm.w, Category.id_comp]
        obtain ⟨ρ, rfl⟩ := Spec.map_surjective r
        rw [← Spec.map_comp, ← Spec.map_comp] at k
        have k' := congrArg (fun f => f.hom Polynomial.X) (Spec.map_injective k)
        have : ψ x = ρ.hom (Polynomial.eval (0 : A) Polynomial.X) := k'
        rw [this, Polynomial.eval_X, map_zero]
    have h₂ : ψ y = 0 ↔ (z ≫ e₁).appTop u = 0 := by
      have n := congrArg (fun f => f.hom y) (Scheme.ΓSpecIso_inv_naturality of(ψ))
      have : (z ≫ e₁).appTop u = (Scheme.ΓSpecIso (.of K)).inv.hom (ψ y) := by
        rw [Scheme.Hom.comp_appTop]
        exact (congrArg z.appTop hy).trans n.symm
      rw [this]
      exact (map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).1).symm
    rw [h₁, h₂, hu]
    constructor
    · rintro ⟨r, hr⟩
      have k : z ≫ e₁ = r ≫ b ≫ σ := by
        rw [← cancel_mono j, Category.assoc, he₁, ← Category.assoc, ← hr]
        simp only [Category.assoc]
        rw [hm, hσ]
      rw [k]
      simp only [Category.assoc]
      rw [← Category.assoc σ j, hσ, ← Category.assoc μ p, hμ, Category.id_comp]
    · intro h
      have k : (z ≫ e₀) ≫ t = (z ≫ e₀ ≫ t ≫ p) ≫ μ := by
        have := congrArg (· ≫ j) h
        simp only [Category.assoc] at this ⊢
        rw [he₁, hσ, ← Category.assoc e₁ j, he₁] at this
        simpa only [Category.assoc] using this.symm
      exact ⟨pm.lift _ _ k, pm.lift_fst _ _ k⟩
  have hspan : Ideal.span {x} = Ideal.span {y} := by
    apply le_antisymm <;> rw [Ideal.span_singleton_le_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    · exact (key _).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
    · exact (key _).mp (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  obtain ⟨f, hf, het⟩ := exists_etale_aeval_of_span_eq x y hxe hspan
  have hσ₁ : e₁ y₁ = σ s := by
    apply j.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, he₁, ← Scheme.Hom.comp_apply, hσ, Scheme.Hom.comp_apply, hy₁, hu₀]
  have hy₀ : y ∈ y₁.asIdeal := by
    by_contra hn
    have z₀ : σ.appTop u = 0 := (hu σ).mpr (by rw [← Category.assoc σ j, hσ, ← Category.assoc, hμ, Category.id_comp])
    have h₁ : y₁ ∈ (Spec (.of B)).basicOpen (e₁.appTop u) := by
      rw [hy, basicOpen_eq_of_affine']
      have e : (Scheme.ΓSpecIso (.of B)).hom.hom ((Scheme.ΓSpecIso (.of B)).inv.hom y) = y :=
        Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of B)) y
      refine (congrArg (y₁ ∈ PrimeSpectrum.basicOpen ·) e).mpr ?_
      exact hn
    have h₂ : σ s ∈ N.basicOpen u := by
      rw [← hσ₁]
      rw [← Scheme.preimage_basicOpen_top] at h₁
      exact h₁
    have h₃ : s ∈ S.basicOpen (σ.appTop u) := by
      rw [← Scheme.preimage_basicOpen_top]
      exact h₂
    rw [z₀, Scheme.basicOpen_zero] at h₃
    exact h₃
  have hfy : f ∉ y₁.asIdeal := fun h => y₁.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    obtain ⟨a, c, h'⟩ := hf
    rw [← h']
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ hy₀)))
  let B' := Localization.Away f
  let φ : B →ₐ[A] B' := IsScalarTower.toAlgHom A B B'
  have hφ : φ.toRingHom = algebraMap B B' := rfl
  have : IsOpenImmersion (Spec.map of(algebraMap B B')) := inferInstance
  have hφe : φ.toRingHom.Etale := by
    rw [hφ]
    exact (HasRingHomProperty.Spec_iff (P := @Etale) (φ := of(algebraMap B B'))).mp inferInstance
  refine ⟨A, B', c, inferInstance, inferInstance, b, Spec.map of(algebraMap B B') ≫ e₁, φ y, hb, inferInstance,
    het B' φ hφe (IsLocalization.Away.algebraMap_isUnit f), ?_, ?_, ?_⟩
  · have a : Spec.map of(algebraMap A B') = Spec.map of(algebraMap B B') ≫ Spec.map of(algebraMap A B) := by
      rw [← Spec.map_comp]; rfl
    rw [a, Category.assoc, Category.assoc, d, ← Category.assoc e₁, he₁, Category.assoc, hw]
    simp only [Category.assoc]
  · rw [Scheme.Hom.comp_appTop]
    exact (congrArg (Spec.map of(algebraMap B B')).appTop hy).trans
      (congrArg (fun f => f.hom y) (Scheme.ΓSpecIso_inv_naturality of(algebraMap B B'))).symm
  · obtain ⟨y₂, hy₂⟩ : y₁ ∈ Set.range (PrimeSpectrum.comap (algebraMap B B')) := by
      rw [PrimeSpectrum.localization_away_comap_range B' f]
      exact hfy
    refine ⟨(y₂ : Spec (.of B')), ?_⟩
    rw [← hσ₁]
    exact (Scheme.Hom.comp_apply (Spec.map of(algebraMap B B')) e₁ _).trans (congrArg e₁ hy₂)

end HodgeAtoms
