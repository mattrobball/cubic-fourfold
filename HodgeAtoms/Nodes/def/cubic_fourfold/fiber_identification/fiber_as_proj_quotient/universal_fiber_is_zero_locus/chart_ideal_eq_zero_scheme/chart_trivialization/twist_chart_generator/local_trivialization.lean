module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

/-!
# Multiplication by `f ^ r / 1` trivializes the local-fraction sheaf on `D₊(f)`

For `f` homogeneous of degree `m ≥ 1` and `n = r * m`, multiplication by the global section
`f ^ r / 1` of the local-fraction sheaf `F_n` is a bijection `Γ(W, 𝒪) → F_n(W)` for every open
`W ⊆ D₊(f)`, and `a / 1 = (a / f ^ r) • (f ^ r / 1)` on `D₊(f)` for `a ∈ A_n`.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace TopCat AlgebraicGeometry

namespace HodgeAtoms

universe u

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]

set_option backward.isDefEq.respectTransparency false in
/-- Let `f ∈ A_m` with `m ≥ 1`, `r ∈ ℕ` and `n = r * m`. The canonical global
sections are supplied by `Proj.toTwistingSheaf`; the optional witnesses `fr` and `t` are
pointwise equal to these sections, so can also be supplied by existing callers.
The trailing optional degree proof preserves their positional argument order.
Then (1) for every open `W ⊆ D₊(f)`,
`e ↦ e • fr|_W` is a bijection `Γ(W, 𝒪) → F_n(W)`; (2) for `a ∈ A_n` and the global section
`t = a / 1`, `t|_{D₊(f)} = ψ_f(a / f ^ r) • fr|_{D₊(f)}` with `ψ_f = Proj.awayToSection`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator.local_trivialization"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator.local_trivialization»
    {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (r : ℕ)
    (fr : Γ(Proj.twistingSheaf 𝒜 ((r * m : ℕ) : ℤ), ⊤) :=
      AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := (r * m)) rfl ⊤ ⟨f ^ r, by
        simpa only [smul_eq_mul] using SetLike.pow_mem_graded r hf⟩)
    (hfr : ∀ x, fr.1 x =
      (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := (r * m)) rfl ⊤ ⟨f ^ r, by
        simpa only [smul_eq_mul] using SetLike.pow_mem_graded r hf⟩).1 x := by
      intro x
      rfl)
    (_hm : 1 ≤ m := by omega) :
    (∀ (W : (Proj 𝒜).Opens), W ≤ Proj.basicOpen 𝒜 f →
      Function.Bijective fun e : Γ(Proj 𝒜, W) =>
        e • (Proj.twistingSheaf 𝒜 ((r * m : ℕ) : ℤ)).presheaf.map
          (homOfLE le_top : W ⟶ ⊤).op fr) ∧
    ∀ (a : A) (ha : a ∈ 𝒜 (r • m))
      (t : Γ(Proj.twistingSheaf 𝒜 ((r * m : ℕ) : ℤ), ⊤) :=
        AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := (r * m)) rfl ⊤ ⟨a, by simpa only [smul_eq_mul] using ha⟩)
      (_ht : ∀ x, t.1 x =
        (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := (r * m)) rfl ⊤ ⟨a, by simpa only [smul_eq_mul] using ha⟩).1 x := by
        intro x
        rfl),
      (Proj.twistingSheaf 𝒜 ((r * m : ℕ) : ℤ)).presheaf.map
          (homOfLE le_top : Proj.basicOpen 𝒜 f ⟶ ⊤).op t =
        (Proj.awayToSection 𝒜 f).hom (HomogeneousLocalization.Away.mk 𝒜 hf r a ha) •
          (Proj.twistingSheaf 𝒜 ((r * m : ℕ) : ℤ)).presheaf.map
            (homOfLE le_top : Proj.basicOpen 𝒜 f ⟶ ⊤).op fr := by
  have hfr : ∀ x, fr.1 x = Localization.mk (f ^ r) 1 := hfr
  -- `f ^ r / 1` is a unit in `A_x` for every `x ∈ D₊(f)`.
  have hunit : ∀ x : ProjectiveSpectrum 𝒜, f ∉ x.asHomogeneousIdeal →
      IsUnit (Localization.mk (f ^ r) 1 : Localization x.asHomogeneousIdeal.toIdeal.primeCompl) :=
    fun x hx => by
      rw [Localization.mk_one_eq_algebraMap]
      exact IsLocalization.map_units _
        (⟨f ^ r, fun h => hx (x.isPrime.mem_of_pow_mem r h)⟩ :
          x.asHomogeneousIdeal.toIdeal.primeCompl)
  refine ⟨fun W hW => ⟨fun e e' h => ?_, fun s => ?_⟩, fun a ha t ht => ?_⟩
  · have h' := fun x => congrArg (fun s => s.1 x) h
    apply Subtype.ext
    funext x
    apply HomogeneousLocalization.val_injective
    have := h' x
    change (e.1 x).val * fr.1 ⟨x.1, trivial⟩ = (e'.1 x).val * fr.1 ⟨x.1, trivial⟩ at this
    rw [hfr] at this
    exact (hunit x.1 (hW x.2)).mul_left_injective this
  · -- a local fraction `b / t` of degree `n` divided by `f ^ r` is the degree-zero `b / (t f ^ r)`
    have hq : ∀ (y : ProjectiveSpectrum 𝒜) (i : ℕ) (b t : A) (hb : b ∈ 𝒜 (i + r * m))
        (ht : t ∈ 𝒜 i) (hty : t ∉ y.asHomogeneousIdeal) (hfy : f ∉ y.asHomogeneousIdeal),
        (HomogeneousLocalization.mk ⟨i + r * m, ⟨b, hb⟩,
            ⟨t * f ^ r, by simpa [smul_eq_mul] using
              SetLike.mul_mem_graded ht (SetLike.pow_mem_graded r hf)⟩,
            fun h => (y.isPrime.mem_or_mem h).elim hty
              fun h' => hfy (y.isPrime.mem_of_pow_mem r h')⟩ :
          HomogeneousLocalization.AtPrime 𝒜 y.asHomogeneousIdeal.toIdeal).val *
            Localization.mk (f ^ r) 1 = Localization.mk b ⟨t, hty⟩ := by
      intro y i b t hb ht hty hfy
      rw [HomogeneousLocalization.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
      exact ⟨1, by simp only [Submonoid.coe_one, mul_one]; ring⟩
    have key : ∀ x : W, ∃ c : HomogeneousLocalization.AtPrime 𝒜 x.1.asHomogeneousIdeal.toIdeal,
        c.val * Localization.mk (f ^ r) 1 = s.1 x := by
      intro x
      obtain ⟨V, hxV, iV, i, j, hij, ⟨b, hb⟩, ⟨t, ht⟩, h, w⟩ := s.2 x
      obtain rfl : j = i + r * m := by omega
      exact ⟨_, (hq x.1 i b t hb ht (h ⟨x.1, hxV⟩) (hW x.2)).trans (w ⟨x.1, hxV⟩).symm⟩
    choose c hc using key
    refine ⟨⟨c, fun x => ?_⟩, ?_⟩
    · obtain ⟨V, hxV, iV, i, j, hij, ⟨b, hb⟩, ⟨t, ht⟩, h, w⟩ := s.2 x
      obtain rfl : j = i + r * m := by omega
      refine ⟨V, hxV, iV, i + r * m, ⟨b, hb⟩,
        ⟨t * f ^ r, by simpa [smul_eq_mul] using
          SetLike.mul_mem_graded ht (SetLike.pow_mem_graded r hf)⟩,
        fun y h' => (y.1.isPrime.mem_or_mem h').elim (h y)
          fun h'' => hW (iV y).2 (y.1.isPrime.mem_of_pow_mem r h''), fun y => ?_⟩
      apply HomogeneousLocalization.val_injective
      apply (hunit y.1 (hW (iV y).2)).mul_left_injective
      exact (hc (iV y)).trans ((w y).trans
        (hq y.1 i b t hb ht (h y) (hW (iV y).2)).symm)
    · apply Subtype.ext
      funext x
      change (c x).val * fr.1 ⟨x.1, trivial⟩ = s.1 x
      rw [hfr]
      exact hc x
  · have ht : ∀ x, t.1 x = Localization.mk a 1 := ht
    apply Subtype.ext
    funext x
    change t.1 ⟨x.1, trivial⟩ =
      (((Proj.awayToSection 𝒜 f).hom (HomogeneousLocalization.Away.mk 𝒜 hf r a ha)).1 x).val *
        fr.1 ⟨x.1, trivial⟩
    have hψ := ProjectiveSpectrum.Proj.awayToSection_apply 𝒜 f
      (HomogeneousLocalization.Away.mk 𝒜 hf r a ha) x
    rw [ht, hfr]
    erw [hψ]
    simp only [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
      IsLocalization.map_mk', RingHom.id_apply]
    rw [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_iff_eq]
    simp only [Submonoid.coe_one, one_mul, mul_one, mul_comm]

end HodgeAtoms
