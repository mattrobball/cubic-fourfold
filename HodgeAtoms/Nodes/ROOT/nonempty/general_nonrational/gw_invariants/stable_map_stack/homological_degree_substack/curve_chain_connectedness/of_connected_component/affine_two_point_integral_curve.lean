module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.RingTheory.KrullDimension.Quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_two_point_integral_curve.irreducible_curve_through_points.exists_ne_bot_prime_le_of_one_lt
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Valuation.ValuationRing

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

namespace HodgeAtoms.ConnectedCurveChain

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_two_point_integral_curve.irreducible_curve_through_points"]
theorem irreducibleCurveThroughTwoPoints
    (Z : Over (Spec (CommRingCat.of ℂ)))
    (hAffine : IsAffine Z.left)
    (hIntegral : IsIntegral Z.left)
    (hLocallyOfFiniteType : LocallyOfFiniteType Z.hom)
    (a b : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Z)
    (hDistinct : a.left (⊥ : PrimeSpectrum ℂ) ≠ b.left (⊥ : PrimeSpectrum ℂ)) :
    ∃ C : Set Z.left, IsClosed C ∧ IsIrreducible C ∧
      a.left (⊥ : PrimeSpectrum ℂ) ∈ C ∧ b.left (⊥ : PrimeSpectrum ℂ) ∈ C ∧
        topologicalKrullDim C = 1 := by
  classical
  -- Algebra: a prime maximal among those inside both maximal ideals cuts out a curve.
  have core : ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
      (P Q : Ideal B) [P.IsMaximal] [Q.IsMaximal], P ≠ Q →
      ∃ r : Ideal B, r.IsPrime ∧ r ≤ P ∧ r ≤ Q ∧ ringKrullDim (B ⧸ r) = 1 := by
    intro B _ _ _ _ P Q hP hQ hPQ
    have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
    obtain ⟨r, ⟨hrp, hrP, hrQ⟩, hrmax⟩ :=
      (wellFounded_gt (α := Ideal B)).has_min {r : Ideal B | r.IsPrime ∧ r ≤ P ∧ r ≤ Q}
        ⟨⊥, Ideal.isPrime_bot, bot_le, bot_le⟩
    have := hrp
    let π : B →+* B ⧸ r := Ideal.Quotient.mk r
    have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
    have hcm : ∀ I : Ideal B, r ≤ I → (I.map π).comap π = I := by
      intro I hI
      rw [Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      exact sup_eq_left.2 hI
    have hmap : ∀ I : Ideal B, I.IsMaximal → r ≤ I → (I.map π).IsMaximal := by
      intro I hI hrI
      refine (Ideal.map_eq_top_or_isMaximal_of_surjective π hπ hI).resolve_left fun htop => ?_
      have := hcm I hrI
      rw [htop, Ideal.comap_top] at this
      exact hI.ne_top this.symm
    have hP' := hmap P hP hrP
    have hQ' := hmap Q hQ hrQ
    have hle : ringKrullDim (B ⧸ r) ≤ 1 := by
      by_contra hgt
      obtain ⟨t, htp, htne, htP, htQ⟩ :=
        exists_ne_bot_prime_le_of_one_lt (P.map π) (Q.map π) (not_le.mp hgt)
      have := htp
      have hrt : r ≤ t.comap π := fun x hx => by
        have : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hx
        simp [Ideal.mem_comap, this]
      have hne : r ≠ t.comap π := by
        intro hEq
        apply htne
        rw [eq_bot_iff]
        intro y hy
        obtain ⟨x, rfl⟩ := hπ y
        have hx : x ∈ t.comap π := hy
        rw [← hEq] at hx
        exact (Submodule.mem_bot _).2 (Ideal.Quotient.eq_zero_iff_mem.2 hx)
      exact hrmax (t.comap π)
        ⟨Ideal.comap_isPrime π t, (Ideal.comap_mono htP).trans_eq (hcm P hrP),
          (Ideal.comap_mono htQ).trans_eq (hcm Q hrQ)⟩ (lt_of_le_of_ne hrt hne)
    have hge : 1 ≤ ringKrullDim (B ⧸ r) := by
      refine Order.one_le_krullDim_iff.2
        ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨P.map π, hP'.isPrime⟩, ?_⟩
      refine lt_of_le_of_ne (show (⊥ : Ideal (B ⧸ r)) ≤ P.map π from bot_le) fun hbot => ?_
      have hbot' : P.map π = ⊥ := congrArg PrimeSpectrum.asIdeal hbot.symm
      have hPr : P ≤ r := by
        intro x hx
        have : π x ∈ P.map π := Ideal.mem_map_of_mem π hx
        rw [hbot'] at this
        exact Ideal.Quotient.eq_zero_iff_mem.1 ((Submodule.mem_bot _).1 this)
      exact hPQ (hP.eq_of_le hQ.ne_top (hPr.trans hrQ))
    exact ⟨r, hrp, hrP, hrQ, le_antisymm hle hge⟩
  -- Geometry: move to the spectrum of the global sections.
  let R : CommRingCat := Γ(Z.left, ⊤)
  let e : Z.left ≅ Spec R := Z.left.isoSpec
  let h : Z.left ≃ₜ PrimeSpectrum R := e.hom.homeomorph
  let φ : CommRingCat.of ℂ ⟶ R := Spec.preimage (e.inv ≫ Z.hom)
  have hφ : Spec.map φ = e.inv ≫ Z.hom := Spec.map_preimage _
  have hft : φ.hom.FiniteType := by
    have : LocallyOfFiniteType (Spec.map φ) := by
      rw [hφ]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  let : Algebra ℂ R := φ.hom.toAlgebra
  have : Algebra.FiniteType ℂ R := hft
  have : IsDomain R := inferInstanceAs (IsDomain Γ(Z.left, ⊤))
  have hmax : ∀ c : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Z,
      (h (c.left (⊥ : PrimeSpectrum ℂ))).asIdeal.IsMaximal := by
    intro c
    let f : Spec (CommRingCat.of ℂ) ⟶ Spec R := c.left ≫ e.hom
    let ψ : R ⟶ CommRingCat.of ℂ := Spec.preimage f
    have hψ : Spec.map ψ = f := Spec.map_preimage _
    have hc : c.left ≫ Z.hom = 𝟙 _ := by simp
    have hcomp : φ ≫ ψ = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hψ, hφ, Spec.map_id]
      simp [f, e, hc]
    have hsurj : Function.Surjective ψ.hom := fun z =>
      ⟨φ.hom z, by simpa using congr($(hcomp).hom z)⟩
    have hpt : h (c.left (⊥ : PrimeSpectrum ℂ)) = (Spec.map ψ) (⊥ : PrimeSpectrum ℂ) := by
      rw [hψ]
      rfl
    rw [hpt]
    have hker : ((Spec.map ψ) (⊥ : PrimeSpectrum ℂ)).asIdeal = RingHom.ker ψ.hom := by
      ext x
      rw [RingHom.mem_ker]
      change ψ.hom x ∈ (⊥ : Ideal ℂ) ↔ _
      exact Ideal.mem_bot
    rw [hker]
    exact RingHom.ker_isMaximal_of_surjective ψ.hom hsurj
  have hPa := hmax a
  have hPb := hmax b
  have hne : (h (a.left (⊥ : PrimeSpectrum ℂ))).asIdeal ≠
      (h (b.left (⊥ : PrimeSpectrum ℂ))).asIdeal := fun hEq =>
    hDistinct (h.injective (PrimeSpectrum.ext hEq))
  obtain ⟨r, hr, hra, hrb, hdim⟩ := core R _ _ hne
  have := hr
  let V : Set (PrimeSpectrum R) := PrimeSpectrum.zeroLocus (r : Set R)
  refine ⟨h.symm '' V, h.symm.isClosedMap _ (PrimeSpectrum.isClosed_zeroLocus _), ?_,
    ⟨h _, hra, h.symm_apply_apply _⟩, ⟨h _, hrb, h.symm_apply_apply _⟩, ?_⟩
  · exact ((PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical r hr.isRadical).2 hr).image _
      h.symm.continuous.continuousOn
  · rw [← IsHomeomorph.topologicalKrullDim_eq _ (h.symm.image V).isHomeomorph,
      Ideal.topologicalKrullDim_zeroLocus, hdim]

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_two_point_integral_curve"]
theorem affineTwoPointIntegralCurve
    (Z : Over (Spec (CommRingCat.of ℂ)))
    (hAffine : IsAffine Z.left)
    (hIntegral : IsIntegral Z.left)
    (hLocallyOfFiniteType : LocallyOfFiniteType Z.hom)
    (hQuasiCompact : QuasiCompact Z.hom)
    (a b : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Z)
    (hDistinct : a.left (⊥ : PrimeSpectrum ℂ) ≠ b.left (⊥ : PrimeSpectrum ℂ)) :
    ∃ D : Over (Spec (CommRingCat.of ℂ)),
      IsAffine D.left ∧ IsIntegral D.left ∧ LocallyOfFiniteType D.hom ∧
        QuasiCompact D.hom ∧ topologicalKrullDim D.left = 1 ∧
          ∃ i : D ⟶ Z, IsClosedImmersion i.left ∧
            ∃ d_a : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ D,
              ∃ d_b : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ D,
                d_a ≫ i = a ∧ d_b ≫ i = b := by
  obtain ⟨C, hCcl, hCirr, haC, hbC, hdim⟩ :=
    irreducibleCurveThroughTwoPoints Z hAffine hIntegral hLocallyOfFiniteType a b hDistinct
  let S : Closeds Z.left := ⟨C, hCcl⟩
  let ι := reducedClosedSubschemeι S
  have hrange : Set.range ι = C := by
    have h := Scheme.IdealSheafData.range_subschemeι (I := Scheme.IdealSheafData.vanishingIdeal S)
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
    exact h
  let e : reducedClosedSubscheme S ≃ₜ C :=
    ι.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have : IrreducibleSpace C := Subtype.irreducibleSpace hCirr
  have : IrreducibleSpace (reducedClosedSubscheme S) :=
    e.symm.surjective.irreducibleSpace e.symm.continuous
  have : IsAffine (reducedClosedSubscheme S) := isAffine_of_isAffineHom ι
  have : IsIntegral (reducedClosedSubscheme S) := isIntegral_of_irreducibleSpace_of_isReduced _
  have key : ∀ p : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Z,
      p.left (⊥ : PrimeSpectrum ℂ) ∈ C →
        ∃ d : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ Over.mk (ι ≫ Z.hom),
          d ≫ Over.homMk ι rfl = p := by
    intro p hp
    have : IsReduced (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))).left :=
      inferInstanceAs (IsReduced (Spec (CommRingCat.of ℂ)))
    have H : ι.ker ≤ p.left.ker := by
      rw [show ι.ker = Scheme.IdealSheafData.vanishingIdeal S from
          Scheme.IdealSheafData.ker_subschemeι _,
        ← Scheme.IdealSheafData.map_bot, ← Scheme.nilradical_eq_bot,
        ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal]
      apply Scheme.IdealSheafData.vanishingIdeal_antimono
      rw [TopologicalSpace.Closeds.closure_le]
      rintro _ ⟨x, -, rfl⟩
      obtain rfl : x = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
      exact hp
    refine ⟨Over.homMk (IsClosedImmersion.lift ι p.left H) ?_, ?_⟩
    · simp
    · ext1
      simp
  obtain ⟨d_a, ha⟩ := key a haC
  obtain ⟨d_b, hb⟩ := key b hbC
  refine ⟨Over.mk (ι ≫ Z.hom), ‹_›, ‹_›, ?_, ?_, ?_, Over.homMk ι rfl,
    inferInstanceAs (IsClosedImmersion ι), d_a, d_b, ha, hb⟩
  · change LocallyOfFiniteType (ι ≫ Z.hom)
    infer_instance
  · change QuasiCompact (ι ≫ Z.hom)
    infer_instance
  · change topologicalKrullDim (reducedClosedSubscheme S) = 1
    rw [IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph, hdim]

end HodgeAtoms.ConnectedCurveChain

end
