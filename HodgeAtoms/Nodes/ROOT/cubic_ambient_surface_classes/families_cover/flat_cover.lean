module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.Perfect

import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Generic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace HodgeAtoms

/-- A finite-type family over a finite-type scheme over a perfect field admits a finite
cover of its rational points by smooth integral locally closed bases with flat pullback. -/
@[blueprint "finite_smooth_integral_flat_cover"]
theorem finiteSmoothIntegralFlatCover {K : Type u} [Field K] [PerfectField K]
    {T W : Scheme.{u}} (a : T ⟶ Spec (.of K)) (f : W ⟶ T)
    [LocallyOfFiniteType a] [QuasiCompact a] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (n : ℕ) (S : Fin n → Scheme.{u}) (r : ∀ k, S k ⟶ T),
      (∀ k, IsIntegral (S k) ∧ Smooth (r k ≫ a) ∧ QuasiCompact (r k ≫ a) ∧
        IsImmersion (r k) ∧ Flat (pullback.snd f (r k))) ∧
      ∀ t : Spec (.of K) ⟶ T, t ≫ a = 𝟙 _ →
        ∃ (k : Fin n) (s : Spec (.of K) ⟶ S k), s ≫ r k = t := by
  classical
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian T := { __ := LocallyOfFiniteType.isLocallyNoetherian a }
  let Covered (Z : Set T) := ∃ (J : Type) (_ : Finite J)
      (S : J → Scheme.{u}) (r : ∀ k, S k ⟶ T),
    (∀ k, IsIntegral (S k) ∧ Smooth (r k ≫ a) ∧
      QuasiCompact (r k ≫ a) ∧ IsImmersion (r k) ∧
      Flat (pullback.snd f (r k))) ∧
    ∀ t : Spec (.of K) ⟶ T, Set.range t ⊆ Z →
      ∃ (k : J) (s : Spec (.of K) ⟶ S k), s ≫ r k = t
  have join {Z₁ Z₂ : Set T} (h₁ : Covered Z₁) (h₂ : Covered Z₂) :
      Covered (Z₁ ∪ Z₂) := by
    obtain ⟨J₁, hJ₁, S₁, r₁, hr₁, hc₁⟩ := h₁
    obtain ⟨J₂, hJ₂, S₂, r₂, hr₂, hc₂⟩ := h₂
    let S := Sum.elim S₁ S₂
    let r : ∀ k, S k ⟶ T := fun k ↦
      match k with
      | .inl k => r₁ k
      | .inr k => r₂ k
    refine ⟨J₁ ⊕ J₂, inferInstance, S, r, ?_, ?_⟩
    · intro k
      cases k with
      | inl k => exact hr₁ k
      | inr k => exact hr₂ k
    · intro t ht
      let x : Spec (.of K) := IsLocalRing.closedPoint K
      have hx := ht (Set.mem_range_self x)
      suffices h : (Set.range t ⊆ Z₁) ∨ (Set.range t ⊆ Z₂) by
        rcases h with h | h
        · obtain ⟨k, s, hs⟩ := hc₁ t h
          exact ⟨.inl k, s, hs⟩
        · obtain ⟨k, s, hs⟩ := hc₂ t h
          exact ⟨.inr k, s, hs⟩
      rcases hx with hx | hx
      · exact Or.inl (by rintro _ ⟨y, rfl⟩; rwa [Subsingleton.elim y x])
      · exact Or.inr (by rintro _ ⟨y, rfl⟩; rwa [Subsingleton.elim y x])
  have cover : ∀ Z : Closeds T, Covered (Z : Set T) := by
    intro Z
    refine wellFounded_lt.induction (C := fun Z : Closeds T ↦ Covered (Z : Set T)) Z ?_
    intro Z ih
    rcases eq_or_ne Z ⊥ with rfl | hZ
    · refine ⟨Empty, inferInstance, Empty.elim, fun k ↦ k.elim, fun k ↦ k.elim, ?_⟩
      intro t ht
      exact (ht (Set.mem_range_self (IsLocalRing.closedPoint K))).elim
    by_cases hirr : IsPreirreducible (Z : Set T)
    swap
    · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hirr
      obtain ⟨A, B, hA, hB, hAB, hZA, hZB⟩ := hirr
      lift A to Closeds T using hA
      lift B to Closeds T using hB
      have hsplit : Z ⊓ A ⊔ Z ⊓ B = Z := by
        rw [← inf_sup_left, inf_eq_left]
        exact hAB
      rw [← hsplit, Closeds.coe_sup]
      exact join (ih _ (inf_lt_left.mpr hZA)) (ih _ (inf_lt_left.mpr hZB))
    let e := reducedClosedSubschemeι Z
    have hrange : Set.range e = (Z : Set T) := by
      change Set.range (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = _
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    have : IrreducibleSpace (reducedClosedSubscheme Z) := by
      let h := e.isClosedEmbedding.isEmbedding.toHomeomorph.trans (.setCongr hrange)
      exact h.irreducibleSpace_iff.mpr
        (isIrreducible_iff_irreducibleSpace.mp ⟨Closeds.coe_nonempty.mpr hZ, hirr⟩)
    have : IsIntegral (reducedClosedSubscheme Z) :=
      isIntegral_of_irreducibleSpace_of_isReduced _
    let b := e ≫ a
    have : LocallyOfFiniteType b := by dsimp [b, e]; infer_instance
    let g := pullback.snd f e
    have : QuasiCompact g := by dsimp [g]; infer_instance
    have : LocallyOfFiniteType g := by dsimp [g]; infer_instance
    obtain ⟨D, hD, hflat⟩ := g.exists_dense_open_flat_of_isIntegral
    let U := D ⊓ b.smoothLocus
    have hU : (U : Set (reducedClosedSubscheme Z)).Nonempty :=
      hD.inter_of_isOpen_left b.dense_smoothLocus_of_perfectField D.isOpen |>.nonempty
    let R : Closeds T :=
      ⟨e '' (U : Set (reducedClosedSubscheme Z))ᶜ,
        e.isClosedEmbedding.isClosedMap _ U.isOpen.isClosed_compl⟩
    have hR : R < Z := by
      obtain ⟨x, hx⟩ := hU
      refine lt_of_le_of_ne (fun y hy ↦ hrange.le (Set.image_subset_range _ _ hy)) ?_
      intro heq
      have hy : e x ∈ R := heq.symm ▸ hrange.le (Set.mem_range_self x)
      obtain ⟨z, hz, he⟩ := hy
      exact hz (e.isClosedEmbedding.injective he ▸ hx)
    let u := U.ι ≫ e
    have hcoverU : Covered (e '' (U : Set (reducedClosedSubscheme Z))) := by
      have : Nonempty U := hU.to_subtype
      refine ⟨Unit, inferInstance, fun _ ↦ U.toScheme, fun _ ↦ u, ?_, ?_⟩
      · intro _
        refine ⟨isIntegral_of_isOpenImmersion U.ι, ?_, ?_, ?_, ?_⟩
        · have := b.smooth_restrict_smoothLocus
          let j := (reducedClosedSubscheme Z).homOfLE (inf_le_right : U ≤ b.smoothLocus)
          have hs : Smooth (j ≫ b.smoothLocus.ι ≫ b) := inferInstance
          have he : u ≫ a = U.ι ≫ b := Category.assoc _ _ _
          have hι : j ≫ b.smoothLocus.ι = U.ι := Scheme.homOfLE_ι _ _
          rw [he, ← hι, Category.assoc]
          exact hs
        · have hu : IsImmersion u := by dsimp [u, e]; infer_instance
          have : NoetherianSpace U := u.isEmbedding.isInducing.noetherianSpace
          infer_instance
        · dsimp [u, e]
          infer_instance
        · have hUflat : Flat (g ∣_ U) :=
            (g.flat_restrict_iff U).mpr fun x hx ↦
              (g.flat_restrict_iff D).mp hflat x (show g x ∈ D from hx.1)
          have hpb := (isPullback_morphismRestrict g U).flip.paste_horiz
            (IsPullback.of_hasPullback f e)
          rw [← hpb.isoPullback_inv_snd]
          infer_instance
      · intro t ht
        have htz : Set.range t ⊆ (Z : Set T) := fun _ hy ↦
          hrange.le (Set.image_subset_range _ _ (ht hy))
        have hk : e.ker ≤ t.ker := by
          change (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι.ker ≤ t.ker
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset t htz
        let l := IsClosedImmersion.lift e t hk
        have hl : l ≫ e = t := IsClosedImmersion.lift_fac _ _ _
        have hlu : Set.range l ⊆ Set.range U.ι := by
          rintro _ ⟨x, rfl⟩
          obtain ⟨y, hy, hye⟩ := ht (Set.mem_range_self x)
          have he : e (l x) = t x := by
            change (l ≫ e) x = t x
            rw [hl]
          rw [Scheme.Opens.range_ι, e.isClosedEmbedding.injective (he.trans hye.symm)]
          exact hy
        exact ⟨(), IsOpenImmersion.lift U.ι l hlu, by simp [u, ← Category.assoc, hl]⟩
    have hsplit : (Z : Set T) = e '' (U : Set (reducedClosedSubscheme Z)) ∪ R := by
      change (Z : Set T) = _ ∪ e '' (U : Set (reducedClosedSubscheme Z))ᶜ
      rw [← Set.image_union, Set.union_compl_self, Set.image_univ, hrange]
    rw [hsplit]
    exact join hcoverU (ih R hR)
  obtain ⟨J, hJ, S, r, hr, hc⟩ := cover ⊤
  let eq := Finite.equivFin J
  refine ⟨_, S ∘ eq.symm, fun k ↦ r (eq.symm k), fun k ↦ hr (eq.symm k), ?_⟩
  intro t _
  obtain ⟨k, s, hs⟩ := hc t (by simp)
  have he : eq.symm (eq k) = k := eq.symm_apply_apply k
  refine ⟨eq k, ?_⟩
  change ∃ s : Spec (.of K) ⟶ S (eq.symm (eq k)), s ≫ r (eq.symm (eq k)) = t
  rw [he]
  exact ⟨s, hs⟩

end HodgeAtoms
