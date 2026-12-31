module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.W
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod

@[expose] public section


open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical





lemma hOpenOfCharts (a' b' : ℕ) (i1 : Fin (a' + 1)) (i2 : Fin (b' + 1))
    (hcond : (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inl : Fin a' → Fin a' ⊕ Fin b')).toRingHom) ≫
        ProjectiveSpace.chart i1) ≫ (P a').hom =
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inr : Fin b' → Fin a' ⊕ Fin b')).toRingHom) ≫
        ProjectiveSpace.chart i2) ≫ (P b').hom) :
    let φ := pullback.lift
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inl : Fin a' → Fin a' ⊕ Fin b')).toRingHom) ≫
        ProjectiveSpace.chart i1)
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := ℂ) (Sum.inr : Fin b' → Fin a' ⊕ Fin b')).toRingHom) ≫
        ProjectiveSpace.chart i2) hcond
    IsOpenImmersion φ ∧
      Set.range φ = (pullback.fst (P a').hom (P b').hom ⁻¹ᵁ ProjectiveSpace.U a' ℂ i1 ⊓
        pullback.snd (P a').hom (P b').hom ⁻¹ᵁ ProjectiveSpace.U b' ℂ i2 : Set (W a' b')) := by
  intro φ
  let c1 := ProjectiveSpace.chart (n := a') (R := ℂ) i1
  let c2 := ProjectiveSpace.chart (n := b') (R := ℂ) i2
  let mid := pullback (c1 ≫ (P a').hom) (P b').hom
  let φ1 : mid ⟶ W a' b' :=
    pullback.lift (pullback.fst (c1 ≫ (P a').hom) (P b').hom ≫ c1)
      (pullback.snd (c1 ≫ (P a').hom) (P b').hom)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hpb1 : IsPullback φ1 (pullback.fst (c1 ≫ (P a').hom) (P b').hom)
      (pullback.fst (P a').hom (P b').hom) c1 := by
    have hOut : IsPullback (φ1 ≫ pullback.snd (P a').hom (P b').hom)
        (pullback.fst (c1 ≫ (P a').hom) (P b').hom) (P b').hom (c1 ≫ (P a').hom) := by
      have hsnd : φ1 ≫ pullback.snd (P a').hom (P b').hom =
          pullback.snd (c1 ≫ (P a').hom) (P b').hom := pullback.lift_snd _ _ _
      rw [hsnd]
      exact (IsPullback.of_hasPullback _ _).flip
    exact IsPullback.of_right hOut (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback _ _).flip
  have hc1_open : IsOpenImmersion c1 :=
    inferInstanceAs (IsOpenImmersion (ProjectiveSpace.chart (n := a') (R := ℂ) i1))
  have hc2_open : IsOpenImmersion c2 :=
    inferInstanceAs (IsOpenImmersion (ProjectiveSpace.chart (n := b') (R := ℂ) i2))
  have : IsOpenImmersion φ1 := MorphismProperty.of_isPullback hpb1.flip hc1_open
  let φ2 : Spec (CommRingCat.of (MvPolynomial (Fin a' ⊕ Fin b') ℂ)) ⟶ mid :=
    pullback.lift (Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inl).toRingHom))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr).toRingHom) ≫ c2) (by
        dsimp only [c1, c2]; exact (Category.assoc _ _ _).symm.trans hcond)
  have hpb2 : IsPullback φ2
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr).toRingHom))
      (pullback.snd (c1 ≫ (P a').hom) (P b').hom) c2 := by
    have hOut : IsPullback (φ2 ≫ pullback.fst (c1 ≫ (P a').hom) (P b').hom)
        (Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr).toRingHom))
        (c1 ≫ (P a').hom) (c2 ≫ (P b').hom) := by
      have hfst : φ2 ≫ pullback.fst (c1 ≫ (P a').hom) (P b').hom =
          Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inl).toRingHom) :=
        pullback.lift_fst _ _ _
      rw [hfst, hToSpec a', hToSpec b']
      dsimp only [c1, c2]
      rw [ProjectiveSpace.chart_toSpec, ProjectiveSpace.chart_toSpec]
      exact hSumPB a' b'
    exact IsPullback.of_right hOut (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback _ _)
  have : IsOpenImmersion φ2 := MorphismProperty.of_isPullback hpb2.flip hc2_open
  have hFac : φ2 ≫ φ1 = φ := by
    apply pullback.hom_ext
    · dsimp only [φ, φ1, φ2]
      erw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst]; rfl
    · dsimp only [φ, φ1, φ2]
      erw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact (pullback.lift_snd _ _ _).symm
  have : IsOpenImmersion φ := by rw [← hFac]; exact IsOpenImmersion.comp φ2 φ1
  refine ⟨inferInstance, ?_⟩
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨?_, ?_⟩
    · change (φ ≫ pullback.fst (P a').hom (P b').hom) p ∈ ProjectiveSpace.U a' ℂ i1
      dsimp only [φ]
      erw [pullback.lift_fst]
      change ProjectiveSpace.chart i1 _ ∈ ProjectiveSpace.U a' ℂ i1
      rw [← ProjectiveSpace.opensRange_chart]
      exact Set.mem_range_self _
    · change (φ ≫ pullback.snd (P a').hom (P b').hom) p ∈ ProjectiveSpace.U b' ℂ i2
      dsimp only [φ]
      erw [pullback.lift_snd]
      change ProjectiveSpace.chart i2 _ ∈ ProjectiveSpace.U b' ℂ i2
      rw [← ProjectiveSpace.opensRange_chart]
      exact Set.mem_range_self _
  · rintro ⟨hy1, hy2⟩
    rw [← ProjectiveSpace.opensRange_chart] at hy1 hy2
    obtain ⟨p1, hp1⟩ := hy1
    obtain ⟨p2, hp2⟩ := hy2
    have h1 : y ∈ Set.range φ1 := by
      obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback y p1 hp1.symm
      refine ⟨hpb1.isoPullback.inv z, ?_⟩
      change (hpb1.isoPullback.inv ≫ φ1) z = y
      rw [IsPullback.isoPullback_inv_fst hpb1]; exact hz1
    obtain ⟨y1, rfl⟩ := h1
    have h2 : y1 ∈ Set.range φ2 := by
      have hy1_2 : (pullback.snd (c1 ≫ (P a').hom) (P b').hom) y1 = c2 p2 := by
        have hEq : φ1 ≫ pullback.snd (P a').hom (P b').hom =
            pullback.snd (c1 ≫ (P a').hom) (P b').hom := pullback.lift_snd _ _ _
        rw [← hEq, Scheme.Hom.comp_apply]; exact hp2.symm
      obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback y1 p2 hy1_2
      refine ⟨hpb2.isoPullback.inv z, ?_⟩
      change (hpb2.isoPullback.inv ≫ φ2) z = y1
      rw [IsPullback.isoPullback_inv_fst hpb2]; exact hz1
    obtain ⟨p, rfl⟩ := h2
    exact ⟨p, by rw [← hFac]; rfl⟩


end BidegProj
end
end HodgeAtoms
end
