module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- If the pullback of `ρ` along an open immersion `j` is an isomorphism, then `ρ` is an
isomorphism over the image of `j`, and the preimage of that image lies in the image of the
pulled back morphism `k`. -/
theorem isIso_morphismRestrict_opensRange_of_isPullback {L A W P : Scheme.{u}} {k : L ⟶ W}
    {i : L ⟶ A} [IsIso i] {ρ : W ⟶ P} {j : A ⟶ P} [IsOpenImmersion j]
    (h : IsPullback k i ρ j) :
    IsIso (ρ ∣_ j.opensRange) ∧ (ρ ⁻¹ᵁ j.opensRange : Set W) ⊆ Set.range k := by
  have h2 : IsPullback k (i ≫ j.isoOpensRange.hom) ρ j.opensRange.ι :=
    h.of_iso (Iso.refl _) (Iso.refl _) j.isoOpensRange (Iso.refl _) (by simp) (by simp)
      (by simp) (by simp)
  have h' := (isPullback_morphismRestrict ρ j.opensRange).flip
  let e := h'.isoIsPullback _ _ h2
  have h1 : e.hom ≫ (i ≫ j.isoOpensRange.hom) = ρ ∣_ j.opensRange :=
    h'.isoIsPullback_hom_snd _ _ h2
  have h3 : e.hom ≫ k = (ρ ⁻¹ᵁ j.opensRange).ι := h'.isoIsPullback_hom_fst _ _ h2
  refine ⟨?_, fun x hx => ?_⟩
  · rw [← h1]
    infer_instance
  · refine ⟨e.hom ⟨x, hx⟩, ?_⟩
    change (e.hom ≫ k) ⟨x, hx⟩ = x
    rw [h3]
    rfl

/-- A morphism with the same rational map as a partial isomorphism agrees with it on its source. -/
theorem source_ι_comp_eq_of_toRationalMap_eq {S X Y : Scheme.{0}} (sX : X ⟶ S) (sY : Y ⟶ S)
    [IsReduced X] [IsSeparated sY] (φ : X.PartialIso Y) (hφ : φ.IsOver sX sY) (f : X ⟶ Y)
    (hf : f ≫ sY = sX) (h : f.toRationalMap = φ.toRationalMap) :
    φ.source.ι ≫ f = φ.toPartialMap.hom := by
  haveI := Scheme.Hom.isOver_toPartialMap (f := f) (sX := sX) (sY := sY) hf
  haveI : φ.toPartialMap.IsOver sX sY := Scheme.PartialMap.isOver_iff.mpr (by
    change (φ.iso.hom ≫ φ.target.ι) ≫ sY = φ.source.ι ≫ sX
    rw [Category.assoc]
    exact hφ)
  have h' := (Scheme.PartialMap.equiv_iff_of_isSeparated_of_le sX sY (f := f.toPartialMap)
    (g := φ.toPartialMap) (W := φ.source) φ.dense_source le_top le_rfl).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h)
  have e1 : X.homOfLE (le_top : φ.source ≤ ⊤) ≫ X.topIso.hom = φ.source.ι := by
    rw [Scheme.topIso_hom, Scheme.homOfLE_ι]
  have e2 : X.homOfLE (le_refl φ.source) = 𝟙 _ := Scheme.homOfLE_rfl _ _
  change X.homOfLE (le_top : φ.source ≤ ⊤) ≫ X.topIso.hom ≫ f =
    X.homOfLE (le_refl φ.source) ≫ φ.toPartialMap.hom at h'
  rw [← Category.assoc, e1, e2] at h'
  exact h'.trans (Category.id_comp _)

/-- A proper morphism from an integral scheme which agrees with a partial isomorphism on its
source is an isomorphism over the target of the partial isomorphism. -/
theorem isIso_morphismRestrict_target {X Y : Scheme.{0}} [IsIntegral X] (f : X ⟶ Y) [IsProper f]
    (φ : X.PartialIso Y) (h : φ.source.ι ≫ f = φ.iso.hom ≫ φ.target.ι) :
    IsIso (f ∣_ φ.target) := by
  have hr : Set.range (φ.iso.inv ≫ φ.source.ι) ⊆ Set.range (f ⁻¹ᵁ φ.target).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    have e : (φ.iso.inv ≫ φ.source.ι) ≫ f = φ.target.ι := by
      rw [Category.assoc, h, Iso.inv_hom_id_assoc]
    have e' : f ((φ.iso.inv ≫ φ.source.ι) y) = φ.target.ι y :=
      congrArg (fun q : φ.target.toScheme ⟶ Y => q y) e
    change f ((φ.iso.inv ≫ φ.source.ι) y) ∈ φ.target
    rw [e']
    exact y.2
  let σ : φ.target.toScheme ⟶ (f ⁻¹ᵁ φ.target).toScheme :=
    IsOpenImmersion.lift (f ⁻¹ᵁ φ.target).ι (φ.iso.inv ≫ φ.source.ι) hr
  have hσ : σ ≫ (f ⁻¹ᵁ φ.target).ι = φ.iso.inv ≫ φ.source.ι := IsOpenImmersion.lift_fac _ _ _
  have hsec : σ ≫ (f ∣_ φ.target) = 𝟙 _ := by
    rw [← cancel_mono φ.target.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hσ, h,
      Iso.inv_hom_id_assoc, Category.id_comp]
  haveI : IsOpenImmersion (σ ≫ (f ⁻¹ᵁ φ.target).ι) := by
    rw [hσ]
    infer_instance
  haveI : IsOpenImmersion σ := IsOpenImmersion.of_comp σ (f ⁻¹ᵁ φ.target).ι
  haveI : IsClosedImmersion (σ ≫ (f ∣_ φ.target)) := by
    rw [hsec]
    infer_instance
  haveI : IsClosedImmersion σ := IsClosedImmersion.of_comp σ (f ∣_ φ.target)
  have hY : Nonempty Y := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    exact ⟨f x⟩
  obtain ⟨y, hy⟩ : Nonempty φ.target.toScheme := by
    obtain ⟨y, -, hy⟩ := φ.dense_target.inter_open_nonempty Set.univ isOpen_univ
      ⟨Classical.choice hY, trivial⟩
    exact ⟨⟨y, hy⟩⟩
  haveI : Nonempty (f ⁻¹ᵁ φ.target).toScheme := ⟨σ ⟨y, hy⟩⟩
  have hsurj : Set.range σ = Set.univ :=
    IsClopen.eq_univ ⟨σ.isClosedEmbedding.isClosed_range, σ.isOpenEmbedding.isOpen_range⟩
      ⟨_, ⟨⟨y, hy⟩, rfl⟩⟩
  haveI : Surjective σ := ⟨Set.range_eq_univ.mp hsurj⟩
  haveI : IsIso σ := (isIso_iff_isOpenImmersion_and_epi_base σ).mpr
    ⟨inferInstance, (TopCat.epi_iff_surjective _).mpr σ.surjective⟩
  have e : f ∣_ φ.target = inv σ := by
    rw [← cancel_epi σ, hsec, IsIso.hom_inv_id]
  rw [e]
  infer_instance

end HodgeAtoms
