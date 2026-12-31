module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import StacksFrontier.AlgebraicGeometry.Smooth.StrongLifting
public import StacksFrontier.AlgebraicGeometry.Smooth.FormallySmoothScheme
public import StacksFrontier.AlgebraicGeometry.Thickenings.BaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.Immersions
public import StacksFrontier.AlgebraicGeometry.Quot.NumericalSubstackLocus
public import StacksFrontier.Deformation.Artin.Obstruction.NaiveVersalityOpenRestriction

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `Spec B' -> Spec B` be induced by a small extension of local Artinian rings, and let
`f' : X' ⟶ Spec B'` be a family restricting to `f : X ⟶ Spec B` over `B`. Markings of `f` that
lie in smooth opens `U j` of `X'` lift to markings of `f'` in the smooth locus, and stay
pairwise disjoint. -/
theorem exists_section_lifts_of_smooth_open
    {B' B : Type u} [CommRing B'] [CommRing B] (φ : B' →+* B)
    [IsLocalRing B']
    (hφ : Stacks.InfinitesimalLifting.IsSmallExtension (CommRingCat.ofHom φ))
    {X X' : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of B)}
    {f' : X' ⟶ Spec (CommRingCat.of B')} (p : X ⟶ X')
    [LocallyOfFinitePresentation f']
    (hsq : IsPullback p f f' (Spec.map (CommRingCat.ofHom φ)))
    (n : ℕ) (s : Fin n → (Spec (CommRingCat.of B) ⟶ X))
    (hs : ∀ j, s j ≫ f = 𝟙 (Spec (CommRingCat.of B)))
    (hdisj : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j)))
    (U : Fin n → X'.Opens)
    (hU_aff : ∀ j, IsAffine (U j).toScheme)
    (hU : ∀ j, Set.range (s j ≫ p) ⊆ (U j : Set X'))
    (hsmoothU : ∀ j, Smooth ((U j).ι ≫ f')) :
    ∃ s' : Fin n → (Spec (CommRingCat.of B') ⟶ X'),
      (∀ j, s' j ≫ f' = 𝟙 (Spec (CommRingCat.of B'))) ∧
      (∀ j, Spec.map (CommRingCat.ofHom φ) ≫ s' j = s j ≫ p) ∧
      (∀ j, Set.range (s' j) ⊆ f'.smoothLocus) ∧
      Pairwise fun i j => Disjoint (Set.range (s' i)) (Set.range (s' j)) := by
  classical
  let iS : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B') :=
    Spec.map (CommRingCat.ofHom φ)
  have hsurj : Function.Surjective φ := by
    simpa only [CommRingCat.hom_ofHom] using
      (hφ.2.2.2.2.1 : Function.Surjective (CommRingCat.ofHom φ).hom)
  have hsurjCat : Function.Surjective (CommRingCat.ofHom φ) := by
    simpa using hsurj
  have hclosedS : IsClosedImmersion iS :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom φ) hsurjCat
  have hsqzero := Stacks.InfinitesimalLifting.IsSmallExtension.isSquareZeroSurjection
    (CommRingCat.ofHom φ) hφ
  have hker : (RingHom.ker (CommRingCat.ofHom φ).hom) ^ 2 = ⊥ := hsqzero.2.2.2
  have hkerApp : RingHom.ker (Scheme.Hom.appTop iS).hom ^ 2 = ⊥ :=
    Stacks.Smooth.ker_specMap_appTop_pow_eq_bot (CommRingCat.ofHom φ) hker
  haveI : IsClosedImmersion iS := hclosedS
  have hqc : QuasiCompact iS :=
    ((Stacks.AlgebraicGeometry.isClosedImmersion_finiteType_and_isImmersion_locallyOfFiniteType).1
      iS).2
  haveI : QuasiCompact iS := hqc
  have hkerSheaf : iS.ker ^ 2 = ⊥ :=
    (Stacks.Smooth.ker_pow_eq_bot_iff_of_isAffine iS 2).mpr hkerApp
  have hfin : Stacks.Thickenings.IsFiniteOrderThickening iS :=
    ⟨hclosedS, 1, by simpa using hkerSheaf⟩
  have hthickS : Stacks.Thickenings.IsThickening iS := hfin.isThickening
  have hsurjS : Function.Surjective iS.base := hthickS.2
  have hthickP : Stacks.Thickenings.IsThickening p :=
    Stacks.Thickenings.isThickening_of_isPullback hsq hthickS
  have hinjP : Function.Injective p :=
    hthickP.1.isClosedEmbedding.injective
  -- Each marking of the closed family factors through its chosen open.
  have hfactor : ∀ j, ∃ l : Spec (CommRingCat.of B) ⟶ (U j).toScheme,
      l ≫ (U j).ι = s j ≫ p := by
    intro j
    exact (Stacks.AlgebraicGeometry.Scheme.Opens.exists_comp_ι_eq_iff_range_subset
      (U j) (s j ≫ p)).mpr (hU j)
  choose l hl using hfactor
  have hlift : ∀ j, ∃ b : Spec (CommRingCat.of B') ⟶ (U j).toScheme,
      b ≫ ((U j).ι ≫ f') = 𝟙 (Spec (CommRingCat.of B')) ∧ iS ≫ b = l j := by
    intro j
    haveI : IsAffine (U j).toScheme := hU_aff j
    have hcomm : l j ≫ ((U j).ι ≫ f') = iS ≫ 𝟙 (Spec (CommRingCat.of B')) := by
      rw [Category.comp_id]
      calc l j ≫ ((U j).ι ≫ f') = (l j ≫ (U j).ι) ≫ f' := (Category.assoc _ _ _).symm
        _ = (s j ≫ p) ≫ f' := by rw [hl j]
        _ = s j ≫ (p ≫ f') := by rw [Category.assoc]
        _ = s j ≫ (f ≫ iS) := by rw [hsq.w]
        _ = (s j ≫ f) ≫ iS := (Category.assoc _ _ _).symm
        _ = iS := by rw [hs j, Category.id_comp]
        _ = iS ≫ 𝟙 (Spec (CommRingCat.of B')) := by rw [Category.comp_id]
    exact Stacks.Smooth.exists_lift_of_isClosedImmersion_of_surjective
      ((U j).ι ≫ f') (i := iS) hsurjS (l j) (𝟙 (Spec (CommRingCat.of B'))) hcomm
  choose b hb_sec hb_lift using hlift
  let s' : Fin n → (Spec (CommRingCat.of B') ⟶ X') := fun j => b j ≫ (U j).ι
  have hsec : ∀ j, s' j ≫ f' = 𝟙 (Spec (CommRingCat.of B')) := by
    intro j
    change (b j ≫ (U j).ι) ≫ f' = 𝟙 _
    rw [Category.assoc]
    exact hb_sec j
  have hred : ∀ j, iS ≫ s' j = s j ≫ p := by
    intro j
    change iS ≫ (b j ≫ (U j).ι) = s j ≫ p
    rw [← Category.assoc, hb_lift j, hl j]
  have hU_smooth : ∀ j, (U j : Set X') ⊆ f'.smoothLocus := by
    intro j
    have hpre : (U j).ι ⁻¹ᵁ f'.smoothLocus = ((U j).ι ≫ f').smoothLocus :=
      Scheme.Hom.preimage_smoothLocus_eq (U j).ι f'
    have htop : ((U j).ι ≫ f').smoothLocus = ⊤ := Scheme.Hom.smoothLocus_eq_top _
    rw [htop] at hpre
    intro x hx
    have hx' : x ∈ Set.range (U j).ι := by
      rw [Scheme.Opens.range_ι]
      exact hx
    obtain ⟨u, rfl⟩ := hx'
    have hu : u ∈ (U j).ι ⁻¹ᵁ f'.smoothLocus := by
      rw [hpre]
      trivial
    exact hu
  have hrange : ∀ j, Set.range (s' j) ⊆ f'.smoothLocus := by
    intro j
    rintro y ⟨t, rfl⟩
    apply hU_smooth j
    rw [← Scheme.Opens.range_ι (U j)]
    exact ⟨b j t, rfl⟩
  have hdisj' : Pairwise fun i j => Disjoint (Set.range (s' i)) (Set.range (s' j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro y ⟨t_i, rfl⟩ ⟨t_j, ht_j⟩
    haveI : IsArtinianRing B' := hφ.2.2.1
    have hti : t_i = t_j :=
      Stacks.Deformation.Artin.subsingleton_spec_of_isArtinianRing B' t_i t_j
    subst hti
    haveI : IsLocalRing B := hφ.2.1
    haveI : IsArtinianRing B := hφ.2.2.2.1
    let t0 : Spec (CommRingCat.of B) := IsLocalRing.closedPoint B
    have hti0 : iS t0 = t_i :=
      Stacks.Deformation.Artin.subsingleton_spec_of_isArtinianRing B' (iS t0) t_i
    have hpi : p (s i t0) = s' i t_i := by
      have h := congrArg (fun (g : Spec (CommRingCat.of B) ⟶ X') => g t0) (hred i)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
      rw [hti0] at h
      exact h.symm
    have hpj : p (s j t0) = s' i t_i := by
      have h := congrArg (fun (g : Spec (CommRingCat.of B) ⟶ X') => g t0) (hred j)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
      rw [hti0] at h
      exact h.symm.trans ht_j
    have heq : s i t0 = s j t0 := hinjP (hpi.trans hpj.symm)
    exact (Set.disjoint_left.mp (hdisj hij) ⟨t0, heq⟩) ⟨t0, rfl⟩
  exact ⟨s', hsec, hred, hrange, hdisj'⟩

end HodgeAtoms.Stack
