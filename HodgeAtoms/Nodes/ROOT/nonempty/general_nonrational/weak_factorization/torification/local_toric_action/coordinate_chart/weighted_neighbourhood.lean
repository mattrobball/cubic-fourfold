module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.RecoveringMorphisms.Existence.PreimageOpen
import TauCeti.AlgebraicGeometry.Scheme.Opens
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.closed_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.closed_orbit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.etale_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.chart_restriction

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

variable (K : Type u) [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)

/-- An invariant principal neighbourhood of the point `q` on which a weighted coordinate system is
defined: a function `h` on the quotient, not vanishing at the image of `q`, whose pullback is a
multiple of every coordinate which does not vanish at `q`. -/
private theorem exists_invariant_multiple (V Q : Over 𝐒) [IsAffine V.left] [IsAffine Q.left]
    [ModObj 𝔾 V] (π : V ⟶ Q) (hinv : (γ[𝔾, V]).left ≫ π.left = (snd 𝔾 V).left ≫ π.left)
    (hgood : affineGoodQuotient 𝔾 V Q inferInstance π (by ext; exact hinv))
    (q : 𝟙_ (Over 𝐒) ⟶ V)
    (hq : ∀ d a, IsWeightFunction K V d a → q.left.appTop a ≠ 0 →
      ∃ b, IsWeightFunction K V (-d) b ∧ q.left.appTop b ≠ 0)
    {n : ℕ} (z : Fin n → Γ(V.left, ⊤)) (w : Fin n → ℤ) (hz : ∀ i, IsWeightFunction K V (w i) (z i))
    (hone : ∀ i j, q.left.appTop (z i) ≠ 0 → q.left.appTop (z j) ≠ 0 → i = j) :
    ∃ h : Γ(Q.left, ⊤), Set.range (q ≫ π).left.base ⊆ (Q.left.basicOpen h : Set Q.left) ∧
      ∀ i, q.left.appTop (z i) ≠ 0 → ∃ b, z i * b = π.left.appTop h := by
  let := V.hom.hironaka_sectionsAlgebra ⊤
  let := Q.hom.hironaka_sectionsAlgebra ⊤
  obtain ⟨q₀, -, hne, -⟩ := exists_value_unitPoint K V (specMap_sectionsAlgebra_top K V) q
  obtain ⟨r₀, -, hne', hmem⟩ :=
    exists_value_unitPoint K Q (specMap_sectionsAlgebra_top K Q) (q ≫ π)
  have hsub : ∀ h : Γ(Q.left, ⊤), q.left.appTop (π.left.appTop h) ≠ 0 →
      Set.range (q ≫ π).left.base ⊆ (Q.left.basicOpen h : Set Q.left) := by
    intro h hh y hy
    exact (hmem y hy h).mpr fun h0 => hh ((hne' h).mpr h0)
  by_cases hex : ∃ i, q.left.appTop (z i) ≠ 0
  · obtain ⟨i, hi⟩ := hex
    obtain ⟨b, hb, hqb⟩ := hq _ _ (hz i) hi
    have h0 := (hz i).mul hb
    rw [add_neg_cancel] at h0
    obtain ⟨h, hh⟩ := exists_of_isWeightFunction_zero K V Q π hinv hgood _ h0
    refine ⟨h, hsub h ?_, fun i' hi' => ⟨b, by rw [hh, hone i' i hi' hi]⟩⟩
    rw [hh, ne_eq, hne, map_mul]
    exact mul_ne_zero (fun h => hi ((hne _).mpr h)) (fun h => hqb ((hne _).mpr h))
  · refine ⟨1, ?_, fun i hi => absurd ⟨i, hi⟩ hex⟩
    rw [Scheme.basicOpen_one]
    exact Set.subset_univ _

/-- Let `V` be an affine smooth integral scheme over an algebraically closed field of
characteristic zero, with an action of `𝔾ₘ` and an affine good quotient `Q`, and let `p` be a
rational point. Over an affine open neighbourhood `Q'` of the image of `p` in `Q` there is a point
`q` with closed orbit and the same image, and étale coordinates `z i` of pure weights `w i` near
`q`, such that a coordinate is invertible or vanishes at `q`; either there are none, or
one of them has nonzero weight. A point of `𝔾ₘ` which does not change the coordinates of `q`
fixes `q`. -/
theorem exists_weighted_neighbourhood [IsAlgClosed K] [CharZero K] (V Q : Over 𝐒)
    [IsAffine V.left] [IsIntegral V.left] [LocallyOfFiniteType V.hom] [IsAffine Q.left]
    [IsIntegral Q.left] [LocallyOfFiniteType Q.hom] [actV : ModObj 𝔾 V] (π : V ⟶ Q)
    (hπ : actV.smul ≫ π = snd 𝔾 V ≫ π) (hgood : affineGoodQuotient 𝔾 V Q actV π hπ)
    (n : ℕ) [SmoothOfRelativeDimension n V.hom] (p : 𝟙_ (Over 𝐒) ⟶ V) :
    ∃ (V' Q' : Over 𝐒) (_ : IsAffine V'.left) (_ : IsIntegral V'.left)
      (_ : LocallyOfFiniteType V'.hom) (_ : IsAffine Q'.left) (_ : IsIntegral Q'.left)
      (_ : LocallyOfFiniteType Q'.hom) (actV' : ModObj 𝔾 V') (i : V' ⟶ V) (j : Q' ⟶ Q)
      (π' : V' ⟶ Q') (hπ' : actV'.smul ≫ π' = snd 𝔾 V' ≫ π') (q : 𝟙_ (Over 𝐒) ⟶ V')
      (z : Fin n → Γ(V'.left, ⊤)) (w : Fin n → ℤ) (I : Set (Fin n)),
      affineGoodQuotient 𝔾 V' Q' actV' π' hπ' ∧ IsModHom 𝔾 i ∧ IsOpenImmersion i.left ∧
      IsOpenImmersion j.left ∧ π' ≫ j = i ≫ π ∧ IsPullback i.left π'.left π.left j.left ∧
      q ≫ π' ≫ j = p ≫ π ∧ (∀ i, IsWeightFunction K V' (w i) (z i)) ∧ (∀ i ∈ I, IsUnit (z i)) ∧
      (∀ i, i ∉ I → q.left.appTop (z i) = 0) ∧
      ((∀ i, q.left.appTop (z i) = 0) ∨ ∃ i₀ ∈ I, w i₀ ≠ 0) ∧
      IsClosed (Set.range (TauCeti.orbitMap 𝔾 q).left.base) ∧
      (∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾,
        (∀ i, (q ≫ (TauCeti.translation V' t).hom).left.appTop (z i) = q.left.appTop (z i)) →
          q ≫ (TauCeti.translation V' t).hom = q) ∧
      ∃ (O : V'.left.Opens) (h : V'.left ⟶ Spec (CommRingCat.of (MvPolynomial (Fin n) K))),
        Set.range q.left.base ⊆ (O : Set V'.left) ∧
        h ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K))) = V'.hom ∧
        (∀ i, h.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) = z i) ∧ Etale (O.ι ≫ h) := by
  have hinv : (γ[𝔾, V]).left ≫ π.left = (snd 𝔾 V).left ≫ π.left := congrArg CommaMorphism.left hπ
  obtain ⟨q, hqp, hsymm⟩ := exists_point_symmetric_weights K V Q π hinv hgood p
  obtain ⟨z, w, k, hzw, hk, hcase, O, h, hqO, hh, hhz, het⟩ :=
    exists_etale_weighted_coordinates K V Q π hinv hgood n q hsymm
  have hone : ∀ i j, q.left.appTop (z i) ≠ 0 → q.left.appTop (z j) ≠ 0 → i = j := by
    intro i j hi hj
    rcases hcase with ⟨-, h0⟩ | ⟨-, i₀, -, -, h0⟩
    · exact absurd (h0 i) hi
    · have h1 : i = i₀ := by
        by_contra hne
        exact hi (h0 i hne)
      have h2 : j = i₀ := by
        by_contra hne
        exact hj (h0 j hne)
      rw [h1, h2]
  obtain ⟨c, hqc, hc⟩ := exists_invariant_multiple K V Q π hinv hgood q hsymm z w hzw hone
  have hS : Nonempty 𝐒 := inferInstanceAs (Nonempty (PrimeSpectrum K))
  obtain ⟨V', Q', a₁, a₂, a₃, b₁, b₂, b₃, actV', i, j, π', hπ', q', hgood', hmod, hi, hj, hjr,
    hcomm, hpull, hq'⟩ := exists_affine_restriction 𝔾 V Q π hπ hgood (Q.left.basicOpen c)
      ((isAffineOpen_top Q.left).basicOpen c) q hqc
  have hval : ∀ a, q'.left.appTop (i.left.appTop a) = q.left.appTop a := by
    intro a
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, hq']
  have hmono : Mono i := Over.mono_of_mono_left i
  have hcu : IsUnit (j.left.appTop c) := by
    suffices h0 : (⊤ : Q'.left.Opens) ≤ Q'.left.basicOpen (j.left.appTop c) by
      have h2 := Scheme.isUnit_res_of_le_basicOpen Q'.left (j.left.appTop c) h0
      have h3 : Q'.left.presheaf.map (homOfLE (h0.trans (Q'.left.basicOpen_le _))).op = 𝟙 _ :=
        Q'.left.presheaf.map_id _
      rw [h3] at h2
      exact h2
    have h1 : j.left ⁻¹ᵁ Q.left.basicOpen c = Scheme.basicOpen _ (j.left.appTop c) :=
      Scheme.preimage_basicOpen j.left c
    rw [← h1]
    intro x _
    exact (hjr ▸ Set.mem_range_self x : j.left x ∈ (Q.left.basicOpen c : Set Q.left))
  have htr : ∀ t : 𝟙_ (Over 𝐒) ⟶ 𝔾, q' ≫ (TauCeti.translation V' t).hom ≫ i =
      q ≫ (TauCeti.translation V t).hom := by
    intro t
    rw [TauCeti.translation_hom_comp, ← Category.assoc, hq']
  refine ⟨V', Q', a₁, a₂, a₃, b₁, b₂, b₃, actV', i, j, π', hπ', q', fun m => i.left.appTop (z m), w,
    {m | q.left.appTop (z m) ≠ 0}, hgood', hmod, hi, hj, hcomm, hpull, ?_,
    fun m => (hzw m).pullback i, fun m hm => ?_, fun m hm => (hval _).trans (not_not.mp hm), ?_, ?_,
    fun t ht => ?_, i.left ⁻¹ᵁ O, i.left ≫ h, ?_, ?_, fun m => ?_, ?_⟩
  · rw [hcomm, ← Category.assoc, hq', hqp]
  · obtain ⟨b, hb⟩ := hc m hm
    refine isUnit_of_mul_isUnit_left (y := i.left.appTop b) ?_
    have h1 : i.left.appTop (π.left.appTop c) = π'.left.appTop (j.left.appTop c) := by
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        ← Scheme.Hom.comp_appTop, ← Over.comp_left, ← Over.comp_left, hcomm]
    rw [← map_mul, hb, h1]
    exact hcu.map _
  · rcases hcase with ⟨-, h0⟩ | ⟨hk0, i₀, hw, hz₀, -⟩
    · exact Or.inl fun m => (hval _).trans (h0 m)
    · exact Or.inr ⟨i₀, hz₀, hw ▸ hk0⟩
  · have h1 := isClosed_orbit_of_symmetric_weights K V Q π hinv hgood q hsymm
    have h2 : TauCeti.orbitMap 𝔾 q' ≫ i = TauCeti.orbitMap 𝔾 q := by
      rw [TauCeti.orbitMap_comp, hq']
    have h3 : Set.range (TauCeti.orbitMap 𝔾 q').left.base =
        i.left.base ⁻¹' Set.range (TauCeti.orbitMap 𝔾 q).left.base := by
      rw [← h2]
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨y, rfl⟩
      · rintro ⟨y, hy⟩
        exact ⟨y, i.left.isOpenEmbedding.injective hy⟩
    rw [h3]
    exact h1.preimage i.left.continuous
  · rw [← cancel_mono i, Category.assoc, htr, hq']
    refine translation_unitPoint_of_weights K V Q π hinv hgood q k hk t ?_
    rcases hcase with ⟨hk0, -⟩ | ⟨-, i₀, hw, hz₀, -⟩
    · exact Or.inl hk0
    · refine Or.inr ⟨z i₀, hw ▸ hzw i₀, hz₀, ?_⟩
      have h1 := ht i₀
      rw [hval, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left,
        Category.assoc, htr] at h1
      exact h1
  · rintro _ ⟨x, rfl⟩
    refine hqO ⟨x, ?_⟩
    rw [← hq']
    rfl
  · rw [Category.assoc, hh, Over.w i]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hhz]
  · have h1 : (i.left ⁻¹ᵁ O).ι ≫ i.left ≫ h = (i.left ∣_ O) ≫ O.ι ≫ h := by
      rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
    rw [h1]
    infer_instance

end HodgeAtoms
