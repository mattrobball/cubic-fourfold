module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
public import Hironaka.Scheme.BlowUp.UniversalProperty
import Hironaka.Scheme.BlowUp.Composite.Transition
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import Hironaka.Scheme.BlowUp.ProductCenter
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Hironaka.Scheme.BlowUp.AffineBlowUp.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import Hironaka.Scheme.IdealSheaf.StalkIdeal
import Hironaka.Scheme.BlowUpSequence.Functoriality
import Hironaka.Scheme.BlowUp.FlatBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.blowup_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.stalk_ideal_spread
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- The coordinate ideal `(t)` on `𝔸(PUnit; Y)` pulls back to zero along the
zero section `homOfVector f 0`: the coordinate map is evaluation at `0`. -/
private theorem tIdeal_comap_zeroSection {Y X₁ : Scheme.{u}} (f : X₁ ⟶ Y) :
    ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
        (AffineSpace.toSpecMvPoly PUnit Y)).comap
        (AffineSpace.homOfVector f (fun _ => 0)) = ⊥ := by
  rw [← Scheme.IdealSheafData.comap_comp, AffineSpace.homOfVector_toSpecMvPoly]
  show (specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
      (X₁.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((algebraMap ℤ Γ(X₁, ⊤)).comp
          ULift.ringEquiv.toRingHom) (fun _ => (0 : Γ(X₁, ⊤)))))) = ⊥
  rw [Scheme.IdealSheafData.comap_comp, comap_specIdealSheaf_Spec_map]
  have hev : Ideal.map (MvPolynomial.eval₂Hom ((algebraMap ℤ Γ(X₁, ⊤)).comp
        ULift.ringEquiv.toRingHom) (fun _ => (0 : Γ(X₁, ⊤))))
      (Ideal.span {MvPolynomial.X PUnit.unit}) = ⊥ := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  rw [hev]
  simp only [specIdealSheaf, Ideal.map_bot]
  rw [← Scheme.IdealSheafData.comap_bot]
  congr 1
  apply Scheme.IdealSheafData.ext
  funext U
  simp [Scheme.IdealSheafData.ofIdealTop_ideal]

/-- (JOB 3a) The zero-section lift to the blow-up of `J + (t)` on `Y × A¹`:
for `f : X₁ ⟶ Y` the blow-up of `J` and `w : W ⟶ 𝔸(PUnit; Y)` the blow-up of
the ideal `J·O + (t)`, the morphism `(f, 0) : X₁ ⟶ 𝔸(PUnit; Y)` lifts uniquely
to `s : X₁ ⟶ W`, because its pullback of `J + (t)` is the pullback of `J`. -/
theorem exists_zeroSectionLift {Y X₁ W : Scheme.{u}} (J : Y.IdealSheafData)
    (f : X₁ ⟶ Y) (hf : IsBlowUp J f)
    (w : W ⟶ AffineSpace PUnit Y)
    (hw : IsBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))) w) :
    ∃! s : X₁ ⟶ W, s ≫ w = AffineSpace.homOfVector f (fun _ => 0) := by
  have hadm : ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)))).comap
        (AffineSpace.homOfVector f (fun _ => 0))).IsInvertible := by
    rw [Scheme.IdealSheafData.comap_sup, tIdeal_comap_zeroSection, sup_bot_eq,
      ← Scheme.IdealSheafData.comap_comp, AffineSpace.homOfVector_over]
    exact hf.admissible
  exact hw.existsUnique_lift _ hadm

/-- At a point of the zero section, the stalk ideals of the pullbacks of `J`
and of `J + (t)` to `W` agree: the generator of the invertible pullback of
`J + (t)` decomposes into a `J`-part and a `(t)`-part, the `(t)`-part dies
under the zero section, and the determinant trick (the `J`-part is a unit
multiple of the generator) puts the generator in the `J`-stalk. -/
private theorem stalkIdeal_eq_zeroSection {Y X₁ W : Scheme.{u}} (J : Y.IdealSheafData)
    (f : X₁ ⟶ Y) (hf : IsBlowUp J f)
    (w : W ⟶ AffineSpace PUnit Y)
    (hw : IsBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))) w)
    (s : X₁ ⟶ W) (hs : s ≫ w = AffineSpace.homOfVector f (fun _ => 0)) (x : X₁) :
    ((J.comap (AffineSpace PUnit Y ↘ Y)).comap w).stalkIdeal (s x) =
      ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap w).stalkIdeal (s x)) := by
  have hML : (J.comap (AffineSpace PUnit Y ↘ Y)).comap w ≤
      (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap w) :=
    Scheme.IdealSheafData.comap_mono w le_sup_left
  obtain ⟨ℓ, hℓNZD, hℓspan⟩ :=
    hw.admissible.exists_mem_nonZeroDivisors_stalkIdeal_eq_span (s x)
  have hIg0 : (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap
        (AffineSpace.homOfVector f (fun _ => 0))) = J.comap f := by
    rw [Scheme.IdealSheafData.comap_sup, tIdeal_comap_zeroSection, sup_bot_eq,
      ← Scheme.IdealSheafData.comap_comp, AffineSpace.homOfVector_over]
  have hφℓ : (s.stalkMap x).hom ℓ ∈ nonZeroDivisors (X₁.presheaf.stalk x) := by
    obtain ⟨κ, hκNZD, hκspan⟩ :=
      hf.admissible.exists_mem_nonZeroDivisors_stalkIdeal_eq_span x
    have hK : Ideal.span {(s.stalkMap x).hom ℓ} = Ideal.span {κ} := by
      have h1 : ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
            ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
              (AffineSpace.toSpecMvPoly PUnit Y))).comap w).stalkIdeal (s x)).map
            (s.stalkMap x).hom = Ideal.span {(s.stalkMap x).hom ℓ} := by
        rw [hℓspan, Ideal.map_span, Set.image_singleton]
      rw [← h1, ← Scheme.IdealSheafData.stalkIdeal_comap,
        ← Scheme.IdealSheafData.comap_comp, hs, hIg0, hκspan]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp
      (hK.symm.ge (Ideal.mem_span_singleton_self _))
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp
      (hK.ge (Ideal.mem_span_singleton_self _))
    have huv : u * v = 1 := by
      have e1 : κ * (u * v) = κ := by
        calc κ * (u * v) = (κ * u) * v := by rw [mul_assoc]
          _ = (s.stalkMap x).hom ℓ * v := by rw [← hu]
          _ = κ := hv.symm
      have h0 : κ * (1 - u * v) = 0 := by rw [mul_sub, mul_one, e1, sub_self]
      have h00 := (mem_nonZeroDivisors_iff.mp hκNZD).1 _ h0
      exact (sub_eq_zero.mp h00).symm
    have hvu : v * u = 1 := by rw [mul_comm]; exact huv
    have huunit : IsUnit u := ⟨⟨u, v, huv, hvu⟩, rfl⟩
    rw [mem_nonZeroDivisors_iff]
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have ht1 : κ * (u * t) = 0 := by
        rw [← mul_assoc, ← hu]
        exact ht
      have ht2 : u * t = 0 := (mem_nonZeroDivisors_iff.mp hκNZD).1 _ ht1
      calc t = v * (u * t) := by rw [← mul_assoc, hvu, one_mul]
        _ = 0 := by rw [ht2, mul_zero]
    · have ht1 : (t * κ) * u = 0 := by
        rw [mul_assoc, ← hu]
        exact ht
      have ht2 : t * κ = 0 := huunit.mul_left_eq_zero.mp ht1
      exact (mem_nonZeroDivisors_iff.mp hκNZD).2 _ ht2
  have hLsup : (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap w).stalkIdeal (s x) =
      ((J.comap (AffineSpace PUnit Y ↘ Y)).comap w).stalkIdeal (s x) ⊔
        (((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)).comap w).stalkIdeal (s x) := by
    rw [Scheme.IdealSheafData.comap_sup, Scheme.IdealSheafData.stalkIdeal_sup]
  have hℓL : ℓ ∈ (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))).comap w).stalkIdeal (s x) := by
    rw [hℓspan]
    exact Ideal.mem_span_singleton_self ℓ
  rw [hLsup] at hℓL
  obtain ⟨a, haM, b, hbT, hab⟩ := Submodule.mem_sup.mp hℓL
  have hφb : (s.stalkMap x).hom b = 0 := by
    rw [Scheme.IdealSheafData.stalkIdeal_comap] at hbT
    obtain ⟨tfin, htfin, c, hc⟩ :=
      (Ideal.mem_map_iff_exists_sum_mul_map (w.stalkMap (s x)).hom).mp hbT
    have hbot : (((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)).comap
          (AffineSpace.homOfVector f (fun _ => 0))).stalkIdeal x = ⊥ := by
      rw [tIdeal_comap_zeroSection]
      exact Scheme.IdealSheafData.stalkIdeal_bot x
    have hφτ : ∀ τ ∈ ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)).stalkIdeal (w (s x)),
        (s.stalkMap x).hom ((w.stalkMap (s x)).hom τ) = 0 := by
      intro τ hτ
      have hmem1 : (w.stalkMap (s x)).hom τ ∈
          (((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y)).comap w).stalkIdeal (s x) := by
        rw [Scheme.IdealSheafData.stalkIdeal_comap]
        exact Ideal.mem_map_of_mem _ hτ
      have hmem2 : (s.stalkMap x).hom ((w.stalkMap (s x)).hom τ) ∈
          ((((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y)).comap w).comap s).stalkIdeal x := by
        rw [Scheme.IdealSheafData.stalkIdeal_comap]
        exact Ideal.mem_map_of_mem _ hmem1
      have hbot2 : (((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y)).comap w).comap s = ⊥ := by
        rw [← Scheme.IdealSheafData.comap_comp, hs]
        exact tIdeal_comap_zeroSection f
      rw [hbot2, Scheme.IdealSheafData.stalkIdeal_bot] at hmem2
      exact Ideal.mem_bot.mp hmem2
    rw [← hc, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_mul, hφτ i (htfin i.2), mul_zero]
  have haL : a ∈ Ideal.span {ℓ} := by
    rw [← hℓspan]
    exact Scheme.IdealSheafData.stalkIdeal_mono hML _ haM
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp haL
  have hbL : b ∈ Ideal.span {ℓ} := by
    rw [← hℓspan, hLsup]
    exact Submodule.mem_sup_right hbT
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton.mp hbL
  have hde : d + e = 1 := by
    have h0 : (d + e - 1) * ℓ = 0 := by
      rw [sub_mul, add_mul, mul_comm d ℓ, mul_comm e ℓ, ← hd, ← he, hab, one_mul,
        sub_self]
    have h00 := (mem_nonZeroDivisors_iff.mp hℓNZD).2 _ h0
    exact eq_of_sub_eq_zero h00
  have hφe : (s.stalkMap x).hom e = 0 := by
    apply (mem_nonZeroDivisors_iff.mp hφℓ).2
    rw [← map_mul, mul_comm e ℓ, ← he]
    exact hφb
  have hφd : (s.stalkMap x).hom d = 1 := by
    have h := congrArg (s.stalkMap x).hom hde
    simpa [hφe] using h
  have hdunit : IsUnit d := by
    haveI : IsLocalHom (s.stalkMap x).hom := inferInstance
    rw [← isUnit_map_iff (s.stalkMap x).hom d, hφd]
    exact isUnit_one
  have hℓM : ℓ ∈ ((J.comap (AffineSpace PUnit Y ↘ Y)).comap w).stalkIdeal (s x) := by
    obtain ⟨u, hu⟩ := hdunit
    have hℓeq : ℓ = a * ↑u⁻¹ := by
      calc ℓ = (ℓ * ↑u) * ↑u⁻¹ := by simp [mul_assoc]
        _ = a * ↑u⁻¹ := by rw [hu, ← hd]
    rw [hℓeq]
    exact Ideal.mul_mem_right _ _ haM
  apply le_antisymm
  · exact Scheme.IdealSheafData.stalkIdeal_mono hML _
  · rw [hℓspan]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hℓM)

/-- (JOB 3b) The open `W0` of `W` where the pullback of `J` alone already gives
the pullback of `J + (t)`, with the projection `p : W0 ⟶ X₁` induced by the
universal property of `f`, and the zero section `s` landing in `W0` as a
section of `p`. -/
theorem exists_zeroSectionOpen {Y X₁ W : Scheme.{u}} (J : Y.IdealSheafData)
    (f : X₁ ⟶ Y) (hf : IsBlowUp J f)
    (w : W ⟶ AffineSpace PUnit Y)
    (hw : IsBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))) w)
    (s : X₁ ⟶ W) (hs : s ≫ w = AffineSpace.homOfVector f (fun _ => 0)) :
    ∃ (W0 : W.Opens) (p : W0.toScheme ⟶ X₁) (s0 : X₁ ⟶ W0.toScheme),
      p ≫ f = W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y) ∧
      (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W0.ι ≫ w) =
        (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y)))).comap (W0.ι ≫ w) ∧
      s0 ≫ W0.ι = s ∧ s0 ≫ p = 𝟙 X₁ ∧
      (∀ W' : W.Opens, (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W'.ι ≫ w) =
        (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y)))).comap (W'.ι ≫ w) → W' ≤ W0) := by
  set S : Set W.Opens := {U | (J.comap (AffineSpace PUnit Y ↘ Y)).comap (U.ι ≫ w) =
      (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)))).comap (U.ι ≫ w)} with hSdef
  set W0 : W.Opens := sSup S with hW0def
  have hrng : ∀ U : {U // U ∈ S}, Set.range ⇑U.1.ι ⊆ Set.range ⇑W0.ι := by
    intro U y hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨⟨U.1.ι z, le_sSup U.2 z.2⟩, rfl⟩
  haveI : ∀ U : {U // U ∈ S},
      IsOpenImmersion (IsOpenImmersion.lift W0.ι U.1.ι (hrng U)) := by
    intro U
    haveI : IsOpenImmersion (IsOpenImmersion.lift W0.ι U.1.ι (hrng U) ≫ W0.ι) := by
      rw [IsOpenImmersion.lift_fac]
      infer_instance
    exact IsOpenImmersion.of_comp (IsOpenImmersion.lift W0.ι U.1.ι (hrng U)) W0.ι
  have hEqW0 : (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W0.ι ≫ w) =
      (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)))).comap (W0.ι ≫ w) := by
    apply Scheme.IdealSheafData.eq_of_comap_eq_of_covers
      (fun U : {U // U ∈ S} => IsOpenImmersion.lift W0.ι U.1.ι (hrng U))
    · intro y
      obtain ⟨U0, hU0S, hyU0⟩ := TopologicalSpace.Opens.mem_sSup.mp y.2
      let U1 : W.Opens := U0
      refine ⟨⟨U1, hU0S⟩, ⟨W0.ι y, hyU0⟩, ?_⟩
      have hfac := congrArg (fun φ : U1.toScheme ⟶ W => φ ⟨W0.ι y, hyU0⟩)
        (IsOpenImmersion.lift_fac W0.ι U1.ι (hrng ⟨U1, hU0S⟩))
      exact Subtype.ext hfac
    · intro U
      have e1 : ((J.comap (AffineSpace PUnit Y ↘ Y)).comap (W0.ι ≫ w)).comap
            (IsOpenImmersion.lift W0.ι U.1.ι (hrng U)) =
          (J.comap (AffineSpace PUnit Y ↘ Y)).comap (U.1.ι ≫ w) := by
        rw [(Scheme.IdealSheafData.comap_comp (J.comap (AffineSpace PUnit Y ↘ Y))
          (IsOpenImmersion.lift W0.ι U.1.ι (hrng U)) (W0.ι ≫ w)).symm,
          ← Category.assoc, IsOpenImmersion.lift_fac]
      have e2 : ((((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
              ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
                (AffineSpace.toSpecMvPoly PUnit Y))).comap (W0.ι ≫ w)).comap
            (IsOpenImmersion.lift W0.ι U.1.ι (hrng U)) =
          (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
            ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
              (AffineSpace.toSpecMvPoly PUnit Y)))).comap (U.1.ι ≫ w)) := by
        rw [(Scheme.IdealSheafData.comap_comp (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
            ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
              (AffineSpace.toSpecMvPoly PUnit Y))))
          (IsOpenImmersion.lift W0.ι U.1.ι (hrng U)) (W0.ι ≫ w)).symm,
          ← Category.assoc, IsOpenImmersion.lift_fac]
      rw [e1, e2]
      exact U.2
  have hadm : (J.comap (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y))).IsInvertible := by
    have e1 : J.comap (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y)) =
        (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W0.ι ≫ w) := by
      simp only [Scheme.IdealSheafData.comap_comp]
    rw [e1, hEqW0, Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _ hw.admissible
  obtain ⟨p, hp⟩ := (hf.existsUnique_lift _ hadm).exists
  have hmem : ∀ x : X₁, s x ∈ W0 := by
    intro x
    obtain ⟨W', hxW', hEqW'⟩ := exists_open_comap_eq_of_stalkIdeal_eq
      (Scheme.IdealSheafData.comap_mono w le_sup_left) hw.admissible (s x)
      (stalkIdeal_eq_zeroSection J f hf w hw s hs x)
    have hW'S : W' ∈ S := by
      show (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W'.ι ≫ w) =
        (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
          ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
            (AffineSpace.toSpecMvPoly PUnit Y)))).comap (W'.ι ≫ w)
      rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
      exact hEqW'
    exact le_sSup hW'S hxW'
  have hrngs : Set.range ⇑s ⊆ Set.range ⇑W0.ι := by
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨⟨s x, hmem x⟩, rfl⟩
  set s0 : X₁ ⟶ W0.toScheme := IsOpenImmersion.lift W0.ι s hrngs with hs0def
  have hs0 : s0 ≫ W0.ι = s := IsOpenImmersion.lift_fac _ _ _
  have hs0p : s0 ≫ p = 𝟙 X₁ := by
    apply hf.hom_ext f hf.admissible
    · calc (s0 ≫ p) ≫ f = s0 ≫ (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y)) := by
            rw [Category.assoc, hp]
        _ = (s0 ≫ W0.ι) ≫ w ≫ (AffineSpace PUnit Y ↘ Y) := by
            rw [Category.assoc]
        _ = AffineSpace.homOfVector f (fun _ => 0) ≫ (AffineSpace PUnit Y ↘ Y) := by
            rw [hs0, ← Category.assoc, hs]
        _ = f := AffineSpace.homOfVector_over _ _
    · exact Category.id_comp _
  refine ⟨W0, p, s0, hp, hEqW0, hs0, hs0p, ?_⟩
  intro W' hW'eq
  exact le_sSup hW'eq

/-- The canonical blow-up morphism is separated: Zariski-locally on the target
it is the affine blow-up map followed by the affine-open identification. -/
private theorem isSeparated_blowUpπ_of {X : Scheme.{u}} (I : X.IdealSheafData) :
    IsSeparated I.blowUpπ := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsSeparated)
    (fun U : X.affineOpens => (U : X.Opens)) (iSup_affineOpens_eq_top X) fun U => ?_
  have sq := Scheme.IdealSheafData.blowUp.isPullback_ι I U
  have he := (isPullback_morphismRestrict I.blowUpπ U.1).isoIsPullback_hom_fst _ _ sq
  rw [← he]
  infer_instance

/-- (JOB 3c) The zero section `s0 : X₁ ⟶ W0` from (b) is a closed immersion
into `W0`. -/
theorem isClosedImmersion_zeroSectionOpen {Y X₁ W : Scheme.{u}}
    (J : Y.IdealSheafData)
    (f : X₁ ⟶ Y) (hf : IsBlowUp J f)
    (w : W ⟶ AffineSpace PUnit Y)
    (hw : IsBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))) w)
    (W0 : W.Opens) (p : W0.toScheme ⟶ X₁) (s0 : X₁ ⟶ W0.toScheme)
    (hp : p ≫ f = W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y))
    (hgen : (J.comap (AffineSpace PUnit Y ↘ Y)).comap (W0.ι ≫ w) =
      (((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y)))).comap (W0.ι ≫ w))
    (hsec : s0 ≫ p = 𝟙 X₁) :
    IsClosedImmersion s0 := by
  have hwsep : IsSeparated w := by
    obtain ⟨e, he, -⟩ := hw.exists_iso (Scheme.IdealSheafData.blowUp.isBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))))
    rw [← he]
    haveI := isSeparated_blowUpπ_of ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
      ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
        (AffineSpace.toSpecMvPoly PUnit Y)))
    infer_instance
  haveI : IsSeparated (W0.ι ≫ w ≫ (AffineSpace PUnit Y ↘ Y)) := by
    haveI := hwsep
    infer_instance
  haveI : IsSeparated p := by
    haveI : IsSeparated (p ≫ f) := by
      rw [hp]
      infer_instance
    exact IsSeparated.of_comp p f
  have hclosed : IsClosedImmersion (s0 ≫ p) := by
    rw [hsec]
    infer_instance
  exact IsClosedImmersion.of_comp s0 p

/-- (JOB 3d) If `f` is proper, the zero section `s : X₁ ⟶ W` is a closed
immersion: it is proper (it is a lift of the proper `f` over the separated
`W ⟶ Y`) and an immersion by (b) and (c). -/
theorem isClosedImmersion_zeroSection {Y X₁ W : Scheme.{u}}
    (J : Y.IdealSheafData)
    (f : X₁ ⟶ Y) (hf : IsBlowUp J f) [IsProper f]
    (w : W ⟶ AffineSpace PUnit Y)
    (hw : IsBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))) w)
    (s : X₁ ⟶ W) (hs : s ≫ w = AffineSpace.homOfVector f (fun _ => 0))
    (W0 : W.Opens) (s0 : X₁ ⟶ W0.toScheme) (hs0 : s0 ≫ W0.ι = s)
    (hs0closed : IsClosedImmersion s0) :
    IsClosedImmersion s := by
  haveI := hs0closed
  have hcomp : s ≫ w ≫ (AffineSpace PUnit Y ↘ Y) = f := by
    rw [← Category.assoc, hs, AffineSpace.homOfVector_over]
  have hwsep : IsSeparated w := by
    obtain ⟨e, he, -⟩ := hw.exists_iso (Scheme.IdealSheafData.blowUp.isBlowUp
      ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
        ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
          (AffineSpace.toSpecMvPoly PUnit Y))))
    rw [← he]
    haveI := isSeparated_blowUpπ_of ((J.comap (AffineSpace PUnit Y ↘ Y)) ⊔
      ((specIdealSheaf (Ideal.span {MvPolynomial.X PUnit.unit})).comap
        (AffineSpace.toSpecMvPoly PUnit Y)))
    infer_instance
  have hsep : IsSeparated (w ≫ (AffineSpace PUnit Y ↘ Y)) := by
    haveI := hwsep
    infer_instance
  have hsprop : IsProper s := by
    haveI : IsSeparated (w ≫ (AffineSpace PUnit Y ↘ Y)) := hsep
    haveI : IsProper (s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y))) := by
      rw [hcomp]
      infer_instance
    exact IsProper.of_comp s (w ≫ (AffineSpace PUnit Y ↘ Y))
  have hsimm : IsImmersion s := by
    have h : IsImmersion (s0 ≫ W0.ι) := inferInstance
    rwa [hs0] at h
  haveI := hsimm
  haveI : IsSeparated (w ≫ (AffineSpace PUnit Y ↘ Y)) := hsep
  haveI : UniversallyClosed (s ≫ (w ≫ (AffineSpace PUnit Y ↘ Y))) := by
    rw [hcomp]
    infer_instance
  exact AlgebraicGeometry.IsClosedImmersion.of_comp_of_isSeparated s
    (w ≫ (AffineSpace PUnit Y ↘ Y))

end HodgeAtoms

end
