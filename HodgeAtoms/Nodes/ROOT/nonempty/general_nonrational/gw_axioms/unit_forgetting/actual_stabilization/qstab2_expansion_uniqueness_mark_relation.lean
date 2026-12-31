module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_relations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Polynomial

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- In a local ring, if two elements generate a principal ideal, one divides the other. -/
private theorem dvd_or_dvd_of_span_pair {L : Type*} [CommRing L] [IsLocalRing L] {a b e : L}
    (h : Ideal.span {a, b} = Ideal.span {e}) : a ∣ b ∨ b ∣ a := by
  have ha : a ∈ Ideal.span {e} := h ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hb : b ∈ Ideal.span {e} := h ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have he : e ∈ Ideal.span {a, b} := h.symm ▸ Ideal.mem_span_singleton_self e
  obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp he
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (α * x + β * y) with hu | hu
  · rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with hx | hy
    · left
      exact ((isUnit_of_mul_isUnit_right hx).mul_left_dvd).mpr (dvd_mul_left e y)
    · right
      exact ((isUnit_of_mul_isUnit_right hy).mul_left_dvd).mpr (dvd_mul_left e x)
  · have h0 : e = 0 := hu.mul_right_eq_zero.mp (by linear_combination -hαβ)
    left
    rw [h0, mul_zero, mul_zero]

/-- A point lies in the basic open of a function on an affine open exactly when the function is
not in the prime of the point. -/
theorem mem_basicOpen_iff_notMem_prime {Z : Scheme.{u}} {W : Z.Opens}
    (hW : IsAffineOpen W) (z : Z) (hz : z ∈ W) (a : Γ(Z, W)) :
    z ∈ Z.basicOpen a ↔ a ∉ (hW.primeIdealOf ⟨z, hz⟩).asIdeal := by
  let : Algebra Γ(Z, W) (Z.presheaf.stalk z) :=
    Z.presheaf.algebra_section_stalk (U := W) ⟨z, hz⟩
  have : IsLocalization.AtPrime (Z.presheaf.stalk z) (hW.primeIdealOf ⟨z, hz⟩).asIdeal :=
    hW.isLocalization_stalk ⟨z, hz⟩
  rw [Z.mem_basicOpen a z hz]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (Z.presheaf.stalk z)
    (hW.primeIdealOf ⟨z, hz⟩).asIdeal a

/-- A point in the image of a morphism along which a function vanishes is outside its basic
open. -/
theorem notMem_basicOpen_of_app_eq_zero {S Y : Scheme.{u}} (τ : S ⟶ Y) {V : Y.Opens}
    (a : Γ(Y, V)) (ha : τ.app V a = 0) (s : S) : τ s ∉ Y.basicOpen a := by
  intro h
  have h' : s ∈ τ ⁻¹ᵁ Y.basicOpen a := h
  rw [Scheme.preimage_basicOpen, ha, Scheme.basicOpen_zero] at h'
  exact h'

namespace PoleData

variable {S Y X : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens} {V : Y.Opens}

/-- **The relations of the pole function at a second marking.** Suppose a second marking `x`
lies on the zero locus of `h`, its ideal is locally principal, and `g` generates the ideal of
its image in the target. At every point where that image meets the image of the first marking,
some linear relation `f h = w g` has a coefficient `w` which is invertible there. -/
theorem exists_relation_isUnit_of_mark [IsClosedImmersion p] [IsClosedImmersion (p ≫ r)]
    [IsAffineHom (Um.ι ≫ r)] (D : PoleData r p Um V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hr : ∀ W : Y.Opens, IsIso (r.app W))
    (x : S ⟶ X) [IsClosedImmersion x] [IsClosedImmersion (x ≫ r)]
    (hxUm : ∀ s, x s ∈ Um)
    (hx : ∀ e : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um),
      x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e D.h = 0)
    (hprin : ∀ z : X, ∃ N : X.affineOpens, z ∈ N.1 ∧ ∃ e, x.ker.ideal N = Ideal.span {e})
    (g : Γ(Y, V)) (hg : (x ≫ r).ker.ideal ⟨V, hV⟩ = Ideal.span {g})
    (hreg : g ∈ nonZeroDivisors Γ(Y, V))
    (s₀ s₁ : S) (hs : r (x s₀) = r (p s₁)) (hsV : r (x s₀) ∈ V) :
    ∃ f w : Γ(Y, V), (p ≫ r).app V f = 0 ∧
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f * D.h =
        pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] (w * g) ∧
      r (x s₀) ∈ Y.basicOpen w := by
  have hzU : x s₀ ∈ r ⁻¹ᵁ V ⊓ Um := ⟨hsV, hxUm s₀⟩
  have hU : IsAffineOpen (r ⁻¹ᵁ V ⊓ Um) := PoleData.isAffineOpen_compl hV
  have e : (x ≫ r) ⁻¹ᵁ V ≤ x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um) := fun s hs => ⟨hs, hxUm s⟩
  set 𝔭 := (hV.primeIdealOf ⟨r (x s₀), hsV⟩).asIdeal with h𝔭
  have mem𝔭 : ∀ a : Γ(Y, V), r (x s₀) ∈ Y.basicOpen a ↔ a ∉ 𝔭 := fun a =>
    mem_basicOpen_iff_notMem_prime hV _ hsV a
  have h𝔭prime : 𝔭.IsPrime := (hV.primeIdealOf ⟨r (x s₀), hsV⟩).isPrime
  -- `g` and every function vanishing on the first marking vanish at the point
  have hxg : (x ≫ r).app V g = 0 := by
    have h1 : g ∈ (x ≫ r).ker.ideal ⟨V, hV⟩ := by
      rw [hg]
      exact Ideal.mem_span_singleton_self g
    rw [Scheme.Hom.ker_apply] at h1
    exact h1
  have hg𝔭 : g ∈ 𝔭 := by
    by_contra h
    exact notMem_basicOpen_of_app_eq_zero (x ≫ r) g hxg s₀ ((mem𝔭 g).mpr h)
  have hI𝔭 : ∀ f : Γ(Y, V), (p ≫ r).app V f = 0 → f ∈ 𝔭 := by
    intro f hf
    by_contra h
    have h1 := (mem𝔭 f).mpr h
    rw [hs] at h1
    exact notMem_basicOpen_of_app_eq_zero (p ≫ r) f hf s₁ h1
  -- pullback of functions of the target along the second marking
  have key : ∀ a : Γ(Y, V), x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e
      (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a) = (x ≫ r).app V a := by
    intro a
    have h1 : r.appLE V (r ⁻¹ᵁ V ⊓ Um) inf_le_left ≫
        x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e = (x ≫ r).app V := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun φ => φ.hom a) h1
  have keyP : ∀ P : Polynomial Γ(Y, V), x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e
      (P.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h) =
        (x ≫ r).app V (P.coeff 0) := by
    intro P
    conv_lhs => rw [← X_mul_divX_add P]
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, map_add, map_mul, hx e, zero_mul,
      zero_add, key]
  by_contra hcon
  -- every linear relation then has its coefficient in the prime
  have hcoef : ∀ f c : Γ(Y, V), (p ≫ r).app V f = 0 →
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f * D.h =
        pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c → ∃ w ∈ 𝔭, c = w * g := by
    intro f c hf hc
    have h1 : c ∈ (x ≫ r).ker.ideal ⟨V, hV⟩ := by
      rw [Scheme.Hom.ker_apply]
      exact D.app_relation_eq_zero_of_marking x hxUm hx f c hc
    rw [hg] at h1
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h1
    refine ⟨w, ?_, hw.symm⟩
    by_contra h
    exact hcon ⟨f, w, hf, by rw [hw]; exact hc, (mem𝔭 w).mpr h⟩
  let 𝔞 : Ideal (Polynomial Γ(Y, V)) :=
    { carrier := {Q | Q.coeff 1 ∈ 𝔭 ∧ ∃ a ∈ 𝔭, Q.coeff 0 = a * g}
      zero_mem' := ⟨by simp, 0, 𝔭.zero_mem, by simp⟩
      add_mem' := by
        rintro P Q ⟨hP1, a, ha, hP0⟩ ⟨hQ1, b, hb, hQ0⟩
        refine ⟨by rw [coeff_add]; exact 𝔭.add_mem hP1 hQ1, a + b, 𝔭.add_mem ha hb, ?_⟩
        rw [coeff_add, hP0, hQ0, add_mul]
      smul_mem' := by
        rintro R Q ⟨hQ1, a, ha, hQ0⟩
        refine ⟨?_, R.coeff 0 * a, 𝔭.mul_mem_left _ ha, ?_⟩
        · rw [smul_eq_mul, mul_coeff_one, hQ0]
          exact 𝔭.add_mem (𝔭.mul_mem_left _ hQ1)
            (𝔭.mul_mem_left _ (𝔭.mul_mem_right _ ha))
        · rw [smul_eq_mul, mul_coeff_zero, hQ0, mul_assoc] }
  have hker : ∀ Q : Polynomial Γ(Y, V),
      Q.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h = 0 →
      Q.coeff 1 ∈ 𝔭 ∧ ∃ a ∈ 𝔭, Q.coeff 0 = a * g := by
    intro Q hQ
    refine D.mem_of_eval_h_eq_zero hUm hr 𝔞 (fun f c hf hc => ?_) Q hQ
    obtain ⟨w, hw, hcw⟩ := hcoef f c hf hc
    refine ⟨?_, -w, 𝔭.neg_mem hw, ?_⟩
    · rw [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C, ite_eq_right one_ne_zero,
        sub_zero]
      exact hI𝔭 f hf
    · rw [coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_sub, hcw,
        neg_mul]
  -- the ideal of the second marking is generated by `g` and `h`
  set a := pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] g with haa
  have hxapp : ∀ m, x.app (r ⁻¹ᵁ V ⊓ Um) m = 0 ↔
      x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e m = 0 := by
    intro m
    have hge : x ⁻¹ᵁ (r ⁻¹ᵁ V ⊓ Um) ≤ (x ≫ r) ⁻¹ᵁ V := fun s hs => hs.1
    constructor
    · intro h
      change (S.presheaf.map (homOfLE e).op) (x.app (r ⁻¹ᵁ V ⊓ Um) m) = 0
      rw [h, map_zero]
    · intro h
      have h1 : x.app (r ⁻¹ᵁ V ⊓ Um) =
          x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e ≫
            S.presheaf.map (homOfLE hge).op := by
        rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
      rw [h1, CommRingCat.comp_apply, h, map_zero]
  have hxker : x.ker.ideal ⟨r ⁻¹ᵁ V ⊓ Um, hU⟩ = Ideal.span {a, D.h} := by
    rw [Scheme.Hom.ker_apply]
    apply le_antisymm
    · intro m hm
      obtain ⟨P, rfl⟩ := D.exists_eval_h hUm hr hV m
      have h0 : P.coeff 0 ∈ (x ≫ r).ker.ideal ⟨V, hV⟩ := by
        rw [Scheme.Hom.ker_apply, RingHom.mem_ker, ← keyP]
        exact (hxapp _).mp hm
      rw [hg] at h0
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp h0
      refine Ideal.mem_span_pair.mpr ⟨pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] w,
        P.divX.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h, ?_⟩
      conv_rhs => rw [← X_mul_divX_add P]
      rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, ← hw, map_mul, haa]
      ring
    · rw [Ideal.span_le]
      rintro m (rfl | rfl)
      · exact (hxapp _).mpr ((key g).trans hxg)
      · exact (hxapp _).mpr (hx e)
  -- it is principal in the local ring at the point
  obtain ⟨N, hzN, n0, hN⟩ := hprin (x s₀)
  obtain ⟨b, hbN, hzb⟩ := hU.exists_basicOpen_le ⟨x s₀, hzN⟩ hzU
  set T : X.Opens := X.basicOpen b with hT
  have hTaff : IsAffineOpen T := hU.basicOpen b
  have hTU : T ≤ r ⁻¹ᵁ V ⊓ Um := X.basicOpen_le b
  have hspan : Ideal.span {res[X, hTU] a, res[X, hTU] D.h} =
      Ideal.span {res[X, hbN] n0} := by
    have h1 := x.ker.map_ideal (U := ⟨T, hTaff⟩) (V := ⟨r ⁻¹ᵁ V ⊓ Um, hU⟩) hTU
    have h2 := x.ker.map_ideal (U := ⟨T, hTaff⟩) (V := N) hbN
    rw [hxker, Ideal.map_span, Set.image_pair] at h1
    rw [hN, Ideal.map_span, Set.image_singleton] at h2
    exact h1.trans h2.symm
  set L := X.presheaf.stalk (x s₀) with hL
  set 𝔮 := (hU.primeIdealOf ⟨x s₀, hzU⟩).asIdeal with h𝔮
  have h𝔮prime : 𝔮.IsPrime := (hU.primeIdealOf ⟨x s₀, hzU⟩).isPrime
  let : Algebra Γ(X, r ⁻¹ᵁ V ⊓ Um) L :=
    X.presheaf.algebra_section_stalk (U := r ⁻¹ᵁ V ⊓ Um) ⟨x s₀, hzU⟩
  have hloc : IsLocalization.AtPrime L 𝔮 := hU.isLocalization_stalk ⟨x s₀, hzU⟩
  have hgerm : ∀ m : Γ(X, r ⁻¹ᵁ V ⊓ Um),
      X.presheaf.germ T (x s₀) hzb (res[X, hTU] m) = algebraMap _ L m := fun m =>
    X.presheaf.germ_res_apply (homOfLE hTU) (x s₀) hzb m
  have hstalk : Ideal.span {algebraMap _ L a, algebraMap _ L D.h} =
      Ideal.span {X.presheaf.germ T (x s₀) hzb (res[X, hbN] n0)} := by
    have h1 := congrArg (Ideal.map (X.presheaf.germ T (x s₀) hzb).hom) hspan
    rw [Ideal.map_span, Ideal.map_span, Set.image_pair, Set.image_singleton] at h1
    rw [← hgerm, ← hgerm]
    exact h1
  -- membership in the prime of the point is read off the constant coefficient
  have hout : ∀ Q : Polynomial Γ(Y, V),
      Q.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h ∉ 𝔮 → Q.coeff 0 ∉ 𝔭 := by
    intro Q hQ
    have h1 : x s₀ ∈ X.basicOpen (Q.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h) :=
      (mem_basicOpen_iff_notMem_prime hU _ hzU _).mpr hQ
    have h2 : s₀ ∈ S.basicOpen (x.appLE (r ⁻¹ᵁ V ⊓ Um) ((x ≫ r) ⁻¹ᵁ V) e
        (Q.eval₂ pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h)) := by
      rw [Scheme.basicOpen_appLE]
      exact ⟨hsV, h1⟩
    rw [keyP] at h2
    have h3 : s₀ ∈ (x ≫ r) ⁻¹ᵁ Y.basicOpen (Q.coeff 0) := by
      rw [Scheme.preimage_basicOpen]
      exact h2
    exact (mem𝔭 _).mp h3
  have hdiv : ∀ c d : Γ(X, r ⁻¹ᵁ V ⊓ Um), algebraMap _ L c ∣ algebraMap _ L d →
      ∃ t ∉ 𝔮, ∃ m, t * d = m * c := by
    rintro c d ⟨k, hk⟩
    obtain ⟨⟨m, t⟩, hmt⟩ := IsLocalization.surj 𝔮.primeCompl k
    have h1 : algebraMap _ L (d * t) = algebraMap _ L (c * m) := by
      rw [map_mul, map_mul, hk, mul_assoc]
      exact congrArg _ hmt
    obtain ⟨t', ht'⟩ := IsLocalization.exists_of_eq (M := 𝔮.primeCompl) h1
    refine ⟨t' * t, 𝔮.primeCompl.mul_mem t'.2 t.2, t' * m, ?_⟩
    linear_combination ht'
  rcases dvd_or_dvd_of_span_pair hstalk with h | h
  · obtain ⟨t, ht, m, htm⟩ := hdiv _ _ h
    obtain ⟨Pt, hPt⟩ := D.exists_eval_h hUm hr hV t
    obtain ⟨Pm, hPm⟩ := D.exists_eval_h hUm hr hV m
    have h0 : Pt.coeff 0 ∉ 𝔭 := hout Pt (by rw [hPt]; exact ht)
    have hQ := (hker (Pt * Polynomial.X - Pm * C g) (by
      rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_X, eval₂_C, hPt, hPm, ← haa, htm,
        sub_self])).1
    rw [coeff_sub, coeff_mul_X, coeff_mul_C] at hQ
    apply h0
    have := 𝔭.add_mem hQ (𝔭.mul_mem_left (Pm.coeff 1) hg𝔭)
    rwa [sub_add_cancel] at this
  · obtain ⟨t, ht, m, htm⟩ := hdiv _ _ h
    obtain ⟨Pt, hPt⟩ := D.exists_eval_h hUm hr hV t
    obtain ⟨Pm, hPm⟩ := D.exists_eval_h hUm hr hV m
    have h0 : Pt.coeff 0 ∉ 𝔭 := hout Pt (by rw [hPt]; exact ht)
    obtain ⟨-, b', hb', hQ⟩ := hker (Pt * C g - Pm * Polynomial.X) (by
      rw [eval₂_sub, eval₂_mul, eval₂_mul, eval₂_X, eval₂_C, hPt, hPm, ← haa, htm,
        sub_self])
    rw [coeff_sub, coeff_mul_C, coeff_mul_X_zero, sub_zero] at hQ
    have h1 : Pt.coeff 0 - b' = 0 :=
      mem_nonZeroDivisors_iff_right.mp hreg _ (by rw [sub_mul, hQ, sub_self])
    exact h0 (sub_eq_zero.mp h1 ▸ hb')

end PoleData

end HodgeAtoms
