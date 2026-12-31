module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».borel_projection_formula
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_pushforward
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.cap_general
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Cohomology.Cap.Unit

public section

open CategoryTheory AlgebraicTopology.Singular Manifold MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Hc(" X "," j ")" =>
  (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j)
local notation "pull(" f "," j ")" =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f j)
local notation "cap(" X "," p "," q "," n "," h ")" =>
  (TopCat.singularCap X ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q n h)

local notation "cup(" X "," q "," a "," b ")" =>
  (TopCat.singularCup X ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
    2 q (2 + q) rfl a b)

-- A1
theorem homologyMap_injective_of_cohomology_surjective {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ)
    (h : Function.Surjective (pull(f, q)).hom) :
    Function.Injective (homologyMap ℂ q f) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℂ x).1 fun φ => ?_
  have hproj : ∀ n, Projective (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) n).obj
      (ModuleCat.of ℂ ℂ)).obj X) := fun n => inferInstance
  obtain ⟨α, hα⟩ := (TopCat.singularKronecker_bijective_of_projective_homology X
    (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) q).2 (ModuleCat.ofHom φ)
  obtain ⟨β, rfl⟩ := h α
  have hn := TopCat.singularKronecker_naturality (R := ModuleCat.of ℂ ℂ)
    (M := ModuleCat.of ℂ ℂ) f ℂ q β
  have h1 := congrArg (fun g => g.hom x) (hα.symm.trans hn)
  refine h1.trans ?_
  change (Y.singularKronecker ℂ q β).hom (homologyMap ℂ q f x) = 0
  rw [hx, map_zero]

-- A1b
theorem homologyMap_cap_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) {q m n : ℕ} (h : q + m = n)
    (a : Hc(Y, q)) (z : Homology ℂ X n) :
    homologyMap ℂ m f ((cap(X, q, m, n, h) ((pull(f, q)).hom a)).hom z) =
      (cap(Y, q, m, n, h) a).hom (homologyMap ℂ n f z) :=
  homologyMap_singularCap_pullback_all ℂ f h a z

-- A2
theorem singularCap_assoc_deg {X : TopCat.{0}} {p q s r m n : ℕ} (hs : p + q = s)
    (hp : p + m = n) (hq : q + r = m) (hn : s + r = n)
    (a : Hc(X, p)) (b : Hc(X, q)) (z : Homology ℂ X n) :
    (cap(X, q, r, m, hq) b).hom ((cap(X, p, m, n, hp) a).hom z) =
      (cap(X, s, r, n, hn) (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom p q s hs a b)).hom z := by
  subst hs
  have h := singularCap_assoc_field ℂ hp hq a b z
  rw [show (ρ_ (ModuleCat.of ℂ ℂ)).hom = (λ_ (ModuleCat.of ℂ ℂ)).hom from
    unitors_equal.symm] at h
  exact h

-- A3
theorem singularCap_comm_of_even {X : TopCat.{0}} {c k r m₁ m₂ n : ℕ}
    (h1 : 2 * c + m₁ = n) (h2 : k + r = m₁) (h3 : k + m₂ = n) (h4 : 2 * c + r = m₂)
    (a : Hc(X, 2 * c)) (b : Hc(X, k)) (z : Homology ℂ X n) :
    (cap(X, k, r, m₁, h2) b).hom ((cap(X, 2 * c, m₁, n, h1) a).hom z) =
      (cap(X, 2 * c, r, m₂, h4) a).hom ((cap(X, k, m₂, n, h3) b).hom z) := by
  rw [singularCap_assoc_deg (s := 2 * c + k) rfl h1 h2 (by omega),
    singularCap_assoc_deg (s := 2 * c + k) (by omega) h3 h4 (by omega)]
  have hμ : (β_ (𝟙_ (ModuleCat ℂ)) (𝟙_ (ModuleCat ℂ))).hom ≫ (λ_ (𝟙_ (ModuleCat ℂ))).hom =
      (λ_ (𝟙_ (ModuleCat ℂ))).hom := by
    rw [unitors_equal, braiding_tensorUnit_left, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, unitors_equal]
  have hc := TopCat.singularCup_gradedComm_tensorUnit (X := X) ℂ hμ
    (p := 2 * c) (q := k) (n := 2 * c + k) rfl a b
  have hs : ((-1 : ℤ) ^ (2 * c * k)) = 1 := by rw [mul_assoc, pow_mul]; norm_num
  rw [hs, one_zsmul] at hc
  exact congrArg (fun w => (cap(X, 2 * c + k, r, n, (by omega)) w).hom z) hc.symm

section Gysin
variable {d x : ℕ} {D X : Type} [TopologicalSpace D] [T2Space D] [ChartedSpace (Fin d → ℝ) D]
  [CompactSpace D] [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
  (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
  (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)

-- A4
theorem bettiOrientedGysin_cap_deg (j : TopCat.of D ⟶ TopCat.of X) {m t r : ℕ}
    (hs : m + x = t + d) (hm : m + r = d) (ht : t + r = x) (α : Hc(TopCat.of D, m)) :
    (cap(TopCat.of X, t, r, x, ht) (bettiOrientedGysinPushforward ℂ d x D X oD oX j m t hs α)).hom
        (coefficientFundamentalClass ℂ x X oX) =
      homologyMap ℂ r j ((cap(TopCat.of D, m, r, d, hm) α).hom
        (coefficientFundamentalClass ℂ d D oD)) := by
  obtain rfl : r = d - m := by omega
  exact (bettiOrientedGysin_cap d x D X oD oX j m t hs (by omega) α).symm

-- A5
theorem bettiOrientedGysin_one_cap (j : TopCat.of D ⟶ TopCat.of X) {t : ℕ} (ht : t + d = x)
    (hs : 0 + x = t + d) :
    (cap(TopCat.of X, t, d, x, ht) (bettiOrientedGysinPushforward ℂ d x D X oD oX j 0 t hs
        ((TopCat.of D).singularCohomologyZeroOne (k := ℂ)))).hom
        (coefficientFundamentalClass ℂ x X oX) =
      homologyMap ℂ d j (coefficientFundamentalClass ℂ d D oD) := by
  rw [bettiOrientedGysin_cap_deg oD oX j hs (Nat.zero_add d) ht]
  congr 1
  rw [TopCat.singularCohomologyZeroOne_def]
  exact congrArg (fun φ => φ.hom (coefficientFundamentalClass ℂ d D oD))
    (TauCeti.singularCap_unit (C := ModuleCat ℂ) (X := TopCat.of D) ℂ (𝟙_ (ModuleCat ℂ)) d)

-- A6
theorem bettiOrientedGysin_cup_eq_zero (p : TopCat.of D ⟶ TopCat.of X) {k t : ℕ}
    (hs : (2 + k) + x = t + d) (ht : t < 2) (hk : 2 + k ≤ d)
    (c : Hc(TopCat.of X, 2)) (α : Hc(TopCat.of D, k)) :
    bettiOrientedGysinPushforward ℂ d x D X oD oX p (2 + k) t hs
      ((TopCat.of D).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        2 k (2 + k) rfl ((pull(p, 2)).hom c) α) = 0 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  have hinj : Function.Injective fun γ : Hc(TopCat.of X, t) =>
      (cap(TopCat.of X, t, r, x, (by omega)) γ).hom (coefficientFundamentalClass ℂ x X oX) :=
    (tauCap_capFundamentalClass_bijective (K := ℂ) t r (by omega) oX).injective
  apply hinj
  dsimp only
  rw [bettiOrientedGysin_cap_deg oD oX p hs hr.symm (by omega),
    ← singularCap_assoc_deg (m := k + r) rfl (by omega) rfl hr.symm,
    singularCap_comm_of_even (c := 1) (m₂ := 2 + r) (by omega) rfl (by omega) rfl]
  refine (homologyMap_cap_pullback p (q := 2) rfl c _).trans ?_
  rw [homology_eq_zero_of_gt x (by omega) (homologyMap ℂ (2 + r) p _), map_zero, map_zero]
  rfl

-- A8
theorem bettiOrientedGysin_projection (p : TopCat.of D ⟶ TopCat.of X) {k t : ℕ}
    (hs : (2 + k) + x = (2 + t) + d) (hs' : k + x = t + d) (hk : 2 + k ≤ d)
    (c : Hc(TopCat.of X, 2)) (α : Hc(TopCat.of D, k)) :
    bettiOrientedGysinPushforward ℂ d x D X oD oX p (2 + k) (2 + t) hs
      ((TopCat.of D).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        2 k (2 + k) rfl ((pull(p, 2)).hom c) α) =
      (TopCat.of X).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
        2 t (2 + t) rfl c (bettiOrientedGysinPushforward ℂ d x D X oD oX p k t hs' α) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  have hinj : Function.Injective fun γ : Hc(TopCat.of X, 2 + t) =>
      (cap(TopCat.of X, 2 + t, r, x, (by omega)) γ).hom (coefficientFundamentalClass ℂ x X oX) :=
    (tauCap_capFundamentalClass_bijective (K := ℂ) (2 + t) r (by omega) oX).injective
  apply hinj
  dsimp only
  rw [bettiOrientedGysin_cap_deg oD oX p hs hr.symm (by omega),
    ← singularCap_assoc_deg (m := k + r) rfl (by omega) rfl hr.symm,
    singularCap_comm_of_even (c := 1) (m₂ := 2 + r) (by omega) rfl (by omega) rfl]
  refine (homologyMap_cap_pullback p (q := 2) rfl c _).trans ?_
  rw [← bettiOrientedGysin_cap_deg oD oX p hs' (r := 2 + r) (by omega) (by omega) α,
    ← singularCap_assoc_deg (m := t + r) rfl (by omega) rfl (by omega)]
  exact (singularCap_comm_of_even (c := 1) (m₂ := 2 + r) (by omega) rfl (by omega) rfl _ _ _).symm
end Gysin

-- A7
theorem bettiOrientedGysin_baseChange_of_fundamentalClass
    {w' w b' b c : ℕ} {W' W B' B : Type}
    [TopologicalSpace W'] [T2Space W'] [ChartedSpace (Fin w' → ℝ) W'] [CompactSpace W']
    [TopologicalSpace W] [T2Space W] [ChartedSpace (Fin w → ℝ) W] [CompactSpace W]
    [TopologicalSpace B'] [T2Space B'] [ChartedSpace (Fin b' → ℝ) B'] [CompactSpace B']
    [TopologicalSpace B] [T2Space B] [ChartedSpace (Fin b → ℝ) B] [CompactSpace B]
    (oW' : TauCeti.HomologicalOrientation W' (Fin w' → ℝ) w')
    (oW : TauCeti.HomologicalOrientation W (Fin w → ℝ) w)
    (oB' : TauCeti.HomologicalOrientation B' (Fin b' → ℝ) b')
    (oB : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (iW : TopCat.of W' ⟶ TopCat.of W) (iB : TopCat.of B' ⟶ TopCat.of B)
    (p' : TopCat.of W' ⟶ TopCat.of B') (p : TopCat.of W ⟶ TopCat.of B)
    (hcomm : iW ≫ p = p' ≫ iB) (hw : 2 * c + w' = w) (hb : 2 * c + b' = b)
    (u : Hc(TopCat.of B, 2 * c))
    (huB : (cap(TopCat.of B, 2 * c, b', b, hb) u).hom (coefficientFundamentalClass ℂ b B oB) =
      homologyMap ℂ b' iB (coefficientFundamentalClass ℂ b' B' oB'))
    (huW : (cap(TopCat.of W, 2 * c, w', w, hw) ((pull(p, 2 * c)).hom u)).hom
        (coefficientFundamentalClass ℂ w W oW) =
      homologyMap ℂ w' iW (coefficientFundamentalClass ℂ w' W' oW'))
    {k t r : ℕ} (hkr : k + r = w') (htr : t + r = b')
    (hinj : Function.Injective (homologyMap ℂ r iB))
    (hs : k + b = t + w) (hs' : k + b' = t + w') (β : Hc(TopCat.of W, k)) :
    (pull(iB, t)).hom (bettiOrientedGysinPushforward ℂ w b W B oW oB p k t hs β) =
      bettiOrientedGysinPushforward ℂ w' b' W' B' oW' oB' p' k t hs' ((pull(iW, k)).hom β) := by
  have hcapinj : Function.Injective fun γ : Hc(TopCat.of B', t) =>
      (cap(TopCat.of B', t, r, b', htr) γ).hom (coefficientFundamentalClass ℂ b' B' oB') :=
    (tauCap_capFundamentalClass_bijective (K := ℂ) t r htr oB').injective
  apply hcapinj
  apply hinj
  dsimp only
  rw [bettiOrientedGysin_cap_deg oW' oB' p' hs' hkr htr,
    homologyMap_cap_pullback iB htr, ← huB,
    singularCap_comm_of_even hb htr (m₂ := 2 * c + r) (by omega) rfl,
    bettiOrientedGysin_cap_deg oW oB p hs (r := 2 * c + r) (by omega) (by omega),
    ← homologyMap_cap_pullback p rfl,
    ← singularCap_comm_of_even hw hkr (by omega) rfl, huW,
    ← homologyMap_cap_pullback iW hkr]
  change (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℂ) r).obj (ModuleCat.of ℂ ℂ)).map iW ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℂ) r).obj (ModuleCat.of ℂ ℂ)).map p).hom _ =
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℂ) r).obj (ModuleCat.of ℂ ℂ)).map p' ≫
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℂ) r).obj (ModuleCat.of ℂ ℂ)).map iB).hom _
  rw [← Functor.map_comp, ← Functor.map_comp, hcomm]

end HodgeAtoms
