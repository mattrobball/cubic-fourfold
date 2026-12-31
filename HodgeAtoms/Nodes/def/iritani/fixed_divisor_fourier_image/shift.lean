module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier.cocycle
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.linear
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import TauCeti.Algebra.BigOperators.Finprod

public section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- The Fourier image of the shift of a family by a cocharacter `k`, with exponents moved by
`off`, is the translate by `off + k • step` of the Fourier image of the family. The shift is
translation by `k` times the normal Chern multiplier, and the shifted family may be indexed by a
larger set, on which it vanishes outside the old indices. -/
@[blueprint "fixed_divisor_fourier_image_shift"]
theorem fixedDivisorFourierImage_shift (F : Type) [TopologicalSpace F]
    {D D' L M M' : Type} [AddCommGroup L] (coord : D → L) (coord' : D' → L) (step off : L)
    (base : Bool) (j : D → D') (hj : Function.Injective j) (hcoord : ∀ d, coord' (j d) = coord d + off)
    (k : ℤ) (σ : M' → M) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (point : Subalgebra.center ℂ A) (normal : ℤ → B) (units : ℤ → (Subring.center B)ˣ)
      (f : D → M → B) (v : D' → M' → B) (out : L → M → ℤ → OrdinaryCohomologyRing F ℂ),
      (∀ c, (units c).val.val = normal c) →
      (∀ a c : ℤ, localizedBorelTranslate F (fun _ _ => rfl) a (normal c) =
        normal (c + if base then a else -a)) →
      (∀ d m, v (j d) m = (iritaniChernMultiplier (R := Subring.center B) units
        (if base then k else -k)).1.1 *
          localizedBorelTranslate F (fun _ _ => rfl) k (f d (σ m))) →
      (∀ d', d' ∉ Set.range j → ∀ m, v d' m = 0) →
      FixedDivisorFourierImage F coord step base point normal f out →
      FixedDivisorFourierImage F coord' step base point normal v
        (fun l m => out (l - (off + k • step)) (σ m)) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A point normal units f v out hunits hnormal hv hv0 h
  classical
  obtain ⟨units', mode, hu, hm, ho⟩ :=
    (fixedDivisorFourierImage_def F coord step base point normal f out).mp h
  obtain rfl : units = units' :=
    funext fun c => Units.ext (Subtype.ext ((hunits c).trans (hu c).symm))
  have hcomp (a b : ℤ) (x : B) : localizedBorelTranslate F (fun _ _ => rfl) a
      (localizedBorelTranslate F (fun _ _ => rfl) b x) =
      localizedBorelTranslate F (fun _ _ => rfl) (a + b) x :=
    (trivialActionLocalizedHom_spec F (fun _ _ => rfl)).2.2.2.2.1 a b x
  have hcoc (κ : ℤ) : (iritaniChernMultiplier (R := Subring.center B) units
        (if base then -κ else κ)).1.1 * localizedBorelTranslate F (fun _ _ => rfl) (-κ)
        (iritaniChernMultiplier (R := Subring.center B) units (if base then k else -k)).1.1 =
      (iritaniChernMultiplier (R := Subring.center B) units
        (if base then -(κ - k) else κ - k)).1.1 := by
    have key := iritaniChernMultiplier_cocycle (B := B) units
      (localizedBorelTranslate F (fun _ _ => rfl) (-κ)).toRingEquiv.toRingHom
      (if base then -κ else κ) (fun c => by
        rw [hunits, hunits]
        refine (hnormal (-κ) c).trans (congrArg normal ?_)
        cases base
        · exact congrArg (c + ·) (neg_neg κ)
        · rfl) (if base then k else -k)
    refine key.trans (congrArg (fun q => (iritaniChernMultiplier (R := Subring.center B) units q).1.1) ?_)
    cases base
    · exact (sub_eq_add_neg κ k).symm
    · exact (show -κ + k = -(κ - k) by ring)
  have hmode (d : D) (m : M') (κ : ℤ) : RegularFixedDivisorKirwanValue F point
      ((iritaniChernMultiplier (R := Subring.center B) units (if base then -κ else κ)).1.1 *
        localizedBorelTranslate F (fun _ _ => rfl) (-κ) (v (j d) m)) (mode d (σ m) (κ - k)) := by
    have hval : (iritaniChernMultiplier (R := Subring.center B) units
          (if base then -κ else κ)).1.1 *
        localizedBorelTranslate F (fun _ _ => rfl) (-κ) (v (j d) m) =
        (iritaniChernMultiplier (R := Subring.center B) units
          (if base then -(κ - k) else κ - k)).1.1 *
        localizedBorelTranslate F (fun _ _ => rfl) (-(κ - k)) (f d (σ m)) := by
      rw [hv, map_mul, hcomp, ← mul_assoc, hcoc, neg_sub, neg_add_eq_sub]
    rw [hval]
    exact hm d (σ m) (κ - k)
  let mode' (d' : D') (m : M') (κ : ℤ) : A :=
    if hd : d' ∈ Set.range j then mode hd.choose (σ m) (κ - k) else 0
  have hmode' (d : D) (m : M') (κ : ℤ) : mode' (j d) m κ = mode d (σ m) (κ - k) := by
    have hd : j d ∈ Set.range j := ⟨d, rfl⟩
    exact (dite_eq_left hd).trans (congrArg (fun x => mode x (σ m) (κ - k)) (hj hd.choose_spec))
  refine (fixedDivisorFourierImage_def F coord' step base point normal _ _).mpr
    ⟨units, mode', hu, fun d' m κ => ?_, fun l m n => ?_⟩
  · by_cases hd : d' ∈ Set.range j
    · obtain ⟨d, rfl⟩ := hd
      rw [hmode']
      exact hmode d m κ
    · have h0 : mode' d' m κ = 0 := dite_eq_right hd
      rw [h0, hv0 d' hd, map_zero, mul_zero]
      exact regularFixedDivisorKirwanValue_zero F point
  · let Φ (u : D × ℤ) : D' × ℤ := (j u.1, u.2 + k)
    have hΦ : Function.Injective Φ := fun a b hab => Prod.ext (hj (congrArg Prod.fst hab))
      (add_right_cancel (congrArg Prod.snd hab))
    let term (u : D' × ℤ) := if coord' u.1 + u.2 • step = l then (mode' u.1 m u.2).coeff n else 0
    have hterm (u : D × ℤ) : term (Φ u) =
        if coord u.1 + u.2 • step = l - (off + k • step) then
          (mode u.1 (σ m) u.2).coeff n else 0 := by
      have hiff : coord' (j u.1) + (u.2 + k) • step = l ↔
          coord u.1 + u.2 • step = l - (off + k • step) := by
        rw [hcoord, eq_sub_iff_add_eq, add_smul]
        constructor <;> intro h <;> rw [← h] <;> abel
      refine if_congr hiff ?_ rfl
      change (mode' (j u.1) m (u.2 + k)).coeff n = _
      rw [hmode', add_sub_cancel_right]
    have hterm0 (u : D' × ℤ) (hu : u ∉ Set.range Φ) : term u = 0 := by
      have hd : u.1 ∉ Set.range j := by
        rintro ⟨d, hd⟩
        exact hu ⟨(d, u.2 - k), Prod.ext hd (sub_add_cancel _ _)⟩
      have h0 : mode' u.1 m u.2 = 0 := dite_eq_right hd
      change (if _ then (mode' u.1 m u.2).coeff n else 0) = 0
      rw [h0]
      exact ite_self _
    have hsum := ho (l - (off + k • step)) (σ m) n
    dsimp only at hsum
    rw [← funext hterm] at hsum
    refine ⟨(hsum.1.image Φ).subset fun u hu => ?_, ?_⟩
    · by_contra hmem
      refine hu ?_
      by_cases hr : u ∈ Set.range Φ
      · obtain ⟨x, rfl⟩ := hr
        by_contra hx
        exact hmem ⟨x, hx, rfl⟩
      · exact hterm0 u hr
    · exact hsum.2.trans (TauCeti.finsum_comp_eq_of_injective hΦ term hterm0)

end HodgeAtoms
