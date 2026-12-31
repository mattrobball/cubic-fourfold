module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse
public import Mathlib.Data.Matrix.Mul
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.substitution_from_action
import TauCeti.Algebra.Ring.Invertible

public noncomputable section

namespace HodgeAtoms
open TauCeti

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The formal inverse theorem with an arbitrary invertible linear term. Normalize
by the inverse matrix, invert the tangent-to-identity family, and substitute the
inverse linear change. -/
theorem admissibleInverse_of_isUnit_linear
    {D K L : Type} [AddCommMonoid D] [LinearOrder K] {inst : DecidableEq K} [Fintype K] [CommRing L]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (h2 : ∀ a : L, a + a = 0 → a = 0)
    (f : K → 𝒮(p,e,L)) (hf : ∀ i, ((f i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((f i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (hunit : IsUnit (Matrix.of fun i j : K => ((f i).coeff 0).coeff (Finsupp.single j 1))) :
    (∃! F, IsAdmissibleCoordinateInverse p e f F) ∧
    ∀ x y out, NovikovSuperSubstitution p e f x out →
      NovikovSuperSubstitution p e f y out → x = y := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  classical
  let R := 𝒮(p,e,L)
  let X (i : K) : R := NovikovSeries.single 0 (SuperMvPowerSeries.X p (AlgHom.id L L) i)
  let A : Matrix K K L := Matrix.of fun i j => ((f i).coeff 0).coeff (Finsupp.single j 1)
  let B := Ring.inverse A
  have hBA : B * A = 1 := Ring.inverse_mul_cancel A hunit
  have hAB : A * B = 1 := Ring.mul_inverse_cancel A hunit
  have hodd (i : K) : (oddDegree p (Finsupp.single i 1) : ZMod 2) = p i := by
    rw [oddDegree_single]
    have hv : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hv (p i) with h | h <;> simp [h]
  have hB (i j : K) (hn : B i j ≠ 0) : p j = p i := by
    let d (a : K) : L := if p a = p i then 1 else 0
    have hc : Commute (Matrix.diagonal d) A := by
      refine Matrix.ext fun a b => ?_
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hab : A a b = 0
      · rw [hab, mul_zero, zero_mul]
      · have he : p b = p a := (hodd b).symm.trans (hpar a 0 _ hab)
        simp only [d, he, mul_comm]
    have he := congrArg (fun Z : Matrix K K L => Z i j) hc.ringInverse_right.eq
    change (Matrix.diagonal d * B) i j = (B * Matrix.diagonal d) i j at he
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
    by_contra h
    exact hn (by simpa [d, h] using he)
  let act (C : Matrix K K L) (g : K → R) (i : K) : R := ∑ j, C i j • g j
  have hcancel (g : K → R) (i : K) : act A (act B g) i = g i := by
    dsimp only [act]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hAB, Matrix.one_apply]
    simp
  have hcoeff (g : K → R) (i : K) (d : D) (m : K →₀ ℕ) :
      ((act B g i).coeff d).coeff m = ∑ j, B i j * ((g j).coeff d).coeff m := by
    dsimp only [act]
    rw [NovikovSeries.coeff_sum, superCoeff_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, smul_eq_mul]
  let centered (g : K → R) := ∀ i, ((g i).coeff 0).coeff 0 = 0
  let evenMap (g : K → R) := ∀ i d m,
    ((g i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i
  have hcenter (g : K → R) (hg : centered g) : centered (act B g) := by
    intro i
    rw [hcoeff]
    exact Finset.sum_eq_zero fun j _ => by rw [hg j, mul_zero]
  have heven (g : K → R) (hg : evenMap g) : evenMap (act B g) := by
    intro i d m hn
    rw [hcoeff] at hn
    obtain ⟨j, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    exact (hg j d m (right_ne_zero_of_mul h)).trans (hB i j (left_ne_zero_of_mul h))
  have hx0 : centered X := by
    intro i
    dsimp only [X]
    rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_X_ne]
    exact fun h => one_ne_zero (Finsupp.single_eq_zero.mp h.symm)
  have hxp : evenMap X := by
    intro i d m hn
    dsimp only [X] at hn
    by_cases hd : d = 0
    · subst d
      rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_X] at hn
      split_ifs at hn with hm
      · rw [hm, hodd]
      · exact absurd rfl hn
    · rw [NovikovSeries.coeff_single_of_ne hd] at hn
      exact absurd rfl hn
  let g := act B f
  have hg1 : ∀ i j, ((g i).coeff 0).coeff (Finsupp.single j 1) = if i = j then 1 else 0 := by
    intro i j
    dsimp only [g]
    rw [hcoeff]
    change (∑ l, B i l * A l j) = _
    rw [← Matrix.mul_apply, hBA, Matrix.one_apply]
  obtain ⟨V, hV0, hVp, hVg, hgV⟩ :=
    novikovSuper_exists_inverse hp hfin h2 (hcenter f hf) hg1 (heven f hpar)
  let good (σ : R →+* R) :=
    (∀ (a : L) (x : R), σ (a • x) = a • σ x) ∧
    (∀ d, σ (NovikovSeries.single d 1) = NovikovSeries.single d 1) ∧
    ∀ d n, ∃ s : Finset (D × (K →₀ ℕ)), ∀ x y : R,
      (∀ t ∈ s, (x.coeff t.1).coeff t.2 = (y.coeff t.1).coeff t.2) →
        ((σ x).coeff d).coeff n = ((σ y).coeff d).coeff n
  have comp (σ τ : R →+* R) (hs : good σ) (ht : good τ) : good (σ.comp τ) := by
    refine ⟨fun a x => by rw [RingHom.comp_apply, ht.1, hs.1, RingHom.comp_apply],
      fun d => by rw [RingHom.comp_apply, ht.2.1, hs.2.1], ?_⟩
    intro d n
    obtain ⟨s, hs'⟩ := hs.2.2 d n
    choose r hr using ht.2.2
    exact ⟨s.biUnion fun t => r t.1 t.2, fun x y h => hs' _ _ fun t ht' =>
      hr t.1 t.2 x y fun u hu => h u (Finset.mem_biUnion.mpr ⟨t, ht', hu⟩)⟩
  have sub (σ : R →+* R) (hs : good σ) (U : K → R) (hu : centered U)
      (he : ∀ i, σ (X i) = U i) (x : R) : NovikovSuperSubstitution p e U x (σ x) :=
    novikovSuperSubstitution_of_action hp hfin σ hs.1 hs.2.1 hs.2.2 U hu he x
  have mk (U : K → R) (hu : centered U) (hup : evenMap U) :
      ∃ σ : R →+* R, good σ ∧ ∀ i, σ (X i) = U i := by
    obtain ⟨hs, hq⟩ := novikovSuper_relations_of_parity hp hfin h2 hup
    obtain ⟨σ, -, hl, he, hd⟩ := novikovSuperSubstitution_ringHom hp hfin U hu hs hq
    refine ⟨σ, ⟨hl, fun d => ?_, hd⟩, fun i => ?_⟩
    · have h := he (d, 0)
      rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one] at h
      exact h
    · have h := he ((0 : D), Finsupp.single i 1)
      dsimp only [X]
      rw [SuperMvPowerSeries.X_def]
      refine h.trans ?_
      rw [show (NovikovSeries.single (0 : D) 1 : R) = 1 from rfl, one_mul,
        Finsupp.support_single _ one_ne_zero, Finset.sort_singleton, List.map_singleton,
        List.prod_singleton, Finsupp.single_eq_same, pow_one]
  have hact (σ : R →+* R) (hs : good σ) (C : Matrix K K L) (a b : K → R)
      (he : ∀ i, σ (a i) = b i) (i : K) : σ (act C a i) = act C b i := by
    dsimp only [act]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hs.1, he]
  obtain ⟨σ, hs, hsX⟩ := mk f hf hpar
  obtain ⟨τ, ht, htX⟩ := mk V hV0 hVp
  obtain ⟨ρ, hr, hrX⟩ := mk (act B X) (hcenter X hx0) (heven X hxp)
  have hτg (i : K) : τ (g i) = X i :=
    NovikovSuperSubstitution_unique_output p e V _ _ _ (sub τ ht V hV0 htX (g i)) (hVg i)
  let F (i : K) := ρ (V i)
  have hF0 : centered F := fun i =>
    (novikovSuperSubstitution_origin hp (hcenter X hx0)
      (sub ρ hr _ (hcenter X hx0) hrX (V i))).trans (hV0 i)
  have hσF (i : K) : σ (F i) = X i := by
    have hfg : ∀ j, (σ.comp ρ) (X j) = g j := fun j =>
      (congrArg σ (hrX j)).trans (hact σ hs B X f hsX j)
    exact NovikovSuperSubstitution_unique_output p e g _ _ _
      (sub _ (comp σ ρ hs hr) g (hcenter f hf) hfg (V i)) (hgV i)
  let S := ρ.comp τ
  have hS : good S := comp ρ τ hr ht
  have hSX (i : K) : S (X i) = F i := congrArg ρ (htX i)
  have hSf (i : K) : S (f i) = X i := by
    calc
      _ = S (act A g i) := congrArg S (hcancel f i).symm
      _ = ρ (act A X i) := congrArg ρ (hact τ ht A g X hτg i)
      _ = act A (act B X) i := hact ρ hr A X _ hrX i
      _ = X i := hcancel X i
  have hid : good (RingHom.id R) := ⟨fun _ _ => rfl, fun _ => rfl,
    fun d n => ⟨{(d,n)}, fun _ _ h => h _ (Finset.mem_singleton_self _)⟩⟩
  have hinv (x : R) : S (σ x) = x :=
    NovikovSuperSubstitution_unique_output p e X _ _ _
      (sub _ (comp S σ hS hs) X hx0 (fun i => (congrArg S (hsX i)).trans (hSf i)) x)
      (sub _ hid X hx0 (fun _ => rfl) x)
  have inj : ∀ x y out, NovikovSuperSubstitution p e f x out →
      NovikovSuperSubstitution p e f y out → x = y := by
    intro x y out hx hy
    have h1 := NovikovSuperSubstitution_unique_output p e f _ _ _ (sub σ hs f hf hsX x) hx
    have h2 := NovikovSuperSubstitution_unique_output p e f _ _ _ (sub σ hs f hf hsX y) hy
    exact (hinv x).symm.trans ((congrArg S (h1.trans h2.symm)).trans (hinv y))
  refine ⟨?_, inj⟩
  refine ⟨F, (isAdmissibleCoordinateInverse_iff _ _ _ _).mpr fun i =>
    ⟨hF0 i, by
      have h := sub S hS F hF0 hSX (f i)
      rw [hSf] at h
      exact h, by
      have h := sub σ hs f hf hsX (F i)
      rw [hσF] at h
      exact h⟩, ?_⟩
  intro F' hF'
  funext i
  have hh : σ (F' i) = X i := NovikovSuperSubstitution_unique_output p e f _ _ _
    (sub σ hs f hf hsX (F' i)) (((isAdmissibleCoordinateInverse_iff _ _ _ _).mp hF' i).2.2)
  exact (hinv (F' i)).symm.trans ((congrArg S hh).trans (hSX i))

end HodgeAtoms
