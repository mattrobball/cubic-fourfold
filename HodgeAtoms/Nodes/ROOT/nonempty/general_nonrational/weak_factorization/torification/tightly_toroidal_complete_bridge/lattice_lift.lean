module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.FreeModule.PID

public section

namespace HodgeAtoms

variable {n : ℕ}

/-- The pairing map into `J → ℤ` given by a family of linear forms. -/
def facetPairing {J : Type*} (l : J → (Fin n → ℤ) →+ ℤ) :
    (Fin n → ℤ) →ₗ[ℤ] (J → ℤ) :=
  LinearMap.pi fun j => (l j).toIntLinearMap

/-- The face subgroup of `ℤ ^ n` cut out by a family of linear forms: the
exponents on which every form vanishes. -/
def facetFaceSubgroup {J : Type*} (l : J → (Fin n → ℤ) →+ ℤ) :
    Submodule ℤ (Fin n → ℤ) :=
  LinearMap.ker (facetPairing l)

/-- Membership in the face subgroup is vanishing of every linear form. -/
theorem mem_facetFaceSubgroup {J : Type*} {l : J → (Fin n → ℤ) →+ ℤ} {x : Fin n → ℤ} :
    x ∈ facetFaceSubgroup l ↔ ∀ j, l j x = 0 := by
  simp only [facetFaceSubgroup, LinearMap.mem_ker]
  constructor
  · intro hx j
    have h := congrFun hx j
    simpa [facetPairing] using h
  · intro hx
    ext j
    simpa [facetPairing] using hx j

variable {J : Type*} [Fintype J] [DecidableEq J] {l : J → (Fin n → ℤ) →+ ℤ}
  {S : AddSubmonoid (Fin n → ℤ)} {sf xx : J → Fin n → ℤ}

/-- The monoid cut out by the facet inequalities generates `ℤ ^ n` as a group:
every exponent can be shifted into `S` by adding an element of `S`. -/
theorem exists_mem_add_mem
    (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)
    (_hsfS : ∀ j, sf j ∈ S) (hsf0 : ∀ j, l j (sf j) = 0)
    (hsfpos : ∀ j k, k ≠ j → 0 < l k (sf j)) (hxx : ∀ j, l j (xx j) = 1)
    (x : Fin n → ℤ) :
    ∃ y, y ∈ S ∧ x + y ∈ S := by
  classical
  rcases em (∃ j k : J, j ≠ k) with hpair | hnopair
  · -- The sum of the facet-interior exponents is positive under every form.
    set s : Fin n → ℤ := ∑ j, sf j with hs
    have hterm : ∀ k j, 0 ≤ l k (sf j) := by
      intro k j
      by_cases hjk : j = k
      · subst hjk
        exact le_of_eq (hsf0 j).symm
      · exact le_of_lt (hsfpos j k (Ne.symm hjk))
    have hspos : ∀ k, 0 < l k s := by
      intro k
      obtain ⟨j, k', hjk⟩ := hpair
      -- pick an index different from k
      obtain ⟨j0, hj0⟩ : ∃ j0, j0 ≠ k := by
        by_cases hk : k = j
        · exact ⟨k', fun h => hjk (hk.symm.trans h.symm)⟩
        · exact ⟨j, fun h => hk h.symm⟩
      have hsum : l k s = ∑ j, l k (sf j) := by
        rw [hs, map_sum]
      rw [hsum]
      exact lt_of_lt_of_le (hsfpos j0 k (Ne.symm hj0))
        (Finset.single_le_sum (fun j _ => hterm k j) (Finset.mem_univ j0))
    set N : ℕ := ∑ k, (l k (-x)).toNat with hN
    refine ⟨N • s, ?_, ?_⟩
    · refine (hS _).mpr fun k => ?_
      rw [map_nsmul, nsmul_eq_mul]
      exact mul_nonneg (by exact_mod_cast Nat.zero_le N) (le_of_lt (hspos k))
    · refine (hS _).mpr fun k => ?_
      have hNk : (l k (-x)).toNat ≤ N := by
        rw [hN]
        exact Finset.single_le_sum (f := fun k => (l k (-x)).toNat)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
      rw [map_add, map_nsmul, nsmul_eq_mul]
      have h1 : (1 : ℤ) ≤ l k s := hspos k
      have h2 : (N : ℤ) ≤ (N : ℤ) * l k s := by
        calc (N : ℤ) = (N : ℤ) * 1 := (mul_one _).symm
          _ ≤ (N : ℤ) * l k s :=
            mul_le_mul_of_nonneg_left h1 (by exact_mod_cast Nat.zero_le N)
      have hneg : l k (-x) = -l k x := map_neg (l k) x
      omega
  · -- At most one facet form: shift by multiples of its exponent of value one.
    rcases isEmpty_or_nonempty J with hJ | hJ
    · exact ⟨0, zero_mem S, (hS _).mpr fun j => (hJ.false j).elim⟩
    · obtain ⟨j0⟩ := hJ
      have hall : ∀ j, j = j0 := by
        intro j
        by_contra hj
        exact hnopair ⟨j, j0, hj⟩
      set N : ℕ := (l j0 (-x)).toNat with hN
      refine ⟨N • xx j0, ?_, ?_⟩
      · refine (hS _).mpr fun k => ?_
        rw [hall k, map_nsmul, nsmul_eq_mul, hxx j0, mul_one]
        exact_mod_cast Nat.zero_le N
      · refine (hS _).mpr fun k => ?_
        rw [hall k, map_add, map_nsmul, nsmul_eq_mul, hxx j0, mul_one]
        have hneg : l j0 (-x) = -l j0 x := map_neg (l j0) x
        omega

/-- Lattice lift: an additive map from the second monoid to the quotient by
the first face subgroup, with the same image as the first monoid and kernel
the second face subgroup, lifts to an additive equivalence of `ℤ ^ n`
preserving the two monoids. -/
theorem exists_addEquiv_lift_al
    (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x)
    (hsfS : ∀ j, sf j ∈ S) (hsf0 : ∀ j, l j (sf j) = 0)
    (hsfpos : ∀ j k, k ≠ j → 0 < l k (sf j)) (hxx : ∀ j, l j (xx j) = 1)
    {J2 : Type*} [Fintype J2] [DecidableEq J2] {l2 : J2 → (Fin n → ℤ) →+ ℤ}
    {S2 : AddSubmonoid (Fin n → ℤ)} {sf2 xx2 : J2 → Fin n → ℤ}
    (hS2 : ∀ x, x ∈ S2 ↔ ∀ j, 0 ≤ l2 j x)
    (hsfS2 : ∀ j, sf2 j ∈ S2) (hsf02 : ∀ j, l2 j (sf2 j) = 0)
    (hsfpos2 : ∀ j k, k ≠ j → 0 < l2 k (sf2 j)) (hxx2 : ∀ j, l2 j (xx2 j) = 1)
    (al : S2 →+ ((Fin n → ℤ) ⧸ facetFaceSubgroup l))
    (hal_image : (∀ y : S2, ∃ x : S, al y = (facetFaceSubgroup l).mkQ x.1) ∧
      (∀ x : S, ∃ y : S2, al y = (facetFaceSubgroup l).mkQ x.1))
    (hker : ∀ y y' : S2, al y = al y' ↔ ∀ j, l2 j (y.1 - y'.1) = 0) :
    ∃ th : (Fin n → ℤ) ≃+ (Fin n → ℤ), (∀ y, y ∈ S2 ↔ th y ∈ S) ∧
      ∀ y : S2, (facetFaceSubgroup l).mkQ (th y.1) = al y := by
  classical
  have hmkQ_zero : ∀ (p : Submodule ℤ (Fin n → ℤ)) (a : Fin n → ℤ),
      p.mkQ a = 0 ↔ a ∈ p := by
    intro p a
    constructor
    · intro ha
      have h : (Submodule.Quotient.mk a : (Fin n → ℤ) ⧸ p) =
          Submodule.Quotient.mk 0 := by
        show p.mkQ a = p.mkQ 0
        rw [ha, map_zero]
      simpa using ((Submodule.Quotient.eq p).mp h)
    · intro ha
      have h : (Submodule.Quotient.mk a : (Fin n → ℤ) ⧸ p) =
          Submodule.Quotient.mk 0 :=
        (Submodule.Quotient.eq p).mpr (by simpa using ha)
      show p.mkQ a = 0
      rw [show p.mkQ a = p.mkQ 0 from h, map_zero]
  have hgen2 : ∀ x : Fin n → ℤ, ∃ y, y ∈ S2 ∧ x + y ∈ S2 :=
    fun x => exists_mem_add_mem hS2 hsfS2 hsf02 hsfpos2 hxx2 x
  have hgen1 : ∀ x : Fin n → ℤ, ∃ y, y ∈ S ∧ x + y ∈ S :=
    fun x => exists_mem_add_mem hS hsfS hsf0 hsfpos hxx x
  have hgen2' : ∀ x : Fin n → ℤ, ∃ y, y ∈ S2 ∧ x + y ∈ S2 := hgen2
  choose g hgS2 hg2 using hgen2
  have hφshift : ∀ (x t : Fin n → ℤ) (ht : t ∈ S2) (hxt : x + t ∈ S2),
      al ⟨x + t, hxt⟩ - al ⟨t, ht⟩ = al ⟨x + g x, hg2 x⟩ - al ⟨g x, hgS2 x⟩ := by
    intro x t ht hxt
    have e1 : al ⟨x + t + g x, add_mem hxt (hgS2 x)⟩ =
        al ⟨x + t, hxt⟩ + al ⟨g x, hgS2 x⟩ := by
      rw [← map_add]
      congr 1
    have e2 : al ⟨x + t + g x, add_mem hxt (hgS2 x)⟩ =
        al ⟨x + g x, hg2 x⟩ + al ⟨t, ht⟩ := by
      rw [← map_add]
      congr 1
      apply Subtype.ext
      show x + t + g x = (x + g x) + t
      abel
    have h3 : al ⟨x + t, hxt⟩ + al ⟨g x, hgS2 x⟩ =
        al ⟨x + g x, hg2 x⟩ + al ⟨t, ht⟩ := by rw [← e1, e2]
    have h4 : al ⟨x + t, hxt⟩ =
        al ⟨x + g x, hg2 x⟩ + al ⟨t, ht⟩ - al ⟨g x, hgS2 x⟩ := by
      rw [← h3]; abel
    rw [h4]; abel
  obtain ⟨φ, hφapply⟩ : ∃ φ : (Fin n → ℤ) →+ ((Fin n → ℤ) ⧸ (facetFaceSubgroup l)),
      ∀ x, φ x = al ⟨x + g x, hg2 x⟩ - al ⟨g x, hgS2 x⟩ := by
    let φ0 : (Fin n → ℤ) →+ ((Fin n → ℤ) ⧸ (facetFaceSubgroup l)) :=
      { toFun := fun x => al ⟨x + g x, hg2 x⟩ - al ⟨g x, hgS2 x⟩,
        map_zero' := by
          have e : (⟨0 + g 0, hg2 0⟩ : S2) = ⟨g 0, hgS2 0⟩ :=
            Subtype.ext (zero_add _)
          show al ⟨0 + g 0, hg2 0⟩ - al ⟨g 0, hgS2 0⟩ = 0
          rw [e, sub_self],
        map_add' := by
          intro x1 x2
          have hmem : x1 + x2 + (g x1 + g x2) ∈ S2 := by
            have he : x1 + x2 + (g x1 + g x2) = (x1 + g x1) + (x2 + g x2) := by abel
            rw [he]; exact add_mem (hg2 x1) (hg2 x2)
          have step1 := hφshift (x1 + x2) (g x1 + g x2)
            (add_mem (hgS2 x1) (hgS2 x2)) hmem
          have e3 : al ⟨x1 + x2 + (g x1 + g x2), hmem⟩ =
              al ⟨x1 + g x1, hg2 x1⟩ + al ⟨x2 + g x2, hg2 x2⟩ := by
            rw [← map_add]; congr 1; apply Subtype.ext
            show x1 + x2 + (g x1 + g x2) = (x1 + g x1) + (x2 + g x2); abel
          have e4 : al ⟨g x1 + g x2, add_mem (hgS2 x1) (hgS2 x2)⟩ =
              al ⟨g x1, hgS2 x1⟩ + al ⟨g x2, hgS2 x2⟩ := by
            rw [← map_add]; congr 1
          show al ⟨x1 + x2 + g (x1 + x2), hg2 (x1 + x2)⟩ -
              al ⟨g (x1 + x2), hgS2 (x1 + x2)⟩ =
            (al ⟨x1 + g x1, hg2 x1⟩ - al ⟨g x1, hgS2 x1⟩) +
              (al ⟨x2 + g x2, hg2 x2⟩ - al ⟨g x2, hgS2 x2⟩)
          rw [← step1, e3, e4]; abel }
    exact ⟨φ0, fun x => rfl⟩
  have hφal : ∀ y : S2, φ y.1 = al y := by
    intro y
    have hymem : y.1 + 0 ∈ S2 := by rw [add_zero]; exact y.2
    have step := hφshift y.1 0 (zero_mem S2) hymem
    have e1 : (⟨y.1 + 0, hymem⟩ : S2) = y := Subtype.ext (add_zero _)
    have e0 : al (⟨0, zero_mem S2⟩ : S2) = 0 := by
      have hz : (⟨0, zero_mem S2⟩ : S2) = 0 := Subtype.ext rfl
      rw [hz, map_zero]
    rw [hφapply, ← step, e1, e0, sub_zero]
  have hkerφ : ∀ x : Fin n → ℤ, φ x = 0 ↔ x ∈ (facetFaceSubgroup l2) := by
    intro x
    constructor
    · intro h0
      obtain ⟨t, htS, hxtS⟩ := hgen2' x
      have h1 : φ x = al ⟨x + t, hxtS⟩ - al ⟨t, htS⟩ := by
        rw [hφapply]; exact (hφshift x t htS hxtS).symm
      rw [h1] at h0
      have heq := sub_eq_zero.mp h0
      have h2 := (hker ⟨x + t, hxtS⟩ ⟨t, htS⟩).mp heq
      refine mem_facetFaceSubgroup.mpr fun j => ?_
      have h3 := h2 j
      rw [add_sub_cancel_right] at h3
      exact h3
    · intro hxH2
      obtain ⟨t, htS, hxtS⟩ := hgen2' x
      have h1 : φ x = al ⟨x + t, hxtS⟩ - al ⟨t, htS⟩ := by
        rw [hφapply]; exact (hφshift x t htS hxtS).symm
      rw [h1]
      apply sub_eq_zero.mpr
      apply (hker ⟨x + t, hxtS⟩ ⟨t, htS⟩).mpr
      intro j
      rw [add_sub_cancel_right]
      exact mem_facetFaceSubgroup.mp hxH2 j
  have hφsurj : Function.Surjective φ := by
    intro q
    obtain ⟨z, hz⟩ := Submodule.mkQ_surjective (p := (facetFaceSubgroup l)) q
    obtain ⟨t, htS, hztS⟩ := hgen1 z
    obtain ⟨y, hy⟩ := hal_image.2 ⟨z + t, hztS⟩
    obtain ⟨y', hy'⟩ := hal_image.2 ⟨t, htS⟩
    have hy2 : al y = (facetFaceSubgroup l).mkQ (z + t) := hy
    have hy'2 : al y' = (facetFaceSubgroup l).mkQ t := hy'
    refine ⟨y.1 - y'.1, ?_⟩
    rw [map_sub, hφal y, hφal y', hy2, hy'2, ← hz, ← map_sub, add_sub_cancel_right]
  haveI : Module.Finite ℤ (LinearMap.range (facetPairing l)) :=
    Module.Finite.of_surjective
      (LinearMap.codRestrict _ (facetPairing l) (fun x => ⟨x, rfl⟩))
      (fun ⟨y, hy⟩ => by obtain ⟨x, hx⟩ := hy; exact ⟨x, Subtype.ext hx⟩)
  haveI : Module.Finite ℤ (LinearMap.range (facetPairing l2)) :=
    Module.Finite.of_surjective
      (LinearMap.codRestrict _ (facetPairing l2) (fun x => ⟨x, rfl⟩))
      (fun ⟨y, hy⟩ => by obtain ⟨x, hx⟩ := hy; exact ⟨x, Subtype.ext hx⟩)
  haveI : Module.Finite ℤ (facetFaceSubgroup l) := inferInstance
  haveI : Module.Finite ℤ (facetFaceSubgroup l2) := inferInstance
  haveI : Module.IsTorsionFree ℤ (LinearMap.range (facetPairing l)) := inferInstance
  haveI : Module.IsTorsionFree ℤ (LinearMap.range (facetPairing l2)) := inferInstance
  haveI : Module.IsTorsionFree ℤ (facetFaceSubgroup l) := inferInstance
  haveI : Module.IsTorsionFree ℤ (facetFaceSubgroup l2) := inferInstance
  haveI : Module.Free ℤ ((Fin n → ℤ) ⧸ (facetFaceSubgroup l)) :=
    Module.Free.of_equiv (LinearMap.quotKerEquivRange (facetPairing l)).symm
  haveI : Module.Free ℤ ((Fin n → ℤ) ⧸ (facetFaceSubgroup l2)) :=
    Module.Free.of_equiv (LinearMap.quotKerEquivRange (facetPairing l2)).symm
  obtain ⟨s1, hs1⟩ : ∃ s : ((Fin n → ℤ) ⧸ (facetFaceSubgroup l)) →ₗ[ℤ] (Fin n → ℤ),
      ∀ q, (facetFaceSubgroup l).mkQ (s q) = q := by
    let b := (Module.Free.chooseBasis ℤ (LinearMap.range (facetPairing l))).map
      (LinearMap.quotKerEquivRange (facetPairing l)).symm
    choose lift hlift using (Submodule.mkQ_surjective (p := (facetFaceSubgroup l)))
    let s1lin : ((Fin n → ℤ) ⧸ (facetFaceSubgroup l)) →ₗ[ℤ] (Fin n → ℤ) :=
      b.constr ℤ (fun k => lift (b k))
    have hcomp : (facetFaceSubgroup l).mkQ.comp s1lin = LinearMap.id := by
      apply b.ext
      intro k
      show (facetFaceSubgroup l).mkQ (s1lin (b k)) = b k
      rw [show s1lin (b k) = lift (b k) from Module.Basis.constr_basis b ℤ _ k]
      exact hlift (b k)
    have hs : ∀ q, (facetFaceSubgroup l).mkQ (s1lin q) = q := by
      intro q
      have h := LinearMap.congr_fun hcomp q
      simpa using h
    exact ⟨s1lin, hs⟩
  obtain ⟨s2, hs2⟩ : ∃ s : ((Fin n → ℤ) ⧸ (facetFaceSubgroup l2)) →ₗ[ℤ] (Fin n → ℤ),
      ∀ q, (facetFaceSubgroup l2).mkQ (s q) = q := by
    let b := (Module.Free.chooseBasis ℤ (LinearMap.range (facetPairing l2))).map
      (LinearMap.quotKerEquivRange (facetPairing l2)).symm
    choose lift hlift using (Submodule.mkQ_surjective (p := (facetFaceSubgroup l2)))
    let s2lin : ((Fin n → ℤ) ⧸ (facetFaceSubgroup l2)) →ₗ[ℤ] (Fin n → ℤ) :=
      b.constr ℤ (fun k => lift (b k))
    have hcomp : (facetFaceSubgroup l2).mkQ.comp s2lin = LinearMap.id := by
      apply b.ext
      intro k
      show (facetFaceSubgroup l2).mkQ (s2lin (b k)) = b k
      rw [show s2lin (b k) = lift (b k) from Module.Basis.constr_basis b ℤ _ k]
      exact hlift (b k)
    have hs : ∀ q, (facetFaceSubgroup l2).mkQ (s2lin q) = q := by
      intro q
      have h := LinearMap.congr_fun hcomp q
      simpa using h
    exact ⟨s2lin, hs⟩
  choose P hP using (fun y => hφsurj ((facetFaceSubgroup l).mkQ y))
  choose W hW using (Submodule.mkQ_surjective (p := facetFaceSubgroup l))
  obtain ⟨ψ, hψapply⟩ : ∃ ψ : (Fin n → ℤ) →+
      ((Fin n → ℤ) ⧸ (facetFaceSubgroup l2)),
      ∀ x, ψ x = (facetFaceSubgroup l2).mkQ (P x) := by
    let ψ0 : (Fin n → ℤ) →+ ((Fin n → ℤ) ⧸ (facetFaceSubgroup l2)) :=
      { toFun := fun x => (facetFaceSubgroup l2).mkQ (P x),
        map_zero' := by
          show (facetFaceSubgroup l2).mkQ (P 0) = 0
          rw [(hmkQ_zero _ _).mpr ((hkerφ (P 0)).mp (by rw [hP, map_zero]))],
        map_add' := by
          intro x y
          show (facetFaceSubgroup l2).mkQ (P (x + y)) =
            (facetFaceSubgroup l2).mkQ (P x) + (facetFaceSubgroup l2).mkQ (P y)
          rw [← map_add]
          apply (Submodule.Quotient.eq _).mpr
          apply (hkerφ _).mp
          rw [map_sub, map_add, hP, hP, hP, ← map_add, sub_self] }
    exact ⟨ψ0, fun x => rfl⟩
  let Φbar : ((Fin n → ℤ) ⧸ (facetFaceSubgroup l2)) →+
      ((Fin n → ℤ) ⧸ (facetFaceSubgroup l)) :=
    QuotientAddGroup.lift (facetFaceSubgroup l2).toAddSubgroup φ
      (by intro x hx; exact (hkerφ x).mpr hx)
  have hΦbar : ∀ x, Φbar ((facetFaceSubgroup l2).mkQ x) = φ x :=
    fun x => QuotientAddGroup.lift_mk _ _ _
  let Ψbar : ((Fin n → ℤ) ⧸ (facetFaceSubgroup l)) →+
      ((Fin n → ℤ) ⧸ (facetFaceSubgroup l2)) :=
    QuotientAddGroup.lift (facetFaceSubgroup l).toAddSubgroup ψ (by
      intro x hx
      show ψ x = 0
      have hx' : x ∈ facetFaceSubgroup l := hx
      rw [hψapply, (hmkQ_zero _ _).mpr ((hkerφ (P x)).mp (by
        rw [hP]; exact (hmkQ_zero _ _).mpr hx'))])
  have hΨbar : ∀ y, Ψbar ((facetFaceSubgroup l).mkQ y) = ψ y :=
    fun y => QuotientAddGroup.lift_mk _ _ _
  let eQ : ((Fin n → ℤ) ⧸ (facetFaceSubgroup l2)) ≃+
      ((Fin n → ℤ) ⧸ (facetFaceSubgroup l)) :=
    { toFun := Φbar,
      invFun := Ψbar,
      left_inv := by
        intro q
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (p := facetFaceSubgroup l2) q
        rw [hΦbar, ← hW (φ x), hΨbar, hψapply]
        apply (Submodule.Quotient.eq _).mpr
        apply (hkerφ _).mp
        rw [map_sub, hP, hW, sub_self],
      right_inv := by
        intro q
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (p := facetFaceSubgroup l) q
        rw [hΨbar, hψapply, hΦbar, hP],
      map_add' := fun a b => Φbar.map_add a b }
  have hfinQeq : Module.finrank ℤ ((Fin n → ℤ) ⧸ (facetFaceSubgroup l2)) =
      Module.finrank ℤ ((Fin n → ℤ) ⧸ (facetFaceSubgroup l)) :=
    eQ.toIntLinearEquiv.finrank_eq
  let E1 : (Fin n → ℤ) ≃ₗ[ℤ]
      ((facetFaceSubgroup l) × ((Fin n → ℤ) ⧸ (facetFaceSubgroup l))) :=
    { toFun := fun x => (⟨x - s1 ((facetFaceSubgroup l).mkQ x), by
        apply (hmkQ_zero _ _).mp
        rw [map_sub, hs1, sub_self]⟩, (facetFaceSubgroup l).mkQ x),
      map_add' := by
        intro x y
        apply Prod.ext
        · apply Subtype.ext
          show (x + y) - s1 ((facetFaceSubgroup l).mkQ (x + y)) =
            (x - s1 ((facetFaceSubgroup l).mkQ x)) + (y - s1 ((facetFaceSubgroup l).mkQ y))
          rw [map_add, map_add]; abel
        · show (facetFaceSubgroup l).mkQ (x + y) =
            (facetFaceSubgroup l).mkQ x + (facetFaceSubgroup l).mkQ y
          rw [map_add],
      map_smul' := by
        intro c x
        apply Prod.ext
        · apply Subtype.ext
          show (c • x) - s1 ((facetFaceSubgroup l).mkQ (c • x)) =
            c • (x - s1 ((facetFaceSubgroup l).mkQ x))
          rw [map_smul, map_smul, smul_sub]
        · show (facetFaceSubgroup l).mkQ (c • x) = c • (facetFaceSubgroup l).mkQ x
          rw [map_smul],
      invFun := fun pq => pq.1.1 + s1 pq.2,
      left_inv := by
        intro x
        show (x - s1 ((facetFaceSubgroup l).mkQ x)) + s1 ((facetFaceSubgroup l).mkQ x) = x
        rw [sub_add_cancel],
      right_inv := by
        intro pq
        apply Prod.ext
        · apply Subtype.ext
          show (pq.1.1 + s1 pq.2) - s1 ((facetFaceSubgroup l).mkQ (pq.1.1 + s1 pq.2)) =
            pq.1.1
          have hmk : (facetFaceSubgroup l).mkQ (pq.1.1 + s1 pq.2) = pq.2 := by
            rw [map_add, hs1, (hmkQ_zero _ _).mpr pq.1.2, zero_add]
          rw [hmk, add_sub_cancel_right]
        · show (facetFaceSubgroup l).mkQ (pq.1.1 + s1 pq.2) = pq.2
          rw [map_add, hs1, (hmkQ_zero _ _).mpr pq.1.2, zero_add] }
  have hfinE1 : Module.finrank ℤ (Fin n → ℤ) =
      Module.finrank ℤ (facetFaceSubgroup l) +
        Module.finrank ℤ ((Fin n → ℤ) ⧸ (facetFaceSubgroup l)) := by
    rw [← Module.finrank_prod]
    exact E1.finrank_eq
  let E2 : (Fin n → ℤ) ≃ₗ[ℤ]
      ((facetFaceSubgroup l2) × ((Fin n → ℤ) ⧸ (facetFaceSubgroup l2))) :=
    { toFun := fun x => (⟨x - s2 ((facetFaceSubgroup l2).mkQ x), by
        apply (hmkQ_zero _ _).mp
        rw [map_sub, hs2, sub_self]⟩, (facetFaceSubgroup l2).mkQ x),
      map_add' := by
        intro x y
        apply Prod.ext
        · apply Subtype.ext
          show (x + y) - s2 ((facetFaceSubgroup l2).mkQ (x + y)) =
            (x - s2 ((facetFaceSubgroup l2).mkQ x)) + (y - s2 ((facetFaceSubgroup l2).mkQ y))
          rw [map_add, map_add]; abel
        · show (facetFaceSubgroup l2).mkQ (x + y) =
            (facetFaceSubgroup l2).mkQ x + (facetFaceSubgroup l2).mkQ y
          rw [map_add],
      map_smul' := by
        intro c x
        apply Prod.ext
        · apply Subtype.ext
          show (c • x) - s2 ((facetFaceSubgroup l2).mkQ (c • x)) =
            c • (x - s2 ((facetFaceSubgroup l2).mkQ x))
          rw [map_smul, map_smul, smul_sub]
        · show (facetFaceSubgroup l2).mkQ (c • x) = c • (facetFaceSubgroup l2).mkQ x
          rw [map_smul],
      invFun := fun pq => pq.1.1 + s2 pq.2,
      left_inv := by
        intro x
        show (x - s2 ((facetFaceSubgroup l2).mkQ x)) + s2 ((facetFaceSubgroup l2).mkQ x) = x
        rw [sub_add_cancel],
      right_inv := by
        intro pq
        apply Prod.ext
        · apply Subtype.ext
          show (pq.1.1 + s2 pq.2) - s2 ((facetFaceSubgroup l2).mkQ (pq.1.1 + s2 pq.2)) =
            pq.1.1
          have hmk : (facetFaceSubgroup l2).mkQ (pq.1.1 + s2 pq.2) = pq.2 := by
            rw [map_add, hs2, (hmkQ_zero _ _).mpr pq.1.2, zero_add]
          rw [hmk, add_sub_cancel_right]
        · show (facetFaceSubgroup l2).mkQ (pq.1.1 + s2 pq.2) = pq.2
          rw [map_add, hs2, (hmkQ_zero _ _).mpr pq.1.2, zero_add] }
  have hfinE2 : Module.finrank ℤ (Fin n → ℤ) =
      Module.finrank ℤ (facetFaceSubgroup l2) +
        Module.finrank ℤ ((Fin n → ℤ) ⧸ (facetFaceSubgroup l2)) := by
    rw [← Module.finrank_prod]
    exact E2.finrank_eq
  have hfinHeq : Module.finrank ℤ (facetFaceSubgroup l) =
      Module.finrank ℤ (facetFaceSubgroup l2) := by omega
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (facetFaceSubgroup l)) =
      Fintype.card (Module.Free.ChooseBasisIndex ℤ (facetFaceSubgroup l2)) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex,
      ← Module.finrank_eq_card_chooseBasisIndex, hfinHeq]
  let θlin : (facetFaceSubgroup l2) ≃ₗ[ℤ] (facetFaceSubgroup l) :=
    (Module.Free.chooseBasis ℤ (facetFaceSubgroup l2)).equiv (Module.Free.chooseBasis ℤ (facetFaceSubgroup l))
      (Fintype.equivOfCardEq hcard.symm)
  have hmkQ1θ : ∀ v : (facetFaceSubgroup l2),
      (facetFaceSubgroup l).mkQ ((θlin v : (facetFaceSubgroup l)) : Fin n → ℤ) = 0 :=
    fun v => (hmkQ_zero _ _).mpr (θlin v).2
  have hmkQ2θ : ∀ v : (facetFaceSubgroup l),
      (facetFaceSubgroup l2).mkQ ((θlin.symm v : (facetFaceSubgroup l2)) : Fin n → ℤ) = 0 :=
    fun v => (hmkQ_zero _ _).mpr (θlin.symm v).2
  let comp2 : (Fin n → ℤ) → (facetFaceSubgroup l2) := fun x =>
    ⟨x - s2 ((facetFaceSubgroup l2).mkQ x), by
      apply (hmkQ_zero _ _).mp
      rw [map_sub, hs2, sub_self]⟩
  have hcomp2 : ∀ x, (comp2 x : Fin n → ℤ) =
      x - s2 ((facetFaceSubgroup l2).mkQ x) := fun x => rfl
  let comp1 : (Fin n → ℤ) → (facetFaceSubgroup l) := fun y =>
    ⟨y - s1 ((facetFaceSubgroup l).mkQ y), by
      apply (hmkQ_zero _ _).mp
      rw [map_sub, hs1, sub_self]⟩
  have hcomp1 : ∀ y, (comp1 y : Fin n → ℤ) =
      y - s1 ((facetFaceSubgroup l).mkQ y) := fun y => rfl
  let thFun : (Fin n → ℤ) → (Fin n → ℤ) := fun x =>
    s1 (φ x) + ((θlin (comp2 x) : (facetFaceSubgroup l)) : Fin n → ℤ)
  have hthFun : ∀ x, thFun x =
      s1 (φ x) + ((θlin (comp2 x) : (facetFaceSubgroup l)) : Fin n → ℤ) :=
    fun x => rfl
  let thInvFun : (Fin n → ℤ) → (Fin n → ℤ) := fun y =>
    s2 ((facetFaceSubgroup l2).mkQ (P y)) +
      ((θlin.symm (comp1 y) : (facetFaceSubgroup l2)) : Fin n → ℤ)
  have hthInvFun : ∀ y, thInvFun y =
      s2 ((facetFaceSubgroup l2).mkQ (P y)) +
        ((θlin.symm (comp1 y) : (facetFaceSubgroup l2)) : Fin n → ℤ) :=
    fun y => rfl
  have hmkth : ∀ x, (facetFaceSubgroup l).mkQ (thFun x) = φ x := by
    intro x
    rw [hthFun, map_add, hs1, hmkQ1θ, add_zero]
  have hthadd : ∀ x1 x2, thFun (x1 + x2) = thFun x1 + thFun x2 := by
    intro x1 x2
    have hsub : comp2 (x1 + x2) = comp2 x1 + comp2 x2 := by
      apply Subtype.ext
      show (x1 + x2) - s2 ((facetFaceSubgroup l2).mkQ (x1 + x2)) =
        (x1 - s2 ((facetFaceSubgroup l2).mkQ x1)) +
          (x2 - s2 ((facetFaceSubgroup l2).mkQ x2))
      rw [map_add, map_add]; abel
    rw [hthFun, hthFun, hthFun, map_add φ, map_add s1, hsub, map_add θlin]
    show s1 (φ x1) + s1 (φ x2) +
        (((θlin (comp2 x1) : (facetFaceSubgroup l)) : Fin n → ℤ) +
          ((θlin (comp2 x2) : (facetFaceSubgroup l)) : Fin n → ℤ)) =
      (s1 (φ x1) + ((θlin (comp2 x1) : (facetFaceSubgroup l)) : Fin n → ℤ)) +
        (s1 (φ x2) + ((θlin (comp2 x2) : (facetFaceSubgroup l)) : Fin n → ℤ))
    abel
  have hleft : ∀ x, thInvFun (thFun x) = x := by
    intro x
    have hφP : φ (P (thFun x)) = φ x := by rw [hP, hmkth]
    have hmem : P (thFun x) - x ∈ facetFaceSubgroup l2 :=
      (hkerφ _).mp (by rw [map_sub, hφP, sub_self])
    have hmk2 : (facetFaceSubgroup l2).mkQ (P (thFun x)) =
        (facetFaceSubgroup l2).mkQ x :=
      (Submodule.Quotient.eq _).mpr hmem
    have hcomp1eq : comp1 (thFun x) = θlin (comp2 x) := by
      apply Subtype.ext
      show thFun x - s1 ((facetFaceSubgroup l).mkQ (thFun x)) =
        ((θlin (comp2 x) : (facetFaceSubgroup l)) : Fin n → ℤ)
      rw [hmkth, hthFun]
      abel
    rw [hthInvFun, hmk2, hcomp1eq, LinearEquiv.symm_apply_apply, hcomp2]
    abel
  have hright : ∀ y, thFun (thInvFun y) = y := by
    intro y
    have hdiff : s2 ((facetFaceSubgroup l2).mkQ (P y)) - P y ∈
        facetFaceSubgroup l2 := by
      apply (hmkQ_zero _ _).mp
      rw [map_sub, hs2, sub_self]
    have h1 : φ (s2 ((facetFaceSubgroup l2).mkQ (P y))) = φ (P y) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact (hkerφ _).mpr hdiff)
    have h2 : φ (((θlin.symm (comp1 y) : (facetFaceSubgroup l2)) : Fin n → ℤ)) = 0 :=
      (hkerφ _).mpr (θlin.symm (comp1 y)).2
    have hφinv : φ (thInvFun y) = (facetFaceSubgroup l).mkQ y := by
      rw [hthInvFun, map_add, h1, hP, h2, add_zero]
    have hmk2inv : (facetFaceSubgroup l2).mkQ (thInvFun y) =
        (facetFaceSubgroup l2).mkQ (P y) := by
      rw [hthInvFun, map_add, hs2, hmkQ2θ, add_zero]
    have hcomp2eq : comp2 (thInvFun y) = θlin.symm (comp1 y) := by
      apply Subtype.ext
      show thInvFun y - s2 ((facetFaceSubgroup l2).mkQ (thInvFun y)) =
        ((θlin.symm (comp1 y) : (facetFaceSubgroup l2)) : Fin n → ℤ)
      rw [hmk2inv, hthInvFun]
      abel
    rw [hthFun, hφinv, hcomp2eq, LinearEquiv.apply_symm_apply, hcomp1]
    abel
  let th : (Fin n → ℤ) ≃+ (Fin n → ℤ) :=
    { toFun := thFun, invFun := thInvFun, left_inv := hleft, right_inv := hright,
      map_add' := hthadd }
  refine ⟨th, ?_, ?_⟩
  · intro y
    constructor
    · intro hy2
      obtain ⟨x, hx⟩ := hal_image.1 ⟨y, hy2⟩
      have hx2 : al ⟨y, hy2⟩ = (facetFaceSubgroup l).mkQ x.1 := hx
      have hφy : φ y = al ⟨y, hy2⟩ := hφal ⟨y, hy2⟩
      have hclass : (facetFaceSubgroup l).mkQ (th y) =
          (facetFaceSubgroup l).mkQ x.1 := by
        show (facetFaceSubgroup l).mkQ (thFun y) = (facetFaceSubgroup l).mkQ x.1
        rw [hmkth, hφy, hx2]
      have hdiff : th y - x.1 ∈ facetFaceSubgroup l :=
        (Submodule.Quotient.eq _).mp hclass
      refine (hS _).mpr fun j => ?_
      have e1 : l j (th y) = l j x.1 := by
        have h3 := mem_facetFaceSubgroup.mp hdiff j
        rw [map_sub] at h3
        omega
      rw [e1]
      exact (hS x.1).mp x.2 j
    · intro hy1
      obtain ⟨y', hy'⟩ := hal_image.2 ⟨th y, hy1⟩
      have hy'2 : al y' = (facetFaceSubgroup l).mkQ (th y) := hy'
      have hφeq : φ y'.1 = φ y := by
        rw [hφal y', hy'2]
        exact hmkth y
      have hdiff : y'.1 - y ∈ facetFaceSubgroup l2 :=
        (hkerφ _).mp (by rw [map_sub, hφeq, sub_self])
      refine (hS2 _).mpr fun j => ?_
      have h3 := mem_facetFaceSubgroup.mp hdiff j
      rw [map_sub] at h3
      have hge := (hS2 y'.1).mp y'.2 j
      omega
  · intro y
    show (facetFaceSubgroup l).mkQ (thFun y.1) = al y
    rw [hmkth]
    exact hφal y

end HodgeAtoms
