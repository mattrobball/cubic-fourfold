module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.PrimesCongruentOne
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.numerical_detecting_family.detecting_of_fg_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.finite_picard_quotient_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.base_change_picard_pairing

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- If `p` is prime and `A / pA` is finite, then every additive map `f : A →+ (G →+ ℤ)`
has finitely generated `ℤ`-span of its range. Strong induction on the cardinal of `A / pA`:
split off a `ℤ` summand using a generator of the image of a nonzero evaluation, whose kernel
has strictly smaller quotient cardinal modulo `p`. -/
theorem fg_span_range_of_finite_quotient_nsmul {p : ℕ} (hp : p.Prime)
    {A G : Type u} [AddCommGroup A] [AddCommGroup G] (f : A →+ (G →+ ℤ))
    (hfin : Finite (A ⧸ (nsmulAddMonoidHom p : A →+ A).range)) :
    (Submodule.span ℤ (Set.range f)).FG := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hp2 : 2 ≤ p := hp.two_le
  have key : ∀ (n : ℕ) (A : Type u) [AddCommGroup A] (G : Type u) [AddCommGroup G]
      (f : A →+ (G →+ ℤ)),
      Nat.card (A ⧸ (nsmulAddMonoidHom p : A →+ A).range) = n →
      Finite (A ⧸ (nsmulAddMonoidHom p : A →+ A).range) →
      (Submodule.span ℤ (Set.range f)).FG := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n IH =>
      intro A _ G _ f hn hfin
      by_cases hf0 : f = 0
      · subst hf0
        have hrange : Set.range ((0 : A →+ (G →+ ℤ)) : A → (G →+ ℤ)) = {0} := by
          ext x
          constructor
          · rintro ⟨a, rfl⟩
            simp
          · intro hx
            rw [hx]
            exact ⟨0, by simp⟩
        rw [hrange]
        simpa using (Submodule.fg_bot : (⊥ : Submodule ℤ (G →+ ℤ)).FG)
      · obtain ⟨a₁, ha₁⟩ : ∃ a, f a ≠ 0 := by
          by_contra h
          push Not at h
          exact hf0 (AddMonoidHom.ext fun a => by simpa using h a)
        obtain ⟨g, hg⟩ : ∃ g, f a₁ g ≠ 0 := by
          by_contra h
          push Not at h
          exact ha₁ (by ext x; simpa using h x)
        let ev : (G →+ ℤ) →+ ℤ :=
          { toFun := fun φ => φ g
            map_zero' := by simp
            map_add' := by intro φ ψ; simp }
        let φ : A →+ ℤ := ev.comp f
        have hφa₁ : φ a₁ ≠ 0 := hg
        have hcyc : IsAddCyclic ↥(AddMonoidHom.range φ) :=
          AddSubgroup.isAddCyclic _
        obtain ⟨d, hd⟩ :=
          (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq _).mp hcyc
        have hd0 : d ≠ 0 := by
          intro hd00
          apply hφa₁
          have hmem : φ a₁ ∈ AddSubgroup.zmultiples d := by
            rw [hd]
            exact ⟨a₁, rfl⟩
          rw [hd00] at hmem
          simpa using hmem
        have hdiv : ∀ a : A, ∃ k : ℤ, φ a = k • d := by
          intro a
          have hmem : φ a ∈ AddSubgroup.zmultiples d := by
            rw [hd]
            exact ⟨a, rfl⟩
          obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
          exact ⟨k, hk.symm⟩
        choose q hq using hdiv
        let ψ : A →+ ℤ :=
          { toFun := q
            map_zero' := by
              have h0 := hq 0
              simp only [map_zero, smul_eq_mul] at h0
              exact (mul_eq_zero.mp h0.symm).resolve_right hd0
            map_add' := by
              intro x y
              apply mul_right_cancel₀ hd0
              have h1 := hq (x + y)
              have h2 := hq x
              have h3 := hq y
              simp only [smul_eq_mul] at h1 h2 h3
              calc q (x + y) * d = φ (x + y) := h1.symm
                _ = φ x + φ y := map_add φ x y
                _ = q x * d + q y * d := by rw [h2, h3]
                _ = (q x + q y) * d := by rw [add_mul] }
        have hψ : ∀ a, φ a = ψ a • d := fun a => hq a
        obtain ⟨a0, ha0⟩ : ∃ a, φ a = d := by
          have hmem : d ∈ AddSubgroup.zmultiples d :=
            AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩
          rw [hd] at hmem
          obtain ⟨a, ha⟩ := hmem
          exact ⟨a, ha⟩
        have hψa0 : ψ a0 = 1 := by
          have h1 := hψ a0
          rw [ha0] at h1
          simp only [smul_eq_mul] at h1
          apply mul_right_cancel₀ hd0
          rw [one_mul]
          exact h1.symm
        let K : AddSubgroup A := AddMonoidHom.ker ψ
        let fK : ↥K →+ (G →+ ℤ) := f.comp K.subtype
        have hψdiff : ∀ a : A, ψ (a - ψ a • a0) = 0 := by
          intro a
          rw [map_sub, map_zsmul, hψa0]
          simp
        let pA : AddSubgroup A := (nsmulAddMonoidHom p : A →+ A).range
        let pK : AddSubgroup ↥K := (nsmulAddMonoidHom p : ↥K →+ ↥K).range
        have hle : pK ≤ AddSubgroup.comap K.subtype pA := by
          intro x hx
          obtain ⟨y, hy⟩ := AddMonoidHom.mem_range.mp hx
          have hxA : (x : A) = p • (y : A) := by
            have h := congrArg (fun k : ↥K => (k : A)) hy
            simpa using h.symm
          exact ⟨↑y, by simpa using hxA.symm⟩
        set Φ : (↥K ⧸ pK) →+ (A ⧸ pA) :=
          QuotientAddGroup.map pK pA K.subtype hle with hΦdef
        have hΦinj : Function.Injective Φ := by
          intro x y hxy
          obtain ⟨k₁, rfl⟩ := QuotientAddGroup.mk_surjective x
          obtain ⟨k₂, rfl⟩ := QuotientAddGroup.mk_surjective y
          rw [hΦdef, QuotientAddGroup.map_mk, QuotientAddGroup.map_mk] at hxy
          rw [QuotientAddGroup.eq_iff_sub_mem] at hxy
          obtain ⟨a, ha⟩ := hxy
          have hψa : ψ a = 0 := by
            have h1 : ψ (p • a) = 0 := by
              have e1 : (p • a : A) = (k₁ : A) - (k₂ : A) := by
                simpa using ha
              rw [e1, map_sub]
              have e2 : ψ (k₁ : A) = 0 := k₁.property
              have e3 : ψ (k₂ : A) = 0 := k₂.property
              rw [e2, e3, sub_zero]
            rw [map_nsmul] at h1
            have h2 : (p : ℤ) * ψ a = 0 := by simpa [nsmul_eq_mul] using h1
            exact (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast hp0)
          let ak : ↥K := ⟨a, AddMonoidHom.mem_ker.mpr hψa⟩
          rw [QuotientAddGroup.eq_iff_sub_mem]
          refine ⟨ak, ?_⟩
          apply Subtype.ext
          show ((nsmulAddMonoidHom p : ↥K →+ ↥K) ak : A) = ((k₁ - k₂ : ↥K) : A)
          simpa using ha
        have hΦnot : ¬ Function.Surjective Φ := by
          intro hsurj
          obtain ⟨x, hx⟩ := hsurj (QuotientAddGroup.mk a0)
          obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective x
          rw [hΦdef, QuotientAddGroup.map_mk] at hx
          rw [QuotientAddGroup.eq_iff_sub_mem] at hx
          obtain ⟨a, ha⟩ := hx
          have hψeq : ψ (p • a) = -1 := by
            have e1 : (p • a : A) = (k : A) - a0 := by simpa using ha
            rw [e1, map_sub]
            have e2 : ψ (k : A) = 0 := k.property
            rw [e2, hψa0, zero_sub]
          rw [map_nsmul] at hψeq
          have h2 : (p : ℤ) * ψ a = -1 := by simpa [nsmul_eq_mul] using hψeq
          have h3 : p * (ψ a).natAbs = 1 := by
            have h4 := congrArg Int.natAbs h2
            simpa [Int.natAbs_mul] using h4
          have hdvd : p ∣ 1 := ⟨(ψ a).natAbs, h3.symm⟩
          have hle1 : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
          omega
        haveI : Finite (A ⧸ pA) := hfin
        have hfinK : Finite (↥K ⧸ pK) := Finite.of_injective Φ hΦinj
        haveI := hfinK
        haveI : Fintype (A ⧸ pA) := Fintype.ofFinite _
        haveI : Fintype (↥K ⧸ pK) := Fintype.ofFinite _
        have hcardlt : Nat.card (↥K ⧸ pK) < Nat.card (A ⧸ pA) := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_lt_of_injective_not_surjective Φ hΦinj hΦnot
        have hKfg : (Submodule.span ℤ (Set.range fK)).FG :=
          IH _ (by rw [← hn]; exact hcardlt) ↥K G fK rfl hfinK
        have hfgins : (Submodule.span ℤ (insert (f a0) (Set.range fK))).FG := by
          rw [Submodule.span_insert]
          exact Submodule.FG.sup (Submodule.fg_span_singleton _) hKfg
        have heq : Submodule.span ℤ (Set.range f) =
            Submodule.span ℤ (insert (f a0) (Set.range fK)) := by
          apply le_antisymm
          · rw [Submodule.span_le]
            rintro _ ⟨a, rfl⟩
            have hmemK : a - ψ a • a0 ∈ K :=
              AddMonoidHom.mem_ker.mpr (hψdiff a)
            have h1 : f (a - ψ a • a0) ∈
                Submodule.span ℤ (insert (f a0) (Set.range fK)) := by
              apply Submodule.subset_span
              exact Or.inr ⟨⟨a - ψ a • a0, hmemK⟩, rfl⟩
            have h2 : (ψ a • f a0) ∈
                Submodule.span ℤ (insert (f a0) (Set.range fK)) := by
              apply Submodule.smul_mem
              apply Submodule.subset_span
              exact Or.inl rfl
            have h3 : f a = f (a - ψ a • a0) + ψ a • f a0 := by
              rw [← map_zsmul, ← map_add, sub_add_cancel]
            rw [h3]
            exact Submodule.add_mem _ h1 h2
          · rw [Submodule.span_le]
            rintro _ (rfl | ⟨k, rfl⟩)
            · exact Submodule.subset_span ⟨a0, rfl⟩
            · exact Submodule.subset_span ⟨(k : A), rfl⟩
        rw [heq]
        exact hfgins
  exact key _ A G f rfl hfin

/-- For any proper scheme over a field admitting an ample invertible sheaf, finitely many invertible sheaves detect numerical triviality of one-cycles.
Finite generation of the degree-pairing span (Lazarsfeld, Prop. 1.1.14 over C;
Fulton, Intersection Theory, 2nd ed., Sec. 19.1, Def. 19.1 and Ex. 19.1.4 for
N_1 of a complete scheme over an algebraically closed field, via base change
to an algebraic closure with compatible degrees; proper plus ample is
projective by Stacks Tags 01VW and 0BCL). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_numerical_detecting_family_general"]
theorem exists_finite_numerical_detecting_family_general
    {K : Type u} [Field K] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of K)) [IsProper f]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y) (hA : HodgeAtoms.IsAmple Y A) :
    ∃ (b : ℕ) (M : Fin b → TauCeti.AlgebraicGeometry.InvertibleSheaf Y),
      ∀ z : oneCycleGroup Y, (∀ j, oneCyclePairing f (M j) z = 0) →
        ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
          oneCyclePairing f L z = 0 := by
  classical
  let k := AlgebraicClosure K
  haveI : IsAlgClosed k := inferInstance
  obtain ⟨p, hp, hpk⟩ : ∃ p : ℕ, p.Prime ∧ IsUnit (p : k) := by
    by_cases hK : CharZero K
    · haveI : CharZero K := hK
      haveI : CharZero k := inferInstance
      refine ⟨2, Nat.prime_two, ?_⟩
      rw [isUnit_iff_ne_zero]
      exact_mod_cast (by norm_num : (2 : ℕ) ≠ 0)
    · have hq0 : ringChar K ≠ 0 := fun h =>
        hK ((CharP.ringChar_zero_iff_CharZero K).mp h)
      have hq1 : ringChar K ≠ 1 := by
        intro h
        have : Subsingleton K := (ringChar.ringChar_eq_one).mp h
        exact zero_ne_one (Subsingleton.elim (0 : K) 1)
      obtain ⟨p, hp, hpq, hpmod⟩ :=
        Nat.exists_prime_gt_modEq_one (k := ringChar K) (n := ringChar K) hq0
      refine ⟨p, hp, ?_⟩
      rw [isUnit_iff_ne_zero]
      intro hpzero
      have hqeq : ringChar k = ringChar K := (Algebra.ringChar_eq K k).symm
      have hdvd : ringChar K ∣ p := by
        rw [← hqeq]
        exact (ringChar.spec k p).mp hpzero
      have hmod0 : p % ringChar K = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hmod1 : p % ringChar K = 1 % ringChar K := hpmod
      have h1mod : 1 % ringChar K = 0 := by rw [← hmod1, hmod0]
      have hq_dvd1 : ringChar K ∣ 1 := Nat.dvd_of_mod_eq_zero h1mod
      have hqle : ringChar K ≤ 1 := Nat.le_of_dvd (by norm_num) hq_dvd1
      omega
  let σ : Spec (.of k) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K k))
  let B : Scheme.{u} := pullback f σ
  let g : B ⟶ Y := pullback.fst f σ
  let fB : B ⟶ Spec (.of k) := pullback.snd f σ
  have square : IsPullback g fB f σ := IsPullback.of_hasPullback f σ
  haveI : IsProper fB := MorphismProperty.of_isPullback square inferInstance
  obtain ⟨φ, hφ⟩ :=
    exists_baseChange_picard_pairing (K := K) (k := k) f B g fB square
  let G := oneCycleGroup Y
  let upHom : G →+ ULift.{u + 1} G :=
    { toFun := fun x => ULift.up x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let downAdd : ULift.{u + 1} G →+ G :=
    { toFun := fun x => ULift.down x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let e : (ULift.{u + 1} G →+ ℤ) ≃+ (G →+ ℤ) :=
    { toFun := fun ψ => ψ.comp upHom
      invFun := fun ψ => ψ.comp downAdd
      left_inv := fun ψ => by
        ext x
        cases x
        rfl
      right_inv := fun ψ => by
        ext x
        rfl
      map_add' := fun ψ₁ ψ₂ => by
        ext x
        rfl }
  let φ' : Stacks.Picard.ofScheme B →+ (ULift.{u + 1} G →+ ℤ) :=
    e.symm.toAddMonoidHom.comp φ
  have hfin : Finite (Stacks.Picard.ofScheme B ⧸
      (nsmulAddMonoidHom p : Stacks.Picard.ofScheme B →+ Stacks.Picard.ofScheme B).range) :=
    finite_picard_quotient_proper fB p hp hpk
  have hfg' : (Submodule.span ℤ (Set.range φ')).FG :=
    fg_span_range_of_finite_quotient_nsmul hp φ' hfin
  let eLin : (ULift.{u + 1} G →+ ℤ) ≃ₗ[ℤ] (G →+ ℤ) := e.toIntLinearEquiv
  have hmapfg : (Submodule.map eLin.toLinearMap
      (Submodule.span ℤ (Set.range φ'))).FG :=
    hfg'.map (f := eLin.toLinearMap)
  have hpairfg : (Submodule.span ℤ (Set.range (oneCyclePairing f))).FG := by
    refine Submodule.FG.of_le hmapfg ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨L, rfl⟩
    obtain ⟨a, ha⟩ := hφ L
    have h1 : φ' a = e.symm (oneCyclePairing f L) := by
      change e.symm (φ a) = e.symm (oneCyclePairing f L)
      rw [ha]
    have h2 : eLin (φ' a) = oneCyclePairing f L := by
      change e (φ' a) = oneCyclePairing f L
      rw [h1, AddEquiv.apply_symm_apply]
    rw [← h2]
    exact ⟨φ' a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩
  obtain ⟨b, j, hj⟩ := detecting_of_fg_span (oneCyclePairing f) hpairfg
  refine ⟨b, j, fun z hz L => hj z (fun idx => hz idx) L⟩

end HodgeAtoms.BlowupCoefficientRings
