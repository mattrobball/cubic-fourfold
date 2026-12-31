module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import Mathlib.Data.Int.Interval

public section
namespace HodgeAtoms

/-- The inverse degree is determined by the effective exponent, the monomial
and the total weight. Bounding this weight by an additive function gives a
cone with finite decompositions and a positive integral rank. -/
theorem exists_lineSubstitutionCone {L J : Type} [AddCommGroup L] [LinearOrder J]
    (Eff : AddSubmonoid L) (rk : L →+ ℤ)
    (hrk : ∀ x ∈ Eff, x ≠ 0 → 0 < rk x)
    (hfin : ∀ n : ℤ, {x ∈ Eff | rk x ≤ n}.Finite)
    (wt : (L × ℤ) × (J →₀ ℕ) →+ ℤ)
    (hi : ∀ l m, Function.Injective (fun k : ℤ => wt ((l,k),m)))
    (B : ℤ) :
    ∃ (A : AddSubmonoid ((L × ℤ) × (J →₀ ℕ))) (r : (L × ℤ) × (J →₀ ℕ) →+ ℤ),
      (∀ x, x ∈ A ↔ x.1.1 ∈ Eff ∧ wt x ≤ B * (rk x.1.1 + (x.2.degree : ℤ))) ∧
      (∀ x ∈ A, x ≠ 0 → 0 < r x) ∧
      ∀ x ∈ A, {fs : List ((L × ℤ) × (J →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  let π : (L × ℤ) × (J →₀ ℕ) →+ L × (J →₀ ℕ) :=
    { toFun := fun x => (x.1.1,x.2)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let R := (familyExponentRank rk).comp π
  let q := B • R - wt
  have hq (x) : q x = B * (rk x.1.1 + (x.2.degree : ℤ)) - wt x := by
    simp only [q, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, zsmul_eq_mul, Int.cast_id,
      R, AddMonoidHom.comp_apply, familyExponentRank_apply, π, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  let A : AddSubmonoid ((L × ℤ) × (J →₀ ℕ)) :=
    { carrier := {x | π x ∈ effMonomialCone Eff ∧ 0 ≤ q x}
      zero_mem' := ⟨by rw [map_zero]; exact AddSubmonoid.zero_mem _, by simp⟩
      add_mem' := by
        rintro x y ⟨hx,hqx⟩ ⟨hy,hqy⟩
        exact ⟨by rw [map_add]; exact AddSubmonoid.add_mem _ hx hy,
          by rw [map_add]; exact add_nonneg hqx hqy⟩ }
  let f := fun x => (π x, q x)
  have hf : Function.Injective f := by
    rintro ⟨⟨l,k⟩,m⟩ ⟨⟨l',k'⟩,m'⟩ h
    have h1 : (l,m) = (l',m') := congrArg Prod.fst h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h1
    have h2 : q ((l,k),m) = q ((l,k'),m) := congrArg Prod.snd h
    rw [hq,hq] at h2
    have hk : k = k' := hi l m (sub_right_inj.mp h2)
    rw [hk]
  have hpos : ∀ x ∈ A, x ≠ 0 → 0 < (R + q) x := by
    rintro x ⟨hx,hqx⟩ hne
    rw [AddMonoidHom.add_apply]
    by_cases h : π x = 0
    · have hq0 : q x ≠ 0 := fun h0 => hne (hf (by simp [f,h,h0]))
      have hR : R x = 0 := by simp [R,h]
      omega
    · exact add_pos_of_pos_of_nonneg (familyExponentRank_pos hrk hx h) hqx
  refine ⟨A, R + q, ?_, hpos, finite_decompositions A _ hpos ?_⟩
  · intro x
    change (π x ∈ effMonomialCone Eff ∧ 0 ≤ q x) ↔ _
    rw [mem_effMonomialCone, hq, sub_nonneg]
    rfl
  intro x _
  have hp := (effMonomialCone_pairwise_finite hrk hfin (π x)).prod (Set.finite_Icc 0 (q x))
  refine (hp.preimage hf.injOn).subset ?_
  rintro y ⟨⟨hy,hqy⟩,z,⟨hz,hqz⟩,rfl⟩
  exact ⟨⟨hy,π z,hz,(map_add π y z).symm⟩,hqy,by rw [map_add]; exact le_add_of_nonneg_right hqz⟩

end HodgeAtoms
