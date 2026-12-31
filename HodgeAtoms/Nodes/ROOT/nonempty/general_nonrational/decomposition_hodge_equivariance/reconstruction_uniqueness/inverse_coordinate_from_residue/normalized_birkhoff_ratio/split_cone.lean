module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Real.Basic
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import Mathlib.Tactic.Linarith

public section
namespace HodgeAtoms

/-- A common cone for the split exponents and all bulk parameters
above a prescribed exceptional lower bound. -/
theorem split_curve_support_cone
    {M Λ K : Type} [AddCommGroup M] [AddCommGroup Λ] [LinearOrder K]
    (DM : AddSubmonoid M) (eM : DM →+ ℝ)
    (heM_pos : ∀ x : DM, x ≠ 0 → 0 < eM x)
    (heM_fin : ∀ B : ℝ, {x : DM | eM x < B}.Finite)
    (D : AddSubmonoid Λ) (eD : D →+ ℝ)
    (heD_pos : ∀ x : D, x ≠ 0 → 0 < eD x)
    (heD_fin : ∀ B : ℝ, {x : D | eD x < B}.Finite)
    (c₀ : D × (K →₀ ℕ) → ℕ) (hc₀0 : c₀ (0, 0) = 0) :
    ∃ A : AddSubmonoid ((M × (Λ × ℤ)) × (K →₀ ℕ)),
      (∀ x ∈ A, {fs : List ((M × (Λ × ℤ)) × (K →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite) ∧
      (∀ μ ∈ DM, ((μ,0),0) ∈ A) ∧
      ∀ (d : D) k m, -(c₀ (d,m) : ℤ) ≤ k → ((0,(d.val,k)),m) ∈ A := by
  have hDM_fin := finite_decompositions_of_energy DM eM heM_pos heM_fin
  have hD_fin := finite_decompositions_of_energy D eD heD_pos heD_fin
  have hD0 : ∀ a b, a ∈ D → b ∈ D → a + b = 0 → a = 0 := by
    intro a b ha hb hab
    by_contra ha0
    have hpa : 0 < eD ⟨a, ha⟩ := heD_pos ⟨a, ha⟩ (fun h => ha0 (congrArg Subtype.val h))
    have hnb : 0 ≤ eD ⟨b, hb⟩ := by
      by_cases hb0 : (⟨b, hb⟩ : D) = 0
      · rw [hb0, map_zero]
      · exact (heD_pos ⟨b, hb⟩ hb0).le
    have hsum0 : (⟨a, ha⟩ : D) + ⟨b, hb⟩ = 0 := Subtype.ext hab
    have he0 : eD ⟨a, ha⟩ + eD ⟨b, hb⟩ = 0 := by
      rw [← map_add, hsum0, map_zero]
    linarith
  obtain ⟨C, Au, hC0, hc₀_le, _, hAu_iff, hAu_fin⟩ :=
    exists_superadditive_cone_of_lowerBound D hD_fin hD0 c₀ hc₀0
  let eAssoc : (M × (Λ × ℤ)) × (K →₀ ℕ) ≃+ M × ((Λ × ℤ) × (K →₀ ℕ)) :=
    { toFun := fun x => (x.1.1, (x.1.2, x.2))
      invFun := fun y => ((y.1, y.2.1), y.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      map_add' := fun _ _ => rfl }
  let A' : AddSubmonoid ((M × (Λ × ℤ)) × (K →₀ ℕ)) :=
    (DM.prod Au).comap eAssoc.toAddMonoidHom
  have hA' : ∀ x ∈ A',
      {fs : List ((M × (Λ × ℤ)) × (K →₀ ℕ)) | (∀ y ∈ fs, y ∈ A' ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
    have hprod := finite_decompositions_prod DM Au hDM_fin hAu_fin
    intro x hx
    refine (hprod (eAssoc x) hx).preimage
      (List.map_injective_iff.mpr eAssoc.injective).injOn |>.subset ?_
    rintro fs ⟨hfs, hsum⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact ⟨(hfs y hy).1, fun h0 => (hfs y hy).2 (eAssoc.injective (h0.trans (map_zero eAssoc).symm))⟩
    · have heAssoc_sum : ∀ l : List ((M × (Λ × ℤ)) × (K →₀ ℕ)),
          (l.map eAssoc).sum = eAssoc l.sum := by
        intro l
        induction l with
        | nil => exact (map_zero eAssoc).symm
        | cons a xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih, map_add]
      rw [heAssoc_sum, hsum]
  refine ⟨A', hA', fun μ hμ => ⟨hμ,Au.zero_mem⟩, ?_⟩
  intro d k m hk
  exact ⟨DM.zero_mem,(hAu_iff ((d.val,k),m)).mpr
    ⟨d.property,le_trans (neg_le_neg (Int.ofNat_le.mpr (hc₀_le (d,m)))) hk⟩⟩
end HodgeAtoms
