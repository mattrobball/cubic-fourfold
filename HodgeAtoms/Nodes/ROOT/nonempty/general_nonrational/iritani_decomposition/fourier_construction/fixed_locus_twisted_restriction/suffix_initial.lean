module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_caps


public import Mathlib.GroupTheory.Submonoid.Centralizer
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.Finset.Sort

public section
namespace HodgeAtoms
open scoped IsMulCommutative
/-- Group the marked powers, smoothing powers and signs by occupied
slot, leaving all central Euler factors and cotangent powers at the base. -/
theorem bigJFixed_suffix_initial {R : Type*} [Ring R] {m s n : ℕ}
    (σ : Fin m → Fin s) (u : Fin n ↪ Fin s) (free : Finset (Fin s))
    (hf : free = (Finset.univ.map u)ᶜ)
    (mark : Fin m → R) (ψ : Fin (s+1) → R) (E : Fin s → R)
    (units : Fin s → Rˣ) (k : Fin m → ℕ) (k₀ t : Fin s → ℕ) (j : ℕ) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let c := fun a => if σ a ∈ free then (1 : R) else mark a ^ k a
    let b := fun i : Fin n => (-1 : R) ^ (t (u i) + 1) *
      (↑(units (u i) ^ (-(t (u i) : ℤ) - 1)) : R)
    let p := (List.ofFn fun i => ψ i ^ Fin.snoc (α := fun _ => ℕ) t j i).prod
    ∀ (A : Submonoid R) [IsMulCommutative A],
    (∀ a, c a ∈ A) → (∀ i, b i ∈ A) → (∀ i, E (u i) ∈ A) → p ∈ A →
    (List.ofFn c).prod * (p *
      (List.ofFn fun i => if i ∈ free then (if t i = k₀ i then (1 : R) else 0)
        else (-1 : R) ^ (t i + 1) * E i * (↑(units i ^ (-(t i : ℤ) - 1)) : R)).prod) =
    if ∀ i ∈ free, t i = k₀ i then
      (List.ofFn fun i : Fin n => b i *
        (List.ofFn fun a : Fin (L (u i)).card =>
          mark ((L (u i)).orderEmbOfFin rfl a) ^ k ((L (u i)).orderEmbOfFin rfl a)).reverse.prod).prod *
        ((List.ofFn fun i => E (u i)).prod * p)
    else 0 := by
  intro L c b p A hA hc hb he hp
  let d := fun i => if i ∈ free then (if t i = k₀ i then (1 : R) else 0)
        else (-1 : R) ^ (t i + 1) * E i * (↑(units i ^ (-(t i : ℤ) - 1)) : R)
  by_cases h : ∀ i ∈ free, t i = k₀ i
  case neg =>
    rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,hn⟩ := h
    have hz : (List.ofFn d).prod = 0 :=
      List.prod_eq_zero (List.mem_ofFn.mpr ⟨i,by simp [d,hi,hn]⟩)
    rw [hz,mul_zero,mul_zero]
  rw [ite_eq_left h]
  let C : Fin m → A := fun a => ⟨_,hc a⟩
  let B : Fin n → A := fun i => ⟨_,hb i⟩
  let D : Fin n → A := fun i => ⟨_,he i⟩
  let P : A := ⟨p,hp⟩
  have occ (i) : u i ∉ free := by simp [hf]
  have eq (i) : d (u i) = A.subtype (B i * D i) := by
    change d (u i) = b i * E (u i)
    simp only [d,ite_eq_right (occ i)]
    rw [((Commute.neg_one_left (E (u i))).pow_left _).eq, mul_assoc]
    exact congrArg A.subtype (mul_comm (D i) (B i))
  have hd : (List.ofFn d).prod = A.subtype (∏ i, B i * D i) := by
    rw [bigJFixed_prod_reorder u d, ← Fin.prod_ofFn, map_list_prod, List.map_ofFn]
    · exact congrArg List.prod (congrArg List.ofFn (funext eq))
    · intro i hi
      have hi' : i ∈ free := by simpa [hf] using hi
      simp [d,hi',h i hi']
    · intro i j
      rw [eq,eq]
      exact (Commute.all _ _).map A.subtype
  let F := fun i => ∏ a ∈ L i, C a
  have cf : (List.ofFn c).prod = A.subtype (∏ i, F (u i)) := by
    have hF : (∏ i, F i) = ∏ i, F (u i) := by
      rw [← Fin.prod_ofFn, ← Fin.prod_ofFn]
      apply bigJFixed_prod_reorder u F _ (fun _ _ => Commute.all _ _)
      intro i hi
      have hi' : i ∈ free := by simpa [hf] using hi
      apply Finset.prod_eq_one
      intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      apply Subtype.ext
      change c a = 1
      simp [c,ha',hi']
    rw [← hF, show (∏ i, F i) = ∏ a, C a from Finset.prod_fiberwise _ σ C,
      ← Fin.prod_ofFn, map_list_prod,List.map_ofFn]
    rfl
  have block (i : Fin n) :
      (List.ofFn fun a : Fin (L (u i)).card =>
          mark ((L (u i)).orderEmbOfFin rfl a) ^ k ((L (u i)).orderEmbOfFin rfl a)).reverse.prod =
        A.subtype (F (u i)) := by
    let Z := L (u i)
    have ez : F (u i) = ∏ a : Fin Z.card, C (Z.orderEmbOfFin rfl a) := by
      exact (Finset.prod_attach Z C).symm.trans
        (Fintype.prod_equiv (Z.orderIsoOfFin rfl).toEquiv.symm _ _ (by
          intro a
          change C a.val = C (((Z.orderIsoOfFin rfl) ((Z.orderIsoOfFin rfl).symm a)).val)
          rw [OrderIso.apply_symm_apply]))
    rw [ez, ← Fin.prod_ofFn, ← List.prod_reverse (List.ofFn fun a : Fin Z.card => C (Z.orderEmbOfFin rfl a)), map_list_prod, List.map_reverse, List.map_ofFn]
    congr 2
    apply congrArg List.ofFn
    funext a
    have ha := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem Z rfl a)).2
    change _ = c (Z.orderEmbOfFin rfl a)
    simp only [c,ha,ite_eq_right (occ i)]
    rfl
  simp only [block]
  rw [cf,hd]
  have main : (∏ i, F (u i)) * (P * ∏ i, B i * D i) =
      (List.ofFn fun i => B i * F (u i)).prod * ((List.ofFn D).prod * P) := by
    rw [Fin.prod_ofFn,Fin.prod_ofFn,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
    ac_rfl
  have fin := congrArg A.subtype main
  simp only [map_mul,map_list_prod,List.map_ofFn,Function.comp_def] at fin
  exact fin
end HodgeAtoms
