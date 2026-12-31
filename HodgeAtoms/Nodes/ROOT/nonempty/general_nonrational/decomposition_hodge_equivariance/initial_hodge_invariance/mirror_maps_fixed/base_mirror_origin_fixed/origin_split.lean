module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

public noncomputable section

namespace HodgeAtoms
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

/-- Split off the inverse q coordinate. The image of the source cone in
the complementary coordinates is pointed because the other extra
generator projects to the strict transform of the fibre. -/
theorem baseOrigin_split_cone (A : Type) [AddCommGroup A]
    (Q C : AddSubmonoid (A × (Fin 3 → ℤ)))
    (hc : C = Q ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, -1, 1])})
    (hp : ∀ x ∈ C, ∀ y ∈ C, x + y = 0 → x = 0 ∧ y = 0)
    (hz : ∀ q ∈ Q, q.2 2 = 0) (hf : (0, ![1, -1, 0]) ∈ Q) :
    ∃ (e : (A × (Fin 3 → ℤ)) ≃+ ((A × ℤ × ℤ) × ℤ)) (D : AddSubmonoid (A × ℤ × ℤ)),
      (∀ k : ℤ, e.symm (0, k) = (-k) • qExponent A) ∧
      (∀ a : A, e (a, 0) = ((a, 0, 0), 0)) ∧
      (∀ x ∈ C, (e x).1 ∈ D) ∧
      (∀ x ∈ D, ∀ y ∈ D, x + y = 0 → x = 0 ∧ y = 0) := by
  let e : (A × (Fin 3 → ℤ)) ≃+ ((A × ℤ × ℤ) × ℤ) :=
    { toFun := fun x => ((x.1, x.2 0, x.2 1 + x.2 2), x.2 2)
      invFun := fun y => (y.1.1, ![y.1.2.1, y.1.2.2 - y.2, y.2])
      left_inv := by
        intro x
        refine Prod.ext rfl ?_
        funext i
        fin_cases i <;> simp
      right_inv := by
        rintro ⟨⟨a,b,c⟩,d⟩
        simp
      map_add' := by
        intro x y
        exact Prod.ext (Prod.ext rfl (Prod.ext rfl
          (add_add_add_comm (x.2 1) (y.2 1) (x.2 2) (y.2 2)))) rfl }
  let j : (A × ℤ × ℤ) →+ (A × (Fin 3 → ℤ)) :=
    e.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ ℤ)
  let π := (AddMonoidHom.fst (A × ℤ × ℤ) ℤ).comp e.toAddMonoidHom
  let f := j.comp π
  have hj (x : A × ℤ × ℤ) : e (j x) = (x, 0) := e.apply_symm_apply _
  have hi (x) (hx : j x = 0) : x = 0 := by
    have h := hj x
    rw [hx, map_zero] at h
    exact (congrArg Prod.fst h).symm
  have hsub : Q ≤ C := by rw [hc]; exact le_sup_left.trans le_sup_left
  refine ⟨e, C.comap j, ?_, ?_, ?_, ?_⟩
  · intro k
    change ((0 : A), ![(0 : ℤ), 0 - k, k]) = _
    refine Prod.ext (by simp [qExponent]) ?_
    funext i
    fin_cases i <;> simp [qExponent]
  · intro a
    change ((a, (0 : ℤ), (0 : ℤ) + 0), 0) = _
    simp
  · intro x hx
    change f x ∈ C
    rw [hc, AddSubmonoid.mem_sup] at hx
    obtain ⟨y, hy, z, hz', rfl⟩ := hx
    obtain ⟨d, hd, u, hu, rfl⟩ := AddSubmonoid.mem_sup.mp hy
    obtain ⟨a, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hu
    obtain ⟨b, rfl⟩ := AddSubmonoid.mem_closure_singleton.mp hz'
    have hd' : f d = d := by
      apply e.injective
      change e (j (π d)) = e d
      rw [hj]
      exact Prod.ext rfl (hz d hd).symm
    have hu' : f (0, ![1,0,-1]) = (0, ![1,-1,0]) := by
      change ((0 : A), ![(1 : ℤ), 0 + -1 - 0, 0]) = _
      simp
    have hv' : f (0, ![0,-1,1]) = 0 := by
      change ((0 : A), ![(0 : ℤ), -1 + 1 - 0, 0]) = _
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> simp
    rw [map_add, map_add, map_nsmul, map_nsmul, hd', hu', hv', smul_zero, add_zero]
    exact hsub (Q.add_mem hd (Q.nsmul_mem hf a))
  · intro x hx y hy hxy
    have h := hp (j x) hx (j y) hy (by rw [← map_add, hxy, map_zero])
    exact ⟨hi x h.1, hi y h.2⟩

end HodgeAtoms
