module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- For a space with trivial `ℂˣ`-action and finite-dimensional ordinary complex
singular cohomology in every degree, the finrank of the degree-`k` Borel
cohomology is the sum of the finranks of the ordinary cohomology in degrees
`k, k - 2, k - 4, …`. -/
theorem finrank_borelCohomology_of_trivial (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (hfin : ∀ m, Module.Finite ℂ
      ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) m))
    (k : ℕ) :
    Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) F k) =
      ∑ j ∈ Finset.range (k / 2 + 1),
        Module.finrank ℂ ((TopCat.of F).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j)) := by
  classical
  haveI : ∀ j : {j : ℕ // j ≤ k ∧ 2 * j ≤ k}, Module.Finite ℂ
      ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) (k - 2 * j.1)) := fun j => hfin _
  obtain ⟨K, -, -, -⟩ := kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)
  have hfinrank : Module.finrank ℂ (borelCohomology (ModuleCat.of ℂ ℂ) F k) =
      Module.finrank ℂ (DirectSum {j : ℕ // j ≤ k ∧ 2 * j ≤ k}
        (fun j => ↥((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) (k - 2 * j.1)))) :=
    ((K k k).finrank_eq).symm
  let e : {j : ℕ // j ≤ k ∧ 2 * j ≤ k} ≃ Fin (k / 2 + 1) :=
    { toFun j := ⟨j.1, by have hj := j.2.2; omega⟩
      invFun j := ⟨j.1, by have hj := j.2; constructor <;> omega⟩
      left_inv j := Subtype.ext rfl
      right_inv j := Fin.ext rfl }
  haveI : Fintype {j : ℕ // j ≤ k ∧ 2 * j ≤ k} := Fintype.ofEquiv _ e.symm
  rw [hfinrank, Module.finrank_directSum]
  rw [Fintype.sum_equiv e
    (fun j => Module.finrank ℂ ((TopCat.of F).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j.1)))
    (fun i : Fin (k / 2 + 1) => Module.finrank ℂ ((TopCat.of F).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * i.val))) (fun j => rfl)]
  exact Fin.sum_univ_eq_sum_range
    (fun j => Module.finrank ℂ ((TopCat.of F).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k - 2 * j))) (k / 2 + 1)

end HodgeAtoms
