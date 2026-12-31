module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

public section

namespace HodgeAtoms

/-- The lift of a homogeneous element along a linear map into a scalar extension stays
homogeneous of the same degree. -/
@[blueprint "lift_mem_homogeneousSubmodule_base"]
theorem lift_mem_homogeneousSubmodule_base
    {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    {P M : Type*} [AddCommGroup P] [Module k P] [AddCommGroup M] [Module B M]
    [Module k M] [IsScalarTower k B M]
    (L : P →ₗ[k] M) (d : ℕ) {F : SymmetricAlgebra k P}
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule k P d) :
    SymmetricAlgebra.lift (R := k) ((SymmetricAlgebra.ι B M).restrictScalars k ∘ₗ L) F ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule B M d := by
  rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rw [map_list_prod]
    subst hl
    simp only [List.map_map, Function.comp_def, SymmetricAlgebra.lift_ι_apply,
      LinearMap.comp_apply, LinearMap.restrictScalars_apply]
    have hmem := TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule B M (l.map L)
    simpa only [List.map_map, Function.comp_def, List.length_map] using hmem
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul r x _ ih =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ih

end HodgeAtoms
