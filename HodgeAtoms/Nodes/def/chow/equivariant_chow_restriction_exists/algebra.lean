module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped DirectSum

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k]

/-- The unit testwise operator is a homogeneous operational class of degree zero. -/
theorem equivariantOperationalChowClass_one
    {r : ℕ} (X : AffineEquivariantDMStack k r) :
    (1 : EquivariantChowOperators X) ∈ EquivariantOperationalChowClass X 0 := by
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · exact (equivariantNaturalChowOperators X).one_mem
  · refine Submodule.mem_pi.mpr fun a _ => ?_
    apply LinearMap.mem_homogeneousSubmodule.mpr
    rw [Pi.one_apply, Module.End.one_eq_id]
    simp

/-- A rational scalar, viewed as a constant testwise operator, is a homogeneous operational class
of degree zero. -/
theorem equivariantOperationalChowClass_algebraMap
    {r : ℕ} (X : AffineEquivariantDMStack k r) (q : ℚ) :
    (algebraMap ℚ (EquivariantChowOperators X) q) ∈
      EquivariantOperationalChowClass X 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (EquivariantOperationalChowClass X 0).smul_mem q
    (equivariantOperationalChowClass_one X)

/-- Products of homogeneous operational classes of degrees `p` and `q` are homogeneous
operational classes of degree `p + q`. -/
theorem equivariantOperationalChowClass_mul
    {r : ℕ} (X : AffineEquivariantDMStack k r) {p q : ℤ}
    {c d : EquivariantChowOperators X}
    (hc : c ∈ EquivariantOperationalChowClass X p)
    (hd : d ∈ EquivariantOperationalChowClass X q) :
    c * d ∈ EquivariantOperationalChowClass X (p + q) := by
  obtain ⟨hcNat, hcHom⟩ := Submodule.mem_inf.mp hc
  obtain ⟨hdNat, hdHom⟩ := Submodule.mem_inf.mp hd
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · exact (equivariantNaturalChowOperators X).mul_mem hcNat hdNat
  · refine Submodule.mem_pi.mpr fun a _ => ?_
    let piece : ℤ → Submodule ℚ (equivariantChowTotalModule a.source : Type _) :=
      fun i => LinearMap.range
        (DirectSum.lof ℚ ℤ (fun v : ℤ => EquivariantChowGroup a.source v) i)
    have hcA : (c a) ∈ LinearMap.homogeneousSubmodule (S := ℚ) (R := ℚ)
        piece piece (-p) :=
      Submodule.mem_pi.mp hcHom a (Set.mem_univ a)
    have hdA : (d a) ∈ LinearMap.homogeneousSubmodule (S := ℚ) (R := ℚ)
        piece piece (-q) :=
      Submodule.mem_pi.mp hdHom a (Set.mem_univ a)
    have hca : LinearMap.IsHomogeneous (c a) piece piece (-p) :=
      LinearMap.mem_homogeneousSubmodule.mp hcA
    have hda : LinearMap.IsHomogeneous (d a) piece piece (-q) :=
      LinearMap.mem_homogeneousSubmodule.mp hdA
    have hmulapp : (c * d) a = (c a) * (d a) := rfl
    rw [hmulapp, Module.End.mul_eq_comp]
    apply LinearMap.mem_homogeneousSubmodule.mpr
    have hcomp : LinearMap.IsHomogeneous ((c a).comp (d a)) piece piece ((-q) + (-p)) :=
      hca.comp hda
    have hdeg : (-q) + (-p) = (-(p + q) : ℤ) := by ring
    simpa only [hdeg] using hcomp

end HodgeAtoms.Stack
