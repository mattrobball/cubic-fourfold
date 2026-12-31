module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup

public section

namespace HodgeAtoms.Stack

universe u

@[blueprint "equivariant_chow_nonempty_eq"]
theorem equivariantChowGroup_eq_of_nonempty {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (i : ℤ)
    (hX : Nonempty (GeometricPoint X.toStackOver.X)) :
    EquivariantChowGroup X i = edidinGrahamEquivariantChowGroup (X.comparisons i) := by
  classical
  exact if_pos hX

/-- The equivariant Chow group of a stack without geometric points is zero. -/
theorem equivariantChowGroup_subsingleton {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) (i : ℤ)
    (hX : ¬ Nonempty (GeometricPoint X.toStackOver.X)) :
    Subsingleton (EquivariantChowGroup X i) := by
  classical
  have h : EquivariantChowGroup X i = ⊥ := if_neg hX
  rw [h]
  infer_instance

end HodgeAtoms.Stack
