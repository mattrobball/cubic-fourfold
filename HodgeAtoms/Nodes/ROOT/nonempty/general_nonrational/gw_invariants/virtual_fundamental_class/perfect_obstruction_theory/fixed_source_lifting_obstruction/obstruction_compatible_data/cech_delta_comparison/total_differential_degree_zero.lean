module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations
public import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Category.Grp.Basic

public section

open CategoryTheory Limits Opposite HomologicalComplex

namespace HodgeAtoms.PseudoTorsor

attribute [local instance] HodgeAtoms.siteCechTotalComplexShape

universe w

/-- The degree-0-to-1 total differential of a degree-0 element in a first-quadrant double
cochain complex is the sum of its horizontal and vertical differentials, with both signs
equal to `+1` at bidegree `(0, 0)`. -/
theorem total_d_ιTotal_zero_zero
    (K : HomologicalComplex₂ AddCommGrpCat.{w} (ComplexShape.up ℕ) (ComplexShape.up ℕ))
    [K.HasTotal (ComplexShape.up ℕ)]
    (x : (K.X 0).X 0) :
    (K.total (ComplexShape.up ℕ)).d 0 1
        (K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) x) =
      K.ιTotal (ComplexShape.up ℕ) 1 0 1 (Nat.add_zero 1) ((K.d 0 1).f 0 x) +
        K.ιTotal (ComplexShape.up ℕ) 0 1 1 (Nat.zero_add 1) ((K.X 0).d 0 1 x) := by
  classical
  have hrel : (ComplexShape.up ℕ).Rel 0 1 := by
    rw [ComplexShape.up_Rel]
    rfl
  have hπ10 : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (1, 0) = 1 := Nat.add_zero 1
  have hπ01 : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (0, 1) = 1 := Nat.zero_add 1
  have hε₁ : ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (0, 0) = 1 := rfl
  have hε₂ : ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)
      (0, 0) = 1 := by
    simp [ComplexShape.ε₂, ComplexShape.ε]
  have hD : K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
      (K.total (ComplexShape.up ℕ)).d 0 1 =
      K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
        K.D₁ (ComplexShape.up ℕ) 0 1 +
      K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
        K.D₂ (ComplexShape.up ℕ) 0 1 := by
    rw [HomologicalComplex₂.total_d, Preadditive.comp_add]
  have hD1 : K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
      K.D₁ (ComplexShape.up ℕ) 0 1 =
      (K.d 0 1).f 0 ≫ K.ιTotalOrZero (ComplexShape.up ℕ) 1 0 1 := by
    rw [HomologicalComplex₂.ι_D₁,
      HomologicalComplex₂.d₁_eq' (K := K) (c₁₂ := ComplexShape.up ℕ) hrel 0 1, hε₁,
      Units.smul_def, Units.val_one, one_smul]
  have hD2 : K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
      K.D₂ (ComplexShape.up ℕ) 0 1 =
      (K.X 0).d 0 1 ≫ K.ιTotalOrZero (ComplexShape.up ℕ) 0 1 1 := by
    rw [HomologicalComplex₂.ι_D₂,
      HomologicalComplex₂.d₂_eq' (K := K) (c₁₂ := ComplexShape.up ℕ) 0 hrel 1, hε₂,
      Units.smul_def, Units.val_one, one_smul]
  have hOr10 : K.ιTotalOrZero (ComplexShape.up ℕ) 1 0 1 =
      K.ιTotal (ComplexShape.up ℕ) 1 0 1 hπ10 :=
    HomologicalComplex₂.ιTotalOrZero_eq (K := K) (c₁₂ := ComplexShape.up ℕ) 1 0 1 hπ10
  have hOr01 : K.ιTotalOrZero (ComplexShape.up ℕ) 0 1 1 =
      K.ιTotal (ComplexShape.up ℕ) 0 1 1 hπ01 :=
    HomologicalComplex₂.ιTotalOrZero_eq (K := K) (c₁₂ := ComplexShape.up ℕ) 0 1 1 hπ01
  have h4 : (K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
      K.D₁ (ComplexShape.up ℕ) 0 1 +
      K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
        K.D₂ (ComplexShape.up ℕ) 0 1) x =
      (K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
        K.D₁ (ComplexShape.up ℕ) 0 1) x +
      (K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
        K.D₂ (ComplexShape.up ℕ) 0 1) x :=
    AddCommGrpCat.hom_add_apply _ _ _
  have h5 : ((K.d 0 1).f 0 ≫ K.ιTotalOrZero (ComplexShape.up ℕ) 1 0 1) x =
      K.ιTotal (ComplexShape.up ℕ) 1 0 1 hπ10 ((K.d 0 1).f 0 x) := by
    rw [hOr10]
    rfl
  have h6 : ((K.X 0).d 0 1 ≫ K.ιTotalOrZero (ComplexShape.up ℕ) 0 1 1) x =
      K.ιTotal (ComplexShape.up ℕ) 0 1 1 hπ01 ((K.X 0).d 0 1 x) := by
    rw [hOr01]
    rfl
  calc
    (K.total (ComplexShape.up ℕ)).d 0 1
        (K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) x)
        = (K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
            (K.total (ComplexShape.up ℕ)).d 0 1) x := rfl
    _ = (K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
            K.D₁ (ComplexShape.up ℕ) 0 1 +
          K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
            K.D₂ (ComplexShape.up ℕ) 0 1) x := by rw [hD]
    _ = (K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
            K.D₁ (ComplexShape.up ℕ) 0 1) x +
        (K.ιTotal (ComplexShape.up ℕ) 0 0 0 (Nat.zero_add 0) ≫
            K.D₂ (ComplexShape.up ℕ) 0 1) x := h4
    _ = ((K.d 0 1).f 0 ≫ K.ιTotalOrZero (ComplexShape.up ℕ) 1 0 1) x +
        ((K.X 0).d 0 1 ≫ K.ιTotalOrZero (ComplexShape.up ℕ) 0 1 1) x := by
          rw [hD1, hD2]
    _ = K.ιTotal (ComplexShape.up ℕ) 1 0 1 hπ10 ((K.d 0 1).f 0 x) +
        K.ιTotal (ComplexShape.up ℕ) 0 1 1 hπ01 ((K.X 0).d 0 1 x) := by
          rw [h5, h6]

end HodgeAtoms.PseudoTorsor
