module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Stalk
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.StabilizerLocal
import StacksFrontier.AlgebraicGeometry.Pullback.OpenImmersionPushforwardStalk

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

/-- A contraction quotient restricts to one along the moving section wherever
the denominator has a nonzero germ on the integral base. -/
@[blueprint "HodgeAtoms.Stack.contractionQuotientUnit"]
theorem contractionQuotientUnit {B X C : Scheme.{u}} (π : X ⟶ B) (σ : B ⟶ X)
    (φ : X ⟶ C) (ν : B ⟶ C) (hs : σ ≫ π = 𝟙 _) (hd : σ ≫ φ = ν)
    {U : C.Opens} (x : Γ(C, U)) {V : B.Opens} (hv : V ≤ ν ⁻¹ᵁ U)
    {W : X.Opens} (hu : W ≤ φ ⁻¹ᵁ U) (hw : W ≤ π ⁻¹ᵁ V) (h : Γ(X, W))
    (he : φ.appLE U W hu x = π.appLE V W hw (ν.appLE U V hv x) * h)
    (p : B) (hp : p ∈ V) (hz : σ p ∈ W) [IsDomain (B.presheaf.stalk p)]
    (hn : B.presheaf.germ V p hp (ν.appLE U V hv x) ≠ 0) :
    σ p ∈ X.basicOpen h := by
  let T := V ⊓ σ ⁻¹ᵁ W
  have ht : p ∈ T := ⟨hp, hz⟩
  have i : T ≤ σ ⁻¹ᵁ W := inf_le_right
  have j : T ≤ V := inf_le_left
  have e := congrArg (σ.appLE W T i) he
  rw [map_mul, Stacks.AlgebraicGeometry.Scheme.Hom.appLE_appLE_of_comp_eq hd hu i (j.trans hv),
    Stacks.AlgebraicGeometry.Scheme.Hom.appLE_appLE_of_comp_eq hs hw i (show T ≤ (𝟙 B) ⁻¹ᵁ V from j),
    Stacks.AlgebraicGeometry.appLE_id _ j] at e
  have er := Stacks.AlgebraicGeometry.Scheme.Hom.appLE_appLE_of_comp_eq
    (Category.id_comp ν) hv (show T ≤ (𝟙 B) ⁻¹ᵁ V from j) (j.trans hv) x
  rw [Stacks.AlgebraicGeometry.appLE_id _ j] at er
  rw [← er] at e
  have eg := congrArg (B.presheaf.germ T p ht) e
  erw [map_mul, B.presheaf.germ_res_apply] at eg
  have eh : B.presheaf.germ T p ht (σ.appLE W T i h) = 1 :=
    mul_left_cancel₀ hn (eg.symm.trans (mul_one _).symm)
  have hm := (B.mem_basicOpen _ p ht).mpr (eh.symm ▸ isUnit_one)
  rw [Scheme.basicOpen_appLE] at hm
  exact hm.2

end HodgeAtoms.Stack
