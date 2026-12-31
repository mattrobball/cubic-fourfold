module
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- A map from an object concentrated in degrees at most n that is an
isomorphism through degree n is injective on maps from the next aisle,
and surjective on maps from the original aisle. -/
theorem injective_postcomp_of_truncLE
    {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]
    (t : Triangulated.TStructure D) {X Y : D} (f : X ⟶ Y) (n : ℤ)
    (hX : t.IsLE X n) (hf : IsIso ((t.truncLE n).map f)) (Z : D) (hZ : t.IsLE Z (n + 1)) :
    Function.Injective (fun g : Z ⟶ X => g ≫ f) ∧
    (t.IsLE Z n → Function.Surjective (fun g : Z ⟶ X => g ≫ f)) := by
  let a := inv ((t.truncLEι n).app X) ≫ (t.truncLE n).map f
  have eq : a ≫ (t.truncLEι n).app Y = f := by
    unfold a
    rw [Category.assoc, (t.truncLEι n).naturality, IsIso.inv_hom_id_assoc]
    rfl
  have : IsIso a := by unfold a; infer_instance
  constructor
  · intro g g' h
    change g ≫ f = g' ≫ f at h
    apply (cancel_mono a).mp
    apply sub_eq_zero.mp
    have hz : (g ≫ a - g' ≫ a) ≫ (t.truncLEι n).app Y = 0 := by
      rw [Preadditive.sub_comp, Category.assoc g a, Category.assoc g' a, eq, h, sub_self]
    obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _
      (t.triangleLEGE_distinguished n (n + 1) rfl Y)) _ hz
    have h0 := t.zero_of_isLE_of_isGE k (n + 1) (n + 2) (by omega) hZ
      (by dsimp; apply t.isGE_shift _ (n + 1) (-1) (n + 2) (by omega))
    rw [hk, h0, zero_comp]
  · intro h g
    refine ⟨t.liftTruncLE g n ≫ inv a, ?_⟩
    change (t.liftTruncLE g n ≫ inv a) ≫ f = g
    rw [Category.assoc, ← eq, IsIso.inv_hom_id_assoc, t.liftTruncLE_ι]

end HodgeAtoms.Stack
