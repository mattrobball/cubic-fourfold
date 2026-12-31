module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- In a distinguished triangle `X ⟶ G ⟶ P ⟶ X⟦1⟧`, an endomorphism `v` of `P` that fixes
both maps of the triangle at `P` differs from the identity by a map of square zero. So any
spectral retract for a positive iterated square of `v - 𝟙` is all of `P`. -/
theorem bigJFixed_spectral_unipotent {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {X G P Y : C} (p : X ⟶ G) (t : G ⟶ P) (m : P ⟶ X⟦(1 : ℤ)⟧)
    (tri : Triangle.mk p t m ∈ distTriang C) (v : P ⟶ P) (hv : t ≫ v = t) (hm : v ≫ m = m)
    (k : ℕ) (hk : k ≠ 0) (T : Retract Y P)
    (hT : bigJFixed_spectral_retract ((fun w : P ⟶ P => w ≫ w)^[k] (v - 𝟙 P)) T) :
    T.r ≫ T.i = 𝟙 P := by
  have h1 : t ≫ (v - 𝟙 P) = 0 := by rw [Preadditive.comp_sub, hv, Category.comp_id, sub_self]
  have h2 : (v - 𝟙 P) ≫ m = 0 := by rw [Preadditive.sub_comp, hm, Category.id_comp, sub_self]
  obtain ⟨φ, hφ⟩ := Triangle.yoneda_exact₃ _ tri (v - 𝟙 P) h1
  have h3 : (v - 𝟙 P) ≫ (v - 𝟙 P) = 0 :=
    (congrArg (fun z => (v - 𝟙 P) ≫ z) hφ).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ φ) h2).trans zero_comp))
  have h0 : ∀ n : ℕ, (fun w : P ⟶ P => w ≫ w)^[n] (0 : P ⟶ P) = 0 :=
    fun n => Function.iterate_fixed (f := fun w : P ⟶ P => w ≫ w) (x := 0) comp_zero n
  have h4 : (fun w : P ⟶ P => w ≫ w)^[k] (v - 𝟙 P) = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    exact (Function.iterate_succ_apply _ n _).trans
      ((congrArg ((fun w : P ⟶ P => w ≫ w)^[n]) h3).trans (h0 n))
  rw [h4] at hT
  obtain ⟨-, -, hi⟩ := (bigJFixed_spectral_retract_iff ..).mp hT
  have hi' : IsIso (T.r ≫ T.i) := by
    rw [zero_add] at hi
    exact hi
  have he : (T.r ≫ T.i) ≫ (T.r ≫ T.i) = (T.r ≫ T.i) ≫ 𝟙 P := by
    rw [Category.assoc, T.retract_assoc, Category.comp_id]
  exact (cancel_epi (T.r ≫ T.i)).mp he

end HodgeAtoms.Stack
