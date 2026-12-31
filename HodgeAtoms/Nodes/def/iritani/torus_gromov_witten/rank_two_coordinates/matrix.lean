module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-- An integral matrix acts on the algebraic torus and on its complex points,
sending a cocharacter to the matrix product even for a singular matrix. -/
theorem torusMatrixRestriction (a b c d : ℤ) :
    ∃ (φ : T₂ ⟶ T₂) (ψ : (Bool → ℂˣ) →* (Bool → ℂˣ)),
      Continuous ψ ∧
      (∀ (p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶ (T₂).X)
          (i : Bool),
        TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
          (p ≫ φ.hom.hom) ⟨i⟩ =
          ψ (fun j => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) p ⟨j⟩) i) ∧
      (∀ i j : ℤ, ψ.comp (loopCocharacter i j) =
        loopCocharacter (a*i+c*j) (b*i+d*j)) := by
  let f : (ULift.{0} Bool → ℤ) →ₗ[ℤ] (ULift.{0} Bool → ℤ) :=
    { toFun := fun x k => if k.down then a*x ⟨true⟩ + b*x ⟨false⟩
        else c*x ⟨true⟩ + d*x ⟨false⟩
      map_add' := by
        intro x y
        ext ⟨k⟩
        cases k <;> simp <;> ring
      map_smul' := by
        intro t x
        ext ⟨k⟩
        cases k <;> simp <;> ring }
  let ψ : (Bool → ℂˣ) →* (Bool → ℂˣ) :=
    { toFun := fun t k => if k then t true ^ a * t false ^ c else t true ^ b * t false ^ d
      map_one' := by ext k; cases k <;> simp
      map_mul' := by
        intro t u
        funext k
        cases k <;> simp only [Pi.mul_apply, mul_zpow] <;> simp <;> ac_rfl }
  refine ⟨TauCeti.SplitTorus.ofLinearMap ℂ f, ψ, ?_, ?_, ?_⟩
  · apply continuous_pi
    intro i
    cases i
    · exact ((continuous_apply true).zpow b).mul ((continuous_apply false).zpow d)
    · exact ((continuous_apply true).zpow a).mul ((continuous_apply false).zpow c)
  · intro p i
    rw [TauCeti.SplitTorus.schemePointsMulEquiv_ofLinearMap,
      Finsupp.linearEquivFunOnFinite_single, Finsupp.prod_fintype _ _ (by simp)]
    have prod (g : ULift.{0} Bool → ℂˣ) :
        (∏ k, g k) = g ⟨true⟩ * g ⟨false⟩ :=
      (Equiv.ulift.symm.prod_comp g).symm.trans (Fintype.prod_bool _)
    rw [prod]
    cases i <;> simp [f, ψ]
  · intro i j
    apply MonoidHom.ext
    intro t
    funext k
    cases k <;> simp [ψ, loopCocharacter, zpow_add, ← zpow_mul, mul_comm]

end HodgeAtoms
