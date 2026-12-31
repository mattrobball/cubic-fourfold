module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.respectsOpen
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.respectsOpen

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
/-- `respectsOpen` holds exactly when `U` is contained in the image of the source of `ψ`
under `κ₁.hom`. -/
theorem respectsOpen_iff
    {Qminus Qplus X₁ : Scheme} [IsIntegral Qminus] [IsIntegral Qplus]
    [IsIntegral X₁] (qminus : Qminus ⟶ Spec (CommRingCat.of K))
    (x₁ : X₁ ⟶ Spec (CommRingCat.of K))
    (ψ : Qminus.PartialIso Qplus) (κ₁ : Qminus ≅ X₁)
    (κ₁_over : κ₁.hom ≫ x₁ = qminus) (U : X₁.Opens) :
    respectsOpen qminus x₁ ψ κ₁ κ₁_over U ↔
      (U : Set X₁) ⊆ κ₁.hom '' (ψ.source : Set Qminus) :=
  Iff.rfl

end HodgeAtoms
