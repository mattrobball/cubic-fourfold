module
public import StacksFrontier.AlgebraicGeometry.Limits.CoproductUniversal

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms

/-- Pulling the fold map back to any summand gives the fold on that summand. -/
theorem bigJFixed_coproduct_exchange {J : Type} (U : J → Scheme.{0}) (I : Type) :
    let X := fun j => ∐ fun _ : I => U j
    let d := fun j => Sigma.desc fun _ : I => 𝟙 (U j)
    let D := Sigma.desc fun _ : I => 𝟙 (∐ U)
    ∃ l : ∀ j, X j ⟶ ∐ fun _ : I => ∐ U, ∀ j, IsPullback (l j) (d j) D (Sigma.ι U j) := by
  intro X d D
  refine ⟨fun j => Limits.Sigma.map (fun _ : I => Sigma.ι U j), fun j => ?_⟩
  exact ((Stacks.AlgebraicGeometry.isUniversalColimit_sigmaCofan (fun _ : I => ∐ U)).isPullback_of_isColimit_left
    (fun _ => 𝟙 (∐ U)) D (Sigma.ι U j) (fun _ : I => 𝟙 (U j)) (fun _ : I => Sigma.ι U j)
    (fun _ => IsPullback.of_id_fst) (coproductIsCoproduct (fun _ : I => U j))
    (fun i => Sigma.ι_comp_desc _ _)).flip

end HodgeAtoms
