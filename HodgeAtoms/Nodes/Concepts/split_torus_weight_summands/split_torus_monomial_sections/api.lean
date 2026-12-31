module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- `splitTorusMonomialMultiplication Y χ` is the unit endomorphism associated to the
sheafification of a structure-presheaf section evaluating on every scheme point of every étale
chart to the pullback of `splitTorusMonomial S χ`. -/
theorem splitTorusMonomialMultiplication_spec {S : Scheme.{u}} (Y : StackOver S) {r : ℕ}
    (χ : Fin r → ℤ) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let R := structurePresheaf P.toSchPseudofunctor
    let J := etaleTopology P.toSchPseudofunctor
    let F := ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)
    ∃ b : (R ⋙ forget CommRingCat).sections,
      (∀ (U : AlgebraicSpaceEtaleObject P.toSchPseudofunctor @Etale)
          (j : U.V.obj.Elements),
        let pt := (U.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
        let t : j.1.unop ⟶ T.X.left := pt.fst.down.as
        (show globalFunctions U.V.obj from b.val (op U)).val j =
          (Scheme.Γ.map t.op) (splitTorusMonomial S χ)) ∧
      (∀ U, ((SheafOfModules.unit F).unitHomEquiv
          (splitTorusMonomialMultiplication Y χ)).val U =
        (toSheafify J R).app U (b.val U)) := by
  intro T P R J F
  refine ⟨(splitTorusMonomialSection_exists Y χ).choose,
    (splitTorusMonomialSection_exists Y χ).choose_spec, fun U => ?_⟩
  unfold splitTorusMonomialMultiplication
  dsimp only
  rw [Equiv.apply_symm_apply]
  rfl

end HodgeAtoms
