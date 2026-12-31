module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.def.projective_variety
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction

/-!
# Scheme-theoretic invariance of the zero-section center

For `Y = X ×_S ℙ¹` with the torus `T = ℂˣ` acting trivially on `X` and by scaling on `ℙ¹`,
and the center `C = Z ×_S {0}`, the condition is the equality of the two pulled-back
ideal sheaves `α⁻¹I_C · 𝒪 = p⁻¹I_C · 𝒪` on `T ×_S Y`. The blow-up `W = Bl_C(Y)` of
`ROOT.nonempty.general_nonrational.blowup` is the space this condition is used for; the
condition itself only involves `Y`, `C` and the action.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

/-- The scheme-theoretic invariance condition for the center `C = Z ×_S {0}` of
`Y = X ×_S ℙ¹` under the standard torus action (trivial on `X`, scaling on `ℙ¹`).
Here `I_C` is the kernel of `𝒪_Y → i_* 𝒪_C` for the product closed immersion
`i = (Z ↪ X) × (0 : S → ℙ¹)`, `α` is the product action map `T ×_S Y → Y`
and `p` the projection `T ×_S Y → Y`; the condition is `I_C.comap α = I_C.comap p`.
The point `0 = [1:0]` is the coordinate endpoint `scalingActionEndpoint 0`. -/
@[blueprint "def.scheme_theoretic_invariance_of_zero_section_center"]
def schemeTheoreticInvarianceOfZeroSectionCenter
    (X : Over (Spec (CommRingCat.of ℂ)))
    (_hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    (_hcodim : ∀ z : Z.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z)) : Prop :=
  let P : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
  let Zover : Over (Spec (CommRingCat.of ℂ)) := Over.mk (Z.subschemeι ≫ X.hom)
  -- the product closed immersion `i : C = Z ×_S {0} → Y = X ×_S ℙ¹`
  let i : Zover ⊗ 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X ⊗ P :=
    Over.homMk Z.subschemeι rfl ⊗ₘ scalingActionEndpoint 0
  -- `I_C = ker (𝒪_Y → i_* 𝒪_C)`
  let I_C : (X ⊗ P).left.IdealSheafData := i.left.ker
  -- the product action `α : T ×_S Y → Y` and the projection `p : T ×_S Y → Y`
  let α : (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X ⊗ (X ⊗ P) ⟶ X ⊗ P :=
    (projectiveLineScalingProductAction X (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul
  let p : (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X ⊗ (X ⊗ P) ⟶ X ⊗ P := snd _ _
  I_C.comap α.left = I_C.comap p.left

end HodgeAtoms
