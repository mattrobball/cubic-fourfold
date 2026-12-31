module

public import HodgeAtoms.Nodes.def.scheme_theoretic_invariance_of_zero_section_center
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
import all HodgeAtoms.Nodes.def.scheme_theoretic_invariance_of_zero_section_center
public section

open AlgebraicGeometry CategoryTheory Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

theorem schemeTheoreticInvarianceOfZeroSectionCenter_iff
    (X : Over (Spec (CommRingCat.of ℂ)))
    (_hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    (_hcodim : ∀ z : Z.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Z.subschemeι z)) :
    schemeTheoreticInvarianceOfZeroSectionCenter X _hX Z r _hr _hcodim ↔
      (let P : Over (Spec (CommRingCat.of ℂ)) :=
        Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))
      let Zover : Over (Spec (CommRingCat.of ℂ)) := Over.mk (Z.subschemeι ≫ X.hom)
      let i : Zover ⊗ 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ X ⊗ P :=
        Over.homMk Z.subschemeι rfl ⊗ₘ scalingActionEndpoint 0
      let I_C : (X ⊗ P).left.IdealSheafData := i.left.ker
      I_C.comap ((projectiveLineScalingProductAction X
        (projectiveLineChartAction (k := ℂ) (index := Fin 1))).smul).left =
        I_C.comap (snd (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (X ⊗ P)).left) :=
  Iff.rfl

end HodgeAtoms
