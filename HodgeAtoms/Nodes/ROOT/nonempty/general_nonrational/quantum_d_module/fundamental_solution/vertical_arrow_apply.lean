module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_differential_model.api
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.DifferentialMap

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack

variable {A B U V : Scheme.{0}} (p : U ⟶ B) (q : V ⟶ A)
    (f : A ⟶ B) (g : V ⟶ U) (hp : g ≫ p = q ≫ f)

set_option backward.isDefEq.respectTransparency false in
/-- The relative differential of a square carries each pulled back differential
to the differential of the pulled back function. -/
theorem gwDifferentialArrow_apply_d (W : U.Opens) (r : Γ(U, W)) :
    (gwDifferentialArrow p q f g hp).app (g ⁻¹ᵁ W)
      (g.pullbackSections (gwCotangentΩ p) W ((gwUniversalDerivation p).d r)) =
    (gwUniversalDerivation q).d (g.app W r) := by
  rw [Scheme.Hom.pullbackSections_apply]
  let adj := Scheme.Modules.pullbackPushforwardAdjunction g
  change (adj.homEquiv _ _ (gwDifferentialArrow p q f g hp)).app W
    ((gwUniversalDerivation p).d r) = _
  unfold gwDifferentialArrow
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  have h : (gwToRelativeDifferentials p).app W ((gwUniversalDerivation p).d r) =
      (Stacks.AlgebraicGeometry.Scheme.Hom.universalRelativeDerivation p).d r :=
    congrArg (fun D => D.d r) (gwUniversalDerivation_postcomp_gwToRelativeDifferentials p)
  rw [h]
  refine (congrArg ((ofRelativeDifferentials q).app (g ⁻¹ᵁ W))
    (Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_app_d f hp W r)).trans ?_
  exact congrArg (fun D => D.d (g.app W r))
    (universalRelativeDerivation_postcomp_ofRelativeDifferentials q)

set_option backward.isDefEq.respectTransparency false in
/-- Agreement on the differentials of all local functions determines the
map from the pullback of the ordinary relative differential module. -/
theorem gwDifferentialArrow_ext {N : V.Modules}
    {a b : (Scheme.Modules.pullback g).obj (gwCotangentΩ p) ⟶ N}
    (h : ∀ (W : U.Opens) (r : Γ(U, W)),
      a.app (g ⁻¹ᵁ W) (g.pullbackSections (gwCotangentΩ p) W ((gwUniversalDerivation p).d r)) =
      b.app (g ⁻¹ᵁ W) (g.pullbackSections (gwCotangentΩ p) W ((gwUniversalDerivation p).d r))) :
    a = b := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).injective
  apply eq_of_postcomp_eq_gwUniversalDerivation p
  ext W r
  have e := h W.unop r
  rw [Scheme.Hom.pullbackSections_apply] at e
  exact e

end HodgeAtoms.Stack
