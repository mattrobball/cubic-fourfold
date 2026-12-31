module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api

public section
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

/-- The transposes of the monomial actions exhibit the pushforward of the
pullback of a quasi-coherent module as the coproduct indexed by characters. -/
theorem splitTorus_monomialCofan {S : Scheme.{u}} (r : ℕ)
    (Z : StackOver S) (hZ : IsDeligneMumford Z.X)
    (H : DifferentialStackModules Z.X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) H) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let p := groupSchemeActionProjectionPseudofunctor T.X Z
    let hP := groupSchemeActionProduct_isDeligneMumford T Z hZ
    let M := (dmModulePullback p hZ hP).obj H
    let adj := dmModulePullbackAdj p hZ hP
    Nonempty (IsColimit (Cofan.mk
      ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hZ hP)).obj M)
      (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        adj.homEquiv H M ((λ_ M).inv ≫
          (splitTorusMonomialMultiplication Z i.down ▷ M) ≫ (λ_ M).hom)))) := by
  let I := ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))
  let R := ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)
  have : PreservesColimitsOfShape (Discrete I) (tensorRight H) :=
    tensorRight_preservesColimitsOfShape I H
  let h := isColimitCofanMkObjOfIsColimit (tensorRight H)
    (fun _ : I => SheafOfModules.unit R) (Sigma.ι _) (coproductIsCoproduct _)
  refine nonempty_isColimit_cofan_of_iso _ h (fun _ => (λ_ H).symm)
    ((splitTorusProjectionFormula r Z hZ).moduleProjectionIso H hH).symm _ ?_
  intro i
  have hm := (splitTorus_hmon r Z hZ H hH i.down).symm
  rw [groupAlgebraCoordIncl_def] at hm
  exact hm

end HodgeAtoms
