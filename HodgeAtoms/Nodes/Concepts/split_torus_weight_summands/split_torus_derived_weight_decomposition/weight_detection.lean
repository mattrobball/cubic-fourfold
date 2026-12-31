module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_coproduct
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_coefficient
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.coefficient_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.coefficient_ext
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action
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

open scoped Classical in
/-- An automorphism with orthogonal weight coefficients acts by the corresponding function on each
projected summand, and the pulled back coefficients detect equality after a further pullback. This
is the statement for any morphism whose projection formula matches a family of functions. -/
theorem ProjectionFormulaMatches.weight_detection {U M : StackInGroupoids.{u}} {r : ℕ}
    {p : StackInGroupoids.Hom U M} {hM : IsDeligneMumford M} {hU : IsDeligneMumford U}
    {pf : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)}
    {m : TauCeti.SplitTorus.characterGroup (Fin r) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)) ⟶
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))}
    (h : ProjectionFormulaMatches r p hM hU pf m) (H : DifferentialStackModules M)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) H)
    (hj : IsColimit (Cofan.mk
      ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hM hU)).obj
        ((dmModulePullback p hM hU).obj H))
      (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        (dmModulePullbackAdj p hM hU).homEquiv H ((dmModulePullback p hM hU).obj H)
          ((λ_ ((dmModulePullback p hM hU).obj H)).inv ≫
            (m i.down ▷ (dmModulePullback p hM hU).obj H) ≫
            (λ_ ((dmModulePullback p hM hU).obj H)).hom))))
    (e : TauCeti.SplitTorus.characterGroup (Fin r) → (H ⟶ H))
    (ho : ∀ i k, e i ≫ e k = if i = k then e i else 0)
    (α : (dmModulePullback p hM hU).obj H ≅ (dmModulePullback p hM hU).obj H)
    {pf' : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)} (hpf : pf = pf')
    (he : ∀ i, e i = dmModuleWeightProjectorOfProjFormula r p hM hU pf' H hH α.hom i) :
    (∀ i, α.hom ≫ (dmModulePullback p hM hU).map (e i) = (dmModulePullback p hM hU).map (e i) ≫
      (λ_ ((dmModulePullback p hM hU).obj H)).inv ≫
        (m i ▷ (dmModulePullback p hM hU).obj H) ≫ (λ_ ((dmModulePullback p hM hU).obj H)).hom) ∧
    (∀ {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (u : StackInGroupoids.Hom W U)
      (f g : (dmModulePullback u hU hW).obj ((dmModulePullback p hM hU).obj H) ⟶
        (dmModulePullback u hU hW).obj ((dmModulePullback p hM hU).obj H)),
        (∀ i, f ≫ (dmModulePullback u hU hW).map ((dmModulePullback p hM hU).map (e i)) =
          g ≫ (dmModulePullback u hU hW).map ((dmModulePullback p hM hU).map (e i))) → f = g) := by
  subst hpf
  let I := ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))
  have hq (i k : I) :
      (dmModulePullbackAdj p hM hU).homEquiv H ((dmModulePullback p hM hU).obj H)
          ((λ_ ((dmModulePullback p hM hU).obj H)).inv ≫
            (m i.down ▷ (dmModulePullback p hM hU).obj H) ≫
            (λ_ ((dmModulePullback p hM hU).obj H)).hom) ≫
        projectionFormulaCoefficient r p hM hU pf H hH k.down = if i = k then 𝟙 H else 0 := by
    refine (h.coefficient H hH i.down k.down).trans ?_
    by_cases hi : i = k
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hi (ULift.ext h)), ite_eq_right hi]
  have hE (i : I) : e i.down =
      (dmModulePullbackAdj p hM hU).homEquiv H ((dmModulePullback p hM hU).obj H) α.hom ≫
        projectionFormulaCoefficient r p hM hU pf H hH i.down :=
    (he i.down).trans (dmModuleWeightProjectorOfProjFormula_eq_coefficient r p hM hU pf H hH α.hom i.down)
  constructor
  · intro i
    refine coactionProjector_equivariance (dmModulePullbackAdj p hM hU) _ hj
      (fun k : I => projectionFormulaCoefficient r p hM hU pf H hH k.down) hq α.hom
      (fun k : I => e k.down) hE ?_
      (fun k l => unit_action_naturality (m k.down)
        ((dmModulePullback p hM hU).map (e l.down))) (ULift.up i)
    intro k l
    refine (ho _ _).trans ?_
    by_cases h : k = l
    · subst k
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right (fun heq => h (ULift.ext heq)), ite_eq_right h]
  · intro W hW u f g h
    have : (dmModulePullback p hM hU).IsLeftAdjoint := (dmModulePullbackAdj p hM hU).isLeftAdjoint
    have : (dmModulePullback u hU hW).IsLeftAdjoint := (dmModulePullbackAdj u hU hW).isLeftAdjoint
    exact coactionProjector_ext (dmModulePullbackAdj p hM hU) (dmModulePullback u hU hW) _ hj
      (fun k : I => projectionFormulaCoefficient r p hM hU pf H hH k.down) hq α.hom
      (fun k : I => e k.down) hE f g (fun i => h i.down)

open scoped Classical in
/-- An automorphism with orthogonal weight coefficients acts by the
corresponding scalar on each projected summand. The pulled back coefficients
detect equality even after a further pullback. -/
theorem splitTorus_weight_detection {S : Scheme.{u}} (r : ℕ)
    (Z : StackOver S) (hZ : IsDeligneMumford Z.X)
    (H : DifferentialStackModules Z.X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) H)
    (e : TauCeti.SplitTorus.characterGroup (Fin r) → (H ⟶ H))
    (ho : ∀ i k, e i ≫ e k = if i = k then e i else 0) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Z).X
    let p := groupSchemeActionProjectionPseudofunctor T.X Z
    let hP := groupSchemeActionProduct_isDeligneMumford T Z hZ
    let L := dmModulePullback p hZ hP
    let M := L.obj H
    ∀ (α : M ≅ M), (∀ i, e i = dmModuleWeightProjectorOfProjFormula r p hZ hP
      (splitTorusProjectionFormula r Z hZ) H hH α.hom i) →
    (∀ i, α.hom ≫ L.map (e i) = L.map (e i) ≫ (λ_ M).inv ≫
      (splitTorusMonomialMultiplication Z i ▷ M) ≫ (λ_ M).hom) ∧
    (∀ {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (u : StackInGroupoids.Hom W P),
      let F := dmModulePullback u hP hW
      ∀ f g : F.obj M ⟶ F.obj M,
        (∀ i, f ≫ F.map (L.map (e i)) = g ≫ F.map (L.map (e i))) → f = g) := by
  refine fun α he => ?_
  have hc := (splitTorus_monomialCofan r Z hZ H hH).some
  have h := (splitTorusStackProjectionFormula_matches r Z hZ).weight_detection H hH hc e ho α
    (splitTorusStackProjectionFormula_eq r Z hZ) he
  exact h

end HodgeAtoms
