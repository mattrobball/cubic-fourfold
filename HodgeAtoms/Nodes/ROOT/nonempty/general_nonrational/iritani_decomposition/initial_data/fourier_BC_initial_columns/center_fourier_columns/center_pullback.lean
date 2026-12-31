module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms

/-- Ordinary cohomology pull-back along the identity is the identity. -/
@[blueprint "ordinary_cohomology_pullback_id"]
theorem ordinaryCohomologyPullback_id_apply {X : TopCat.{0}}
    (x : OrdinaryCohomologyRing X ℂ) :
    ordinaryCohomologyPullback ℂ (𝟙 X : X ⟶ X).hom x = x := by
  have h : (ordinaryCohomologyPullback ℂ (𝟙 X : X ⟶ X).hom).toLinearMap = LinearMap.id := by
    refine DirectSum.linearMap_ext _ fun n => LinearMap.ext fun a => ?_
    refine (Stack.ordinaryCohomologyPullback_lof ℂ (𝟙 X) n a).trans ?_
    exact congrArg (DirectSum.lof ℂ ℕ (fun r => ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) r)) n) (singularCohomologyMap_id_apply n a)
  exact LinearMap.congr_fun h x

/-- The comparison of the center with the center of the normal bundle data induces the identity
on ordinary cohomology. -/
@[blueprint "master_center_normal_data_pullback_eq_self"]
theorem masterCenterNormalData_pullback_apply
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (x : OrdinaryCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) :
    ordinaryCohomologyPullback ℂ (Point.continuousMap
      (masterCenterNormalData X I r hr codimension).2.1.hom) x = x := by
  have h := (masterCenterNormalData_inducedTopCat_id X I r hr codimension).2
  refine Eq.trans ?_ (ordinaryCohomologyPullback_id_apply (X := TopCat.of
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) x)
  exact congrArg (fun f : TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ⟶
    TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) =>
      ordinaryCohomologyPullback ℂ f.hom x) h

end HodgeAtoms
