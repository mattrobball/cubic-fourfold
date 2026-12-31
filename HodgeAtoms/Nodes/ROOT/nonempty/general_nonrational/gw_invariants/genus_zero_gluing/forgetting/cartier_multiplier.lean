module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_generator

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- If the chart map sends the old coordinate to a base function times the new
coordinate, its relative differential acts by that same base function. -/
theorem forgettingCartier_chart_multiplier {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y)
    (d : (dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1 ⟶
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap).1)
    (hd : DmRelativeDifferentialOnSections hX hY hX' hY' p p' g d)
    (Q : SchemeChartEtaleObjectData Y'.toSchPseudofunctor)
    (W : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (a : ((sectionPairFunctor g hY hY').obj W.object).obj.obj (op Q.object))
    (b : Γ(W.U, ⊤)) (x : Γ(Q.U, ⊤))
    (B : SchemeChartEtaleObjectData X'.toSchPseudofunctor)
    (t : ((sectionPairFunctor p' hX' hY').obj B.object).obj.obj (op Q.object))
    (c : Γ(B.U, ⊤))
    (hx : (relativeChartMap g hY' hY Q W a).appTop b =
      (relativeChartMap p' hY' hX' Q B t).appTop c * x) :
    let Ω := sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap
    let Ω' := sheafDifferentialPair (inducedEtaleRingedToposMorphism p' hX' hY').structureMap
    d.val.app (op Q.object)
      (dmEvaluateDirectImage g hY hY' _ (dmSectionPairPoint g hY hY' a)
        (((dmModulePullbackAdj g hY hY').unit.app Ω.1).val.app (op W.object)
          (Ω.2.d (dmChartFunction W b)))) =
      dmChartFunction Q ((relativeChartMap p' hY' hX' Q B t).appTop c) •
        Ω'.2.d (dmChartFunction Q x) := by
  intro Ω Ω'
  refine (forgettingCartier_chart_generator hX hY hX' hY' p p' g d hd Q W a b).trans ?_
  let k := (relativeChartMap p' hY' hX' Q B t).appTop c
  have hk : Ω'.2.d (dmChartFunction Q k) = 0 := by
    rw [show dmChartFunction Q k = _ from (dmStructureMap_chartFunction p' hX' hY' Q B t c).symm]
    exact Ω'.2.d_app _
  obtain ⟨e, he⟩ := exists_dmChartFunction_equiv Q
  have hm : dmChartFunction Q (k * x) = dmChartFunction Q k * dmChartFunction Q x := by
    simp only [he, map_mul]
  rw [hx, hm, Ω'.2.d_mul, hk, smul_zero, add_zero]

end HodgeAtoms.Stack
