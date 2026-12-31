module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.stack_flf_chart_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
import all HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.stack_flf_chart_realization

/-!
# Unfolding lemma for `chartTestArrow`
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

universe u

theorem chartTestArrow_def {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (src : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object)) :
    ∃ elemArr :
      Functor.elementsMk src.object.V.obj (op src.U)
          (src.chart.inv.hom.app (op src.U) (𝟙 src.U)) ⟶
        (NatTrans.mapElements (sliceMap T.object).hom).obj
          (Functor.elementsMk T.object.V.obj (op T.U)
            (T.chart.inv.hom.app (op T.U) (𝟙 T.U))),
      elemArr.hom = (schemeChartToBase T (ofPresheafHom src.chart.hom.hom)).op ∧
      chartTestArrow hY src T =
        etaleSiteHomToCoGroth (sliceChartArrow hY src.object T.object)
          (Functor.elementsMk T.object.V.obj (op T.U)
            (T.chart.inv.hom.app (op T.U) (𝟙 T.U))) ≫
        etaleElemHomToCoGroth src.object elemArr :=
  ⟨_, rfl, rfl⟩

end HodgeAtoms.Stack
