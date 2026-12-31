module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option synthInstance.maxSize 512 in
/-- The pullback square for the Zariski-etale square is the composite of the inverse
module-pullback composition comparison, the two-morphism comparison of the given
ringed 2-cell, and the module-pullback composition comparison. -/
theorem schemeCurveIndexPullbackSquare_eq {D T : Scheme.{u}} (p : D ⟶ T)
    (a : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp
        (zariskiLiftedRingedToposMorphism.{u, u + 1} p)
        (etaleZariskiRingedToposMorphism D))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T)
        (inducedEtaleRingedToposMorphism (schemeStackMap p)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford D)))) :
    schemeCurveIndexPullbackSquare p a =
      (Sheaf.modulePullbackCompIso.{u + 1}
          (zariskiLiftedRingedToposMorphism.{u, u + 1} p)
          (etaleZariskiRingedToposMorphism D)).symm ≪≫
        Sheaf.modulePullbackTwoIso.{u + 1} a ≪≫
        Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T)
          (inducedEtaleRingedToposMorphism (schemeStackMap p)
            (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford D)) := by
  simp only [schemeCurveIndexPullbackSquare]

end HodgeAtoms.SchemeEtaleZariski
