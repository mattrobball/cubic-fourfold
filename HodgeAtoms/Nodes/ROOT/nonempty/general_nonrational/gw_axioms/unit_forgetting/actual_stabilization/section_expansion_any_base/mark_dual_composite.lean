module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_dual_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_pullback

public section

open CategoryTheory MonoidalClosed AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Pull back the dual section first by a flat restriction to a Cartier chart,
then by a map preserving the Cartier property. -/
theorem idealDualSection_composite {X U T : Scheme.{u}} (a : T ⟶ U) (b : U ⟶ X) [Flat b]
    (I : X.IdealSheafData) [I.sheaf.IsFinitePresentation] (hI : (I.comap b).IsEffectiveCartier)
    (M : T.IdealSheafData) (hM : M.IsEffectiveCartier) (hm : I.comap (a ≫ b) = M) :
    ∃ e : (Scheme.Modules.pullback (a ≫ b)).obj
        ((ihom (C := X.Modules) I.sheaf).obj (Scheme.Modules.unit X)) ≅
      (ihom (C := T.Modules) M.sheaf).obj (Scheme.Modules.unit T),
      (Scheme.Modules.pullback (a ≫ b)).map (idealDualSection I) ≫ e.hom =
        (Scheme.Modules.pullbackComp a b).inv.app (Scheme.Modules.unit X) ≫
          (Scheme.Modules.pullback a).map (Scheme.Modules.pullbackObjUnitIso b).hom ≫
            (Scheme.Modules.pullbackObjUnitIso a).hom ≫ idealDualSection M := by
  rw [Scheme.IdealSheafData.comap_comp] at hm
  subst M
  obtain ⟨e, he⟩ := idealDualSection_pullback_cartier a _ hI hM
  refine ⟨((Scheme.Modules.pullbackComp a b).app _).symm ≪≫
    (Scheme.Modules.pullback a).mapIso (idealDualPullbackIso b I) ≪≫ e, ?_⟩
  have hn := (Scheme.Modules.pullbackComp a b).inv.naturality (idealDualSection I)
  rw [Functor.comp_map] at hn
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
  rw [← Category.assoc, hn, Category.assoc, ← Category.assoc _ _ e.hom, ← Functor.map_comp,
    idealDualSection_pullback, Functor.map_comp, Category.assoc, he]

end HodgeAtoms.Stack
