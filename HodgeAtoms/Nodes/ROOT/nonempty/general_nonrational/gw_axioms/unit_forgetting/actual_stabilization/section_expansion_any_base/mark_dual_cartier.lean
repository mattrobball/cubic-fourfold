module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.compare_dual

public section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Base change of the canonical section when the divisor remains Cartier. -/
theorem idealDualSection_pullback_cartier {X T : Scheme.{u}} (s : T ⟶ X)
    (I : X.IdealSheafData) (h : I.IsEffectiveCartier) (hs : (I.comap s).IsEffectiveCartier) :
    ∃ e : (Scheme.Modules.pullback s).obj
        ((ihom (C := X.Modules) I.sheaf).obj (Scheme.Modules.unit X)) ≅
      (ihom (C := T.Modules) (I.comap s).sheaf).obj (Scheme.Modules.unit T),
      (Scheme.Modules.pullback s).map (idealDualSection I) ≫ e.hom =
        (Scheme.Modules.pullbackObjUnitIso s).hom ≫ idealDualSection (I.comap s) := by
  have : IsIso (I.pullbackSheafHom s) := I.isIso_pullbackSheafHom s h hs
  have : IsIso ((Scheme.Modules.pullback s).ihomComparison I.sheaf) := by
    rw [← h.toInvertibleSheaf_obj]
    exact FiniteLocallyFreeSheaf.isIso_pullback_ihomComparison
      ((InvertibleSheaf.toFiniteLocallyFree X).obj h.toInvertibleSheaf) s
  let M := (Scheme.Modules.pullback s).obj (Scheme.Modules.unit X)
  have : IsIso ((MonoidalClosed.pre (inv (I.pullbackSheafHom s))).app M) := by
    refine ⟨(MonoidalClosed.pre (I.pullbackSheafHom s)).app M, ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.hom_inv_id,
        MonoidalClosed.pre_id, NatTrans.id_app]
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, IsIso.inv_hom_id,
        MonoidalClosed.pre_id, NatTrans.id_app]
  refine ⟨asIso (((Scheme.Modules.pullback s).ihomComparison I.sheaf).app (Scheme.Modules.unit X))
      ≪≫ asIso ((MonoidalClosed.pre (inv (I.pullbackSheafHom s))).app M)
      ≪≫ asIso ((ihom (I.comap s).sheaf).map (Scheme.Modules.pullbackObjUnitIso s).hom), ?_⟩
  rw [idealDualSection_def, idealDualSection_def]
  have hc := mapDualSection_of_iso (Scheme.Modules.pullback s) I.sheafι (I.comap s).sheafι
    (I.pullbackSheafHom s) (by rw [Scheme.Modules.pullback_η]; exact I.pullbackSheafHom_sheafι s)
  rw [Scheme.Modules.pullback_η] at hc
  exact hc

end HodgeAtoms.Stack
