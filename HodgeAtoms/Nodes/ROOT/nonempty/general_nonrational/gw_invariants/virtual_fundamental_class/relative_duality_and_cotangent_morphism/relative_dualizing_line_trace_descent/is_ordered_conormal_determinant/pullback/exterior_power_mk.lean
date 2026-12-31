module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_wedge_sections

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The exterior-power pullback comparison sends the pullback of a wedge to the wedge of
pulled-back sections, and then composing with the composition iso of pullbacks does the same. -/
theorem exteriorPowerMk_pullback
    {Y Y' C : Scheme.{u}} (g : Y' ⟶ Y) (k : Y ⟶ C) (c : ℕ)
    (E : C.Modules) (s : Fin c → ((pullback k).obj E).val.obj (op ⊤)) :
    let N := (pullback k).obj E
    let N' := (pullback (g ≫ k)).obj E
    let α := (pullbackComp g k).app E
    let s' : Fin c → N'.val.obj (op ⊤) := fun t =>
      α.hom.app ⊤ (g.preimage_top ▸ g.pullbackSections N ⊤ (s t))
    N'.exteriorPowerMk (R := Y'.sheaf) (op ⊤) s' =
      ((SheafOfModules.exteriorPower Y'.sheaf c).map α.hom).val.app (op ⊤)
        (((pullbackExteriorPowerComparison g c).app N).val.app (op ⊤)
          (g.preimage_top ▸ g.pullbackSections
            ((SheafOfModules.exteriorPower Y.sheaf c).obj N) ⊤
            (N.exteriorPowerMk (R := Y.sheaf) (op ⊤) s))) := by
  dsimp only
  have h := HodgeAtoms.pullbackExteriorPowerComparison_app_pullbackSectionsLE_mk
    g ((pullback k).obj E) c ⊤ ⊤ g.preimage_top.ge s
  simp only [Scheme.Hom.pullbackSectionsLE_top,
    Scheme.Modules.exteriorPowerSections_mk] at h
  have h' := congrArg
    (fun x : (((SheafOfModules.exteriorPower Y'.sheaf c).obj
      ((pullback k ⋙ pullback g).obj E)).val.obj (op ⊤)) =>
      (((SheafOfModules.exteriorPower Y'.sheaf c).map
        ((pullbackComp g k).app E).hom).val.app (op ⊤)) x) h
  have hm := SheafOfModules.exteriorPower_map_val_app_mk (R := Y'.sheaf) c
    ((pullbackComp g k).app E).hom (op ⊤)
    (fun j => g.pullbackSections ((pullback k).obj E) ⊤ (s j))
  exact (h'.trans hm).symm

end HodgeAtoms
