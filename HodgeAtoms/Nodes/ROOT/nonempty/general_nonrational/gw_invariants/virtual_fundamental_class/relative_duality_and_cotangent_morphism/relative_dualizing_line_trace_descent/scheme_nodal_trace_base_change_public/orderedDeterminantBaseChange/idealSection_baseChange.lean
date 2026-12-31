module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
import Mathlib.Tactic.CategoryTheory.Slice

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- In a commuting square of schemes with horizontal maps a and a′ and vertical maps j and h, let K and K′ be modules on the targets with maps d and d′ to the unit. Assume a comparison from the pullback of K to K′ respects those maps and the restriction of d′ along a′ is monic. If the images of two sections on the charts under d and d′ correspond under pullback along j, the second section is the transport of the first through the square. -/
theorem idealSection_baseChange
    {P P' X X' : Scheme.{u}} (a : X ⟶ P) (a' : X' ⟶ P') (j : X' ⟶ X) (h : P' ⟶ P)
    (w : a' ≫ h = j ≫ a) {K : P.Modules} {K' : P'.Modules}
    (d : K ⟶ 𝟙_ P.Modules) (d' : K' ⟶ 𝟙_ P'.Modules)
    (f : (pullback h).obj K ⟶ K')
    (hf : f ≫ d' = (pullback h).map d ≫ (pullbackObjUnitIso h).hom)
    (hm : Mono ((pullback a').map d' ≫ (pullbackObjUnitIso a').hom))
    (x : 𝟙_ X.Modules ⟶ (pullback a).obj K) (x' : 𝟙_ X'.Modules ⟶ (pullback a').obj K')
    (hx : (pullback j).map (x ≫ (pullback a).map d ≫ (pullbackObjUnitIso a).hom) ≫
        (pullbackObjUnitIso j).hom = (pullbackObjUnitIso j).hom ≫
          x' ≫ (pullback a').map d' ≫ (pullbackObjUnitIso a').hom) :
    x' = ((pullbackObjUnitIso j).inv ≫ (pullback j).map x ≫ (pullbackComp j a).hom.app K) ≫
      (pullbackCongr w.symm).hom.app K ≫ (pullbackComp a' h).inv.app K ≫ (pullback a').map f := by
  have hxL : x' ≫ (pullback a').map d' ≫ (pullbackObjUnitIso a').hom =
      (pullbackObjUnitIso j).inv ≫
        (pullback j).map (x ≫ (pullback a).map d ≫ (pullbackObjUnitIso a).hom) ≫
        (pullbackObjUnitIso j).hom := by
    calc
      x' ≫ (pullback a').map d' ≫ (pullbackObjUnitIso a').hom
          = 𝟙 _ ≫ (x' ≫ (pullback a').map d' ≫ (pullbackObjUnitIso a').hom) :=
            (Category.id_comp _).symm
      _ = ((pullbackObjUnitIso j).inv ≫ (pullbackObjUnitIso j).hom) ≫
            (x' ≫ (pullback a').map d' ≫ (pullbackObjUnitIso a').hom) := by
            rw [Iso.inv_hom_id]
      _ = (pullbackObjUnitIso j).inv ≫
            ((pullbackObjUnitIso j).hom ≫
              (x' ≫ (pullback a').map d' ≫ (pullbackObjUnitIso a').hom)) :=
            Category.assoc _ _ _
      _ = (pullbackObjUnitIso j).inv ≫
            ((pullback j).map
                (x ≫ (pullback a).map d ≫ (pullbackObjUnitIso a).hom) ≫
              (pullbackObjUnitIso j).hom) := by
            rw [hx]
      _ = (pullbackObjUnitIso j).inv ≫
            (pullback j).map
                (x ≫ (pullback a).map d ≫ (pullbackObjUnitIso a).hom) ≫
            (pullbackObjUnitIso j).hom :=
            (Category.assoc _ _ _).symm
  apply (cancel_mono ((pullback a').map d' ≫ (pullbackObjUnitIso a').hom)).mp
  rw [hxL]
  simp only [Category.assoc]
  slice_rhs 6 7 => rw [← (pullback a').map_comp f d']
  slice_rhs 6 6 => rw [hf]
  slice_rhs 6 6 => rw [(pullback a').map_comp ((pullback h).map d)
    (pullbackObjUnitIso h).hom]
  slice_rhs 5 6 => rw [show (pullback a').map ((pullback h).map d) =
    (pullback h ⋙ pullback a').map d from rfl, ← (pullbackComp a' h).inv.naturality d]
  slice_rhs 6 8 => rw [Scheme.Modules.pullbackObjUnitIso_comp a' h]
  slice_rhs 4 5 => rw [← (pullbackCongr w.symm).hom.naturality d]
  slice_rhs 5 6 => rw [Scheme.Modules.pullbackObjUnitIso_congr w.symm]
  slice_rhs 3 4 => rw [← (pullbackComp j a).hom.naturality d]
  rw [← Scheme.Modules.pullbackObjUnitIso_comp j a]
  slice_rhs 4 5 => rw [Iso.hom_inv_id_app (pullbackComp j a) (𝟙_ P.Modules)]
  slice_rhs 4 5 => rw [Category.id_comp]
  rw [show (pullback a ⋙ pullback j).map d = (pullback j).map ((pullback a).map d) from rfl]
  slice_rhs 3 4 => rw [← (pullback j).map_comp ((pullback a).map d)
    (pullbackObjUnitIso a).hom]
  slice_rhs 2 3 => rw [← (pullback j).map_comp x
    ((pullback a).map d ≫ (pullbackObjUnitIso a).hom)]

end HodgeAtoms
