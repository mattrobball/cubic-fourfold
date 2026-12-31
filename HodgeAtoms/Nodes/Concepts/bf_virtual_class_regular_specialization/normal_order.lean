module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normalized_norm
import TauCeti.RingTheory.OrderOfVanishing

public section

open AlgebraicGeometry CategoryTheory Order

namespace HodgeAtoms.Stack

/-- A regular parameter has nonzero order upstairs precisely over the
vanishing locus downstairs, with no unramifiedness hypothesis. -/
theorem regularSpecialization_normalOrder {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [IsLocallyNoetherian X]
    (p : X ⟶ Y) [IsDominant p] (x : X) (hx : coheight x = 1)
    (f : Y.functionFieldˣ) (a : Y.presheaf.stalk (p x))
    (ha : algebraMap _ Y.functionField a = f.val) :
    X.ord (p.functionFieldMap f.val) x = 0 ↔ IsUnit a := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hn : p.functionFieldMap f.val ≠ 0 := (Units.map p.functionFieldMap.hom.toMonoidHom f).ne_zero
  have he : IsUnit a ↔ Scheme.ordHom x hx (p.functionFieldMap f.val) = 1 := by
    rw [← isUnit_map_iff (p.stalkMap x).hom, ← ha, p.functionFieldMap_algebraMap_stalk]
    exact TauCeti.Ring.isUnit_iff_ordFrac_one
  rw [he, Scheme.ord_eq_unzero_ordHom hx hn]
  have h := (map_ne_zero (Scheme.ordHom x hx)).mpr hn
  change WithZero.unzero h = 1 ↔ _
  rw [← WithZero.coe_inj, WithZero.coe_unzero, WithZero.coe_one]

end HodgeAtoms.Stack
