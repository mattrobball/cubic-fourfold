module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_groupoids

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

namespace Stack

/-- Two genus-zero `n`-marked maps over `T` to `Y` that have isomorphic total spaces of their
source curves over `T`, compatibly with the markings and with the maps to `Y ×_S T`, are
isomorphic in the marked-map groupoid, with underlying total-space isomorphism the given one. -/
theorem markedMapIso_of_totalIso {S Y T : Scheme.{0}} {sY : Y ⟶ S} {s : T ⟶ S}
    {n : ℕ} (x y : MarkedMapObject sY s n)
    (e : x.of.obj.curve.total ≅ y.of.obj.curve.total)
    (hπ : e.hom ≫ y.of.obj.curve.toBase = x.of.obj.curve.toBase)
    (hm : ∀ i, x.of.obj.curve.marking i ≫ e.hom = y.of.obj.curve.marking i)
    (hf : e.hom ≫ y.of.obj.map ≫ pullback.fst sY s = x.of.obj.map ≫ pullback.fst sY s) :
    ∃ i : x ≅ y, i.hom.iso.hom.hom.curve.hom = e.hom := by
  let c : x.of.obj.curve ≅ y.of.obj.curve := PointedPrestableFamily.isoMk e hπ hm
  have hc : c.hom.hom = e.hom := PointedPrestableFamily.isoMk_hom_hom e hπ hm
  have hh : c.hom.hom ≫ y.of.obj.map = x.of.obj.map := by
    apply pullback.hom_ext
    · rw [Category.assoc, hc]
      exact hf
    · rw [Category.assoc, y.of.obj.w, x.of.obj.w, hc]
      exact hπ
  let p := PrestableMap.isoMk c hh
  let q : x.of ≅ y.of := ObjectProperty.isoMk _ p
  refine ⟨Core.isoMk q, ?_⟩
  rw [Core.isoMk_hom_iso]
  have hq : q.hom.hom = p.hom := by
    change (ObjectProperty.isoMk _ p).hom.hom = p.hom
    rw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom]
  have hp : p.hom.curve = c.hom := PrestableMap.isoMk_hom_curve c hh
  rw [hq, hp]
  exact hc

end Stack

end HodgeAtoms
