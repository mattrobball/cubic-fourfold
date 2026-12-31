module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.points_topology
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.def.stack_layer.scheme_point.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A representable étale morphism from a scheme to a presheaf of sets on all schemes induces an
open map from the scheme to the point space of the presheaf. -/
@[blueprint "HodgeAtoms.Stack.etale_points_isOpenMap"]
theorem etale_points_isOpenMap {F : SchemePresheaf.{u}} {W : Scheme.{u}}
    (a : yoneda.obj W ⟶ F) (ha : MorphismProperty.presheaf @Etale a) :
    IsOpenMap (fun y : W => Points.map a (schemePoint W y)) := by
  intro O hO
  rw [isOpen_iSup_iff]
  intro U
  rw [isOpen_iSup_iff]
  intro u
  rw [isOpen_coinduced]
  have hset :
      (fun z : U => Points.map u (schemePoint U z)) ⁻¹'
          ((fun y : W => Points.map a (schemePoint W y)) '' O) =
        ha.rep.snd u '' (ha.rep.fst' u ⁻¹' O) := by
    ext z
    constructor
    · rintro ⟨y, hyO, hyz⟩
      let xy : Spec (W.residueField y) ⟶ W := W.fromSpecResidueField y
      let xz : Spec (U.residueField z) ⟶ U := U.fromSpecResidueField z
      obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff (X := F)
        (a := ⟨Spec (W.residueField y), ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          a.app _ xy⟩)
        (b := ⟨Spec (U.residueField z), ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          u.app _ xz⟩)).1 (by simpa only [schemePoint_eq, Points.map_mk, xy, xz] using hyz)
      have hnat : yoneda.map (i ≫ xy) ≫ a = yoneda.map (k ≫ xz) ≫ u := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
        exact (a.naturality_apply i.op xy).trans (he.trans (u.naturality_apply k.op xz).symm)
      obtain ⟨t⟩ := (isSpecOfField_subsingleton hL).2
      refine ⟨ha.rep.lift' (i ≫ xy) (k ≫ xz) hnat t, ?_, ?_⟩
      · rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, ha.rep.lift'_fst, Scheme.Hom.comp_apply]
        exact (Scheme.fromSpecResidueField_apply y (i t)).symm ▸ hyO
      · rw [← Scheme.Hom.comp_apply, ha.rep.lift'_snd, Scheme.Hom.comp_apply]
        exact Scheme.fromSpecResidueField_apply z (k t)
    · rintro ⟨p, hp, rfl⟩
      refine ⟨ha.rep.fst' u p, hp, ?_⟩
      have hw : yoneda.map (ha.rep.fst' u) ≫ a = yoneda.map (ha.rep.snd u) ≫ u := by
        simpa [ha.rep.map_fst' u] using ha.rep.w u
      have hmap {Y : Scheme.{u}} (v : ha.rep.pullback u ⟶ Y) :
          Points.map (yoneda.map v) (schemePoint _ p) = schemePoint Y (v p) := by
        simp only [schemePoint_eq, Points.map_mk]
        refine Points.sound ⟨Spec ((ha.rep.pullback u).residueField p),
          ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, Spec.map (v.residueFieldMap p), ?_⟩
        simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
          Category.id_comp]
        exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v p).symm
      simp only [← hmap, ← pointsMap_comp, hw]
  rw [hset]
  have : Etale (ha.rep.snd u) := ha.property_snd u
  exact (ha.rep.snd u).isOpenMap _ (hO.preimage (ha.rep.fst' u).continuous)

end HodgeAtoms.Stack
