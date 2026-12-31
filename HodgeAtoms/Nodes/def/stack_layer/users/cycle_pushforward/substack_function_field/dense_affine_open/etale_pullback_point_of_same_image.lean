module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A representable map has a fiber product point over any two points with the same image. -/
@[blueprint "etale_pullback_point_of_same_image"]
theorem etalePullbackPoint_of_sameImage {F : SchemePresheaf.{u}} {W : Scheme.{u}}
    (a : yoneda.obj W ⟶ F)
    (ha : MorphismProperty.presheaf (fun {_ _} _ => True) a)
    {u v : W}
    (huv : Points.map a (schemePoint W u) = Points.map a (schemePoint W v)) :
    ∃ r : ha.rep.pullback a, ha.rep.fst' a r = u ∧ ha.rep.snd a r = v := by
  let xy : Spec (W.residueField u) ⟶ W := W.fromSpecResidueField u
  let xz : Spec (W.residueField v) ⟶ W := W.fromSpecResidueField v
  obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff (X := F)
    (a := ⟨Spec (W.residueField u),
      ⟨W.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩, a.app _ xy⟩)
    (b := ⟨Spec (W.residueField v),
      ⟨W.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩, a.app _ xz⟩)).1
      (by simpa only [schemePoint_eq, Points.map_mk, xy, xz] using huv)
  have hEq : a.app (op L) (i ≫ xy) = a.app (op L) (k ≫ xz) := by
    calc a.app (op L) (i ≫ xy)
        = a.app (op L) ((yoneda.obj W).map i.op xy) := by simp
      _ = F.map i.op (a.app _ xy) := by
          simpa using (a.naturality_apply i.op xy)
      _ = F.map k.op (a.app _ xz) := he
      _ = a.app (op L) ((yoneda.obj W).map k.op xz) := by
          simpa using (a.naturality_apply k.op xz).symm
      _ = a.app (op L) (k ≫ xz) := by simp
  have hnat : yoneda.map (i ≫ xy) ≫ a = yoneda.map (k ≫ xz) ≫ a := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
    exact hEq
  let ℓ : L ⟶ ha.rep.pullback a := ha.rep.lift' (i ≫ xy) (k ≫ xz) hnat
  let pt : L := Classical.choice (isSpecOfField_subsingleton hL).2
  refine ⟨ℓ pt, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply ℓ (ha.rep.fst' a),
      ha.rep.lift'_fst (i ≫ xy) (k ≫ xz) hnat, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply u (i pt)
  · rw [← Scheme.Hom.comp_apply ℓ (ha.rep.snd a),
      ha.rep.lift'_snd (i ≫ xy) (k ≫ xz) hnat, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply v (k pt)

end HodgeAtoms.Stack
