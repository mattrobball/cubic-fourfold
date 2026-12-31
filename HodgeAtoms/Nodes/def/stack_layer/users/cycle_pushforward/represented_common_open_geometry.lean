module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map

/-! # A common represented open of two dense represented opens

On the category of all schemes (any universe `u`, no base): two schemes mapping by representable
open immersions with dense image into isomorphic presheaves of sets meet in a represented pullback
whose projections are open immersions with dense range. -/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

theorem isSpecOfField_subsingleton {S : Scheme.{u}} (hS : IsSpecOfField S) :
    Subsingleton S ∧ Nonempty S := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hS
  let _ := hK.toField
  let e : S ≅ Spec (CommRingCat.of K) := e
  refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
  rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
    Subsingleton.elim (e.hom a) (e.hom b)]

private theorem pointsRel_trans {X : SchemePresheaf.{u}} {a b c : FieldPoint X}
    (h1 : ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
      X.map i.op a.x = X.map j.op b.x)
    (h2 : ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ b.S) (j : L ⟶ c.S),
      X.map i.op b.x = X.map j.op c.x) :
    ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ c.S),
      X.map i.op a.x = X.map j.op c.x := by
  obtain ⟨L1, hL1, i1, j1, e1⟩ := h1
  obtain ⟨L2, hL2, i2, j2, e2⟩ := h2
  let pt1 : L1 := Classical.choice (isSpecOfField_subsingleton hL1).2
  let pt2 : L2 := Classical.choice (isSpecOfField_subsingleton hL2).2
  have hpt : j1 pt1 = i2 pt2 :=
    @Subsingleton.elim _ (isSpecOfField_subsingleton b.isSpecOfField).1 _ _
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
  let P := Limits.pullback j1 i2
  let t : Spec (P.residueField z) ⟶ L1 := P.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
  let s : Spec (P.residueField z) ⟶ L2 := P.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
  have hcomp : t ≫ j1 = s ≫ i2 := by
    simp [t, s, Category.assoc, Limits.pullback.condition]
  refine ⟨Spec (P.residueField z), ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    t ≫ i1, s ≫ j2, ?_⟩
  calc X.map (t ≫ i1).op a.x
      = X.map t.op (X.map i1.op a.x) := by simp [op_comp, Functor.map_comp]
    _ = X.map t.op (X.map j1.op b.x) := by rw [e1]
    _ = X.map (t ≫ j1).op b.x := by simp [op_comp, Functor.map_comp]
    _ = X.map (s ≫ i2).op b.x := by rw [hcomp]
    _ = X.map s.op (X.map i2.op b.x) := by simp [op_comp, Functor.map_comp]
    _ = X.map s.op (X.map j2.op c.x) := by rw [e2]
    _ = X.map (s ≫ j2).op c.x := by simp [op_comp, Functor.map_comp]

/-- Two field-valued points have the same class in `|X|` exactly when they agree on a common
spectrum of a field. -/
theorem points_mk_eq_iff {X : SchemePresheaf.{u}} {a b : FieldPoint X} :
    (Points.mk a : Points X) = Points.mk b ↔
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        X.map i.op a.x = X.map j.op b.x := by
  have hEq : Equivalence (fun a b : FieldPoint X =>
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        X.map i.op a.x = X.map j.op b.x) :=
    { refl := fun a => ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, rfl⟩
      symm := fun {a b} h => by
        obtain ⟨L, hL, i, j, e⟩ := h
        exact ⟨L, hL, j, i, e.symm⟩
      trans := fun h1 h2 => pointsRel_trans h1 h2 }
  constructor
  · intro h
    exact hEq.eqvGen_iff.mp (Points.eqvGen_of_mk_eq h)
  · intro h
    exact Points.sound h

/-- Along a chart, the points of `M` coming from `f` are the image of the represented pullback. -/
theorem chartPreimage_eq_sndRange {M : SchemePresheaf.{u}} {V U : Scheme.{u}}
    (f : yoneda.obj V ⟶ M) (hf : Functor.relativelyRepresentable yoneda f)
    (u : yoneda.obj U ⟶ M) :
    (fun y : U => Points.map u (schemePoint U y)) ⁻¹' Set.range (Points.map f) =
      Set.range (hf.snd u) := by
  ext y
  constructor
  · intro hy
    obtain ⟨q, hq⟩ := hy
    revert hq
    refine Points.ind ?_ q
    intro a hq
    let xy : Spec (U.residueField y) ⟶ U := U.fromSpecResidueField y
    obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff (X := M) (a := ⟨a.S, a.isSpecOfField, f.app _ a.x⟩)
      (b := ⟨Spec (U.residueField y), ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        u.app _ xy⟩)).1 (by simpa only [schemePoint_eq, Points.map_mk, xy] using hq)
    have hEq : f.app (op L) (i ≫ a.x) = u.app (op L) (k ≫ xy) := by
      calc f.app (op L) (i ≫ a.x)
          = f.app (op L) ((yoneda.obj V).map i.op a.x) := by simp
        _ = M.map i.op (f.app (op a.S) a.x) := by
            simpa using (f.naturality_apply i.op a.x)
        _ = M.map k.op (u.app _ xy) := he
        _ = u.app (op L) ((yoneda.obj U).map k.op xy) := by
            simpa using (u.naturality_apply k.op xy).symm
        _ = u.app (op L) (k ≫ xy) := by simp
    have hnat : yoneda.map (i ≫ a.x) ≫ f = yoneda.map (k ≫ xy) ≫ u := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact hEq
    let ℓ : L ⟶ hf.pullback u := hf.lift' (i ≫ a.x) (k ≫ xy) hnat
    let pt : L := Classical.choice (isSpecOfField_subsingleton hL).2
    refine ⟨ℓ pt, ?_⟩
    rw [← Scheme.Hom.comp_apply ℓ (hf.snd u), hf.lift'_snd (i ≫ a.x) (k ≫ xy) hnat,
      Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply y (k pt)
  · intro hy
    obtain ⟨z, rfl⟩ := hy
    refine ⟨Points.map (yoneda.map (hf.fst' u)) (schemePoint (hf.pullback u) z), ?_⟩
    have hw : yoneda.map (hf.fst' u) ≫ f = yoneda.map (hf.snd u) ≫ u := by
      simpa [hf.map_fst' u] using hf.w u
    rw [← pointsMap_comp, hw, pointsMap_comp, schemePoint_map]

/-- The image of a representable open immersion is open in the space of points. -/
theorem presheafOpen_range_isOpen {M : SchemePresheaf.{u}} {V : Scheme.{u}}
    (f : yoneda.obj V ⟶ M) (hf : (@IsOpenImmersion).presheaf f) :
    IsOpen (Set.range (Points.map f)) := by
  rw [isOpen_iSup_iff]
  intro U
  rw [isOpen_iSup_iff]
  intro u
  rw [isOpen_coinduced, chartPreimage_eq_sndRange f hf.rep u]
  have hopen : IsOpenImmersion (hf.rep.snd u) := hf.property_snd u
  exact hopen.isOpen_range

theorem pointsMap_continuous {X Y : SchemePresheaf.{u}} (φ : X ⟶ Y) :
    Continuous (Points.map φ) := by
  refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
  rw [continuous_coinduced_dom]
  rw [show (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
      fun y => Points.map (u ≫ φ) (schemePoint U y) from
      funext fun y => (pointsMap_comp u φ _).symm]
  exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)

theorem pointsMap_isHomeomorph {X Y : SchemePresheaf.{u}} (φ : X ⟶ Y) [IsIso φ] :
    IsHomeomorph (Points.map φ) :=
  (Homeomorph.mk ⟨Points.map φ, Points.map (inv φ),
    (fun x => by rw [← pointsMap_comp, IsIso.hom_inv_id, pointsMap_id]),
    (fun x => by rw [← pointsMap_comp, IsIso.inv_hom_id, pointsMap_id])⟩
    (pointsMap_continuous φ) (pointsMap_continuous (inv φ))).isHomeomorph






end HodgeAtoms.Stack
