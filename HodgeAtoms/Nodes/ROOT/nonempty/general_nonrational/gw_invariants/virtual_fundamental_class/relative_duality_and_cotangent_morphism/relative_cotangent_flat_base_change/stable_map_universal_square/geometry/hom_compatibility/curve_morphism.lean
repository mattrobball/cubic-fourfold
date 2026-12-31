module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.map_on_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
  (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)

/-- The total space of the curve of a marked map `u` is the total space of the family which the
small model of the forgetful morphism attaches to `u`, compatibly with morphisms. -/
theorem exists_total_iso_forgetful {s : LocallyDiscrete (Over S)ᵒᵖ}
    (u : P.fullsubcategory.obj s) :
    ∃ e : yoneda.obj u.obj.of.obj.curve.total ≅ (MarkedCurveSections.familyOf
        (T := s.as.unop.left) ((p₀.app s).toFunctor.obj u)).space.left.obj,
      e.inv = (((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom).1.left.hom ∧
      e.hom ≫ (MarkedCurveSections.familyOf (T := s.as.unop.left)
        ((p₀.app s).toFunctor.obj u)).space.hom.hom = yoneda.map u.obj.of.obj.curve.toBase ∧
      ∀ i, yoneda.map (u.obj.of.obj.curve.marking i) ≫ e.hom =
        ((MarkedCurveSections.familyOf (T := s.as.unop.left)
          ((p₀.app s).toFunctor.obj u)).marking i).hom := by
  let ψ := ((mp.hom.as.app s).toNatTrans.app u).hom.iso
  exact ⟨{ hom := ψ.inv.1.left.hom
           inv := ψ.hom.1.left.hom
           hom_inv_id := congrArg (fun r => r.1.left.hom) ψ.inv_hom_id
           inv_hom_id := congrArg (fun r => r.1.left.hom) ψ.hom_inv_id }, rfl,
    congrArg (·.hom) (Over.w ψ.inv.1), fun i => congrArg (·.hom) (ψ.inv.2 i)⟩

/-- A marked map is the map which it carries on its own family. -/
theorem isMapOnFamily_smallCurveMap {s : LocallyDiscrete (Over S)ᵒᵖ}
    (u : P.fullsubcategory.obj s) :
    IsMapOnFamily (sY := sY) u.obj (show MarkedCurveSections.Family n s.as.unop.left from
      (p₀.app s).toFunctor.obj u) (smallCurveMap P p₀ mp u) := by
  obtain ⟨e, he, h1, h2⟩ := exists_total_iso_forgetful P p₀ mp u
  refine (isMapOnFamily_iff _ _ _).2 ⟨e, h1, h2, ?_⟩
  rw [smallCurveMap_def, ← he]
  exact e.hom_inv_id_assoc _

/-- If a marked map `u` is the map `κ` on the family `A`, then some morphism from `A` to the family
of `u` carries the map of `u` to `κ`. -/
theorem exists_hom_of_isMapOnFamily {s : LocallyDiscrete (Over S)ᵒᵖ}
    (u : P.fullsubcategory.obj s) (A : MarkedCurveSections.Family n s.as.unop.left)
    (κ : (MarkedCurveSections.familyOf A).space.left.obj ⟶ yoneda.obj Y)
    (h : IsMapOnFamily (sY := sY) u.obj A κ) :
    ∃ m : A ⟶ (show MarkedCurveSections.Family n s.as.unop.left from
        (p₀.app s).toFunctor.obj u),
      (MarkedCurveSections.familyHom m).left.hom ≫ smallCurveMap P p₀ mp u = κ := by
  obtain ⟨e, h1, h2, h3⟩ := (isMapOnFamily_iff _ _ _).1 h
  obtain ⟨e', h1', h2', h3'⟩ := (isMapOnFamily_iff _ _ _).1
    (isMapOnFamily_smallCurveMap P p₀ mp u)
  obtain ⟨m, hm⟩ := exists_familyHom_of_total_iso (e.symm ≪≫ e')
    ((Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) h1').trans
      ((Iso.inv_comp_eq e).2 h1.symm)))
    (fun i => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e'.hom)
      ((Iso.comp_inv_eq e).2 (h2 i).symm)).trans (h2' i)))
  refine ⟨m, (congrArg (· ≫ smallCurveMap P p₀ mp u) hm).trans ?_⟩
  exact (Category.assoc _ _ _).trans ((congrArg (e.inv ≫ ·) h3').trans
    ((Iso.inv_comp_eq e).2 h3.symm))

/-- Two morphisms from a family `A` to the families of two marked maps which induce the same map to
`Y` on `A` differ by a morphism of marked maps. -/
theorem exists_map_of_smallCurveMap_eq {s : LocallyDiscrete (Over S)ᵒᵖ}
    (u u' : P.fullsubcategory.obj s) (A : MarkedCurveSections.Family n s.as.unop.left)
    (m : A ⟶ (show MarkedCurveSections.Family n s.as.unop.left from (p₀.app s).toFunctor.obj u))
    (m' : A ⟶ (show MarkedCurveSections.Family n s.as.unop.left from
      (p₀.app s).toFunctor.obj u'))
    (h : (MarkedCurveSections.familyHom m).left.hom ≫ smallCurveMap P p₀ mp u =
      (MarkedCurveSections.familyHom m').left.hom ≫ smallCurveMap P p₀ mp u') :
    ∃ α : u ⟶ u', m ≫ (p₀.app s).toFunctor.map α = m' := by
  obtain ⟨e, he, h1, h2⟩ := exists_total_iso_forgetful P p₀ mp u
  obtain ⟨e', he', h1', h2'⟩ := exists_total_iso_forgetful P p₀ mp u'
  obtain ⟨φ, hφ, hb, hm⟩ := exists_total_iso_of_familyHom m
  obtain ⟨φ', hφ', hb', hm'⟩ := exists_total_iso_of_familyHom m'
  rw [smallCurveMap_def, smallCurveMap_def, ← he, ← he', ← hφ, ← hφ'] at h
  let χ : yoneda.obj u.obj.of.obj.curve.total ≅ yoneda.obj u'.obj.of.obj.curve.total :=
    (e ≪≫ φ.symm) ≪≫ (φ' ≪≫ e'.symm)
  have a1 : (e ≪≫ φ.symm).hom ≫ (MarkedCurveSections.familyOf A).space.hom.hom =
      yoneda.map u.obj.of.obj.curve.toBase :=
    (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) ((Iso.inv_comp_eq φ).2 hb.symm)).trans h1)
  have a2 : (φ' ≪≫ e'.symm).hom ≫ yoneda.map u'.obj.of.obj.curve.toBase =
      (MarkedCurveSections.familyOf A).space.hom.hom :=
    (Category.assoc _ _ _).trans ((congrArg (φ'.hom ≫ ·)
      ((Iso.inv_comp_eq e').2 h1'.symm)).trans hb')
  have a3 : ∀ i, yoneda.map (u.obj.of.obj.curve.marking i) ≫ (e ≪≫ φ.symm).hom =
      ((MarkedCurveSections.familyOf A).marking i).hom := fun i =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.inv) (h2 i)).trans
      ((Iso.comp_inv_eq φ).2 (hm i).symm))
  have a4 : ∀ i, ((MarkedCurveSections.familyOf A).marking i).hom ≫ (φ' ≪≫ e'.symm).hom =
      yoneda.map (u'.obj.of.obj.curve.marking i) := fun i =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e'.inv) (hm' i)).trans
      ((Iso.comp_inv_eq e').2 (h2' i).symm))
  have a5 : (φ' ≪≫ e'.symm).hom ≫
      yoneda.map (u'.obj.of.obj.map ≫ pullback.fst sY s.as.unop.hom) =
      (φ ≪≫ e.symm).hom ≫ yoneda.map (u.obj.of.obj.map ≫ pullback.fst sY s.as.unop.hom) :=
    (Category.assoc _ _ _).trans (h.symm.trans (Category.assoc _ _ _).symm)
  obtain ⟨α, hα⟩ := exists_markedMap_hom_of_total_iso (sY := sY) u.obj u'.obj χ
    ((Category.assoc _ _ _).trans ((congrArg ((e ≪≫ φ.symm).hom ≫ ·) a2).trans a1))
    (fun i => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (φ' ≪≫ e'.symm).hom) (a3 i)).trans (a4 i)))
    ((Category.assoc _ _ _).trans ((congrArg ((e ≪≫ φ.symm).hom ≫ ·) a5).trans
      ((φ ≪≫ e.symm).symm.hom_inv_id_assoc _)))
  refine ⟨ObjectProperty.homMk α, familyHom_injective _ _ ?_⟩
  have h4 := (mp.hom.as.app s).toNatTrans.naturality
    (ULift.up (ObjectProperty.homMk α : u ⟶ u'))
  have h5 : (MarkedCurveSections.familyHom (T := s.as.unop.left)
        ((p₀.app s).toFunctor.map (ObjectProperty.homMk α : u ⟶ u'))).left.hom ≫ e'.inv =
      e.inv ≫ yoneda.map α.iso.hom.hom.curve.hom := by
    rw [he, he']
    exact congrArg (fun φ => φ.hom.iso.hom.1.left.hom) h4
  have h6 : (MarkedCurveSections.familyHom (T := s.as.unop.left)
        ((p₀.app s).toFunctor.map (ObjectProperty.homMk α : u ⟶ u'))).left.hom =
      φ.inv ≫ φ'.hom := by
    refine (cancel_mono e'.inv).1 (h5.trans ((congrArg (e.inv ≫ ·) hα).trans ?_))
    simp only [χ, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  refine (familyHom_comp_left_hom (T := s.as.unop.left) m _).trans ?_
  rw [h6, ← hφ, ← hφ']
  exact φ.hom_inv_id_assoc _

variable {T : Scheme.{0}} (X : MarkedCurveSections.Family n T)

/-- Two marked maps with the same map on the pullback of a family differ by a morphism of marked
maps. -/
theorem exists_map_of_testCurveMap_eq {s : LocallyDiscrete (Over S)ᵒᵖ} (a : s.as.unop.left ⟶ T)
    (u u' : P.fullsubcategory.obj s)
    (m : ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X ⟶ (p₀.app s).toFunctor.obj u)
    (m' : ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X ⟶
      (p₀.app s).toFunctor.obj u')
    (h : testCurveMap P p₀ mp X a u m = testCurveMap P p₀ mp X a u' m') :
    ∃ α : u ⟶ u', m ≫ (p₀.app s).toFunctor.map α = m' := by
  rw [testCurveMap_def, testCurveMap_def] at h
  exact exists_map_of_smallCurveMap_eq P p₀ mp u u' _ m m'
    ((cancel_epi (pullbackSymmetry (yoneda.map a)
      (MarkedCurveSections.familyOf X).space.hom.hom).hom).1 h)

/-- If a marked map is a given map `τ` on the pullback of a family, then `τ` is the map attached to
some morphism from the restricted family to the family of the marked map. -/
theorem exists_testCurveMap_eq {s : LocallyDiscrete (Over S)ᵒᵖ} (a : s.as.unop.left ⟶ T)
    (u : P.fullsubcategory.obj s)
    (τ : pullback (yoneda.map a) (MarkedCurveSections.familyOf X).space.hom.hom ⟶ yoneda.obj Y)
    (h : IsMapOnFamily (sY := sY) u.obj (show MarkedCurveSections.Family n s.as.unop.left from
        ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj X)
      ((pullbackSymmetry (yoneda.map a)
        (MarkedCurveSections.familyOf X).space.hom.hom).inv ≫ τ)) :
    ∃ m, testCurveMap P p₀ mp X a u m = τ := by
  obtain ⟨m, hm⟩ := exists_hom_of_isMapOnFamily P p₀ mp u _ _ h
  refine ⟨m, (testCurveMap_def P p₀ mp X a u m).trans ?_⟩
  exact (congrArg (_ ≫ ·) hm).trans (Iso.hom_inv_id_assoc _ τ)

end HodgeAtoms.Stack
