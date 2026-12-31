module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.curve_map
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.hom_ext
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- An isomorphism of total spaces over the base which carries markings to markings comes from a
morphism of marked families. -/
theorem exists_familyHom_of_total_iso {n : ℕ} {W : Scheme.{0}} {A B : MarkedCurveSections.Family n W}
    (φ : (MarkedCurveSections.familyOf A).space.left.obj ≅
      (MarkedCurveSections.familyOf B).space.left.obj)
    (hφ : φ.hom ≫ (MarkedCurveSections.familyOf B).space.hom.hom =
      (MarkedCurveSections.familyOf A).space.hom.hom)
    (hm : ∀ i, ((MarkedCurveSections.familyOf A).marking i).hom ≫ φ.hom =
      ((MarkedCurveSections.familyOf B).marking i).hom) :
    ∃ m : A ⟶ B, (MarkedCurveSections.familyHom m).left.hom = φ.hom := by
  let E := ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op W⟩)
  let ψ : MarkedCurveSections.familyOf A ≅ MarkedCurveSections.familyOf B :=
    { hom := MarkedCurveFamily.homMk φ.hom hφ hm
      inv := MarkedCurveFamily.homMk φ.inv ((Iso.inv_comp_eq φ).2 hφ.symm)
        (fun i => (Iso.comp_inv_eq φ).2 (hm i).symm)
      hom_inv_id := MarkedCurveFamily.hom_ext φ.hom_inv_id
      inv_hom_id := MarkedCurveFamily.hom_ext φ.inv_hom_id }
  let χ : E.obj A ⟶ E.obj B := ObjectProperty.homMk (Core.isoMk ψ).hom
  exact ⟨(ShrinkHoms.functor _).map χ, congrArg (fun r => r.hom.iso.hom.1.left.hom)
    (Equiv.symm_apply_apply (equivShrink _) χ)⟩

/-- A morphism of marked families is determined by its map on total spaces. -/
theorem familyHom_injective {n : ℕ} {W : Scheme.{0}} {A B : MarkedCurveSections.Family n W}
    (m m' : A ⟶ B) (h : (MarkedCurveSections.familyHom m).left.hom =
      (MarkedCurveSections.familyHom m').left.hom) : m = m' :=
  (equivShrink _).symm.injective (ObjectProperty.hom_ext _ (Core.hom_ext
    (MarkedCurveFamily.hom_ext h)))

/-- The map on total spaces of a morphism of marked families is an isomorphism over the base and
carries markings to markings. -/
theorem exists_total_iso_of_familyHom {n : ℕ} {W : Scheme.{0}} {A B : MarkedCurveSections.Family n W}
    (m : A ⟶ B) : ∃ φ : (MarkedCurveSections.familyOf A).space.left.obj ≅
        (MarkedCurveSections.familyOf B).space.left.obj,
      φ.hom = (MarkedCurveSections.familyHom m).left.hom ∧
      φ.hom ≫ (MarkedCurveSections.familyOf B).space.hom.hom =
        (MarkedCurveSections.familyOf A).space.hom.hom ∧
      ∀ i, ((MarkedCurveSections.familyOf A).marking i).hom ≫ φ.hom =
        ((MarkedCurveSections.familyOf B).marking i).hom := by
  let ψ : MarkedCurveSections.familyOf A ≅ MarkedCurveSections.familyOf B :=
    ((ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op W⟩)).map m).hom.iso
  exact ⟨{ hom := ψ.hom.1.left.hom
           inv := ψ.inv.1.left.hom
           hom_inv_id := congrArg (fun r => r.1.left.hom) ψ.hom_inv_id
           inv_hom_id := congrArg (fun r => r.1.left.hom) ψ.inv_hom_id }, rfl,
    congrArg (·.hom) (Over.w ψ.hom.1), fun i => congrArg (·.hom) (ψ.hom.2 i)⟩

variable {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}

/-- The marked map `ξ` is, through an isomorphism of marked curves over the base, the map `κ` on
the total space of the marked family `A`. -/
def IsMapOnFamily {s : LocallyDiscrete (Over S)ᵒᵖ} (ξ : (markedMapSlicePseudofunctor sY n).obj s)
    (A : MarkedCurveSections.Family n s.as.unop.left)
    (κ : (MarkedCurveSections.familyOf A).space.left.obj ⟶ yoneda.obj Y) : Prop :=
  ∃ e : yoneda.obj ξ.of.obj.curve.total ≅ (MarkedCurveSections.familyOf A).space.left.obj,
    e.hom ≫ (MarkedCurveSections.familyOf A).space.hom.hom = yoneda.map ξ.of.obj.curve.toBase ∧
    (∀ i, yoneda.map (ξ.of.obj.curve.marking i) ≫ e.hom =
      ((MarkedCurveSections.familyOf A).marking i).hom) ∧
    e.hom ≫ κ = yoneda.map (ξ.of.obj.map ≫ pullback.fst sY s.as.unop.hom)

theorem isMapOnFamily_iff {s : LocallyDiscrete (Over S)ᵒᵖ}
    (ξ : (markedMapSlicePseudofunctor sY n).obj s)
    (A : MarkedCurveSections.Family n s.as.unop.left)
    (κ : (MarkedCurveSections.familyOf A).space.left.obj ⟶ yoneda.obj Y) :
    IsMapOnFamily ξ A κ ↔
      ∃ e : yoneda.obj ξ.of.obj.curve.total ≅ (MarkedCurveSections.familyOf A).space.left.obj,
        e.hom ≫ (MarkedCurveSections.familyOf A).space.hom.hom =
          yoneda.map ξ.of.obj.curve.toBase ∧
        (∀ i, yoneda.map (ξ.of.obj.curve.marking i) ≫ e.hom =
          ((MarkedCurveSections.familyOf A).marking i).hom) ∧
        e.hom ≫ κ = yoneda.map (ξ.of.obj.map ≫ pullback.fst sY s.as.unop.hom) := by
  unfold IsMapOnFamily
  exact Iff.rfl

/-- The description of a marked map as a map on a family is transported along morphisms of
families. -/
theorem IsMapOnFamily.comp_familyHom {s : LocallyDiscrete (Over S)ᵒᵖ}
    {ξ : (markedMapSlicePseudofunctor sY n).obj s}
    {A B : MarkedCurveSections.Family n s.as.unop.left}
    {κ : (MarkedCurveSections.familyOf B).space.left.obj ⟶ yoneda.obj Y}
    (h : IsMapOnFamily ξ B κ) (m : A ⟶ B) :
    IsMapOnFamily ξ A ((MarkedCurveSections.familyHom m).left.hom ≫ κ) := by
  rw [isMapOnFamily_iff] at h ⊢
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨φ, hφ, hb, hm⟩ := exists_total_iso_of_familyHom m
  refine ⟨e ≪≫ φ.symm, ?_, fun i => ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·)
      ((Iso.inv_comp_eq φ).2 hb.symm)).trans h1)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.inv) (h2 i)).trans
      ((Iso.comp_inv_eq φ).2 (hm i).symm))
  · rw [← hφ]
    exact (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·)
      (φ.inv_hom_id_assoc κ)).trans h3)

/-- An isomorphism of the total spaces of the curves of two marked maps which respects the base, the
markings and the maps comes from a morphism of marked maps. -/
theorem exists_markedMap_hom_of_total_iso {s : LocallyDiscrete (Over S)ᵒᵖ}
    (ξ ξ' : (markedMapSlicePseudofunctor sY n).obj s)
    (φ : yoneda.obj ξ.of.obj.curve.total ≅ yoneda.obj ξ'.of.obj.curve.total)
    (hb : φ.hom ≫ yoneda.map ξ'.of.obj.curve.toBase = yoneda.map ξ.of.obj.curve.toBase)
    (hm : ∀ i, yoneda.map (ξ.of.obj.curve.marking i) ≫ φ.hom =
      yoneda.map (ξ'.of.obj.curve.marking i))
    (hκ : φ.hom ≫ yoneda.map (ξ'.of.obj.map ≫ pullback.fst sY s.as.unop.hom) =
      yoneda.map (ξ.of.obj.map ≫ pullback.fst sY s.as.unop.hom)) :
    ∃ α : ξ ⟶ ξ', yoneda.map α.iso.hom.hom.curve.hom = φ.hom := by
  let g : ξ.of.obj.curve.total ≅ ξ'.of.obj.curve.total := yoneda.preimageIso φ
  have hg : yoneda.map g.hom = φ.hom := yoneda.map_preimage _
  have g1 : g.hom ≫ ξ'.of.obj.curve.toBase = ξ.of.obj.curve.toBase := yoneda.map_injective
    ((yoneda.map_comp _ _).trans ((congrArg (· ≫ _) hg).trans hb))
  have g2 : ∀ i, ξ.of.obj.curve.marking i ≫ g.hom = ξ'.of.obj.curve.marking i := fun i =>
    yoneda.map_injective ((yoneda.map_comp _ _).trans ((congrArg (_ ≫ ·) hg).trans (hm i)))
  have g3 : g.hom ≫ ξ'.of.obj.map ≫ pullback.fst sY s.as.unop.hom =
      ξ.of.obj.map ≫ pullback.fst sY s.as.unop.hom := yoneda.map_injective
    ((yoneda.map_comp _ _).trans ((congrArg (· ≫ _) hg).trans hκ))
  have g4 : g.hom ≫ ξ'.of.obj.map = ξ.of.obj.map := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans g3
    · exact (Category.assoc _ _ _).trans ((congrArg (g.hom ≫ ·) ξ'.of.obj.w).trans
        (g1.trans ξ.of.obj.w.symm))
  let c : ξ.of.obj.curve ≅ ξ'.of.obj.curve := PointedPrestableFamily.isoMk g g1 g2
  have hc : c.hom.hom = g.hom := PointedPrestableFamily.isoMk_hom_hom g g1 g2
  have g5 : c.hom.hom ≫ ξ'.of.obj.map = ξ.of.obj.map :=
    (congrArg (· ≫ ξ'.of.obj.map) hc).trans g4
  let α : ξ ≅ ξ' := Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk c g5))
  have hα : α.hom.iso.hom.hom.curve = c.hom := PrestableMap.isoMk_hom_curve c g5
  exact ⟨α.hom, (congrArg yoneda.map ((congrArg
    (fun r : ξ.of.obj.curve ⟶ ξ'.of.obj.curve => r.hom) hα).trans hc)).trans hg⟩

/-- Two marked maps which are the same map on the same family are isomorphic. -/
theorem IsMapOnFamily.nonempty_iso {s : LocallyDiscrete (Over S)ᵒᵖ}
    {ξ ξ' : (markedMapSlicePseudofunctor sY n).obj s}
    {A : MarkedCurveSections.Family n s.as.unop.left}
    {κ : (MarkedCurveSections.familyOf A).space.left.obj ⟶ yoneda.obj Y}
    (h : IsMapOnFamily ξ A κ) (h' : IsMapOnFamily ξ' A κ) : Nonempty (ξ ⟶ ξ') := by
  rw [isMapOnFamily_iff] at h h'
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨e', h1', h2', h3'⟩ := h'
  obtain ⟨α, -⟩ := exists_markedMap_hom_of_total_iso ξ ξ' (e ≪≫ e'.symm)
    ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·)
      ((Iso.inv_comp_eq e').2 h1'.symm)).trans h1))
    (fun i => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e'.inv) (h2 i)).trans
      ((Iso.comp_inv_eq e').2 (h2' i).symm)))
    ((Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·)
      ((Iso.inv_comp_eq e').2 h3'.symm)).trans h3))
  exact ⟨α⟩

/-- Every map to `Y` over `S` on the total space of a marked family whose total space is a scheme
is given by a marked map. -/
theorem exists_isMapOnFamily {s : LocallyDiscrete (Over S)ᵒᵖ}
    (A : MarkedCurveSections.Family n s.as.unop.left)
    (κ : (MarkedCurveSections.familyOf A).space.left.obj ⟶ yoneda.obj Y)
    (hκ : κ ≫ yoneda.map sY =
      (MarkedCurveSections.familyOf A).space.hom.hom ≫ yoneda.map s.as.unop.hom)
    (C : PointedPrestableFamily s.as.unop.left n)
    (e : yoneda.obj C.total ≅ (MarkedCurveSections.familyOf A).space.left.obj)
    (h1 : e.hom ≫ (MarkedCurveSections.familyOf A).space.hom.hom = yoneda.map C.toBase)
    (h2 : ∀ i, yoneda.map (C.marking i) ≫ e.hom =
      ((MarkedCurveSections.familyOf A).marking i).hom) :
    ∃ ξ : (markedMapSlicePseudofunctor sY n).obj s, IsMapOnFamily ξ A κ := by
  let k : C.total ⟶ Y := yoneda.preimage (e.hom ≫ κ)
  have hk : yoneda.map k = e.hom ≫ κ := yoneda.map_preimage _
  have hk1 : k ≫ sY = C.toBase ≫ s.as.unop.hom := by
    apply yoneda.map_injective
    refine (yoneda.map_comp _ _).trans ((congrArg (· ≫ yoneda.map sY) hk).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (e.hom ≫ ·) hκ).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
      (yoneda.map_comp _ _).symm)
  let F : PrestableMap (pullback.snd sY s.as.unop.hom) n :=
    { curve := C
      map := pullback.lift k C.toBase hk1
      w := pullback.lift_snd _ _ _ }
  have hid : ∀ {Z W : Scheme.{0}ᵒᵖ ⥤ Type} (f : Z ⟶ W) (g : W ⟶ W), g = 𝟙 _ →
      IsIso (pullback.fst f g) := by
    rintro Z W f _ rfl
    infer_instance
  let j : pullback (MarkedCurveSections.familyOf A).space.hom.hom (yoneda.map (𝟙 s.as.unop.left)) ≅
      (MarkedCurveSections.familyOf A).space.left.obj :=
    @asIso _ _ _ _ (pullback.fst _ _) (hid _ _ (yoneda.map_id _))
  have hj : j.hom = pullback.fst _ _ := rfl
  have hgenus : GenusZero C.toBase := by
    refine ((ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
      ⟨op s.as.unop.left⟩)).obj A).property s.as.unop.left (𝟙 _) inferInstance C (j ≪≫ e.symm) ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (j.hom ≫ ·)
        ((Iso.inv_comp_eq e).2 h1.symm)).trans ?_)
      exact (pullback.condition (f := (MarkedCurveSections.familyOf A).space.hom.hom)
        (g := yoneda.map (𝟙 s.as.unop.left))).trans ((congrArg (_ ≫ ·) (yoneda.map_id _)).trans
          (Category.comp_id _))
    · intro i
      have h3 : (j ≪≫ e.symm).inv ≫ pullback.fst _ _ = e.hom := by
        rw [← hj]
        simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      refine (congrArg (yoneda.map (C.marking i) ≫ ·) h3).trans ((h2 i).trans ?_)
      exact ((congrArg (· ≫ _) (yoneda.map_id _)).trans (Category.id_comp _)).symm
  let ξ : MarkedMapObject sY s.as.unop.hom n := ⟨⟨F, hgenus⟩⟩
  refine ⟨ξ, (isMapOnFamily_iff (s := s) ξ A κ).2 ⟨e, h1, h2, ?_⟩⟩
  exact hk.symm.trans (congrArg yoneda.map (pullback.lift_fst _ _ _).symm)

/-- The map of the restriction of a marked map along `f`, followed by the projection to the
target. -/
theorem markedMap_restrict_fst {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    (ξ : (markedMapSlicePseudofunctor sY n).obj s) :
    (((markedMapSlicePseudofunctor sY n).map f).toFunctor.obj ξ).of.obj.map ≫
        pullback.fst sY s'.as.unop.hom =
      pullback.fst ξ.of.obj.curve.toBase f.as.unop.left ≫
        ξ.of.obj.map ≫ pullback.fst sY s.as.unop.hom := by
  have h : (((markedMapSlicePseudofunctor sY n).map f).toFunctor.obj ξ).of.obj.map =
      ((ξ.of.obj.pullback f.as.unop.left).postcomp
        (pullback.map (pullback.snd sY s.as.unop.hom) f.as.unop.left sY s'.as.unop.hom
          (pullback.fst sY s.as.unop.hom) (𝟙 _) s.as.unop.hom
          (by simp [pullback.condition]) (by simp))
        (by simp)).map := rfl
  refine (congrArg (· ≫ pullback.fst sY s'.as.unop.hom) h).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((ξ.of.obj.pullback f.as.unop.left).map ≫ ·)
    (pullback.lift_fst _ _ _)).trans ?_
  exact PrestableMap.pullback_map_fst_assoc _ _ _

/-- The description of a marked map as a map on a family is compatible with base change. -/
theorem IsMapOnFamily.restrict {s s' : LocallyDiscrete (Over S)ᵒᵖ} (f : s ⟶ s')
    {ξ : (markedMapSlicePseudofunctor sY n).obj s}
    {A : MarkedCurveSections.Family n s.as.unop.left}
    {κ : (MarkedCurveSections.familyOf A).space.left.obj ⟶ yoneda.obj Y}
    (h : IsMapOnFamily ξ A κ) (B : MarkedCurveSections.Family n s'.as.unop.left)
    (D : (MarkedCurveSections.familyOf B).space.left.obj ⟶
      (MarkedCurveSections.familyOf A).space.left.obj)
    (hD : IsPullback D (MarkedCurveSections.familyOf B).space.hom.hom
      (MarkedCurveSections.familyOf A).space.hom.hom (yoneda.map f.as.unop.left))
    (hDm : ∀ i, ((MarkedCurveSections.familyOf B).marking i).hom ≫ D =
      yoneda.map f.as.unop.left ≫ ((MarkedCurveSections.familyOf A).marking i).hom) :
    IsMapOnFamily (((markedMapSlicePseudofunctor sY n).map f).toFunctor.obj ξ) B (D ≫ κ) := by
  rw [isMapOnFamily_iff] at h ⊢
  obtain ⟨e, h1, h2, h3⟩ := h
  let q := ξ.of.obj.curve.toBase
  let b := f.as.unop.left
  have hC : IsPullback (yoneda.map (pullback.fst q b) ≫ e.hom) (yoneda.map (pullback.snd q b))
      (MarkedCurveSections.familyOf A).space.hom.hom (yoneda.map b) :=
    IsPullback.of_iso ((IsPullback.of_hasPullback q b).map yoneda) (Iso.refl _) e (Iso.refl _)
      (Iso.refl _) (Category.id_comp _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans h1.symm) ((Category.comp_id _).trans (Category.id_comp _).symm)
  let j : yoneda.obj (pullback q b) ≅ (MarkedCurveSections.familyOf B).space.left.obj :=
    hC.isoIsPullback _ _ hD
  have j1 : j.hom ≫ D = yoneda.map (pullback.fst q b) ≫ e.hom := hC.isoIsPullback_hom_fst _ _ hD
  have j2 : j.hom ≫ (MarkedCurveSections.familyOf B).space.hom.hom =
      yoneda.map (pullback.snd q b) := hC.isoIsPullback_hom_snd _ _ hD
  refine ⟨j, j2, fun i => ?_, ?_⟩
  · have m1 : (ξ.of.obj.curve.pullback b).marking i ≫ pullback.fst q b =
        b ≫ ξ.of.obj.curve.marking i := PointedPrestableFamily.pullback_marking_fst _ _ _
    have m2 : (ξ.of.obj.curve.pullback b).marking i ≫ pullback.snd q b = 𝟙 _ :=
      PointedPrestableFamily.pullback_marking_snd _ _ _
    apply hD.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) j1).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) ((yoneda.map_comp _ _).symm.trans
        ((congrArg yoneda.map m1).trans (yoneda.map_comp _ _)))).trans ?_)
      exact (Category.assoc _ _ _).trans ((congrArg (yoneda.map b ≫ ·) (h2 i)).trans (hDm i).symm)
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) j2).trans ?_)
      refine (yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map m2).trans ?_)
      exact (yoneda.map_id _).trans
        (congrArg (·.hom) ((MarkedCurveSections.familyOf B).marking_comp_hom i)).symm
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ κ) j1).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h3).trans ?_)
    exact (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map (markedMap_restrict_fst f ξ).symm)

end HodgeAtoms.Stack
