module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.weight_line_frame.dual
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public section
open AlgebraicGeometry CategoryTheory Scheme.Modules MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
variable {A B C D : Scheme.{0}} {x : A ⟶ B} {y : A ⟶ C}
    {M M' : B.Modules} {N N' : C.Modules}

/-- A frame may be transported along isomorphisms before or after evaluation. -/
theorem pointedFrameValue_transport (e : (pullback x).obj M ≅ (pullback y).obj N)
    (i : M' ≅ M) (j : N ≅ N') (u : D ⟶ A) {b : D ⟶ B} {c : D ⟶ C}
    (hb : u ≫ x = b) (hc : u ≫ y = c) :
    (pointedFrameValue ((pullback x).mapIso i ≪≫ e ≪≫ (pullback y).mapIso j) u hb hc).hom =
      (pullback b).map i.hom ≫ (pointedFrameValue e u hb hc).hom ≫ (pullback c).map j.hom := by
  rw [← cancel_epi ((pullbackComp u x ≪≫ pullbackCongr hb).app M').hom,
    pointedFrameValue_hom]
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp,
    Category.assoc]
  let k := pullbackComp u x ≪≫ pullbackCongr hb
  let l := pullbackComp u y ≪≫ pullbackCongr hc
  rw [Iso.app_hom, Iso.app_hom, ← k.hom.naturality_assoc i.hom,
    ← Category.assoc (k.hom.app M)]
  have h := pointedFrameValue_hom e u hb hc
  rw [Iso.app_hom, Iso.app_hom] at h
  rw [h, Category.assoc, ← l.hom.naturality j.hom]
  rfl

/-- The canonical frame of the unit sheaf evaluates to the canonical frame. -/
theorem pointedFrameValue_unit (u : D ⟶ A) {b : D ⟶ B} {c : D ⟶ C}
    (hb : u ≫ x = b) (hc : u ≫ y = c) :
    (pointedFrameValue (pullbackObjUnitIso x ≪≫ (pullbackObjUnitIso y).symm) u hb hc).hom =
      (pullbackObjUnitIso b).hom ≫ (pullbackObjUnitIso c).inv := by
  subst b c
  rw [← cancel_epi ((pullbackComp u x ≪≫ pullbackCongr rfl).app (𝟙_ B.Modules)).hom,
    pointedFrameValue_hom, ← cancel_mono (pullbackObjUnitIso (u ≫ y)).hom]
  simp only [pullbackCongr, eqToIso_refl, Iso.trans_hom, Iso.app_hom, Iso.refl_hom,
    Category.comp_id, Category.assoc, Iso.inv_hom_id]
  rw [← pullbackObjUnitIso_comp, ← pullbackObjUnitIso_comp]
  simp only [Iso.hom_inv_id_app_assoc, Iso.symm_hom, CategoryTheory.Functor.map_comp,
    Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc (pullback u) (pullbackObjUnitIso y).inv,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Dualizing a line frame reverses its scalar transition. -/
theorem seidelDualFrame (L : InvertibleSheaf B)
    (e : (pullback x).obj L.obj ≅ (pullback y).obj (𝟙_ C.Modules)) :
    ∃ E : (pullback x).obj L.dual.obj ≅ (pullback y).obj (𝟙_ C.Modules),
      ∀ (u v : D ⟶ A) (b : D ⟶ B) (c : D ⟶ C)
        (hu : u ≫ x = b) (hv : v ≫ x = b) (hu' : u ≫ y = c) (hv' : v ≫ y = c)
        (r t : Γ(D, ⊤)), t * r = 1 →
        (pointedFrameValue e v hv hv').hom =
          (pointedFrameValue e u hu hu').hom ≫ globalSectionsSmul _ r →
        (pointedFrameValue E v hv hv').hom =
          (pointedFrameValue E u hu hu').hom ≫ globalSectionsSmul _ t := by
  have hL {Z : Scheme.{0}} (p : Z ⟶ B) : IsIso ((pullback p).ihomComparison L.obj) := by
    let V := (InvertibleSheaf.toFiniteLocallyFree B).obj L
    have h : V.obj = L.obj := by simp [V]
    rw [← h]
    infer_instance
  have := hL x
  have := CategoryTheory.Functor.ihomComparison_unit_isIso (pullback y)
  let m := ((pullback x).ihomComparison L.obj).app (𝟙_ B.Modules) ≫
    (ihom ((pullback x).obj L.obj)).map (pullbackObjUnitIso x).hom
  let n := ((pullback y).ihomComparison (𝟙_ C.Modules)).app (𝟙_ C.Modules) ≫
    (ihom ((pullback y).obj (𝟙_ C.Modules))).map (pullbackObjUnitIso y).hom
  let E := asIso n ≪≫ asIso ((pre e.hom).app (𝟙_ A.Modules)) ≪≫ (asIso m).symm
  have he : E.hom ≫ m = n ≫ (pre e.hom).app (𝟙_ A.Modules) := by
    simp [E]
  let i : L.dual.obj ≅ (ihom L.obj).obj (𝟙_ B.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj L)
  let j := unitIsoSelf (𝟙_ C.Modules)
  refine ⟨(pullback x).mapIso i ≪≫ E.symm ≪≫ (pullback y).mapIso j, ?_⟩
  intro u v b c hu hv hu' hv' r t hrt h
  have := hL b
  have hs := pointedFrameValue_dual_scale e E he u v hu hv hu' hv' r h
  rw [pointedFrameValue_transport, pointedFrameValue_transport, pointedFrameValue_symm,
    pointedFrameValue_symm, Iso.symm_hom, Iso.symm_hom]
  have hi : (pointedFrameValue E v hv' hv).inv =
      (pointedFrameValue E u hu' hu).inv ≫ globalSectionsSmul _ t := by
    rw [← cancel_epi (pointedFrameValue E v hv' hv).hom, Iso.hom_inv_id, hs,
      Category.assoc, globalSectionsSmul_naturality_assoc, Iso.hom_inv_id_assoc,
      ← globalSectionsSmul_mul, hrt, globalSectionsSmul_one]
  rw [hi, Category.assoc, Category.assoc, Category.assoc, globalSectionsSmul_naturality]

end HodgeAtoms
