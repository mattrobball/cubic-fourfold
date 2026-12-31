module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_cotangent_transition.api
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.GlobalSections
public section
open AlgebraicGeometry CategoryTheory Scheme.Modules MonoidalCategory MonoidalClosed
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "dual(" M ", " X ")" => (ihom M).obj (𝟙_ (Scheme.Modules X))
local notation "cmp(" f ", " M ", " _X ", " Y ")" =>
  (((pullback f).ihomComparison M).app (𝟙_ (Scheme.Modules Y)) ≫
    (ihom ((pullback f).obj M)).map (pullbackObjUnitIso f).hom)

/-- A square identifying a frame with the transpose of another frame
continues to commute at a point. -/
theorem pointedFrameValue_dual {A B C D : Scheme.{0}} {x : A ⟶ B} {y : A ⟶ C}
    {M : B.Modules} {N : C.Modules}
    (e : (pullback x).obj M ≅ (pullback y).obj N)
    (E : (pullback y).obj dual(N,C) ≅ (pullback x).obj dual(M,B))
    (he : E.hom ≫ cmp(x,M,A,B) = cmp(y,N,A,C) ≫ (pre e.hom).app (𝟙_ A.Modules))
    (u : D ⟶ A) {b : D ⟶ B} {c : D ⟶ C} (hb : u ≫ x = b) (hc : u ≫ y = c) :
    (pointedFrameValue E u hc hb).hom ≫ cmp(b,M,D,B) =
      cmp(c,N,D,C) ≫ (pre (pointedFrameValue e u hb hc).hom).app (𝟙_ D.Modules) := by
  subst b c
  have h := pointedFrameValue_hom e u rfl rfl
  have H := pointedFrameValue_hom E u rfl rfl
  simp only [pullbackCongr, eqToIso_refl, Iso.trans_hom, Iso.app_hom, Iso.refl_hom,
    Category.comp_id] at h H
  have H' := congrArg (fun z => (pullbackComp u y).inv.app dual(N,C) ≫ z ≫
    (pullbackComp u x).inv.app dual(M,B)) H
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app,
    Functor.comp_obj, Category.comp_id] at H'
  have h' := congrArg (fun z => (pre z).app (𝟙_ D.Modules)) h
  simp only [pre_map, NatTrans.comp_app] at h'
  rw [← cancel_mono ((pre ((pullbackComp u x).hom.app M)).app (𝟙_ D.Modules))]
  simp only [Category.assoc]
  rw [h']
  have hx := Scheme.Hom.pullback_ihomComparison_app_unit_comp u x M
  rw [← hx, ← Scheme.Hom.pullback_ihomComparison_app_unit_comp_assoc u y N,
    ← Category.assoc (pointedFrameValue E u _ _).hom, H']
  simp only [Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, he, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [(pullback u).map_pre_app_comp_ihomComparison_app_assoc e.hom (𝟙_ A.Modules),
    NatTrans.naturality]
  rfl

/-- Transposition transports a scalar difference of frames, with the
direction reversed. -/
theorem pointedFrameValue_dual_scale {A B C D : Scheme.{0}} {x : A ⟶ B} {y : A ⟶ C}
    {M : B.Modules} {N : C.Modules}
    (e : (pullback x).obj M ≅ (pullback y).obj N)
    (E : (pullback y).obj dual(N,C) ≅ (pullback x).obj dual(M,B))
    (he : E.hom ≫ cmp(x,M,A,B) = cmp(y,N,A,C) ≫ (pre e.hom).app (𝟙_ A.Modules))
    (u v : D ⟶ A) {b : D ⟶ B} {c : D ⟶ C} (hu : u ≫ x = b) (hv : v ≫ x = b)
    (hu' : u ≫ y = c) (hv' : v ≫ y = c) (r : Γ(D, ⊤))
    [Mono cmp(b,M,D,B)]
    (h : (pointedFrameValue e v hv hv').hom =
      (pointedFrameValue e u hu hu').hom ≫ globalSectionsSmul _ r) :
    (pointedFrameValue E v hv' hv).hom =
      (pointedFrameValue E u hu' hu).hom ≫ globalSectionsSmul _ r := by
  rw [← cancel_mono cmp(b,M,D,B), Category.assoc, globalSectionsSmul_naturality,
    ← Category.assoc _ cmp(b,M,D,B), pointedFrameValue_dual e E he, pointedFrameValue_dual e E he,
    h, pre_map, NatTrans.comp_app, pre_globalSectionsSmul, ihom_map_globalSectionsSmul,
    globalSectionsSmul_naturality]
  simp only [Category.assoc]

end HodgeAtoms
