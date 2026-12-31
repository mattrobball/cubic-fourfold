module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_data
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.dualPullbackIsoOfIso.api
import TauCeti.CategoryTheory.Monoidal.Closed.Unit
import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public noncomputable section
open CategoryTheory MonoidalCategory MonoidalClosed Functor.LaxMonoidal AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

universe u
/-- Evaluation against a section is uncurrying followed on the tensor input by the section and the inverse left unitor. -/
theorem verticalUnitEvaluation {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    {A X : C} (s : 𝟙_ C ⟶ A) (d : X ⟶ (ihom A).obj (𝟙_ C)) :
    d ≫ (pre s).app (𝟙_ C) ≫ (unitIsoSelf (X := 𝟙_ C)).hom =
      (λ_ X).inv ≫ s ▷ X ≫ uncurry d := by
  rw [← Category.assoc, unitIsoSelf_hom, ← Category.assoc, leftUnitor_inv_naturality,
    Category.assoc, ← uncurry_eq, uncurry_pre_app]

/-- A strong monoidal functor transports evaluation at a section via the dual comparison and the unit isomorphism. -/
theorem verticalPullEvaluation {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] {A : C} (s : 𝟙_ C ⟶ A) :
    F.map ((pre s).app (𝟙_ C) ≫ (unitIsoSelf (X := 𝟙_ C)).hom) ≫ Functor.OplaxMonoidal.η F =
      ((F.ihomComparison A).app (𝟙_ C) ≫ (ihom (F.obj A)).map (Functor.OplaxMonoidal.η F)) ≫
        (pre (ε F ≫ F.map s)).app (𝟙_ D) ≫ (unitIsoSelf (X := 𝟙_ D)).hom := by
  have he : (pre s).app (𝟙_ C) ≫ (unitIsoSelf (X := 𝟙_ C)).hom =
      (λ_ _).inv ≫ s ▷ _ ≫ (ihom.ev A).app (𝟙_ C) := by
    rw [unitIsoSelf_hom, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
      ← uncurry_eq, uncurry_pre]
  rw [he, verticalUnitEvaluation, uncurry_eq,
    Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev, comp_whiskerRight,
    Category.assoc]
  dsimp only [Functor.comp_obj]
  rw [μ_natural_left_assoc F s, F.map_comp, F.map_comp,
    Functor.Monoidal.map_leftUnitor_inv]
  simp only [Category.assoc]

/-- Transporting a section through an identification and an isomorphism cancels their contravariant actions on the dual. -/
theorem verticalTransportEvaluation {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    {A B D : C} (h : B = A) (p : B ⟶ D) (q : D ⟶ B) (hp : p ≫ q = 𝟙 _)
    (s : 𝟙_ C ⟶ A) :
    (pre s).app (𝟙_ C) =
      eqToHom (congrArg (fun M : C => (ihom M).obj (𝟙_ C)) h.symm) ≫
        (pre q).app (𝟙_ C) ≫ (pre (s ≫ eqToHom h.symm ≫ p)).app (𝟙_ C) := by
  subst B
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
  apply uncurry_injective
  rw [uncurry_pre, uncurry_pre_app, uncurry_pre, ← Category.assoc, ← comp_whiskerRight,
    Category.assoc, hp, Category.comp_id]

theorem verticalEvaluation_baseChange {T T' : Scheme.{u}} (f : T' ⟶ T)
    (V : FiniteLocallyFreeSheaf T) (V' : FiniteLocallyFreeSheaf T')
    (e : (FiniteLocallyFreeSheaf.pullback f).obj V ≅ V')
    (s : Γ(V.obj, ⊤)) (s' : Γ(V'.obj, ⊤))
    (hs : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f V).symm ≫ e.hom.hom).app ⊤
      (Scheme.Hom.pullbackSections f V.obj ⊤ s) = s') :
    (Scheme.Modules.pullback f).map (verticalEvaluation V s) ≫ (Scheme.Modules.pullbackObjUnitIso f).hom =
      (dualPullbackIsoOfIso f V V' e).hom ≫ verticalEvaluation V' s' := by
  let F := Scheme.Modules.pullback f
  let u := (Scheme.Modules.unitHomEquivTop V.obj).symm s
  let h := FiniteLocallyFreeSheaf.pullback_obj_obj f V
  let p := eqToHom h.symm ≫ e.hom.hom
  have hp : e.hom.hom ≫ e.inv.hom = 𝟙 _ := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, e.hom_inv_id]
    rfl
  have hu : (Scheme.Modules.unitHomEquivTop V'.obj).symm s' = (ε F ≫ F.map u) ≫ p := by
    apply (Scheme.Modules.unitHomEquivTop V'.obj).symm_apply_eq.mpr
    refine hs.symm.trans ?_
    have hc := Scheme.Modules.unitHomEquivTop_comp (F.obj V.obj) (ε F ≫ F.map u) p
    refine Eq.trans ?_ hc.symm
    unfold F u
    erw [Scheme.Modules.pullback_ε, ← Scheme.Modules.unitHomEquivTop_symm_pullbackSections,
      Equiv.apply_symm_apply]
  unfold verticalEvaluation
  rw [hu, dualPullbackIsoOfIso_hom, FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom]
  have hF := verticalPullEvaluation F u
  rw [show Functor.OplaxMonoidal.η F = _ from Scheme.Modules.pullback_η f,
      verticalTransportEvaluation h e.hom.hom e.inv.hom hp (ε F ≫ F.map u)] at hF
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hF ⊢
  exact hF

end HodgeAtoms.Stack
