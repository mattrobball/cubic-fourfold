module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.postcomp_slice_basic

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open AlgebraicTopology AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- In a category, if the two vertical sides of a square are heterogeneously equal to identity
morphisms (on possibly different identities) and the two horizontal sides are heterogeneously
equal, then the square commutes. -/
theorem comp_eq_of_heq_id_square {C : Type u} [Category C] {A₁ A₂ B₁ B₂ T₁ T₂ : C}
    (f : A₁ ⟶ A₂) (g : A₂ ⟶ B₂) (h : A₁ ⟶ B₁) (k : B₁ ⟶ B₂)
    (eA₂ : A₂ = T₂) (eB₂ : B₂ = T₂) (eA₁ : A₁ = T₁) (eB₁ : B₁ = T₁)
    (hg : HEq g (𝟙 T₂)) (hh : HEq h (𝟙 T₁)) (hfk : HEq f k) :
    f ≫ g = h ≫ k := by
  subst eA₂
  subst eB₂
  subst eA₁
  subst eB₁
  cases hg
  cases hh
  cases hfk
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Naturality of the component isomorphism `markedMapPostcompNatObj` in the marked-map
morphism at its source slice object. -/
theorem markedMapPostcompNatObj_naturality
    {Y Y' : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (sY' : Y' ⟶ Spec (.of ℂ))
    (e : Y ≅ Y') (he : e.hom ≫ sY' = sY) (n : ℕ)
    {A B : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : A ⟶ B)
    {η₁ η₂ : (markedMapSlicePseudofunctor sY n).obj A} (φ : η₁ ⟶ η₂) :
    ((markedMapPull sY n f.as.unop ⋙
        markedMapPostcompApp sY sY' e he n B.as.unop).map φ) ≫
      (markedMapPostcompNatObj sY sY' e he n f η₂).hom =
    (markedMapPostcompNatObj sY sY' e he n f η₁).hom ≫
      ((markedMapPostcompApp sY sY' e he n A.as.unop ⋙
        markedMapPull sY' n f.as.unop).map φ) := by
  have hpull : ∀ {C₁ C₂ C₁' C₂' T S : Scheme.{0}}
      (p₁ : C₁ ⟶ S) (p₂ : C₂ ⟶ S) (p₁' : C₁' ⟶ S) (p₂' : C₂' ⟶ S)
      (a : T ⟶ S) (u : C₁ ⟶ C₂) (u' : C₁' ⟶ C₂')
      (w : u ≫ p₂ = p₁) (w' : u' ≫ p₂' = p₁')
      (h1 : C₁ = C₁') (h2 : C₂ = C₂')
      (hp1 : HEq p₁ p₁') (hp2 : HEq p₂ p₂') (hu : HEq u u'),
      HEq
        (Limits.pullback.map p₁ a p₂ a u (𝟙 T) (𝟙 S)
          (by rw [Category.comp_id, w]) (by simp))
        (Limits.pullback.map p₁' a p₂' a u' (𝟙 T) (𝟙 S)
          (by rw [Category.comp_id, w']) (by simp)) := by
    intro C₁ C₂ C₁' C₂' T S p₁ p₂ p₁' p₂' a u u' w w' h1 h2 hp1 hp2 hu
    subst h1
    subst h2
    cases hp1
    cases hp2
    cases hu
    exact HEq.rfl
  have heq_toBase : ∀ {P Q : PointedPrestableFamily A.as.unop.left n} (h : Q = P),
      HEq P.toBase Q.toBase := by
    intro P Q h
    cases h
    exact HEq.rfl
  have hFcurve : ∀ η : MarkedMapObject sY A.as.unop.hom n,
      (((markedMapPull sY n f.as.unop ⋙
        markedMapPostcompApp sY sY' e he n B.as.unop).obj η).of.obj.curve) =
        η.of.obj.curve.pullback f.as.unop.left := by
    intro η
    rw [Functor.comp_obj]
    refine (markedMapPostcompApp_obj_curve sY sY' e he n B.as.unop
      ((markedMapPull sY n f.as.unop).obj η)).trans ?_
    refine (congrArg TauCeti.AlgebraicGeometry.PrestableMap.curve
      (markedMapPull_obj_of_obj sY n f.as.unop η)).trans ?_
    rw [TauCeti.AlgebraicGeometry.PrestableMap.postcomp_curve,
      TauCeti.AlgebraicGeometry.PrestableMap.pullback_curve]
  have hGcurve : ∀ η : MarkedMapObject sY A.as.unop.hom n,
      (((markedMapPostcompApp sY sY' e he n A.as.unop ⋙
        markedMapPull sY' n f.as.unop).obj η).of.obj.curve) =
        η.of.obj.curve.pullback f.as.unop.left := by
    intro η
    rw [Functor.comp_obj]
    refine (congrArg TauCeti.AlgebraicGeometry.PrestableMap.curve
      (markedMapPull_obj_of_obj sY' n f.as.unop
        ((markedMapPostcompApp sY sY' e he n A.as.unop).obj η))).trans ?_
    rw [TauCeti.AlgebraicGeometry.PrestableMap.postcomp_curve,
      TauCeti.AlgebraicGeometry.PrestableMap.pullback_curve]
    rw [markedMapPostcompApp_obj_curve sY sY' e he n A.as.unop η]
  have hL : HEq
      (((markedMapPull sY n f.as.unop ⋙
        markedMapPostcompApp sY sY' e he n B.as.unop).map φ).iso.hom.hom.curve.hom)
      (Limits.pullback.map η₁.of.obj.curve.toBase f.as.unop.left
        η₂.of.obj.curve.toBase f.as.unop.left φ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, φ.iso.hom.hom.curve.hom_comp_toBase])
        (by simp)) :=
    (markedMapPostcompApp_map_curve_heq sY sY' e he n B.as.unop
      ((markedMapPull sY n f.as.unop).map φ)).trans
      (heq_of_eq (markedMapPull_map_curve_hom sY n f.as.unop φ))
  have hR2 := markedMapPull_map_curve_hom sY' n f.as.unop
    ((markedMapPostcompApp sY sY' e he n A.as.unop).map φ)
  have hAppA := markedMapPostcompApp_map_curve_heq sY sY' e he n A.as.unop φ
  have hRcurve₁ := markedMapPostcompApp_obj_curve sY sY' e he n A.as.unop η₁
  have hRcurve₂ := markedMapPostcompApp_obj_curve sY sY' e he n A.as.unop η₂
  have hRTotal₁ : HEq
      (Limits.pullback.map η₁.of.obj.curve.toBase f.as.unop.left
        η₂.of.obj.curve.toBase f.as.unop.left φ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, φ.iso.hom.hom.curve.hom_comp_toBase])
        (by simp))
      (Limits.pullback.map
        ((markedMapPostcompApp sY sY' e he n A.as.unop).obj η₁).of.obj.curve.toBase
        f.as.unop.left
        ((markedMapPostcompApp sY sY' e he n A.as.unop).obj η₂).of.obj.curve.toBase
        f.as.unop.left
        ((markedMapPostcompApp sY sY' e he n A.as.unop).map φ).iso.hom.hom.curve.hom
        (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id,
          ((markedMapPostcompApp sY sY' e he n A.as.unop).map φ).iso.hom.hom.curve.hom_comp_toBase])
        (by simp)) :=
    hpull η₁.of.obj.curve.toBase η₂.of.obj.curve.toBase
      ((markedMapPostcompApp sY sY' e he n A.as.unop).obj η₁).of.obj.curve.toBase
      ((markedMapPostcompApp sY sY' e he n A.as.unop).obj η₂).of.obj.curve.toBase
      f.as.unop.left φ.iso.hom.hom.curve.hom
      ((markedMapPostcompApp sY sY' e he n A.as.unop).map φ).iso.hom.hom.curve.hom
      (by rw [φ.iso.hom.hom.curve.hom_comp_toBase])
      (by rw [((markedMapPostcompApp sY sY' e he n A.as.unop).map φ).iso.hom.hom.curve.hom_comp_toBase])
      (congrArg PointedPrestableFamily.total hRcurve₁).symm
      (congrArg PointedPrestableFamily.total hRcurve₂).symm
      (heq_toBase hRcurve₁)
      (heq_toBase hRcurve₂)
      hAppA.symm
  have hR : HEq
      (((markedMapPostcompApp sY sY' e he n A.as.unop ⋙
        markedMapPull sY' n f.as.unop).map φ).iso.hom.hom.curve.hom)
      (Limits.pullback.map η₁.of.obj.curve.toBase f.as.unop.left
        η₂.of.obj.curve.toBase f.as.unop.left φ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, φ.iso.hom.hom.curve.hom_comp_toBase])
        (by simp)) :=
    (HEq.rfl : HEq
      (((markedMapPostcompApp sY sY' e he n A.as.unop ⋙
        markedMapPull sY' n f.as.unop).map φ).iso.hom.hom.curve.hom)
      (((markedMapPull sY' n f.as.unop).map
        ((markedMapPostcompApp sY sY' e he n A.as.unop).map φ)).iso.hom.hom.curve.hom)).trans
      ((heq_of_eq hR2).trans hRTotal₁.symm)
  have hfk : HEq
      (((markedMapPull sY n f.as.unop ⋙
        markedMapPostcompApp sY sY' e he n B.as.unop).map φ).iso.hom.hom.curve.hom)
      (((markedMapPostcompApp sY sY' e he n A.as.unop ⋙
        markedMapPull sY' n f.as.unop).map φ).iso.hom.hom.curve.hom) :=
    hL.trans hR.symm
  have eF₂ := congrArg PointedPrestableFamily.total (hFcurve η₂)
  have eG₂ := congrArg PointedPrestableFamily.total (hGcurve η₂)
  have eF₁ := congrArg PointedPrestableFamily.total (hFcurve η₁)
  have eG₁ := congrArg PointedPrestableFamily.total (hGcurve η₁)
  have hN₂ := markedMapPostcompNatObj_hom_curve_heq sY sY' e he n f η₂
  have hN₁ := markedMapPostcompNatObj_hom_curve_heq sY sY' e he n f η₁
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom,
    ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
    PointedPrestableFamily.comp_hom]
  exact comp_eq_of_heq_id_square
    (((markedMapPull sY n f.as.unop ⋙
      markedMapPostcompApp sY sY' e he n B.as.unop).map φ).iso.hom.hom.curve.hom)
    (((markedMapPostcompNatObj sY sY' e he n f η₂).hom).iso.hom.hom.curve.hom)
    (((markedMapPostcompNatObj sY sY' e he n f η₁).hom).iso.hom.hom.curve.hom)
    (((markedMapPostcompApp sY sY' e he n A.as.unop ⋙
      markedMapPull sY' n f.as.unop).map φ).iso.hom.hom.curve.hom)
    eF₂ eG₂ eF₁ eG₁ hN₂ hN₁ hfk

end HodgeAtoms
