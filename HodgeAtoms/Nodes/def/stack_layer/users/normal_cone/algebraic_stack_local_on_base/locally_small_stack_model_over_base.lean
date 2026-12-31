module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.locally_small_stack_model_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.locally_small_stack_model_descent
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.points.map

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The base-compatible small model supplied by the universe-shrink step. -/
@[blueprint "locally_small_stack_model_over_base"]
theorem exists_locallySmallModel_overBase
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) {I : Type u} (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (E : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1})
    (hEgrp : ∀ S : Scheme.{u}, IsGroupoid (E.obj ⟨op S⟩))
    (hEstk : E.IsStack Scheme.fppfTopology)
    (π : E ⟶ X.toSchPseudofunctor.comp catULift.{u + 1})
    (A : I → StackInGroupoids.{u}) (hA : ∀ i, IsAlgebraicStack (A i))
    (a : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶ E)
    (b : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶
      (schemeStack (V i)).toSchPseudofunctor.comp catULift.{u + 1})
    (θ : ∀ i, a i ≫ π ≅ b i ≫ liftStrongTrans (v i))
    (hcart : ∀ (i : I) (S : Scheme.{u}),
      (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u + 1} π (liftStrongTrans (v i)) (a i) (b i)
        (θ i) ⟨op S⟩).IsEquivalence)
    (hsmall : ∀ S : Scheme.{u}, LocallySmall.{u} (E.obj ⟨op S⟩)) :
    ∃ (E' : StackInGroupoids.{u}) (π' : StackInGroupoids.Hom E' X)
      (e : Bicategory.Equivalence (E'.toSchPseudofunctor.comp catULift.{u + 1}) E),
      Nonempty (e.hom ≫ π ≅ liftStrongTrans π') := by
  -- The locally small fibres shrink to small fibres.
  haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, LocallySmall.{u} (E.obj b) :=
    fun b => hsmall b.as.unop
  have hgrp : ∀ S : Scheme.{u}, IsGroupoid (ShrinkHoms (E.obj ⟨op S⟩)) := by
    intro S
    haveI := hEgrp S
    refine ⟨?_⟩
    intro X Y f
    have hg : IsIso ((ShrinkHoms.inverse (E.obj ⟨op S⟩)).map f) :=
      IsGroupoid.all_isIso _
    obtain ⟨h, hh1, hh2⟩ := hg.out
    refine ⟨⟨(ShrinkHoms.functor (E.obj ⟨op S⟩)).map h, ?_, ?_⟩⟩
    · apply (ShrinkHoms.inverse (E.obj ⟨op S⟩)).map_injective
      erw [CategoryTheory.Functor.map_comp]
      erw [shrinkHoms_inverse_map_functor_map]
      erw [CategoryTheory.Functor.map_id]
      exact hh1
    · apply (ShrinkHoms.inverse (E.obj ⟨op S⟩)).map_injective
      erw [CategoryTheory.Functor.map_comp]
      erw [shrinkHoms_inverse_map_functor_map]
      erw [CategoryTheory.Functor.map_id]
      exact hh2
  have hstk : (Pseudofunctor.shrinkHoms.{u} E).IsStack Scheme.fppfTopology := by
    haveI : E.IsStack Scheme.fppfTopology := hEstk
    refine Pseudofunctor.IsStack.of_isStackFor fun S R hR => ?_
    rw [Pseudofunctor.isStackFor_iff]
    let f : ∀ i : R.arrows.category, i.obj.left ⟶ S := fun i => i.obj.hom
    have hF : (E.toDescentData f).IsEquivalence :=
      (E.isStackFor' R hR).isEquivalence
    have h_functor_inv : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
        {X Y : ShrinkHoms (E.obj a)} (ψ : X ⟶ Y),
        (ShrinkHoms.functor (E.obj a)).map ((ShrinkHoms.inverse (E.obj a)).map ψ) = ψ := by
      intro a X Y ψ
      exact Equiv.apply_symm_apply _ ψ
    have h_map_map : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (g : a ⟶ b)
        {X Y : E.obj a} (φ : X ⟶ Y),
        ((Pseudofunctor.shrinkHoms.{u} E).map g).toFunctor.map
            ((ShrinkHoms.functor (E.obj a)).map φ) =
          (ShrinkHoms.functor (E.obj b)).map ((E.map g).toFunctor.map φ) := by
      intro a b g X Y φ
      change (ShrinkHoms.functor (E.obj b)).map ((E.map g).toFunctor.map
        ((ShrinkHoms.inverse (E.obj a)).map ((ShrinkHoms.functor (E.obj a)).map φ))) = _
      rw [shrinkHoms_inverse_map_functor_map]
      rfl
    have h_inv_map_map : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (g : a ⟶ b)
        {X Y : ShrinkHoms (E.obj a)} (ψ : X ⟶ Y),
        (ShrinkHoms.inverse (E.obj b)).map
            (((Pseudofunctor.shrinkHoms.{u} E).map g).toFunctor.map ψ) =
          (E.map g).toFunctor.map ((ShrinkHoms.inverse (E.obj a)).map ψ) := by
      intro a b g X Y ψ
      change (ShrinkHoms.inverse (E.obj b)).map ((ShrinkHoms.functor (E.obj b)).map
        ((E.map g).toFunctor.map ((ShrinkHoms.inverse (E.obj a)).map ψ))) = _
      rw [shrinkHoms_inverse_map_functor_map]
    have h_mapComp'_hom : ∀ {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ}
        (g₁ : a ⟶ b) (g₂ : b ⟶ c) (g₁₂ : a ⟶ c) (h : g₁ ≫ g₂ = g₁₂) (X : E.obj a),
        ((Pseudofunctor.shrinkHoms.{u} E).mapComp' g₁ g₂ g₁₂ h).hom.toNatTrans.app
            ((ShrinkHoms.functor (E.obj a)).obj X) =
          (ShrinkHoms.functor (E.obj c)).map
            ((E.mapComp' g₁ g₂ g₁₂ h).hom.toNatTrans.app X) := by
      rintro a b c g₁ g₂ _ rfl X
      simp only [Pseudofunctor.mapComp'_eq_mapComp]
      rfl
    have h_mapComp'_inv : ∀ {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ}
        (g₁ : a ⟶ b) (g₂ : b ⟶ c) (g₁₂ : a ⟶ c) (h : g₁ ≫ g₂ = g₁₂) (X : E.obj a),
        ((Pseudofunctor.shrinkHoms.{u} E).mapComp' g₁ g₂ g₁₂ h).inv.toNatTrans.app
            ((ShrinkHoms.functor (E.obj a)).obj X) =
          (ShrinkHoms.functor (E.obj c)).map
            ((E.mapComp' g₁ g₂ g₁₂ h).inv.toNatTrans.app X) := by
      rintro a b c g₁ g₂ _ rfl X
      simp only [Pseudofunctor.mapComp'_eq_mapComp]
      rfl
    have h_pullHom : ∀ {X₁ X₂ : Scheme.{u}} {M₁ : E.obj (.mk (Opposite.op X₁))}
        {M₂ : E.obj (.mk (Opposite.op X₂))} {Y : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
        (φ : (E.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (E.map f₂.op.toLoc).toFunctor.obj M₂)
        {Y' : Scheme.{u}} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
        (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂),
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Pseudofunctor.shrinkHoms.{u} E)
            (M₁ := (ShrinkHoms.functor (E.obj (.mk (Opposite.op X₁)))).obj M₁)
            (M₂ := (ShrinkHoms.functor (E.obj (.mk (Opposite.op X₂)))).obj M₂)
            ((ShrinkHoms.functor (E.obj (.mk (Opposite.op Y)))).map φ) g gf₁ gf₂ hgf₁ hgf₂ =
          (ShrinkHoms.functor (E.obj (.mk (Opposite.op Y')))).map
            (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := E) φ g gf₁ gf₂ hgf₁ hgf₂) := by
      intro X₁ X₂ M₁ M₂ Y f₁ f₂ φ Y' g gf₁ gf₂ hgf₁ hgf₂
      apply (ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y')))).map_injective
      dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
      erw [h_mapComp'_hom, h_map_map, h_mapComp'_inv]
      change (equivShrink _).symm (equivShrink _ ((equivShrink _).symm (equivShrink _ _) ≫
        (equivShrink _).symm (equivShrink _ ((equivShrink _).symm (equivShrink _ _) ≫
          (equivShrink _).symm (equivShrink _ _))))) =
        (equivShrink _).symm (equivShrink _ _)
      simp only [Equiv.symm_apply_apply]
      erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
      rfl
    have h_inv_pullHom : ∀ {X₁ X₂ : Scheme.{u}}
        {M₁ : ShrinkHoms (E.obj (.mk (Opposite.op X₁)))}
        {M₂ : ShrinkHoms (E.obj (.mk (Opposite.op X₂)))}
        {Y : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
        (ψ : ((Pseudofunctor.shrinkHoms.{u} E).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
          ((Pseudofunctor.shrinkHoms.{u} E).map f₂.op.toLoc).toFunctor.obj M₂)
        {Y' : Scheme.{u}} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
        (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂),
        (ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y')))).map
            (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Pseudofunctor.shrinkHoms.{u} E)
              ψ g gf₁ gf₂ hgf₁ hgf₂) =
          Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := E)
            ((ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map ψ) g gf₁ gf₂ hgf₁ hgf₂ := by
      intro X₁ X₂ M₁ M₂ Y f₁ f₂ ψ Y' g gf₁ gf₂ hgf₁ hgf₂
      have hψ : ψ = (ShrinkHoms.functor (E.obj (.mk (Opposite.op Y)))).map
          ((ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map ψ) :=
        (h_functor_inv (.mk (Opposite.op Y)) ψ).symm
      conv_lhs => rw [hψ]
      erw [h_pullHom (M₁ := (ShrinkHoms.inverse _).obj M₁) (M₂ := (ShrinkHoms.inverse _).obj M₂),
        shrinkHoms_inverse_map_functor_map]
      rfl
    let toShrink : E.DescentData f ⥤ (Pseudofunctor.shrinkHoms.{u} E).DescentData f :=
      { obj := fun D =>
          { obj := fun i => (ShrinkHoms.functor (E.obj (.mk (Opposite.op i.obj.left)))).obj (D.obj i)
            hom := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ =>
              (ShrinkHoms.functor (E.obj (.mk (Opposite.op Y)))).map (D.hom q f₁ f₂ hf₁ hf₂)
            pullHom_hom := fun Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ => by
              rw [h_pullHom]
              exact congrArg _ (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
            hom_self := fun Y q i g hg => by
              rw [D.hom_self q g hg]
              exact (ShrinkHoms.functor (E.obj (.mk (Opposite.op Y)))).map_id _
            hom_comp := fun Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ => by
              erw [← (ShrinkHoms.functor (E.obj (.mk (Opposite.op Y)))).map_comp,
                D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃] }
        map := fun {D₁ D₂} φ =>
          { hom := fun i =>
              (ShrinkHoms.functor (E.obj (.mk (Opposite.op i.obj.left)))).map (φ.hom i)
            comm := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => by
              apply (ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map_injective
              dsimp
              erw [(ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map_comp,
                (ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map_comp,
                h_inv_map_map, h_inv_map_map, shrinkHoms_inverse_map_functor_map,
                shrinkHoms_inverse_map_functor_map, shrinkHoms_inverse_map_functor_map,
                shrinkHoms_inverse_map_functor_map]
              exact φ.comm q f₁ f₂ hf₁ hf₂ }
        map_id := fun D => by
          ext i
          exact (ShrinkHoms.functor _).map_id _
        map_comp := fun φ₁ φ₂ => by
          ext i
          exact (ShrinkHoms.functor _).map_comp _ _ }
    let fromShrink : (Pseudofunctor.shrinkHoms.{u} E).DescentData f ⥤ E.DescentData f :=
      { obj := fun D =>
          { obj := fun i => (ShrinkHoms.inverse (E.obj (.mk (Opposite.op i.obj.left)))).obj (D.obj i)
            hom := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ =>
              (ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map (D.hom q f₁ f₂ hf₁ hf₂)
            pullHom_hom := fun Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ => by
              erw [← h_inv_pullHom]
              exact congrArg _ (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
            hom_self := fun Y q i g hg => by
              rw [D.hom_self q g hg]
              exact (ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map_id _
            hom_comp := fun Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ => by
              erw [← (ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map_comp,
                D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃] }
        map := fun {D₁ D₂} φ =>
          { hom := fun i =>
              (ShrinkHoms.inverse (E.obj (.mk (Opposite.op i.obj.left)))).map (φ.hom i)
            comm := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => by
              dsimp
              erw [← h_inv_map_map, ← h_inv_map_map,
                ← (ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map_comp,
                ← (ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map_comp]
              exact congrArg _ (φ.comm q f₁ f₂ hf₁ hf₂) }
        map_id := fun D => by
          ext i
          exact (ShrinkHoms.inverse _).map_id _
        map_comp := fun φ₁ φ₂ => by
          ext i
          exact (ShrinkHoms.inverse _).map_comp _ _ }
    let eD : E.DescentData f ≌ (Pseudofunctor.shrinkHoms.{u} E).DescentData f :=
      { functor := toShrink
        inverse := fromShrink
        unitIso := NatIso.ofComponents
          (fun D => Pseudofunctor.DescentData.isoMk (fun i => Iso.refl (D.obj i)) (by
            intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
            dsimp [toShrink, fromShrink]
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id, shrinkHoms_inverse_map_functor_map]))
          (fun {D₁ D₂} φ => by
            ext i
            dsimp [toShrink, fromShrink, Pseudofunctor.DescentData.isoMk]
            erw [Category.id_comp, Category.comp_id, shrinkHoms_inverse_map_functor_map])
        counitIso := NatIso.ofComponents
          (fun D => Pseudofunctor.DescentData.isoMk (fun i => Iso.refl (D.obj i)) (by
            intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
            dsimp [toShrink, fromShrink]
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id, h_functor_inv]))
          (fun {D₁ D₂} φ => by
            ext i
            dsimp [toShrink, fromShrink, Pseudofunctor.DescentData.isoMk]
            erw [Category.id_comp, Category.comp_id, h_functor_inv])
        functor_unitIso_comp := fun D => by
          ext i
          dsimp [toShrink, fromShrink, Pseudofunctor.DescentData.isoMk, NatIso.ofComponents]
          erw [(ShrinkHoms.functor _).map_id, Category.id_comp] }
    let eS : E.obj (.mk (Opposite.op S)) ≌ (Pseudofunctor.shrinkHoms.{u} E).obj (.mk (Opposite.op S)) :=
      ShrinkHoms.equivalence (E.obj (.mk (Opposite.op S)))
    let compat : E.toDescentData f ⋙ eD.functor ≅
        eS.functor ⋙ (Pseudofunctor.shrinkHoms.{u} E).toDescentData f :=
      NatIso.ofComponents
        (fun M => Pseudofunctor.DescentData.isoMk (fun i => Iso.refl _) (by
          intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
          apply (ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map_injective
          dsimp [eD, eS, toShrink, Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj,
            ShrinkHoms.equivalence]
          erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
          change (ShrinkHoms.inverse (E.obj (.mk (Opposite.op Y)))).map
            (((Pseudofunctor.shrinkHoms.{u} E).mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc
                _).inv.toNatTrans.app ((ShrinkHoms.functor (E.obj (.mk (Opposite.op S)))).obj M) ≫
              ((Pseudofunctor.shrinkHoms.{u} E).mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc
                _).hom.toNatTrans.app ((ShrinkHoms.functor (E.obj (.mk (Opposite.op S)))).obj M)) = _
          erw [h_mapComp'_inv, h_mapComp'_hom]
          change (equivShrink _).symm (equivShrink _ ((equivShrink _).symm (equivShrink _ _) ≫
            (equivShrink _).symm (equivShrink _ _))) =
            (equivShrink _).symm (equivShrink _ _)
          erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
            Equiv.symm_apply_apply]
          rfl))
        (fun {M₁ M₂} φ => by
          ext i
          dsimp [eD, eS, toShrink, Pseudofunctor.DescentData.isoMk, Pseudofunctor.toDescentData,
            ShrinkHoms.equivalence]
          erw [Category.id_comp, Category.comp_id]
          exact (h_map_map (f i).op.toLoc φ).symm)
    have : eD.functor.IsEquivalence := eD.isEquivalence_functor
    have : (eS.functor ⋙ (Pseudofunctor.shrinkHoms.{u} E).toDescentData f).IsEquivalence :=
      Functor.isEquivalence_of_iso compat
    exact Functor.isEquivalence_of_comp_left eS.functor
      ((Pseudofunctor.shrinkHoms.{u} E).toDescentData f)
  let E' : StackInGroupoids.{u} := ⟨Pseudofunctor.shrinkHoms.{u} E, hgrp, hstk⟩
  obtain ⟨e, -⟩ := locallySmallStackModel_equivalence E
  obtain ⟨π', he⟩ := locallySmallStackModel_descent E π e
  exact ⟨E', π', e, he⟩

end HodgeAtoms.Stack
