module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The shrunk marked curve pseudofunctor is an fppf stack, by transfer from the
unshrunk one along the ShrinkHoms equivalences of its fibres. -/
@[blueprint "marked_curve_stack_is_stack"]
theorem markedCurveStack_isStack (n : ℕ) :
    (markedCurveStack.{u} n).IsStack Scheme.fppfTopology := by
  have : (markedCurveFamilies.{u} n).IsStack Scheme.fppfTopology :=
    markedCurveFamilies_isStack.{u} n
  suffices h_gen : ∀ (F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1})
      [∀ b, LocallySmall.{u} (F.obj b)] [F.IsStack Scheme.fppfTopology],
      (Pseudofunctor.shrinkHoms.{u} F).IsStack Scheme.fppfTopology from
    h_gen (markedCurveFamilies.{u} n)
  intro F _ _
  refine Pseudofunctor.IsStack.of_isStackFor fun S R hR => ?_
  rw [Pseudofunctor.isStackFor_iff]
  let f : ∀ i : R.arrows.category, i.obj.left ⟶ S := fun i => i.obj.hom
  have hF : (F.toDescentData f).IsEquivalence :=
    (F.isStackFor' R hR).isEquivalence
  have h_functor_inv : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
      {X Y : ShrinkHoms (F.obj a)} (ψ : X ⟶ Y),
      (ShrinkHoms.functor (F.obj a)).map ((ShrinkHoms.inverse (F.obj a)).map ψ) = ψ := by
    intro a X Y ψ
    exact Equiv.apply_symm_apply _ ψ
  have h_map_map : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (g : a ⟶ b)
      {X Y : F.obj a} (φ : X ⟶ Y),
      ((Pseudofunctor.shrinkHoms.{u} F).map g).toFunctor.map
          ((ShrinkHoms.functor (F.obj a)).map φ) =
        (ShrinkHoms.functor (F.obj b)).map ((F.map g).toFunctor.map φ) := by
    intro a b g X Y φ
    change (ShrinkHoms.functor (F.obj b)).map ((F.map g).toFunctor.map
      ((ShrinkHoms.inverse (F.obj a)).map ((ShrinkHoms.functor (F.obj a)).map φ))) = _
    rw [shrinkHoms_inverse_map_functor_map]
    rfl
  have h_inv_map_map : ∀ {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (g : a ⟶ b)
      {X Y : ShrinkHoms (F.obj a)} (ψ : X ⟶ Y),
      (ShrinkHoms.inverse (F.obj b)).map
          (((Pseudofunctor.shrinkHoms.{u} F).map g).toFunctor.map ψ) =
        (F.map g).toFunctor.map ((ShrinkHoms.inverse (F.obj a)).map ψ) := by
    intro a b g X Y ψ
    change (ShrinkHoms.inverse (F.obj b)).map ((ShrinkHoms.functor (F.obj b)).map
      ((F.map g).toFunctor.map ((ShrinkHoms.inverse (F.obj a)).map ψ))) = _
    rw [shrinkHoms_inverse_map_functor_map]
  have h_mapComp'_hom : ∀ {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ}
      (g₁ : a ⟶ b) (g₂ : b ⟶ c) (g₁₂ : a ⟶ c) (h : g₁ ≫ g₂ = g₁₂) (X : F.obj a),
      ((Pseudofunctor.shrinkHoms.{u} F).mapComp' g₁ g₂ g₁₂ h).hom.toNatTrans.app
          ((ShrinkHoms.functor (F.obj a)).obj X) =
        (ShrinkHoms.functor (F.obj c)).map
          ((F.mapComp' g₁ g₂ g₁₂ h).hom.toNatTrans.app X) := by
    rintro a b c g₁ g₂ _ rfl X
    simp only [Pseudofunctor.mapComp'_eq_mapComp]
    rfl
  have h_mapComp'_inv : ∀ {a b c : LocallyDiscrete Scheme.{u}ᵒᵖ}
      (g₁ : a ⟶ b) (g₂ : b ⟶ c) (g₁₂ : a ⟶ c) (h : g₁ ≫ g₂ = g₁₂) (X : F.obj a),
      ((Pseudofunctor.shrinkHoms.{u} F).mapComp' g₁ g₂ g₁₂ h).inv.toNatTrans.app
          ((ShrinkHoms.functor (F.obj a)).obj X) =
        (ShrinkHoms.functor (F.obj c)).map
          ((F.mapComp' g₁ g₂ g₁₂ h).inv.toNatTrans.app X) := by
    rintro a b c g₁ g₂ _ rfl X
    simp only [Pseudofunctor.mapComp'_eq_mapComp]
    rfl
  have h_pullHom : ∀ {X₁ X₂ : Scheme.{u}} {M₁ : F.obj (.mk (Opposite.op X₁))}
      {M₂ : F.obj (.mk (Opposite.op X₂))} {Y : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
      (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
      {Y' : Scheme.{u}} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
      (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Pseudofunctor.shrinkHoms.{u} F)
          (M₁ := (ShrinkHoms.functor (F.obj (.mk (Opposite.op X₁)))).obj M₁)
          (M₂ := (ShrinkHoms.functor (F.obj (.mk (Opposite.op X₂)))).obj M₂)
          ((ShrinkHoms.functor (F.obj (.mk (Opposite.op Y)))).map φ) g gf₁ gf₂ hgf₁ hgf₂ =
        (ShrinkHoms.functor (F.obj (.mk (Opposite.op Y')))).map
          (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F) φ g gf₁ gf₂ hgf₁ hgf₂) := by
    intro X₁ X₂ M₁ M₂ Y f₁ f₂ φ Y' g gf₁ gf₂ hgf₁ hgf₂
    apply (ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y')))).map_injective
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
      {M₁ : ShrinkHoms (F.obj (.mk (Opposite.op X₁)))}
      {M₂ : ShrinkHoms (F.obj (.mk (Opposite.op X₂)))}
      {Y : Scheme.{u}} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
      (ψ : ((Pseudofunctor.shrinkHoms.{u} F).map f₁.op.toLoc).toFunctor.obj M₁ ⟶
        ((Pseudofunctor.shrinkHoms.{u} F).map f₂.op.toLoc).toFunctor.obj M₂)
      {Y' : Scheme.{u}} (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂)
      (hgf₁ : g ≫ f₁ = gf₁) (hgf₂ : g ≫ f₂ = gf₂),
      (ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y')))).map
          (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Pseudofunctor.shrinkHoms.{u} F)
            ψ g gf₁ gf₂ hgf₁ hgf₂) =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := F)
          ((ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map ψ) g gf₁ gf₂ hgf₁ hgf₂ := by
    intro X₁ X₂ M₁ M₂ Y f₁ f₂ ψ Y' g gf₁ gf₂ hgf₁ hgf₂
    have hψ : ψ = (ShrinkHoms.functor (F.obj (.mk (Opposite.op Y)))).map
        ((ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map ψ) :=
      (h_functor_inv (.mk (Opposite.op Y)) ψ).symm
    conv_lhs => rw [hψ]
    erw [h_pullHom (M₁ := (ShrinkHoms.inverse _).obj M₁) (M₂ := (ShrinkHoms.inverse _).obj M₂),
      shrinkHoms_inverse_map_functor_map]
    rfl
  let toShrink : F.DescentData f ⥤ (Pseudofunctor.shrinkHoms.{u} F).DescentData f :=
    { obj := fun D =>
        { obj := fun i => (ShrinkHoms.functor (F.obj (.mk (Opposite.op i.obj.left)))).obj (D.obj i)
          hom := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ =>
            (ShrinkHoms.functor (F.obj (.mk (Opposite.op Y)))).map (D.hom q f₁ f₂ hf₁ hf₂)
          pullHom_hom := fun Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ => by
            rw [h_pullHom]
            exact congrArg _ (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
          hom_self := fun Y q i g hg => by
            rw [D.hom_self q g hg]
            exact (ShrinkHoms.functor (F.obj (.mk (Opposite.op Y)))).map_id _
          hom_comp := fun Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ => by
            erw [← (ShrinkHoms.functor (F.obj (.mk (Opposite.op Y)))).map_comp,
              D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃] }
      map := fun {D₁ D₂} φ =>
        { hom := fun i =>
            (ShrinkHoms.functor (F.obj (.mk (Opposite.op i.obj.left)))).map (φ.hom i)
          comm := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => by
            apply (ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map_injective
            dsimp
            erw [(ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map_comp,
              (ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map_comp,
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
  let fromShrink : (Pseudofunctor.shrinkHoms.{u} F).DescentData f ⥤ F.DescentData f :=
    { obj := fun D =>
        { obj := fun i => (ShrinkHoms.inverse (F.obj (.mk (Opposite.op i.obj.left)))).obj (D.obj i)
          hom := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ =>
            (ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map (D.hom q f₁ f₂ hf₁ hf₂)
          pullHom_hom := fun Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ => by
            erw [← h_inv_pullHom]
            exact congrArg _ (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
          hom_self := fun Y q i g hg => by
            rw [D.hom_self q g hg]
            exact (ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map_id _
          hom_comp := fun Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ => by
            erw [← (ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map_comp,
              D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃] }
      map := fun {D₁ D₂} φ =>
        { hom := fun i =>
            (ShrinkHoms.inverse (F.obj (.mk (Opposite.op i.obj.left)))).map (φ.hom i)
          comm := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => by
            dsimp
            erw [← h_inv_map_map, ← h_inv_map_map,
              ← (ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map_comp,
              ← (ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map_comp]
            exact congrArg _ (φ.comm q f₁ f₂ hf₁ hf₂) }
      map_id := fun D => by
        ext i
        exact (ShrinkHoms.inverse _).map_id _
      map_comp := fun φ₁ φ₂ => by
        ext i
        exact (ShrinkHoms.inverse _).map_comp _ _ }
  let eD : F.DescentData f ≌ (Pseudofunctor.shrinkHoms.{u} F).DescentData f :=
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
  let eS : F.obj (.mk (Opposite.op S)) ≌ (Pseudofunctor.shrinkHoms.{u} F).obj (.mk (Opposite.op S)) :=
    ShrinkHoms.equivalence (F.obj (.mk (Opposite.op S)))
  let compat : F.toDescentData f ⋙ eD.functor ≅
      eS.functor ⋙ (Pseudofunctor.shrinkHoms.{u} F).toDescentData f :=
    NatIso.ofComponents
      (fun M => Pseudofunctor.DescentData.isoMk (fun i => Iso.refl _) (by
        intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
        apply (ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map_injective
        dsimp [eD, eS, toShrink, Pseudofunctor.toDescentData, Pseudofunctor.DescentData.ofObj,
          ShrinkHoms.equivalence]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        change (ShrinkHoms.inverse (F.obj (.mk (Opposite.op Y)))).map
          (((Pseudofunctor.shrinkHoms.{u} F).mapComp' (f i₁).op.toLoc f₁.op.toLoc q.op.toLoc
              _).inv.toNatTrans.app ((ShrinkHoms.functor (F.obj (.mk (Opposite.op S)))).obj M) ≫
            ((Pseudofunctor.shrinkHoms.{u} F).mapComp' (f i₂).op.toLoc f₂.op.toLoc q.op.toLoc
              _).hom.toNatTrans.app ((ShrinkHoms.functor (F.obj (.mk (Opposite.op S)))).obj M)) = _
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
  have : (eS.functor ⋙ (Pseudofunctor.shrinkHoms.{u} F).toDescentData f).IsEquivalence :=
    Functor.isEquivalence_of_iso compat
  exact Functor.isEquivalence_of_comp_left eS.functor
    ((Pseudofunctor.shrinkHoms.{u} F).toDescentData f)

end HodgeAtoms.Stack
