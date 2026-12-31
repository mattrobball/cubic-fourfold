module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.fixed_labels_action.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.from_loops
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.stage_loops

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory MonObj Obj

universe u

namespace HodgeAtoms

/-- Given a restriction diagram `Z` of `x` over the identity section with natural vertical labels
from a torus reparametrization `i`, any global multiplicative natural family of loops on `Z` over
those labels produces a homotopy fixed lift of `x` over `Over.mk b`. -/
theorem torusFixedStage_loopModel_backward
    {S : Scheme.{u}} {T : Grp (Over S)} (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i : TorusReparametrizations T) {U : Scheme.{u}} (b : U ⟶ S)
    (x : X.val.obj ⟨op (Over.mk b)⟩)
    (H : Grp (Over U))
    (pts : ∀ D : Over U, (D ⟶ H.X) ≃* i.presheaf.obj (op ((Over.map b).obj D)))
    (pts_nat : ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
      pts E (f ≫ a) = (i.presheaf.map ((Over.map b).map f).op).hom (pts D a))
    (hi_mul_comm : ∀ (W : Over S) (s t : i.presheaf.obj (op W)), s * t = t * s)
    (Z : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
    (hZobj : ∀ D : Over U, Z.obj (op D) =
      (actionFiberInclusion A ((Over.map b).obj D)).obj
        ((X.val.map (Over.homMk D.hom rfl : (Over.map b).obj D ⟶ Over.mk b).op.toLoc).toFunctor.obj x))
    (hbase : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor)
    (label : ∀ D : Over U, (D ⟶ H.X) →
      ((Z.obj (op D)).base ⟶ (Z.obj (op D)).base))
    (hlabel : ∀ D a, label D a =
      eqToHom (Functor.congr_obj hbase (op D)) ≫
        Stack.singleObjSectionLabel (P := yonedaGrp.obj T) (op ((Over.map b).obj D))
          ((i.overTarget.app (op ((Over.map b).obj D))).hom (pts D a)) ≫
        eqToHom (Functor.congr_obj hbase (op D)).symm)
    (hone_lbl : ∀ D, label D 1 = 𝟙 _)
    (m : ∀ D a, {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a})
    (hmul : ∀ D a c, (m D (a * c)).val = (m D a).val ≫ (m D c).val)
    (hnat : ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
      (m D a).val ≫ Z.map f.op = Z.map f.op ≫ (m E (f ≫ a)).val) :
    (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk b)).essImage x := by
  have hActGrp : ∀ c, IsGroupoid (A.action.obj c) :=
    fun ⟨c⟩ => action_fiber_isGroupoid A X.property.1 c
  let Tp : (Over S)ᵒᵖ ⥤ GrpCat.{u} := yonedaGrp.obj T
  have singleObjSectionLabel_congr :
      ∀ {d₁ d₂ : (Over S)ᵒᵖ} (h : d₁ = d₂) (g₁ : Tp.obj d₁) (g₂ : Tp.obj d₂),
        (Tp.map (eqToHom h)).hom g₁ = g₂ →
        eqToHom (congrArg Tp.singleObjSection.toFunctor.obj h) ≫
          Stack.singleObjSectionLabel (P := Tp) d₂ g₂ ≫
          eqToHom (congrArg Tp.singleObjSection.toFunctor.obj h).symm =
        Stack.singleObjSectionLabel (P := Tp) d₁ g₁ := by
    rintro d₁ _ rfl g₁ g₂ hg
    rw [eqToHom_refl, Tp.map_id] at hg
    dsimp at hg
    subst hg
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have singleObjSection_map_congr :
      ∀ {d₁ d₂ e₁ e₂ : (Over S)ᵒᵖ} (hd : d₁ = d₂) (he : e₁ = e₂)
        (f₁ : d₁ ⟶ e₁) (f₂ : d₂ ⟶ e₂),
        f₁ ≫ eqToHom he = eqToHom hd ≫ f₂ →
        eqToHom (congrArg Tp.singleObjSection.toFunctor.obj hd) ≫
          Tp.singleObjSection.toFunctor.map f₂ ≫
          eqToHom (congrArg Tp.singleObjSection.toFunctor.obj he).symm =
        Tp.singleObjSection.toFunctor.map f₁ := by
    rintro d₁ _ e₁ _ rfl rfl f₁ f₂ hf
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf
    subst hf
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hone : ∀ D : Over U, (m D 1).val = 𝟙 (Z.obj (op D)) := by
    intro D
    have hidem : (m D 1).val ≫ (m D 1).val = (m D 1).val ≫ 𝟙 (Z.obj (op D)) := by
      rw [← hmul D 1 1, mul_one, Category.comp_id]
    have : IsIso (m D 1).val :=
      Stack.groth_isIso_of_vertical (P := A.action) (m D 1).val rfl
        ((m D 1).property.trans (hone_lbl D))
    exact (cancel_epi (m D 1).val).mp hidem
  let toOverU : Over (Over.mk b) ⥤ Over U :=
    { obj := fun K => Over.mk K.hom.left
      map := fun {K₁ K₂} f => Over.homMk f.left.left (congrArg Over.Hom.left f.w)
      map_id := fun _ => Over.OverMorphism.ext rfl
      map_comp := fun _ _ => Over.OverMorphism.ext rfl }
  have hK_eq : ∀ K : Over (Over.mk b), (Over.map b).obj (toOverU.obj K) = K.left := by
    intro K
    rcases K with ⟨⟨Kl, ⟨⟩, Kh⟩, ⟨⟩, Khom⟩
    have hw : Khom.left ≫ b = Kh := Over.w Khom
    change Over.mk (Khom.left ≫ b) = Over.mk Kh
    rw [hw]
  let Z' : (Over (Over.mk b))ᵒᵖ ⥤ A.action.Grothendieck := toOverU.op ⋙ Z
  let aOf (K : (Over (Over.mk b))ᵒᵖ) (s : i.presheaf.obj (op K.unop.left)) :
      toOverU.obj K.unop ⟶ H.X :=
    (pts (toOverU.obj K.unop)).symm
      ((i.presheaf.map (eqToHom (congrArg op (hK_eq K.unop).symm))).hom s)
  let m' (K : (Over (Over.mk b))ᵒᵖ) (s : i.presheaf.obj (op K.unop.left)) :
      Z'.obj K ⟶ Z'.obj K :=
    (m (toOverU.obj K.unop) (aOf K s)).val
  have hone' : ∀ K, m' K 1 = 𝟙 _ := by
    intro K
    dsimp only [m', aOf]
    rw [map_one, map_one]
    exact hone (toOverU.obj K.unop)
  have hmul' : ∀ K s t, m' K s ≫ m' K t = m' K (t * s) := by
    intro K s t
    dsimp only [m', aOf]
    rw [hi_mul_comm K.unop.left t s, map_mul, map_mul, hmul]
  have hnat' : ∀ ⦃K₁ K₂ : (Over (Over.mk b))ᵒᵖ⦄ (h : K₁ ⟶ K₂)
      (s : i.presheaf.obj (op K₁.unop.left)),
      m' K₁ s ≫ Z'.map h = Z'.map h ≫ m' K₂ ((i.presheaf.map h.unop.left.op).hom s) := by
    intro K₁ K₂ h s
    dsimp only [m', Z', Functor.comp_map]
    change (m (toOverU.obj K₁.unop) (aOf K₁ s)).val ≫ Z.map (toOverU.map h.unop).op =
      Z.map (toOverU.map h.unop).op ≫ _
    rw [hnat (toOverU.map h.unop) (aOf K₁ s)]
    have ha : toOverU.map h.unop ≫ aOf K₁ s =
        aOf K₂ ((i.presheaf.map h.unop.left.op).hom s) := by
      apply (pts (toOverU.obj K₂.unop)).injective
      rw [pts_nat (toOverU.map h.unop) (aOf K₁ s)]
      dsimp only [aOf]
      rw [(pts _).apply_symm_apply, (pts _).apply_symm_apply]
      change (i.presheaf.map (eqToHom (congrArg op (hK_eq K₁.unop).symm)) ≫
          i.presheaf.map ((Over.map b).map (toOverU.map h.unop)).op).hom s =
        (i.presheaf.map h.unop.left.op ≫
          i.presheaf.map (eqToHom (congrArg op (hK_eq K₂.unop).symm))).hom s
      refine congrArg (fun φ : i.presheaf.obj (op K₁.unop.left) ⟶ _ => φ.hom s) ?_
      rw [← i.presheaf.map_comp, ← i.presheaf.map_comp]
      congr 1
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      simp only [unop_comp, Quiver.Hom.unop_op, Over.comp_left, eqToHom_unop,
        Over.eqToHom_left]
      have h1 : eqToHom (congrArg Over.left (hK_eq K₁.unop)) = 𝟙 K₁.unop.left.left :=
        eqToHom_refl _ _
      have h2 : eqToHom (congrArg Over.left (hK_eq K₂.unop)) = 𝟙 K₂.unop.left.left :=
        eqToHom_refl _ _
      rw [h1, h2]
      exact (Category.comp_id h.unop.left.left).trans (Category.id_comp h.unop.left.left).symm
    rw [ha]
  have hb' : ∀ a : FixedLabels i.presheaf (Over.mk b),
      (Z'.obj a.base).base = (fixedLabelsToAction i.overTarget (Over.mk b)).obj a := by
    intro a
    exact (Functor.congr_obj hbase (toOverU.op.obj a.base)).trans
      ((congrArg (fun X => Tp.singleObjSection.toFunctor.obj (op X)) (hK_eq a.base.unop)).trans
        (fixedLabelsToAction_obj i.overTarget (Over.mk b) a).symm)
  have hlabel' : ∀ ⦃a₁ a₂ : FixedLabels i.presheaf (Over.mk b)⦄ (h : a₁ ⟶ a₂),
      (Z'.map h.base ≫ m' a₂.base h.fiber).base =
        eqToHom (hb' a₁) ≫ (fixedLabelsToAction i.overTarget (Over.mk b)).map h ≫
          eqToHom (hb' a₂).symm := by
    intro a₁ a₂ h
    change (Z.map (toOverU.op.map h.base)).base ≫ (m (toOverU.obj a₂.base.unop) _).val.base = _
    have hZb : (Z.map (toOverU.op.map h.base)).base =
        eqToHom (Functor.congr_obj hbase (toOverU.op.obj a₁.base)) ≫
          Tp.singleObjSection.toFunctor.map ((Over.map b).map (toOverU.map h.base.unop)).op ≫
          eqToHom (Functor.congr_obj hbase (toOverU.op.obj a₂.base)).symm :=
      Functor.congr_hom hbase (toOverU.op.map h.base)
    have hpts : (pts (toOverU.obj a₂.base.unop)) (aOf a₂.base h.fiber) =
        (i.presheaf.map (eqToHom (congrArg op (hK_eq a₂.base.unop).symm))).hom h.fiber :=
      (pts _).apply_symm_apply _
    rw [hZb,
      (m (toOverU.obj a₂.base.unop) _).property, hlabel (toOverU.obj a₂.base.unop) _,
      fixedLabelsToAction_map i.overTarget (Over.mk b) h, hpts]
    have hmap_eq : ((Over.map b).map (toOverU.map h.base.unop)).op ≫
          eqToHom (congrArg op (hK_eq a₂.base.unop)) =
        eqToHom (congrArg op (hK_eq a₁.base.unop)) ≫ h.base.unop.left.op := by
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      simp only [unop_comp, Quiver.Hom.unop_op, Over.comp_left, eqToHom_unop,
        Over.eqToHom_left]
      have h1 : eqToHom (congrArg Over.left (hK_eq a₁.base.unop)).symm = 𝟙 a₁.base.unop.left.left :=
        eqToHom_refl _ _
      have h2 : eqToHom (congrArg Over.left (hK_eq a₂.base.unop)).symm = 𝟙 a₂.base.unop.left.left :=
        eqToHom_refl _ _
      rw [h1, h2, Category.id_comp, Category.comp_id]
      rfl
    have hsec := singleObjSection_map_congr
      (congrArg op (hK_eq a₁.base.unop)) (congrArg op (hK_eq a₂.base.unop))
      ((Over.map b).map (toOverU.map h.base.unop)).op h.base.unop.left.op hmap_eq
    have hnat_ot : (Tp.map (eqToHom (congrArg op (hK_eq a₂.base.unop)))).hom
          ((i.overTarget.app (op ((Over.map b).obj (toOverU.obj a₂.base.unop)))).hom
            ((i.presheaf.map (eqToHom (congrArg op (hK_eq a₂.base.unop).symm))).hom h.fiber)) =
        (i.overTarget.app (op a₂.base.unop.left)).hom h.fiber := by
      have h1 := congrArg (fun φ : i.presheaf.obj (op ((Over.map b).obj (toOverU.obj a₂.base.unop))) ⟶
          Tp.obj (op a₂.base.unop.left) =>
        φ.hom ((i.presheaf.map (eqToHom (congrArg op (hK_eq a₂.base.unop).symm))).hom h.fiber))
        (i.overTarget.naturality (eqToHom (congrArg op (hK_eq a₂.base.unop))))
      have h2 : (i.presheaf.map (eqToHom (congrArg op (hK_eq a₂.base.unop)))).hom
          ((i.presheaf.map (eqToHom (congrArg op (hK_eq a₂.base.unop).symm))).hom h.fiber) =
          h.fiber := by
        change (i.presheaf.map (eqToHom (congrArg op (hK_eq a₂.base.unop).symm)) ≫
          i.presheaf.map (eqToHom (congrArg op (hK_eq a₂.base.unop)))).hom h.fiber = _
        rw [← i.presheaf.map_comp, eqToHom_trans, eqToHom_refl, i.presheaf.map_id]
        rfl
      exact h1.symm.trans (congrArg (i.overTarget.app (op a₂.base.unop.left)).hom h2)
    have hlbl := singleObjSectionLabel_congr (congrArg op (hK_eq a₂.base.unop)) _ _ hnat_ot
    rw [← hsec, ← hlbl]
    have collapse_pair :
        ∀ {x₁ x₂ x₃ y₁ y₂ y₃ z₁ z₂ : Grothendieck (deloopedPresheaf Tp)}
          (a₁ : x₁ = y₁) (b₁ : y₁ = z₁) (a₂ : z₂ = y₂) (b₂ : y₂ = x₂)
          (c₁ : x₂ = y₂) (d₁ : y₂ = z₂) (c₂ : z₂ = y₃) (d₂ : y₃ = x₃)
          (f : z₁ ⟶ z₂) (g : z₂ ⟶ z₂),
          (eqToHom a₁ ≫ (eqToHom b₁ ≫ f ≫ eqToHom a₂) ≫ eqToHom b₂) ≫
            (eqToHom c₁ ≫ (eqToHom d₁ ≫ g ≫ eqToHom c₂) ≫ eqToHom d₂) =
          eqToHom (a₁.trans b₁) ≫ f ≫ g ≫ eqToHom (c₂.trans d₂) := by
      rintro x₁ x₂ x₃ _ _ _ _ _ rfl rfl rfl rfl hc₁ hd₁ rfl rfl f g
      simp
    have collapse_rhs :
        ∀ {x₁ x₃ y₁ y₃ z₁ z₂ : Grothendieck (deloopedPresheaf Tp)}
          (a₁ : x₁ = y₁) (b₁ : y₁ = z₁) (b₂ : z₂ = y₃) (a₂ : y₃ = x₃)
          (f : z₁ ⟶ z₂) (g : z₂ ⟶ z₂),
          eqToHom a₁ ≫ (eqToHom b₁ ≫ f ≫ g ≫ eqToHom b₂) ≫ eqToHom a₂ =
          eqToHom (a₁.trans b₁) ≫ f ≫ g ≫ eqToHom (b₂.trans a₂) := by
      rintro x₁ x₃ _ _ _ _ rfl rfl rfl rfl f g
      simp
    exact (collapse_pair _ _ _ _ _ _ _ _ _ _).trans (collapse_rhs _ _ _ _ _ _).symm
  obtain ⟨y, hy⟩ := HomotopyFixedFiber.exists_of_loops i.overTarget A (Over.mk b) Z' m'
    hone' hmul' hnat' hb' hlabel'
  have hy_incl : (actionFiberInclusion A (Over.mk b)).obj
        ((HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk b)).obj y) =
      (actionFiberInclusion A ((Over.map b).obj (Over.mk (𝟙 U)))).obj
        ((X.val.map (Over.homMk (𝟙 U) rfl : (Over.map b).obj (Over.mk (𝟙 U)) ⟶ Over.mk b).op.toLoc).toFunctor.obj x) := by
    have h1 : (actionFiberInclusion A (Over.mk b)).obj
          ((HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk b)).obj y) =
        (HomotopyFixedFiber.evaluate i.overTarget A (Over.mk b)).obj y :=
      Functor.congr_obj (HomotopyFixedFiber.evaluateToFiber_spec i.overTarget A (Over.mk b)) y
    rw [h1, hy]
    change Z.obj (toOverU.op.obj (fixedLabelIdentity i.presheaf (Over.mk b)).base) = _
    rw [fixedLabelIdentity_base]
    exact hZobj (Over.mk (𝟙 U))
  have hW0 : (Over.map b).obj (Over.mk (𝟙 U)) = Over.mk b := by
    change Over.mk (𝟙 U ≫ b) = Over.mk b
    rw [Category.id_comp]
  have hdHom_id : (Over.homMk (𝟙 U) rfl : (Over.map b).obj (Over.mk (𝟙 U)) ⟶ Over.mk b) =
      eqToHom hW0 := by
    apply Over.OverMorphism.ext
    change 𝟙 U = eqToHom (congrArg Over.left hW0)
    exact (eqToHom_refl U (congrArg Over.left hW0)).symm
  have ess_of_eq : ∀ {W₀ W₁ : Over S} (hW : W₀ = W₁) (f : W₀ ⟶ W₁) (hf : f = eqToHom hW)
      (x₁ : X.val.obj ⟨op W₁⟩) (z : X.val.obj ⟨op W₁⟩),
      (actionFiberInclusion A W₁).obj z =
        (actionFiberInclusion A W₀).obj ((X.val.map f.op.toLoc).toFunctor.obj x₁) →
      Nonempty (z ≅ x₁) := by
    rintro W₀ _ rfl f hf x₁ z hz
    rw [eqToHom_refl] at hf
    subst hf
    have hz' : z = (X.val.map (𝟙 (op W₀)).toLoc).toFunctor.obj x₁ :=
      actionFiberInclusion_obj_injective A W₀ hz
    subst hz'
    exact ⟨(Cat.Hom.toNatIso (X.val.mapId ⟨op W₀⟩)).app x₁⟩
  exact ⟨y, ess_of_eq hW0 _ hdHom_id x _ hy_incl⟩

end HodgeAtoms
