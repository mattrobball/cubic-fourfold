module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_translation
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# Action maps with equal group labels

Two maps of action products whose group labels agree along a map `q` have isomorphic action maps, and
the automorphisms of the points of a stack with trivial action agree along `q`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Trv[" T "," K "]" =>
  ((Grothendieck.forget (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat)).toPseudofunctor.comp K)

variable {S : Scheme.{u}}

/-- If the comparison `c` of the projection with an action map is given by the unit comparisons of a
trivial action, then `c` followed by the arrow with label `g` is the identity after forgetting the
label. -/
theorem labelledTotalForget_fixingArrow_of_label {T : Grp (Over S)}
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {W : SchPseudofunctor.{u}}
    {act pr : W ⟶ sliceExtension ((J T).toPseudofunctor.comp (Trv[T,K]))}
    (t : totalAfter (labelledTotalInclusion (Trv[T,K]) (J T)) act ≅
      totalAfter (labelledTotalInclusion (Trv[T,K]) (J T)) pr) (c : pr ≅ act)
    (V : Scheme.{u}) (z : W.obj ⟨op V⟩) (g : (yonedaGrp.obj T).obj (op (pointTotal pr V z).base))
    (ht : ∃ h : pointTotal act V z = ⟨(pointTotal pr V z).base,
        ((Trv[T,K]).map (singleObjSectionLabel (op (pointTotal pr V z).base) g).toLoc).toFunctor.obj
          (pointTotal pr V z).fiber⟩,
      t.hom.app ⟨V, z⟩ = (labelledTotalInclusion (Trv[T,K]) (J T)).map (eqToHom h) ≫
        labelArrow (Trv[T,K]) g (pointTotal pr V z).fiber)
    (hc : HEq ((sliceExtensionTotalComparison _).map ((CoGrothendieck.ι
          (sliceExtension ((J T).toPseudofunctor.comp (Trv[T,K]))) V).map
            ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι ((J T).toPseudofunctor.comp (Trv[T,K])) (pointTotal pr V z).base).map
          ((((J T).toPseudofunctor.comp (Trv[T,K])).mapId
            ⟨op (pointTotal pr V z).base⟩).inv.toNatTrans.app (pointTotal pr V z).fiber))) :
    (labelledTotalForget (Grothendieck.forget
      (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map (fixingArrow t c V z) =
        𝟙 _ := by
  obtain ⟨h₀, ht₀⟩ := ht
  have hv := sliceExtensionTotalComparison_map_vertical _
    ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)
  have h := forget_unit_labelArrow g (pointTotal pr V z).fiber h₀
    ((c.hom.as.app ⟨op V⟩).toNatTrans.app z).1 ((heq_of_eq hv).symm.trans hc)
  exact (congrArg (labelledTotalForget _ K).map (congrArg (fun k => _ ≫ k) ht₀)).trans h

/-- Let two maps of action products have the same group labels along `q`. Then the action maps are
compared along `q` by a cell which carries the translations into each other. -/
theorem exists_cell_of_equal_labels {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}} {U₁ U₂ : SchPseudofunctor.{u}}
    {a₁ pr₁ : U₁ ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    {a₂ pr₂ : U₂ ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    (t₁ : totalAfter (labelledTotalInclusion B (J T)) a₁ ≅
      totalAfter (labelledTotalInclusion B (J T)) pr₁)
    (t₂ : totalAfter (labelledTotalInclusion B (J T)) a₂ ≅
      totalAfter (labelledTotalInclusion B (J T)) pr₂)
    (q : U₁ ⟶ U₂) (hq : pr₁ = q ≫ pr₂)
    (l₁ : ∀ (V : Scheme.{u}) (z : U₁.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal pr₁ V z).base))
    (h₁ : ∀ (V : Scheme.{u}) (z : U₁.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal a₁ V z)
      (y := pointTotal pr₁ V z) V (l₁ V z) (t₁.hom.app ⟨V, z⟩))
    (l₂ : ∀ (V : Scheme.{u}) (z : U₂.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal pr₂ V z).base))
    (h₂ : ∀ (V : Scheme.{u}) (z : U₂.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal a₂ V z)
      (y := pointTotal pr₂ V z) V (l₂ V z) (t₂.hom.app ⟨V, z⟩))
    (hl : ∀ (V : Scheme.{u}) (z : U₁.obj ⟨op V⟩) (b : Over S)
      (β : b ⟶ (pointTotal pr₁ V z).base)
      (β' : b ⟶ (pointTotal pr₂ V ((q.app ⟨op V⟩).toFunctor.obj z)).base),
      (Over.forget S).IsHomLift (𝟙 V) β → (Over.forget S).IsHomLift (𝟙 V) β' →
      (yonedaGrp.obj T).map β.op (l₁ V z) =
        (yonedaGrp.obj T).map β'.op (l₂ V ((q.app ⟨op V⟩).toFunctor.obj z))) :
    ∃ w : a₁ ≅ q ≫ a₂, ∀ (V : Scheme.{u}) (z : U₁.obj ⟨op V⟩),
      cellTotal (labelledTotalInclusion B (J T)) w V z ≫
          t₂.hom.app ⟨V, (q.app ⟨op V⟩).toFunctor.obj z⟩ =
        t₁.hom.app ⟨V, z⟩ ≫ cellTotal (labelledTotalInclusion B (J T)) (eqToIso hq) V z := by
  subst hq
  obtain ⟨θ, hθ⟩ := exists_natIso_precomp (labelledTotalInclusion B (J T)) t₂ q
  have hlabel : ∀ (V : Scheme.{u}) (z : U₁.obj ⟨op V⟩), ∃ b : Over S,
      HasVerticalLabel (x := pointTotal a₁ V z) (y := pointTotal (q ≫ a₂) V z) V
        (1 : (yonedaGrp.obj T).obj (op b)) ((t₁ ≪≫ θ.symm).hom.app ⟨V, z⟩) := by
    intro V z
    let b := (pointTotal (q ≫ pr₂) V z).base
    have hb : b.left = V := pointTotal_base_left (q ≫ pr₂) V z
    have k₁ := (h₁ V z).pull (𝟙 b) (over_vertical_id hb)
    have k₂ := (h₂ V ((q.app ⟨op V⟩).toFunctor.obj z)).pull (b := b) (𝟙 b) (over_vertical_id hb)
    have k₃ : HasVerticalLabel (x := pointTotal (q ≫ a₂) V z) (y := pointTotal (q ≫ pr₂) V z) V _
      (θ.hom.app ⟨V, z⟩) := (hθ V z).symm ▸ k₂
    have k₄ := HasVerticalLabel.inv (θ.hom_inv_id_app ⟨V, z⟩) (θ.inv_hom_id_app ⟨V, z⟩) k₃
    have k := k₁.comp k₄
    rw [hl V z b (𝟙 b) (𝟙 b) (over_vertical_id hb) (over_vertical_id hb), mul_inv_cancel] at k
    exact ⟨b, k⟩
  obtain ⟨w, hw⟩ := exists_cell_of_label_one (t₁ ≪≫ θ.symm) hlabel
  refine ⟨w, fun V z => ?_⟩
  have hid : cellTotal (labelledTotalInclusion B (J T)) (eqToIso (Eq.refl (q ≫ pr₂))) V z = 𝟙 _ :=
    (labelledTotalInclusion B (J T)).map_id _
  refine Eq.trans ?_ ((congrArg (fun k => _ ≫ k) hid).trans (Category.comp_id _)).symm
  refine (congrArg₂ (fun k l => k ≫ l) (hw V z) (hθ V z).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (fun k => _ ≫ k) (θ.inv_hom_id_app ⟨V, z⟩)).trans (Category.comp_id _)

/-- Let `Φ` be a functor on the labelled total category such that an arrow is determined by its label
and its image under `Φ`. If `Φ` takes the automorphisms of the points given by two action maps to
identities, and the labels agree along `q`, then the automorphisms agree along `q`. -/
theorem fixingArrow_eq_of_equal_labels {T : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    {E : Type*} [Category* E] (Φ : LabelledTotal B ⥤ E)
    (hΦ : ∀ {x y : ((J T).toPseudofunctor.comp B).CoGrothendieck}
      (φ ψ : (labelledTotalInclusion B (J T)).obj x ⟶ (labelledTotalInclusion B (J T)).obj y),
      labelledArrowLabel φ = labelledArrowLabel ψ → Φ.map φ = Φ.map ψ → φ = ψ)
    {W₁ W₂ : SchPseudofunctor.{u}}
    {a₁ pr₁ : W₁ ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    {a₂ pr₂ : W₂ ⟶ sliceExtension ((J T).toPseudofunctor.comp B)}
    (t₁ : totalAfter (labelledTotalInclusion B (J T)) a₁ ≅
      totalAfter (labelledTotalInclusion B (J T)) pr₁)
    (t₂ : totalAfter (labelledTotalInclusion B (J T)) a₂ ≅
      totalAfter (labelledTotalInclusion B (J T)) pr₂)
    (c₁ : pr₁ ≅ a₁) (c₂ : pr₂ ≅ a₂) (q : W₁ ⟶ W₂) (hq : pr₁ = q ≫ pr₂)
    (hc₁ : ∀ (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩), Φ.map (fixingArrow t₁ c₁ V z) = 𝟙 _)
    (hc₂ : ∀ (V : Scheme.{u}) (z : W₂.obj ⟨op V⟩), Φ.map (fixingArrow t₂ c₂ V z) = 𝟙 _)
    (l₁ : ∀ (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal pr₁ V z).base))
    (h₁ : ∀ (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal a₁ V z)
      (y := pointTotal pr₁ V z) V (l₁ V z) (t₁.hom.app ⟨V, z⟩))
    (l₂ : ∀ (V : Scheme.{u}) (z : W₂.obj ⟨op V⟩),
      (yonedaGrp.obj T).obj (op (pointTotal pr₂ V z).base))
    (h₂ : ∀ (V : Scheme.{u}) (z : W₂.obj ⟨op V⟩), HasVerticalLabel (x := pointTotal a₂ V z)
      (y := pointTotal pr₂ V z) V (l₂ V z) (t₂.hom.app ⟨V, z⟩))
    (hl : ∀ (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩) (b : Over S)
      (β : b ⟶ (pointTotal pr₁ V z).base)
      (β' : b ⟶ (pointTotal pr₂ V ((q.app ⟨op V⟩).toFunctor.obj z)).base),
      (Over.forget S).IsHomLift (𝟙 V) β → (Over.forget S).IsHomLift (𝟙 V) β' →
      (yonedaGrp.obj T).map β.op (l₁ V z) =
        (yonedaGrp.obj T).map β'.op (l₂ V ((q.app ⟨op V⟩).toFunctor.obj z)))
    (V : Scheme.{u}) (z : W₁.obj ⟨op V⟩) :
    fixingArrow t₁ c₁ V z ≫ cellTotal (labelledTotalInclusion B (J T)) (eqToIso hq) V z =
      cellTotal (labelledTotalInclusion B (J T)) (eqToIso hq) V z ≫
        fixingArrow t₂ c₂ V ((q.app ⟨op V⟩).toFunctor.obj z) := by
  subst hq
  let b := (pointTotal (q ≫ pr₂) V z).base
  have hb : b.left = V := pointTotal_base_left (q ≫ pr₂) V z
  have k₁ := (hasVerticalLabel_fixingArrow t₁ c₁ (h₁ V z)).pull (𝟙 b) (over_vertical_id hb)
  have k₂ := (hasVerticalLabel_fixingArrow t₂ c₂ (h₂ V ((q.app ⟨op V⟩).toFunctor.obj z))).pull
    (b := b) (𝟙 b) (over_vertical_id hb)
  have e := hΦ (fixingArrow t₁ c₁ V z) (fixingArrow t₂ c₂ V ((q.app ⟨op V⟩).toFunctor.obj z))
    ((((hl V z b (𝟙 b) (𝟙 b) (over_vertical_id hb) (over_vertical_id hb)) ▸ k₁ :
      HasVerticalLabel V ((yonedaGrp.obj T).map (𝟙 b).op
        (l₂ V ((q.app ⟨op V⟩).toFunctor.obj z))) (fixingArrow t₁ c₁ V z))).label_eq k₂)
    ((hc₁ V z).trans (hc₂ V _).symm)
  have hid : cellTotal (labelledTotalInclusion B (J T)) (eqToIso (Eq.refl (q ≫ pr₂))) V z = 𝟙 _ :=
    (labelledTotalInclusion B (J T)).map_id _
  exact ((congrArg (fun k => _ ≫ k) hid).trans (Category.comp_id _)).trans
    (e.trans ((congrArg (fun k => k ≫ _) hid).trans (Category.id_comp _)).symm)

end HodgeAtoms
