module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.fixed_labels_action.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.extract_loops
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory MonObj Obj

universe u

namespace HodgeAtoms

/-- Given a restriction diagram `Z` over the identity section with natural vertical labels coming
from a torus reparametrization `i`, any homotopy fixed lift over a test morphism `j : V ⟶ U`
produces a compatible, multiplicative, natural family of loops over `j` that is trivial at the
identity on `V`. -/
theorem torusFixedStage_loopModel_forward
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
    {V : Scheme.{u}} (j : V ⟶ U)
    (hx : (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (j ≫ b))).essImage
      ((X.val.map (Over.homMk j : Over.mk (j ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x)) :
    ∃ m : ∀ (D : Over U), ∀ v : D.left ⟶ V, v ≫ j = D.hom →
        ∀ a : D ⟶ H.X, {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a},
      (m (Over.mk j) (𝟙 V) (Category.id_comp _) 1).val = 𝟙 _ ∧
      (∀ (D : Over U) (v : D.left ⟶ V) (hv : v ≫ j = D.hom),
        ∀ a c, (m D v hv (a * c)).val = (m D v hv a).val ≫ (m D v hv c).val) ∧
      ∀ {D E : Over U} (f : E ⟶ D) (v : D.left ⟶ V) (hv : v ≫ j = D.hom),
        ∀ a, (m D v hv a).val ≫ Z.map f.op =
          Z.map f.op ≫ (m E (f.left ≫ v) (by rw [Category.assoc, hv, Over.w]) (f ≫ a)).val := by
  have hActGrp : ∀ c, IsGroupoid (A.action.obj c) :=
    fun ⟨c⟩ => action_fiber_isGroupoid A X.property.1 c
  let Tp : (Over S)ᵒᵖ ⥤ GrpCat.{u} := yonedaGrp.obj T
  have over_mk_left_eq :
      ∀ {X₁ X₂ Y : Over S} (h : X₁ = X₂) (f : X₁ ⟶ Y) (g : X₂ ⟶ Y),
        f = eqToHom h ≫ g → Over.mk f = Over.mk g := by
    rintro X₁ _ Y rfl f g hfg
    rw [eqToHom_refl, Category.id_comp] at hfg
    subst hfg
    rfl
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
  have collapse_conj2 :
      ∀ {x₁ x₂ y₁ y₂ z₁ z₂ : Grothendieck (deloopedPresheaf Tp)}
        (a₁ : x₁ = y₁) (b₁ : y₁ = z₁) (a₂ : z₂ = y₂) (b₂ : y₂ = x₂) (f : z₁ ⟶ z₂),
        eqToHom a₁ ≫ (eqToHom b₁ ≫ f ≫ eqToHom a₂) ≫ eqToHom b₂ =
          eqToHom (a₁.trans b₁) ≫ f ≫ eqToHom (a₂.trans b₂) := by
    rintro x₁ x₂ _ _ _ _ rfl rfl rfl rfl f
    simp
  have collapse_conj3 :
      ∀ {x₁ x₂ y₁ y₂ z₁ z₂ w₁ w₂ : Grothendieck (deloopedPresheaf Tp)}
        (a₁ : x₁ = y₁) (b₁ : y₁ = z₁) (c₁ : z₁ = w₁)
        (a₂ : w₂ = z₂) (b₂ : z₂ = y₂) (c₂ : y₂ = x₂) (f : w₁ ⟶ w₂),
        eqToHom a₁ ≫ (eqToHom b₁ ≫ (eqToHom c₁ ≫ f ≫ eqToHom a₂) ≫ eqToHom b₂) ≫ eqToHom c₂ =
          eqToHom (a₁.trans (b₁.trans c₁)) ≫ f ≫ eqToHom (a₂.trans (b₂.trans c₂)) := by
    rintro x₁ x₂ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl f
    simp
  obtain ⟨y, ⟨iso_x⟩⟩ := hx
  let Ly : FixedLabels i.presheaf (Over.mk (j ≫ b)) ⥤ A.action.Grothendieck :=
    (HomotopyFixedFiber.inclusion i.overTarget A (Over.mk (j ≫ b))).obj y
  have hLy_forget : Ly ⋙ Pseudofunctor.Grothendieck.forget A.action =
      fixedLabelsToAction i.overTarget (Over.mk (j ≫ b)) :=
    Functor.congr_obj
      (HomotopyFixedFiber.inclusion_comp_eq_const i.overTarget A (Over.mk (j ≫ b))) y
  let liftOverV : Over V ⥤ Over (Over.mk (j ≫ b)) :=
    { obj := fun W =>
        Over.mk (Over.homMk W.hom rfl : Over.mk (W.hom ≫ (j ≫ b)) ⟶ Over.mk (j ≫ b))
      map := fun {W₁ W₂} f =>
        Over.homMk
          (Over.homMk f.left
            (by change f.left ≫ W₂.hom ≫ (j ≫ b) = W₁.hom ≫ (j ≫ b)
                rw [← Category.assoc, Over.w f]))
          (Over.OverMorphism.ext (Over.w f))
      map_id := fun _ => Over.OverMorphism.ext (Over.OverMorphism.ext rfl)
      map_comp := fun _ _ => Over.OverMorphism.ext (Over.OverMorphism.ext rfl) }
  let PV : (Over V)ᵒᵖ ⥤ GrpCat.{u} := (Over.map (j ≫ b)).op ⋙ i.presheaf
  let preV : Grothendieck (PV ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat) ⥤
      FixedLabels i.presheaf (Over.mk (j ≫ b)) :=
    Grothendieck.pre ((Over.forget (Over.mk (j ≫ b))).op ⋙ deloopedPresheaf i.presheaf)
      liftOverV.op
  let MV : Grothendieck (PV ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat) ⥤
      A.action.Grothendieck := preV ⋙ Ly
  let ZV : (Over V)ᵒᵖ ⥤ A.action.Grothendieck := (Over.map j).op ⋙ Z
  let MV0 : (Over V)ᵒᵖ ⥤ A.action.Grothendieck := PV.singleObjSection.toFunctor ⋙ MV
  have hObjW : ∀ W : Over V, (Over.map b).obj ((Over.map j).obj W) = (Over.map (j ≫ b)).obj W :=
    fun W => (Functor.congr_obj (Over.mapComp_eq j b) W).symm
  have hVM_obj : ∀ W : (Over V)ᵒᵖ, (ZV.obj W).base = (MV0.obj W).base := by
    intro W
    have h1 : (ZV.obj W).base = Tp.singleObjSection.toFunctor.obj
        (op ((Over.map b).obj ((Over.map j).obj W.unop))) :=
      Functor.congr_obj hbase ((Over.map j).op.obj W)
    have h2 : (MV0.obj W).base = Tp.singleObjSection.toFunctor.obj
        (op ((Over.map (j ≫ b)).obj W.unop)) :=
      (Functor.congr_obj hLy_forget (preV.obj (PV.singleObjSection.toFunctor.obj W))).trans
        (fixedLabelsToAction_obj i.overTarget (Over.mk (j ≫ b)) _)
    exact h1.trans ((congrArg (fun X => Tp.singleObjSection.toFunctor.obj (op X))
      (hObjW W.unop)).trans h2.symm)
  have hVM : ZV ⋙ Pseudofunctor.Grothendieck.forget A.action =
      MV0 ⋙ Pseudofunctor.Grothendieck.forget A.action := by
    refine CategoryTheory.Functor.ext hVM_obj ?_
    intro W₁ W₂ h
    have hZ_map : (ZV.map h).base =
        eqToHom (Functor.congr_obj hbase ((Over.map j).op.obj W₁)) ≫
          Tp.singleObjSection.toFunctor.map ((Over.map b).map ((Over.map j).map h.unop)).op ≫
          eqToHom (Functor.congr_obj hbase ((Over.map j).op.obj W₂)).symm :=
      Functor.congr_hom hbase ((Over.map j).op.map h)
    have hM_map : (MV0.map h).base =
        eqToHom (Functor.congr_obj hLy_forget _) ≫
          (fixedLabelsToAction i.overTarget (Over.mk (j ≫ b))).map
            (preV.map (PV.singleObjSection.toFunctor.map h)) ≫
          eqToHom (Functor.congr_obj hLy_forget _).symm :=
      Functor.congr_hom hLy_forget (preV.map (PV.singleObjSection.toFunctor.map h))
    have hfl : (fixedLabelsToAction i.overTarget (Over.mk (j ≫ b))).map
          (preV.map (PV.singleObjSection.toFunctor.map h)) =
        eqToHom (fixedLabelsToAction_obj i.overTarget (Over.mk (j ≫ b)) _) ≫
          Tp.singleObjSection.toFunctor.map ((Over.map (j ≫ b)).map h.unop).op ≫
          eqToHom (fixedLabelsToAction_obj i.overTarget (Over.mk (j ≫ b)) _).symm := by
      refine (fixedLabelsToAction_map i.overTarget (Over.mk (j ≫ b)) _).trans ?_
      have h1 : (i.overTarget.app (op ((Over.map (j ≫ b)).obj W₂.unop))).hom
          (PV.singleObjSection.map h) = 1 := by
        rw [PV.singleObjSection_map h]
        exact map_one _
      change eqToHom _ ≫ Tp.singleObjSection.toFunctor.map ((Over.map (j ≫ b)).map h.unop).op ≫
          Stack.singleObjSectionLabel (P := Tp) (op ((Over.map (j ≫ b)).obj W₂.unop))
            ((i.overTarget.app (op ((Over.map (j ≫ b)).obj W₂.unop))).hom
              (PV.singleObjSection.map h)) ≫ eqToHom _ = _
      rw [h1, Stack.singleObjSectionLabel_one, Category.id_comp]
    change (ZV.map h).base = eqToHom _ ≫ (MV0.map h).base ≫ eqToHom _
    rw [hZ_map, hM_map, hfl]
    have hmap_eq : ((Over.map b).map ((Over.map j).map h.unop)).op ≫
          eqToHom (congrArg op (hObjW W₂.unop)) =
        eqToHom (congrArg op (hObjW W₁.unop)) ≫ ((Over.map (j ≫ b)).map h.unop).op := by
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      simp only [unop_comp, Quiver.Hom.unop_op, Over.comp_left, eqToHom_unop,
        Over.eqToHom_left]
      have h1 : eqToHom (congrArg Over.left (hObjW W₁.unop)).symm = 𝟙 W₁.unop.left :=
        eqToHom_refl _ _
      have h2 : eqToHom (congrArg Over.left (hObjW W₂.unop)).symm = 𝟙 W₂.unop.left :=
        eqToHom_refl _ _
      rw [h1, h2]
      exact (Category.id_comp h.unop.left).trans (Category.comp_id h.unop.left).symm
    have hsec := singleObjSection_map_congr
      (congrArg op (hObjW W₁.unop)) (congrArg op (hObjW W₂.unop))
      ((Over.map b).map ((Over.map j).map h.unop)).op
      ((Over.map (j ≫ b)).map h.unop).op hmap_eq
    rw [← hsec]
    exact (collapse_conj2 _ _ _ _ _).trans (collapse_conj3 _ _ _ _ _ _ _).symm
  let o : (Over V)ᵒᵖ := op (Over.mk (𝟙 V))
  have ho : Limits.IsInitial o := (Over.mkIdTerminal (X := V)).op
  have hZ0 : ZV.obj o =
      (actionFiberInclusion A (Over.mk (j ≫ b))).obj
        ((X.val.map (Over.homMk j : Over.mk (j ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x) := by
    have hVj : (Over.map j).obj (Over.mk (𝟙 V)) = Over.mk j := by
      change Over.mk (𝟙 V ≫ j) = Over.mk j
      rw [Category.id_comp]
    exact (congrArg (fun D : Over U => Z.obj (op D)) hVj).trans (hZobj (Over.mk j))
  have hPreId : fixedLabelIdentity i.presheaf (Over.mk (j ≫ b)) =
      preV.obj (PV.singleObjSection.toFunctor.obj o) := by
    have hbase_id : (fixedLabelIdentity i.presheaf (Over.mk (j ≫ b))).base =
        (preV.obj (PV.singleObjSection.toFunctor.obj o)).base := by
      rw [fixedLabelIdentity_base]
      apply congrArg op
      have hjb : Over.mk (j ≫ b) = Over.mk (𝟙 V ≫ (j ≫ b)) := by
        rw [Category.id_comp]
      refine over_mk_left_eq hjb (𝟙 (Over.mk (j ≫ b)))
        (Over.homMk (𝟙 V) rfl : Over.mk (𝟙 V ≫ (j ≫ b)) ⟶ Over.mk (j ≫ b)) ?_
      apply Over.OverMorphism.ext
      change 𝟙 V = eqToHom (congrArg Over.left hjb) ≫ 𝟙 V
      rw [eqToHom_refl, Category.id_comp]
    rcases h1 : fixedLabelIdentity i.presheaf (Over.mk (j ≫ b)) with ⟨b1, f1⟩
    rcases h2 : preV.obj (PV.singleObjSection.toFunctor.obj o) with ⟨b2, f2⟩
    rw [h1, h2] at hbase_id
    dsimp only at hbase_id
    subst hbase_id
    congr
  have hL0 : (actionFiberInclusion A (Over.mk (j ≫ b))).obj
        ((HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (j ≫ b))).obj y) =
      MV0.obj o :=
    (Functor.congr_obj (HomotopyFixedFiber.evaluateToFiber_spec i.overTarget A (Over.mk (j ≫ b)))
      y).trans
    ((Functor.congr_obj (HomotopyFixedFiber.evaluate_eq_inclusion_comp i.overTarget A
      (Over.mk (j ≫ b))) y).trans (congrArg Ly.obj hPreId))
  let δ : ZV.obj o ⟶ MV0.obj o :=
    eqToHom hZ0 ≫ (actionFiberInclusion A (Over.mk (j ≫ b))).map iso_x.inv ≫ eqToHom hL0
  have hδ : δ.base = eqToHom (Functor.congr_obj hVM o) := by
    change (eqToHom hZ0 ≫ (actionFiberInclusion A (Over.mk (j ≫ b))).map iso_x.inv ≫
      eqToHom hL0).base = _
    rw [groth_conj_base, actionFiberInclusion_map_base]
    exact (congrArg (eqToHom _ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  obtain ⟨eV, _, heV_base⟩ := Stack.groth_vertical_comparison ho ZV MV0 hVM δ hδ
  obtain ⟨mV, hmV_def, hmV_one, hmV_mul, hmV_nat⟩ :=
    Stack.exists_loops_of_labelled_functor MV ZV eV
  have hmV_base : ∀ (W : Over V) (s : PV.obj (op W)),
      (mV (op W) s).base =
        eqToHom ((Functor.congr_obj hbase (op ((Over.map j).obj W))).trans
            (congrArg (fun X => Tp.singleObjSection.toFunctor.obj (op X)) (hObjW W))) ≫
          Stack.singleObjSectionLabel (P := Tp) (op ((Over.map (j ≫ b)).obj W))
            ((i.overTarget.app (op ((Over.map (j ≫ b)).obj W))).hom s) ≫
          eqToHom ((Functor.congr_obj hbase (op ((Over.map j).obj W))).trans
            (congrArg (fun X => Tp.singleObjSection.toFunctor.obj (op X)) (hObjW W))).symm := by
    intro W s
    rw [hmV_def (op W) s]
    change (eV.hom.app (op W)).base ≫
        (MV.map (Stack.singleObjSectionLabel (P := PV) (op W) s)).base ≫
        (eV.inv.app (op W)).base = _
    rw [(heV_base (op W)).1, (heV_base (op W)).2]
    have hMV_map : (MV.map (Stack.singleObjSectionLabel (P := PV) (op W) s)).base =
        eqToHom (Functor.congr_obj hLy_forget _) ≫
          (fixedLabelsToAction i.overTarget (Over.mk (j ≫ b))).map
            (preV.map (Stack.singleObjSectionLabel (P := PV) (op W) s)) ≫
          eqToHom (Functor.congr_obj hLy_forget _).symm :=
      Functor.congr_hom hLy_forget (preV.map (Stack.singleObjSectionLabel (P := PV) (op W) s))
    have hfl : (fixedLabelsToAction i.overTarget (Over.mk (j ≫ b))).map
          (preV.map (Stack.singleObjSectionLabel (P := PV) (op W) s)) =
        eqToHom (fixedLabelsToAction_obj i.overTarget (Over.mk (j ≫ b)) _) ≫
          Stack.singleObjSectionLabel (P := Tp) (op ((Over.map (j ≫ b)).obj W))
            ((i.overTarget.app (op ((Over.map (j ≫ b)).obj W))).hom s) ≫
          eqToHom (fixedLabelsToAction_obj i.overTarget (Over.mk (j ≫ b)) _).symm := by
      refine (fixedLabelsToAction_map i.overTarget (Over.mk (j ≫ b)) _).trans ?_
      have hid_base : (preV.map (Stack.singleObjSectionLabel (P := PV) (op W) s)).base.unop.left.op =
          𝟙 (op ((Over.map (j ≫ b)).obj W)) := rfl
      rw [hid_base, Tp.singleObjSection.toFunctor.map_id]
      change eqToHom _ ≫ 𝟙 _ ≫
          Stack.singleObjSectionLabel (P := Tp) (op ((Over.map (j ≫ b)).obj W))
            ((i.overTarget.app (op ((Over.map (j ≫ b)).obj W))).hom s) ≫ eqToHom _ = _
      rw [Category.id_comp]
    rw [hMV_map, hfl]
    exact collapse_conj3 _ _ _ _ _ _ _
  have hWD : ∀ (D : Over U) (v : D.left ⟶ V), v ≫ j = D.hom →
      (Over.map j).obj (Over.mk v) = D := by
    intro ⟨Dl, ⟨⟨⟩⟩, Dh⟩ v hv
    change Over.mk (v ≫ j) = Over.mk Dh
    rw [hv]
  have hW_S : ∀ (D : Over U) (v : D.left ⟶ V) (hv : v ≫ j = D.hom),
      (Over.map (j ≫ b)).obj (Over.mk v) = (Over.map b).obj D :=
    fun D v hv => (hObjW (Over.mk v)).symm.trans (congrArg (Over.map b).obj (hWD D v hv))
  let sOf (D : Over U) (v : D.left ⟶ V) (hv : v ≫ j = D.hom) (a : D ⟶ H.X) :
      PV.obj (op (Over.mk v)) :=
    (i.presheaf.map (eqToHom (congrArg op (hW_S D v hv).symm))).hom (pts D a)
  let mOut (D : Over U) (v : D.left ⟶ V) (hv : v ≫ j = D.hom) (a : D ⟶ H.X) :
      {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a} :=
    ⟨eqToHom (congrArg (fun X => Z.obj (op X)) (hWD D v hv).symm) ≫
        mV (op (Over.mk v)) (sOf D v hv a) ≫
        eqToHom (congrArg (fun X => Z.obj (op X)) (hWD D v hv)), by
      rw [groth_conj_base, hmV_base (Over.mk v) (sOf D v hv a), hlabel D a]
      have hnat_ot : (Tp.map (eqToHom (congrArg op (hW_S D v hv).symm))).hom
            ((i.overTarget.app (op ((Over.map b).obj D))).hom (pts D a)) =
          (i.overTarget.app (op ((Over.map (j ≫ b)).obj (Over.mk v)))).hom (sOf D v hv a) :=
        congrArg (fun φ : i.presheaf.obj (op ((Over.map b).obj D)) ⟶
            Tp.obj (op ((Over.map (j ≫ b)).obj (Over.mk v))) => φ.hom (pts D a))
          (i.overTarget.naturality (eqToHom (congrArg op (hW_S D v hv).symm))).symm
      have hlbl := singleObjSectionLabel_congr (congrArg op (hW_S D v hv).symm)
        ((i.overTarget.app (op ((Over.map b).obj D))).hom (pts D a)) _ hnat_ot
      rw [← hlbl]
      exact (collapse_conj2 _ _ _ _ _).trans (collapse_conj2 _ _ _ _ _).symm⟩
  refine ⟨mOut, ?_, ?_, ?_⟩
  · dsimp only [mOut, sOf]
    rw [map_one, map_one, hmV_one, Category.id_comp, eqToHom_trans, eqToHom_refl]
  · intro D v hv a c
    dsimp only [mOut, sOf]
    rw [map_mul, map_mul, hi_mul_comm _ _ _, ← hmV_mul]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · intro D E f v hv a
    let Wd : Over V := Over.mk v
    let We : Over V := Over.mk (f.left ≫ v)
    have hvE : (f.left ≫ v) ≫ j = E.hom := by rw [Category.assoc, hv, Over.w]
    let fV : We ⟶ Wd := Over.homMk f.left rfl
    have hfV : (Over.map j).map fV =
        eqToHom (hWD E (f.left ≫ v) hvE) ≫ f ≫ eqToHom (hWD D v hv).symm := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, Over.eqToHom_left]
      exact (Category.id_comp _).symm.trans (Category.comp_id _).symm
    have hZf : ZV.map fV.op =
        eqToHom (congrArg (fun X => Z.obj (op X)) (hWD D v hv)) ≫
          Z.map f.op ≫
          eqToHom (congrArg (fun X => Z.obj (op X)) (hWD E (f.left ≫ v) hvE).symm) := by
      have h2 : (Over.map j).op.map fV.op =
          eqToHom (congrArg op (hWD D v hv)) ≫ f.op ≫
            eqToHom (congrArg op (hWD E (f.left ≫ v) hvE).symm) := by
        apply Quiver.Hom.unop_inj
        simp only [unop_comp, Quiver.Hom.unop_op, eqToHom_unop, Category.assoc]
        exact hfV
      change Z.map ((Over.map j).op.map fV.op) = _
      rw [h2, Z.map_comp, Z.map_comp, eqToHom_map, eqToHom_map]
    have hsV : (PV.map fV.op).hom (sOf D v hv a) = sOf E (f.left ≫ v) hvE (f ≫ a) := by
      dsimp only [PV, sOf, Functor.comp_map]
      rw [pts_nat f a]
      change (i.presheaf.map (eqToHom (congrArg op (hW_S D v hv).symm)) ≫
          i.presheaf.map ((Over.map (j ≫ b)).map fV).op).hom (pts D a) =
        (i.presheaf.map ((Over.map b).map f).op ≫
          i.presheaf.map (eqToHom (congrArg op (hW_S E (f.left ≫ v) hvE).symm))).hom (pts D a)
      refine congrArg (fun φ : i.presheaf.obj (op ((Over.map b).obj D)) ⟶ _ => φ.hom (pts D a)) ?_
      rw [← i.presheaf.map_comp, ← i.presheaf.map_comp]
      congr 1
      apply Quiver.Hom.unop_inj
      apply Over.OverMorphism.ext
      simp only [unop_comp, Quiver.Hom.unop_op, Over.comp_left, eqToHom_unop,
        Over.eqToHom_left]
      have h1 : eqToHom (congrArg Over.left (hW_S D v hv)) = 𝟙 D.left := eqToHom_refl _ _
      have h2 : eqToHom (congrArg Over.left (hW_S E (f.left ≫ v) hvE)) = 𝟙 E.left :=
        eqToHom_refl _ _
      rw [h1, h2]
      exact (Category.comp_id f.left).trans (Category.id_comp f.left).symm
    have hnatV := hmV_nat fV.op (sOf D v hv a)
    rw [hZf, hsV] at hnatV
    dsimp only [mOut]
    have hstep := congrArg (fun g =>
      eqToHom (congrArg (fun X => Z.obj (op X)) (hWD D v hv).symm) ≫ g ≫
        eqToHom (congrArg (fun X => Z.obj (op X)) (hWD E (f.left ≫ v) hvE))) hnatV
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using hstep

end HodgeAtoms
