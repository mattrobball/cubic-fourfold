module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.eq_of_comp_fiberInclusion

public section

open CategoryTheory Opposite
open scoped Bicategory

universe r w z

namespace HodgeAtoms

variable {C : Type*} [Category C]

private theorem grothendieck_pre_congr {D D' : Type*} [Category D] [Category D'] (P : D ⥤ Cat)
    {G₁ G₂ : D' ⥤ D} (h : G₁ = G₂) :
    Grothendieck.pre P G₁ = Grothendieck.map (eqToHom (congrArg (· ⋙ P) h)) ⋙
      Grothendieck.pre P G₂ := by
  subst h
  rw [eqToHom_refl, Grothendieck.map_id_eq]
  rfl

/-- Change of labels is strictly functorial in the test arrow and the group homomorphism. -/
@[blueprint "HodgeAtoms.changeFixedLabels_comp"]
theorem changeFixedLabels_comp {H K M : Cᵒᵖ ⥤ GrpCat.{r}} (σ : K ⟶ H) (σ' : M ⟶ K)
    {W V U : C} (f : V ⟶ U) (g : W ⟶ V) :
    changeFixedLabels σ' g ⋙ changeFixedLabels σ f = changeFixedLabels (σ' ≫ σ) (g ≫ f) := by
  unfold changeFixedLabels
  have hop : (Over.map (g ≫ f)).op = (Over.map g).op ⋙ (Over.map f).op := by
    rw [Over.mapComp_eq]; rfl
  rw [grothendieck_pre_congr _ hop, eqToHom_refl, Grothendieck.map_id_eq, Functor.id_comp,
    Grothendieck.pre_comp, Functor.whiskerRight_comp, Functor.whiskerLeft_comp,
    Grothendieck.map_comp_eq]
  rfl

/-- Restriction of coherent fixed objects is strictly functorial. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.restrict_comp"]
theorem HomotopyFixedFiber.restrict_comp {G H K M : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (σ : K ⟶ H) (τ : K ⟶ G) (h : σ ≫ ρ = τ)
    (σ' : M ⟶ K) (τ' : M ⟶ G) (h' : σ' ≫ τ = τ')
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    {W V U : C} (f : V ⟶ U) (g : W ⟶ V) :
    HomotopyFixedFiber.restrict ρ σ τ h A f ⋙ HomotopyFixedFiber.restrict τ σ' τ' h' A g =
      HomotopyFixedFiber.restrict ρ (σ' ≫ σ) τ' (by rw [Category.assoc, h, h']) A (g ≫ f) := by
  apply HodgeAtoms.Stack.eq_of_comp_fiberInclusion
  change Functor.Fiber.fiberInclusion ⋙
      (Functor.whiskeringLeft _ _ _).obj (changeFixedLabels σ' g ⋙ changeFixedLabels σ f) =
    Functor.Fiber.fiberInclusion ⋙
      (Functor.whiskeringLeft _ _ _).obj (changeFixedLabels (σ' ≫ σ) (g ≫ f))
  rw [changeFixedLabels_comp]

/-- Change of labels along identities is the identity functor. -/
@[blueprint "HodgeAtoms.changeFixedLabels_id"]
theorem changeFixedLabels_id (H : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) :
    changeFixedLabels (𝟙 H) (𝟙 U) = 𝟭 _ := by
  unfold changeFixedLabels
  have hop : (Over.map (𝟙 U)).op = 𝟭 _ := by
    rw [Over.mapId_eq]; rfl
  rw [grothendieck_pre_congr _ hop, eqToHom_refl, Grothendieck.map_id_eq, Functor.id_comp,
    Functor.whiskerRight_id', Functor.whiskerLeft_id', Grothendieck.map_id_eq]
  rfl

/-- Restriction of coherent fixed objects along identities is the identity functor. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.restrict_id"]
theorem HomotopyFixedFiber.restrict_id {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F) (U : C) :
    HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _) A (𝟙 U) = 𝟭 _ := by
  apply HodgeAtoms.Stack.eq_of_comp_fiberInclusion
  change Functor.Fiber.fiberInclusion ⋙
      (Functor.whiskeringLeft _ _ _).obj (changeFixedLabels (𝟙 H) (𝟙 U)) = _
  rw [changeFixedLabels_id]
  rfl

/-- Restriction of coherent fixed objects depends only on the homomorphism and the arrow. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.restrict_congr"]
theorem HomotopyFixedFiber.restrict_congr {G H K : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) {σ σ' : K ⟶ H} (τ : K ⟶ G) (h : σ ≫ ρ = τ) (h' : σ' ≫ ρ = τ)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    {V U : C} {f f' : V ⟶ U} (hσ : σ = σ') (hf : f = f') :
    HomotopyFixedFiber.restrict ρ σ τ h A f = HomotopyFixedFiber.restrict ρ σ' τ h' A f' := by
  subst hσ hf
  rfl

/-- Change of groups on coherent fixed objects commutes with restriction along test arrows. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.restrict_change_comm"]
theorem HomotopyFixedFiber.restrict_change_comm {G H K : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (σ : K ⟶ H) (τ : K ⟶ G) (h : σ ≫ ρ = τ)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    {V U : C} (f : V ⟶ U) :
    HomotopyFixedFiber.restrict ρ σ τ h A (𝟙 U) ⋙
        HomotopyFixedFiber.restrict τ (𝟙 K) τ (Category.id_comp _) A f =
      HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _) A f ⋙
        HomotopyFixedFiber.restrict ρ σ τ h A (𝟙 V) := by
  rw [HomotopyFixedFiber.restrict_comp, HomotopyFixedFiber.restrict_comp]
  exact HomotopyFixedFiber.restrict_congr _ _ _ _ _ (by simp) (by simp)

/-- Change of groups along the identity arrow keeps the identity label. -/
@[blueprint "HodgeAtoms.changeFixedLabels_obj_identity"]
theorem changeFixedLabels_obj_identity {H K : Cᵒᵖ ⥤ GrpCat.{r}} (σ : K ⟶ H) (U : C) :
    (changeFixedLabels σ (𝟙 U)).obj (fixedLabelIdentity K U) = fixedLabelIdentity H U := by
  unfold changeFixedLabels fixedLabelIdentity
  change (⟨op (Over.mk (𝟙 U ≫ 𝟙 U)), SingleObj.star _⟩ : FixedLabels H U) =
    ⟨op (Over.mk (𝟙 U)), SingleObj.star _⟩
  congr 1
  simp

/-- Evaluating after change of groups at the same test object is evaluation. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.restrict_comp_evaluate"]
theorem HomotopyFixedFiber.restrict_comp_evaluate {G H K : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (σ : K ⟶ H) (τ : K ⟶ G) (h : σ ≫ ρ = τ)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F) (U : C) :
    HomotopyFixedFiber.restrict ρ σ τ h A (𝟙 U) ⋙ HomotopyFixedFiber.evaluate τ A U =
      HomotopyFixedFiber.evaluate ρ A U := by
  unfold HomotopyFixedFiber.evaluate
  change Functor.Fiber.fiberInclusion ⋙ (Functor.whiskeringLeft _ _ _).obj (changeFixedLabels σ (𝟙 U)) ⋙
    (CategoryTheory.evaluation _ _).obj (fixedLabelIdentity K U) = _
  change Functor.Fiber.fiberInclusion ⋙
    (CategoryTheory.evaluation _ _).obj ((changeFixedLabels σ (𝟙 U)).obj (fixedLabelIdentity K U)) = _
  rw [changeFixedLabels_obj_identity]
  rfl

private theorem cat_eqToHom_map_injective {C D : Cat.{w, z}} (h : C = D) {x y : C} (f g : x ⟶ y)
    (e : (eqToHom h).toFunctor.map f = (eqToHom h).toFunctor.map g) : f = g := by
  subst h; simpa using e

/-- Including a fibre into the total action category is faithful. -/
@[blueprint "HodgeAtoms.actionFiberInclusion_map_injective"]
theorem actionFiberInclusion_map_injective {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F) (U : C)
    {x y : F.obj ⟨op U⟩} (f g : x ⟶ y)
    (h : (actionFiberInclusion A U).map f = (actionFiberInclusion A U).map g) : f = g := by
  have hf := Pseudofunctor.Grothendieck.Hom.congr h
  unfold actionFiberInclusion at hf
  simp only [Functor.comp_map, eqToHom_refl, Category.id_comp] at hf
  apply cat_eqToHom_map_injective _ f g
  exact (Iso.cancel_iso_hom_left ((Cat.Hom.toNatIso (A.action.mapId _)).app _) _ _).1 hf

private theorem cat_eqToHom_obj_injective {C D : Cat.{w, z}} (h : C = D) {x y : C}
    (e : (eqToHom h).toFunctor.obj x = (eqToHom h).toFunctor.obj y) : x = y := by
  subst h; simpa using e

/-- Functors into a fibre agree once included into the total action category. -/
@[blueprint "HodgeAtoms.actionFiberInclusion_cancel"]
theorem actionFiberInclusion_cancel {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F) (U : C)
    {D : Type*} [Category D] {L₁ L₂ : D ⥤ F.obj ⟨op U⟩}
    (h : L₁ ⋙ actionFiberInclusion A U = L₂ ⋙ actionFiberInclusion A U) : L₁ = L₂ := by
  fapply CategoryTheory.Functor.ext
  · intro d
    have hd := Functor.congr_obj h d
    unfold actionFiberInclusion at hd
    exact cat_eqToHom_obj_injective _ (eq_of_heq (Pseudofunctor.Grothendieck.ext_iff.1 hd).2)
  · intro d e f
    apply actionFiberInclusion_map_injective A U
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h f

set_option backward.isDefEq.respectTransparency false in
private def fibIncl {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}} (q : 𝒮) : P.obj ⟨q⟩ ⥤ Pseudofunctor.Grothendieck P where
  obj x := ⟨q, x⟩
  map {x y} f := ⟨𝟙 q, (P.mapId ⟨q⟩).hom.toNatTrans.app x ≫ f⟩
  map_id x := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    simp only [Pseudofunctor.Grothendieck.categoryStruct_id_fiber, eqToHom_refl, Category.id_comp]
    exact Category.comp_id _
  map_comp {x y z} f g := by
    apply Pseudofunctor.Grothendieck.Hom.ext _ _ (by simp)
    let a : Pseudofunctor.Grothendieck P := ⟨q, x⟩
    have hid := Pseudofunctor.Grothendieck.Hom.congr (Category.id_comp (𝟙 a))
    let M := (P.map (𝟙 (⟨q⟩ : LocallyDiscrete _))).toFunctor
    let η : M ⟶ 𝟭 _ := (P.mapId ⟨q⟩).hom.toNatTrans
    let b : LocallyDiscrete 𝒮 := ⟨q⟩
    let c := (P.mapComp (𝟙 b) (𝟙 b)).hom.toNatTrans.app x
    change c ≫ M.map (η.app x) ≫ η.app x = eqToHom _ ≫ η.app x at hid
    change eqToHom _ ≫ η.app x ≫ f ≫ g =
      c ≫ M.map (η.app x ≫ f) ≫ η.app y ≫ g
    have natural := η.naturality f
    change M.map f ≫ η.app y = η.app x ≫ f at natural
    rw [CategoryTheory.Functor.map_comp, Category.assoc]
    erw [reassoc_of% natural]
    simpa only [Category.assoc] using congrArg (· ≫ f ≫ g) hid.symm

private theorem fibIncl_map_base {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}} (q : 𝒮) {x y : P.obj ⟨q⟩} (f : x ⟶ y) :
    ((fibIncl (P := P) q).map f).base = 𝟙 q := rfl

private theorem grothendieck_eqToHom_base {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}} {a b : Pseudofunctor.Grothendieck P} (h : a = b) :
    (eqToHom h).base = eqToHom (congrArg Pseudofunctor.Grothendieck.base h) := by
  subst h; rfl

private def fibPre {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}} (q : 𝒮) {x y : P.obj ⟨q⟩} (φ : (fibIncl (P := P) q).obj x ⟶ (fibIncl (P := P) q).obj y)
    (h : φ.base = 𝟙 q) : x ⟶ y :=
  (P.mapId ⟨q⟩).inv.toNatTrans.app x ≫
    eqToHom (by rw [h]; rfl) ≫ φ.fiber

private theorem fibIncl_map_fibPre {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}} (q : 𝒮) {x y : P.obj ⟨q⟩} (φ : (fibIncl (P := P) q).obj x ⟶ (fibIncl (P := P) q).obj y)
    (h : φ.base = 𝟙 q) : (fibIncl (P := P) q).map (fibPre q φ h) = φ := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ h.symm ?_
  change _ ≫ (P.mapId ⟨q⟩).hom.toNatTrans.app x ≫ (P.mapId ⟨q⟩).inv.toNatTrans.app x ≫ _ = _
  erw [(Cat.Hom.toNatIso (P.mapId ⟨q⟩)).hom_inv_id_app_assoc x]
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private theorem fibIncl_map_injective {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}} (q : 𝒮) {x y : P.obj ⟨q⟩} (f g : x ⟶ y)
    (h : (fibIncl (P := P) q).map f = (fibIncl (P := P) q).map g) : f = g := by
  have hf := Pseudofunctor.Grothendieck.Hom.congr h
  dsimp only [fibIncl] at hf
  erw [eqToHom_refl, Category.id_comp] at hf
  exact (Iso.cancel_iso_hom_left ((Cat.Hom.toNatIso (P.mapId _)).app _) _ _).1 hf

private theorem fibIncl_lift {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}} (q : 𝒮) {D : Type*} [Category D] (M : D ⥤ Pseudofunctor.Grothendieck P)
    (hM : M ⋙ Pseudofunctor.Grothendieck.forget P = (Functor.const D).obj q) :
    ∃ M' : D ⥤ P.obj ⟨q⟩, M' ⋙ fibIncl (P := P) q = M := by
  have hx : ∀ d, ∃ x, (fibIncl (P := P) q).obj x = M.obj d := by
    intro d
    have hb : (M.obj d).base = q := Functor.congr_obj hM d
    generalize M.obj d = a at hb ⊢
    obtain ⟨b, f⟩ := a
    dsimp only at hb
    subst hb
    exact ⟨f, rfl⟩
  choose o ho using hx
  have hbase : ∀ {d d' : D} (g : d ⟶ d'),
      (eqToHom (ho d) ≫ M.map g ≫ eqToHom (ho d').symm).base = 𝟙 q := by
    intro d d' g
    have hg := Functor.congr_hom hM g
    simp only [Functor.comp_map, Pseudofunctor.Grothendieck.forget_map,
      Functor.const_obj_map] at hg
    change (eqToHom (ho d)).base ≫ (M.map g).base ≫ (eqToHom (ho d').symm).base = _
    rw [grothendieck_eqToHom_base, grothendieck_eqToHom_base, hg]
    erw [Category.id_comp, eqToHom_trans, eqToHom_trans]
    repeat erw [eqToHom_trans]
    exact eqToHom_refl (C := 𝒮) q _
  refine ⟨{ obj := o, map := fun g => fibPre q _ (hbase g), map_id := ?_, map_comp := ?_ }, ?_⟩
  · intro d
    apply fibIncl_map_injective
    rw [fibIncl_map_fibPre, (fibIncl (P := P) q).map_id]
    simp
  · intro d d' d'' g g'
    apply fibIncl_map_injective
    rw [(fibIncl (P := P) q).map_comp, fibIncl_map_fibPre, fibIncl_map_fibPre, fibIncl_map_fibPre]
    simp
  · fapply CategoryTheory.Functor.ext
    · exact ho
    · intro d d' g
      change (fibIncl (P := P) q).map (fibPre q _ (hbase g)) = _
      rw [fibIncl_map_fibPre]

private theorem cat_eqToHom_symm_comp {C₁ C₂ : Cat.{w, z}} (h : C₁ = C₂) :
    (eqToHom h.symm).toFunctor ⋙ (eqToHom h).toFunctor = 𝟭 C₂ := by
  subst h; rfl

/-- A functor into the total action category lying over the identity-labelled base object
over U factors through the inclusion of the fibre at U. -/
@[blueprint "HodgeAtoms.actionFiberInclusion_lift"]
theorem actionFiberInclusion_lift {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F) (U : C)
    {D : Type*} [Category D] (M : D ⥤ A.action.Grothendieck)
    (hM : M ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Functor.const D).obj (G.singleObjSection.toFunctor.obj (op U))) :
    ∃ M' : D ⥤ F.obj ⟨op U⟩, M' ⋙ actionFiberInclusion A U = M := by
  obtain ⟨M'', hM''⟩ := fibIncl_lift (P := A.action) _ M hM
  have h : F.obj ⟨op U⟩ = A.action.obj ⟨G.singleObjSection.toFunctor.obj (op U)⟩ :=
    congrArg (fun P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z} => P.obj ⟨op U⟩) A.restrict.symm
  have hI : actionFiberInclusion A U = (eqToHom h).toFunctor ⋙ fibIncl (P := A.action) _ := rfl
  refine ⟨M'' ⋙ (eqToHom h.symm).toFunctor, ?_⟩
  rw [hI, Functor.assoc, ← Functor.assoc (eqToHom h.symm).toFunctor, cat_eqToHom_symm_comp,
    Functor.id_comp, hM'']

/-- Evaluating a fixed object at the identity label lands over the identity-labelled base
object over U. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.evaluate_comp_forget"]
theorem HomotopyFixedFiber.evaluate_comp_forget {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F) (U : C) :
    HomotopyFixedFiber.evaluate ρ A U ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Functor.const _).obj (G.singleObjSection.toFunctor.obj (op U)) := by
  have hc := Functor.Fiber.fiberInclusion_comp_eq_const
    (p := (Functor.whiskeringRight (FixedLabels H U) _ _).obj
      (Pseudofunctor.Grothendieck.forget A.action)) (S := fixedLabelsToAction ρ U)
  have e : HomotopyFixedFiber.evaluate ρ A U ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Functor.Fiber.fiberInclusion ⋙ (Functor.whiskeringRight (FixedLabels H U) _ _).obj
        (Pseudofunctor.Grothendieck.forget A.action)) ⋙
        (CategoryTheory.evaluation _ _).obj (fixedLabelIdentity H U) := rfl
  rw [e, hc]
  rfl

/-- Evaluation of fixed objects at the identity label factors through the fibre at U. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.evaluate_lift"]
theorem HomotopyFixedFiber.evaluate_lift {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F) (U : C) :
    ∃ E : HomotopyFixedFiber ρ A U ⥤ F.obj ⟨op U⟩,
      E ⋙ actionFiberInclusion A U = HomotopyFixedFiber.evaluate ρ A U :=
  actionFiberInclusion_lift A U _ (HomotopyFixedFiber.evaluate_comp_forget ρ A U)

set_option backward.isDefEq.respectTransparency false in
/-- The identity-label pullback arrow maps to the image of the test arrow under the
identity-section functor. -/
@[blueprint "HodgeAtoms.fixedLabelsToAction_map_pullback"]
theorem fixedLabelsToAction_map_pullback {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) {V U : C}
    (f : V ⟶ U) :
    (fixedLabelsToAction ρ U).map (fixedLabelPullback H f) =
      eqToHom (by rfl) ≫ G.singleObjSection.toFunctor.map f.op ≫ eqToHom (by rfl) := by
  fapply Grothendieck.ext
  · simp [fixedLabelsToAction, fixedLabelPullback, Grothendieck.toTransport]
  · simp [fixedLabelsToAction, fixedLabelPullback, Grothendieck.toTransport]
    change (1 : G.obj (op V)) = (G.map (𝟙 (op V))).hom 1
    rw [map_one]

@[blueprint "HodgeAtoms.groth_conj_base"]
theorem groth_conj_base {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}}
    {a a' b b' : Pseudofunctor.Grothendieck P} (e : a' = a) (φ : a ⟶ b) (e' : b = b') :
    (eqToHom e ≫ φ ≫ eqToHom e').base =
      eqToHom (congrArg Pseudofunctor.Grothendieck.base e) ≫ φ.base ≫
        eqToHom (congrArg Pseudofunctor.Grothendieck.base e') := by
  subst e e'; simp

private theorem conj_collapse {D : Type*} [Category D] {a a' a'' b b' b'' : D} (S : a ⟶ b)
    (M : a' ⟶ b') (N : a'' ⟶ b'') (p : a'' = a') (q : b' = b'') (r : a' = a) (s : b = b')
    (t : a = a'') (u : b'' = b) (hN : N = eqToHom p ≫ M ≫ eqToHom q)
    (hM : M = eqToHom r ≫ S ≫ eqToHom s) : eqToHom t ≫ N ≫ eqToHom u = S := by
  subst hN hM; subst p q r s; simp

@[blueprint "HodgeAtoms.groth_conj_fiber_heq"]
theorem groth_conj_fiber_heq {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}}
    {a a' b b' : Pseudofunctor.Grothendieck P} (e : a' = a) (φ : a ⟶ b) (e' : b = b') :
    HEq (eqToHom e ≫ φ ≫ eqToHom e').fiber φ.fiber := by
  subst e e'; rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
attribute [local simp] PrelaxFunctor.map₂_eqToHom in
@[blueprint "HodgeAtoms.groth_incl_comp"]
theorem groth_incl_comp {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}}
    {q : 𝒮} {a b : P.obj ⟨q⟩} (g : a ⟶ b) {c : Pseudofunctor.Grothendieck P}
    (ψ : (⟨q, b⟩ : Pseudofunctor.Grothendieck P) ⟶ c) :
    (⟨𝟙 q, (P.mapId ⟨q⟩).hom.toNatTrans.app a ≫ g⟩ :
        (⟨q, a⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨q, b⟩) ≫ ψ =
      ⟨ψ.base, (P.map ψ.base.toLoc).toFunctor.map g ≫ ψ.fiber⟩ := by
  fapply Pseudofunctor.Grothendieck.Hom.ext
  · simp
  · simp [P.mapComp_id_left_hom_app, Bicategory.Strict.leftUnitor_eqToIso]
    rw [← Functor.map_comp_assoc]
    erw [(Cat.Hom.toNatIso (P.mapId ⟨q⟩)).inv_hom_id_app a]
    erw [CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
attribute [local simp] PrelaxFunctor.map₂_eqToHom in
@[blueprint "HodgeAtoms.groth_comp_incl"]
theorem groth_comp_incl {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}}
    {q : 𝒮} {a b : P.obj ⟨q⟩} (h : a ⟶ b) {c : Pseudofunctor.Grothendieck P}
    (ψ : c ⟶ (⟨q, a⟩ : Pseudofunctor.Grothendieck P)) :
    ψ ≫ (⟨𝟙 q, (P.mapId ⟨q⟩).hom.toNatTrans.app a ≫ h⟩ :
        (⟨q, a⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨q, b⟩) =
      ⟨ψ.base, ψ.fiber ≫ h⟩ := by
  fapply Pseudofunctor.Grothendieck.Hom.ext
  · simp
  · simp [P.mapComp_id_right_hom_app, Bicategory.Strict.rightUnitor_eqToIso]

private theorem groth_square_fiber {𝒮 : Type*} [Category 𝒮] {P : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{w, z}}
    {s t : 𝒮} (β β' β0 : s ⟶ t) (hβ : β = β0) (hβ' : β' = β0) {a b : P.obj ⟨s⟩} (g : a ⟶ b)
    {c d : P.obj ⟨t⟩} (φ : (P.map β.toLoc).toFunctor.obj a ⟶ c)
    (φ' : (P.map β'.toLoc).toFunctor.obj b ⟶ d) (h : c ⟶ d)
    (E : (⟨β', (P.map β'.toLoc).toFunctor.map g ≫ φ'⟩ :
        (⟨s, a⟩ : Pseudofunctor.Grothendieck P) ⟶ ⟨t, d⟩) = ⟨β, φ ≫ h⟩) :
    (P.map β0.toLoc).toFunctor.map g ≫ eqToHom (by rw [hβ']) ≫ φ' =
      (eqToHom (by rw [hβ]) ≫ φ) ≫ h := by
  subst hβ hβ'
  have hE := Pseudofunctor.Grothendieck.Hom.congr E
  simp only [eqToHom_refl, Category.id_comp] at hE ⊢
  exact hE

/-- The identity-label pullback arrows of fixed objects give a natural transformation from
evaluation over U followed by restriction along f to restriction of fixed objects followed by
evaluation over V. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.pullback_natTrans"]
theorem HomotopyFixedFiber.pullback_natTrans {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    {V U : C} (f : V ⟶ U)
    (EU : HomotopyFixedFiber ρ A U ⥤ F.obj ⟨op U⟩)
    (hU : EU ⋙ actionFiberInclusion A U = HomotopyFixedFiber.evaluate ρ A U)
    (EV : HomotopyFixedFiber ρ A V ⥤ F.obj ⟨op V⟩)
    (hV : EV ⋙ actionFiberInclusion A V = HomotopyFixedFiber.evaluate ρ A V) :
    ∃ N : EU ⋙ (F.map ⟨f.op⟩).toFunctor ⟶
        HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f ⋙ EV,
      ∀ x, HEq (N.app x)
        (((HomotopyFixedFiber.inclusion ρ A U).obj x).map (fixedLabelPullback H f)).fiber := by
  obtain ⟨act, hr⟩ := A
  subst hr
  let A : CoherentGroupPresheafAction G (G.singleObjSection.toFunctor.toPseudofunctor.comp act) :=
    ⟨act, rfl⟩
  have eU : ∀ x, (actionFiberInclusion A U).obj (EU.obj x) =
      ((HomotopyFixedFiber.inclusion ρ A U).obj x).obj (fixedLabelIdentity H U) :=
    fun x => Functor.congr_obj hU x
  have eV : ∀ x, (actionFiberInclusion A V).obj (EV.obj
      ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f).obj x)) =
      ((HomotopyFixedFiber.inclusion ρ A U).obj x).obj
        ((changeFixedLabels (𝟙 H) f).obj (fixedLabelIdentity H V)) :=
    fun x => Functor.congr_obj hV _
  let ψ : ∀ x, (actionFiberInclusion A U).obj (EU.obj x) ⟶ (actionFiberInclusion A V).obj (EV.obj
      ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f).obj x)) := fun x =>
    eqToHom (eU x) ≫ ((HomotopyFixedFiber.inclusion ρ A U).obj x).map (fixedLabelPullback H f) ≫
      eqToHom (eV x).symm
  have hψ : ∀ x, (ψ x).base = G.singleObjSection.toFunctor.map f.op := by
    intro x
    have hx := Functor.congr_hom (Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const ρ A U) x)
      (fixedLabelPullback H f)
    simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.const_obj_obj,
      Functor.comp_map, Pseudofunctor.Grothendieck.forget_map] at hx
    exact (groth_conj_base _ _ _).trans
      (conj_collapse _ _ _ _ _ _ _ _ _ hx (fixedLabelsToAction_map_pullback ρ f))
  have hF : ∀ x, ((G.singleObjSection.toFunctor.toPseudofunctor.comp act).map ⟨f.op⟩).toFunctor.obj (EU.obj x) =
      (A.action.map (ψ x).base.toLoc).toFunctor.obj ((actionFiberInclusion A U).obj (EU.obj x)).fiber := by
    intro x
    rw [hψ x]
    rfl
  refine ⟨{ app := fun x => eqToHom (hF x) ≫ (ψ x).fiber, naturality := ?_ }, ?_⟩
  · intro x y α
    have hUα := Functor.congr_hom hU α
    have hVα := Functor.congr_hom hV
      ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f).map α)
    have nat := ((HomotopyFixedFiber.inclusion ρ A U).map α).naturality (fixedLabelPullback H f)
    have E1 : (actionFiberInclusion A U).map (EU.map α) ≫ ψ y =
        ψ x ≫ (actionFiberInclusion A V).map
          (EV.map ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f).map α)) := by
      rw [Functor.comp_map] at hUα hVα
      rw [hUα, hVα]
      simp only [ψ, Category.assoc, eqToHom_trans_assoc]
      repeat erw [eqToHom_refl]
      repeat erw [Category.id_comp]
      repeat erw [Category.comp_id]
      erw [reassoc_of% nat.symm]
      rfl
    have E2 : (⟨𝟙 _, (act.mapId _).hom.toNatTrans.app _ ≫ EU.map α⟩ :
        (⟨_, EU.obj x⟩ : Pseudofunctor.Grothendieck act) ⟶ ⟨_, EU.obj y⟩) ≫ ψ y =
        ψ x ≫ (⟨𝟙 _, (act.mapId _).hom.toNatTrans.app _ ≫ EV.map
          ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f).map α)⟩ :
        (⟨_, EV.obj ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f).obj x)⟩ :
          Pseudofunctor.Grothendieck act) ⟶
          ⟨_, EV.obj ((HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp ρ) A f).obj y)⟩) :=
      E1
    have E3 := (groth_incl_comp _ _).symm.trans (E2.trans (groth_comp_incl _ _))
    exact groth_square_fiber _ _ _ (hψ x) (hψ y) _ _ _ _ E3
  · intro x
    exact (eqToHom_comp_heq _ _).trans (groth_conj_fiber_heq _ _ _)

/-- The identity-label pullback arrow along an identity arrow is an identification. -/
@[blueprint "HodgeAtoms.fixedLabelPullback_id"]
theorem fixedLabelPullback_id (H : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) :
    fixedLabelPullback H (𝟙 U) =
      eqToHom (Functor.congr_obj (changeFixedLabels_id H U) (fixedLabelIdentity H U)).symm := by
  fapply Grothendieck.ext
  · simp [fixedLabelPullback, Grothendieck.toTransport]
    apply Quiver.Hom.unop_inj
    ext
    erw [eqToHom_unop, Over.eqToHom_left]
    exact (eqToHom_refl _ _).symm
  · simp [fixedLabelPullback, Grothendieck.toTransport]
    erw [Category.comp_id]

/-- Reading the functors of restricted fixed objects is precomposition with the change of labels. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.restrict_comp_inclusion"]
theorem HomotopyFixedFiber.restrict_comp_inclusion {G H K : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (σ : K ⟶ H) (τ : K ⟶ G) (h : σ ≫ ρ = τ)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    {V U : C} (f : V ⟶ U) :
    HomotopyFixedFiber.restrict ρ σ τ h A f ⋙ HomotopyFixedFiber.inclusion τ A V =
      HomotopyFixedFiber.inclusion ρ A U ⋙
        (Functor.whiskeringLeft _ _ _).obj (changeFixedLabels σ f) := by
  unfold HomotopyFixedFiber.inclusion
  rfl

/-- Evaluation of fixed objects reads their functors at the identity label object. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.evaluate_eq_inclusion_comp"]
theorem HomotopyFixedFiber.evaluate_eq_inclusion_comp {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F) (U : C) :
    HomotopyFixedFiber.evaluate ρ A U = HomotopyFixedFiber.inclusion ρ A U ⋙
      (CategoryTheory.evaluation _ _).obj (fixedLabelIdentity H U) := by
  unfold HomotopyFixedFiber.evaluate HomotopyFixedFiber.inclusion
  rfl

/-- The inclusion of a fibre into the total category of an action restricting strictly. -/
@[blueprint "HodgeAtoms.actionFiberInclusion_mk_map"]
theorem actionFiberInclusion_mk_map {G : Cᵒᵖ ⥤ GrpCat.{r}}
    (act : LocallyDiscrete (Grothendieck (deloopedPresheaf G)) ⥤ᵖ Cat.{w, z}) (U : C)
    {x y : act.obj ⟨G.singleObjSection.toFunctor.obj (op U)⟩} (f : x ⟶ y) :
    (actionFiberInclusion (F := G.singleObjSection.toFunctor.toPseudofunctor.comp act)
        ⟨act, rfl⟩ U).map f =
      (⟨𝟙 _, (act.mapId _).hom.toNatTrans.app x ≫ f⟩ :
        (⟨_, x⟩ : Pseudofunctor.Grothendieck act) ⟶ ⟨_, y⟩) := by
  unfold actionFiberInclusion
  rfl

/-- The loop labelled by the unit is the identity of the identity label object. -/
@[blueprint "HodgeAtoms.fixedLabelLoop_one"]
theorem fixedLabelLoop_one (H : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) :
    fixedLabelLoop H U 1 = 𝟙 _ := by
  unfold fixedLabelLoop fixedLabelIdentity
  fapply Grothendieck.ext
  · rfl
  · simp
    exact Category.comp_id _

private theorem singleObj_eqToHom_comp {M : Type r} [Monoid M] {a b c : SingleObj M}
    (h : a = b) (x : b ⟶ c) : eqToHom h ≫ x = x := by
  subst h
  exact Category.id_comp _




private theorem cat_eqToHom_app_comp {D E : Cat.{w, z}} {F G : D ⟶ E} (h : F = G) (X : D)
    {Y : E} (x : G.toFunctor.obj X ⟶ Y) :
    (eqToHom h).toNatTrans.app X ≫ x = eqToHom (by rw [h]) ≫ x := by
  subst h
  rw [eqToHom_refl, eqToHom_refl]
  rfl

private theorem delooped_mk_comp_mk {D : Type*} [Category D] (K : D ⥤ Cᵒᵖ)
    (H : Cᵒᵖ ⥤ GrpCat.{r}) {x y z : Grothendieck (K ⋙ deloopedPresheaf H)}
    (b₁ : x.base ⟶ y.base) (a : H.obj (K.obj y.base)) (b₂ : y.base ⟶ z.base)
    (c : H.obj (K.obj z.base)) :
    @Eq (x ⟶ z)
      (CategoryStruct.comp (obj := Grothendieck (K ⋙ deloopedPresheaf H)) (X := x) (Y := y)
        (Z := z) (Grothendieck.Hom.mk (X := x) (Y := y) b₁ a)
        (Grothendieck.Hom.mk (X := y) (Y := z) b₂ c))
      (Grothendieck.Hom.mk (X := x) (Y := z) (b₁ ≫ b₂) (c * (H.map (K.map b₂)).hom a)) := by
  refine Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp, Grothendieck.comp_fiber]
  exact (singleObj_eqToHom_comp _ _).trans (SingleObj.comp_as_mul _ _ _)

private theorem changeFixedLabels_map_mk (H : Cᵒᵖ ⥤ GrpCat.{r}) {V U : C} (f : V ⟶ U)
    {x y : FixedLabels H V} (b : x.base ⟶ y.base) (a : H.obj (op y.base.unop.left)) :
    (changeFixedLabels (𝟙 H) f).map (⟨b, a⟩ : x ⟶ y) =
      (⟨(Over.map f).op.map b, a⟩ :
        (⟨(Over.map f).op.obj x.base, x.fiber⟩ : FixedLabels H U) ⟶
          ⟨(Over.map f).op.obj y.base, y.fiber⟩) := by
  unfold changeFixedLabels
  refine Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  exact singleObj_eqToHom_comp (M := H.obj (op y.base.unop.left))
    (a := SingleObj.star _) (b := SingleObj.star _) (c := SingleObj.star _) rfl a

private theorem fixedLabelPullback_eq_mk (H : Cᵒᵖ ⥤ GrpCat.{r}) {V U : C} (f : V ⟶ U) :
    fixedLabelPullback H f =
      (Grothendieck.Hom.mk (X := (⟨op (Over.mk (𝟙 U)), SingleObj.star (H.obj (op U))⟩ :
          FixedLabels H U))
        (Y := ⟨op (Over.mk (𝟙 V ≫ f)), SingleObj.star (H.obj (op V))⟩)
        (Over.homMk (U := Over.mk (𝟙 V ≫ f)) (V := Over.mk (𝟙 U)) f (by simp)).op
        (1 : H.obj (op V))) := by
  unfold fixedLabelPullback
  rfl

private theorem fixedLabelLoop_eq_mk (H : Cᵒᵖ ⥤ GrpCat.{r}) (U : C) (t : H.obj (op U)) :
    fixedLabelLoop H U t =
      (Grothendieck.Hom.mk (X := (⟨op (Over.mk (𝟙 U)), SingleObj.star (H.obj (op U))⟩ :
          FixedLabels H U))
        (Y := ⟨op (Over.mk (𝟙 U)), SingleObj.star (H.obj (op U))⟩) (𝟙 _) t) := by
  unfold fixedLabelLoop
  rfl

private theorem fixedLabelPullback_loop_eq (H : Cᵒᵖ ⥤ GrpCat.{r}) {V U : C} (f : V ⟶ U)
    (t : H.obj (op V)) :
    fixedLabelPullback H f ≫ (changeFixedLabels (𝟙 H) f).map (fixedLabelLoop H V t) =
      (Grothendieck.Hom.mk (X := (⟨op (Over.mk (𝟙 U)), SingleObj.star (H.obj (op U))⟩ :
          FixedLabels H U))
        (Y := ⟨op (Over.mk (𝟙 V ≫ f)), SingleObj.star (H.obj (op V))⟩)
        (Over.homMk (U := Over.mk (𝟙 V ≫ f)) (V := Over.mk (𝟙 U)) f (by simp)).op t) := by
  rw [fixedLabelPullback_eq_mk, fixedLabelLoop_eq_mk]
  erw [changeFixedLabels_map_mk]
  refine (delooped_mk_comp_mk (Over.forget U).op H _ _ _ _).trans ?_
  refine Grothendieck.ext _ _ ?_ ?_
  · apply Quiver.Hom.unop_inj
    ext
    change (𝟙 V ≫ f) = f
    simp
  · refine (singleObj_eqToHom_comp _ _).trans ?_
    change t * (H.map (𝟙 (op V))).hom 1 = t
    rw [map_one, mul_one]

/-- Arrows out of the identity label object, composed of a pullback arrow and a loop, compose
by the multiplication of labels. -/
@[blueprint "HodgeAtoms.fixedLabelPullback_comp_loop"]
theorem fixedLabelPullback_comp_loop (H : Cᵒᵖ ⥤ GrpCat.{r}) {W V U : C} (f₁ : V ⟶ U)
    (f₂ : W ⟶ V) (t₁ : H.obj (op V)) (t₂ : H.obj (op W))
    (h : (changeFixedLabels (𝟙 H) (f₂ ≫ f₁)).obj (fixedLabelIdentity H W) =
      (changeFixedLabels (𝟙 H) f₁).obj
        ((changeFixedLabels (𝟙 H) f₂).obj (fixedLabelIdentity H W))) :
    (fixedLabelPullback H (f₂ ≫ f₁) ≫ (changeFixedLabels (𝟙 H) (f₂ ≫ f₁)).map
        (fixedLabelLoop H W (t₂ * (H.map f₂.op).hom t₁))) ≫ eqToHom h =
      (fixedLabelPullback H f₁ ≫ (changeFixedLabels (𝟙 H) f₁).map (fixedLabelLoop H V t₁)) ≫
        (changeFixedLabels (𝟙 H) f₁).map
          (fixedLabelPullback H f₂ ≫ (changeFixedLabels (𝟙 H) f₂).map (fixedLabelLoop H W t₂)) := by
  rw [fixedLabelPullback_loop_eq H (f₂ ≫ f₁), fixedLabelPullback_loop_eq H f₁,
    fixedLabelPullback_loop_eq H f₂]
  erw [changeFixedLabels_map_mk]
  unfold changeFixedLabels fixedLabelIdentity at *
  rw [Grothendieck.eqToHom_eq h]
  refine (delooped_mk_comp_mk (Over.forget U).op H _ _ _ _).trans
    (Eq.trans ?_ (delooped_mk_comp_mk (Over.forget U).op H _ _ _ _).symm)
  refine Grothendieck.ext _ _ ?_ ?_
  · apply Quiver.Hom.unop_inj
    ext
    change (eqToHom (congrArg (fun z : FixedLabels H U => z.base) h)).unop.left ≫
      (f₂ ≫ f₁) = f₂ ≫ f₁
    rw [eqToHom_unop, Over.eqToHom_left]
    exact Category.id_comp _
  · refine (singleObj_eqToHom_comp _ _).trans ?_
    erw [eqToHom_map (Over.forget U).op]
    change (1 : H.obj (op W)) * (H.map (𝟙 (op W))).hom (t₂ * (H.map f₂.op).hom t₁) =
      t₂ * (H.map f₂.op).hom t₁
    rw [one_mul, H.map_id]
    rfl

/-- The action of the identity section on a label arrow, in mk form. -/
private theorem fixedLabelsToAction_map_mk {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (U : C)
    {x y : FixedLabels H U} (b : x.base ⟶ y.base) (a : H.obj (op y.base.unop.left)) :
    (fixedLabelsToAction ρ U).map (⟨b, a⟩ : x ⟶ y) =
      (⟨(Over.forget U).op.map b, (ρ.app (op y.base.unop.left)).hom a⟩ :
        (⟨op x.base.unop.left, SingleObj.star (G.obj (op x.base.unop.left))⟩ :
            Grothendieck (deloopedPresheaf G)) ⟶
          ⟨op y.base.unop.left, SingleObj.star (G.obj (op y.base.unop.left))⟩) := by
  unfold fixedLabelsToAction
  refine Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  refine (cat_eqToHom_app_comp _ _ _).trans ?_
  exact singleObj_eqToHom_comp (M := G.obj (op y.base.unop.left))
    (a := SingleObj.star _) (b := SingleObj.star _) (c := SingleObj.star _) _ _

set_option backward.isDefEq.respectTransparency false in
/-- The base of the image of a loop arrow under the identity section. -/
theorem fixedLabelsToAction_map_loop_base {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (U : C)
    (t : H.obj (op U)) :
    ((fixedLabelsToAction ρ U).map (fixedLabelLoop H U t)).base = 𝟙 _ := by
  rw [fixedLabelLoop_eq_mk, fixedLabelsToAction_map_mk]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The image of a loop arrow whose section dies is the identity arrow. -/
theorem fixedLabelsToAction_map_loop_eq_one {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) (U : C)
    (t : H.obj (op U)) (ht : (ρ.app (op U)).hom t = 1) :
    (fixedLabelsToAction ρ U).map (fixedLabelLoop H U t) = 𝟙 _ := by
  rw [fixedLabelLoop_eq_mk, fixedLabelsToAction_map_mk]
  refine Grothendieck.ext _ _ rfl ?_
  rw [Grothendieck.id_fiber, singleObj_eqToHom_comp _ _]
  show (ρ.app (op U)).hom t = _
  rw [ht]
  rfl

private theorem grothendieck_map_delooped_mk {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
    {x y : Grothendieck (deloopedPresheaf H)} (b : x.base ⟶ y.base) (a : H.obj y.base) :
    (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map
        (Grothendieck.Hom.mk (X := x) (Y := y) b a : x ⟶ y) =
      @id (_ ⟶ _) (Grothendieck.Hom.mk
        (X := (Grothendieck.map
          (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).obj x)
        (Y := (Grothendieck.map
          (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).obj y)
        b ((ρ.app y.base).hom a)) := by
  refine Grothendieck.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  refine (cat_eqToHom_app_comp _ _ _).trans ?_
  exact singleObj_eqToHom_comp (M := G.obj y.base)
    (a := SingleObj.star _) (b := SingleObj.star _) (c := SingleObj.star _) _ _

/-- A pullback arrow followed by a loop maps to the arrow of the identity section with the
image label. -/
@[blueprint "HodgeAtoms.fixedLabelsToAction_map_pullback_loop"]
theorem fixedLabelsToAction_map_pullback_loop {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) {V U : C}
    (f : V ⟶ U) (t : H.obj (op V))
    (g : H.singleObjSection.toFunctor.obj (op U) ⟶ H.singleObjSection.toFunctor.obj (op V))
    (hb : g.base = f.op) (hf : HEq g.fiber t)
    (h₁ : (fixedLabelsToAction ρ U).obj (fixedLabelIdentity H U) =
      (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).obj
        (H.singleObjSection.toFunctor.obj (op U)))
    (h₂ : (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).obj
        (H.singleObjSection.toFunctor.obj (op V)) =
      (fixedLabelsToAction ρ U).obj
        ((changeFixedLabels (𝟙 H) f).obj (fixedLabelIdentity H V))) :
    (fixedLabelsToAction ρ U).map (fixedLabelPullback H f ≫
        (changeFixedLabels (𝟙 H) f).map (fixedLabelLoop H V t)) =
      eqToHom h₁ ≫ (Grothendieck.map
        (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map g ≫ eqToHom h₂ := by
  obtain ⟨gb, gf⟩ := g
  dsimp only at hb hf
  subst hb
  obtain rfl := eq_of_heq hf
  have hid : (Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map
      (⟨f.op, gf⟩ : H.singleObjSection.toFunctor.obj (op U) ⟶
        H.singleObjSection.toFunctor.obj (op V)) =
      eqToHom h₁ ≫ (Grothendieck.map
        (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map ⟨f.op, gf⟩ ≫
        eqToHom h₂ := by
    change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  refine (congrArg _ (fixedLabelPullback_loop_eq H f gf)).trans ?_
  refine (fixedLabelsToAction_map_mk ρ U _ _).trans (Eq.trans ?_ hid)
  exact (grothendieck_map_delooped_mk ρ (x := H.singleObjSection.toFunctor.obj (op U))
    (y := H.singleObjSection.toFunctor.obj (op V)) f.op gf).symm
/-- The inclusion of a restricted fixed object is its lift precomposed with change of labels. -/
@[blueprint "HodgeAtoms.HomotopyFixedFiber.inclusion_obj_restrict"]
theorem HomotopyFixedFiber.inclusion_obj_restrict {G H K : Cᵒᵖ ⥤ GrpCat.{r}}
    (ρ : H ⟶ G) (σ : K ⟶ H) (τ : K ⟶ G) (h : σ ≫ ρ = τ)
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (A : CoherentGroupPresheafAction G F)
    {V U : C} (f : V ⟶ U) (y : HomotopyFixedFiber ρ A U) :
    (HomotopyFixedFiber.inclusion τ A V).obj
        ((HomotopyFixedFiber.restrict ρ σ τ h A f).obj y) =
      changeFixedLabels σ f ⋙ (HomotopyFixedFiber.inclusion ρ A U).obj y := by
  unfold HomotopyFixedFiber.inclusion HomotopyFixedFiber.restrict
  rfl

/-- Change of labels sends identity-label pullbacks to identity-label pullbacks, up to the
identifications of identity labels. -/
@[blueprint "HodgeAtoms.changeFixedLabels_map_pullback"]
theorem changeFixedLabels_map_pullback {H K : Cᵒᵖ ⥤ GrpCat.{r}} (σ : K ⟶ H) {V U : C}
    (f : V ⟶ U) :
    ∃ (e : (changeFixedLabels σ (𝟙 U)).obj (fixedLabelIdentity K U) = fixedLabelIdentity H U)
      (e' : (changeFixedLabels σ (𝟙 U)).obj
          ((changeFixedLabels (𝟙 K) f).obj (fixedLabelIdentity K V)) =
        (changeFixedLabels (𝟙 H) f).obj (fixedLabelIdentity H V)),
      (changeFixedLabels σ (𝟙 U)).map (fixedLabelPullback K f) =
        eqToHom e ≫ fixedLabelPullback H f ≫ eqToHom e'.symm := by
  have e' : (changeFixedLabels σ (𝟙 U)).obj
        ((changeFixedLabels (𝟙 K) f).obj (fixedLabelIdentity K V)) =
      (changeFixedLabels (𝟙 H) f).obj (fixedLabelIdentity H V) := by
    have step1 : ((changeFixedLabels (𝟙 K) f) ⋙ (changeFixedLabels σ (𝟙 U))).obj
        (fixedLabelIdentity K V) =
      (changeFixedLabels σ f).obj (fixedLabelIdentity K V) := by
      rw [changeFixedLabels_comp σ (𝟙 K) (𝟙 U) f, Category.id_comp, Category.comp_id]
    have step2 : ((changeFixedLabels σ (𝟙 V)) ⋙ (changeFixedLabels (𝟙 H) f)).obj
        (fixedLabelIdentity K V) =
      (changeFixedLabels σ f).obj (fixedLabelIdentity K V) := by
      rw [changeFixedLabels_comp (𝟙 H) σ f (𝟙 V), Category.comp_id, Category.id_comp]
    calc (changeFixedLabels σ (𝟙 U)).obj
          ((changeFixedLabels (𝟙 K) f).obj (fixedLabelIdentity K V))
        = ((changeFixedLabels (𝟙 K) f) ⋙ (changeFixedLabels σ (𝟙 U))).obj
          (fixedLabelIdentity K V) := rfl
      _ = (changeFixedLabels σ f).obj (fixedLabelIdentity K V) := step1
      _ = ((changeFixedLabels σ (𝟙 V)) ⋙ (changeFixedLabels (𝟙 H) f)).obj
          (fixedLabelIdentity K V) := step2.symm
      _ = (changeFixedLabels (𝟙 H) f).obj
          ((changeFixedLabels σ (𝟙 V)).obj (fixedLabelIdentity K V)) := rfl
      _ = (changeFixedLabels (𝟙 H) f).obj (fixedLabelIdentity H V) := by
          rw [changeFixedLabels_obj_identity]
  refine ⟨changeFixedLabels_obj_identity σ U, e', ?_⟩
  fapply Grothendieck.ext
  · simp only [changeFixedLabels, fixedLabelPullback, Grothendieck.toTransport]
    erw [Functor.comp_map, Grothendieck.pre_map_base, Grothendieck.map_map_base,
      Grothendieck.comp_base, Grothendieck.comp_base, Grothendieck.base_eqToHom,
      Grothendieck.base_eqToHom]
    have hfun : (Over.map (𝟙 U)).op = 𝟭 _ := by rw [Over.mapId_eq]; rfl
    have hmap : ∀ ψ : op (Over.mk (𝟙 U)) ⟶ op (Over.mk (𝟙 V ≫ f)),
        HEq (((Over.map (𝟙 U)).op).map ψ) ψ := by
      intro ψ
      rw [hfun]
      exact HEq.rfl
    have hconj : ∀ {X' X Y Y' : (Over U)ᵒᵖ} (p : X' = X) (φ : X ⟶ Y) (q : Y = Y'),
        HEq (eqToHom p ≫ φ ≫ eqToHom q) φ := by
      intro X' X Y Y' p φ q
      subst p; subst q
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    apply eq_of_heq
    exact (hmap _).trans (hconj _ _ _).symm
  · have hconjF : ∀ {D : (Over U)ᵒᵖ ⥤ Cat.{r, 0}} {a a' b b' : Grothendieck D} (e : a' = a)
        (φ : a ⟶ b) (e' : b = b'), HEq (eqToHom e ≫ φ ≫ eqToHom e').fiber φ.fiber := by
      intro D a a' b b' e φ e'
      subst e; subst e'
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    apply eq_of_heq
    refine HEq.trans (eqToHom_comp_heq _ _) ?_
    refine HEq.trans ?_ (hconjF _ _ _).symm
    simp only [changeFixedLabels, fixedLabelPullback, Grothendieck.toTransport]
    erw [Functor.comp_map (F := Grothendieck.map _) (G := Grothendieck.pre _ _),
      Grothendieck.pre_map_fiber, Grothendieck.map_map_fiber]
    refine HEq.trans (eqToHom_comp_heq _ _) ?_
    erw [CategoryTheory.Functor.map_id]
    exact HEq.rfl

end HodgeAtoms
