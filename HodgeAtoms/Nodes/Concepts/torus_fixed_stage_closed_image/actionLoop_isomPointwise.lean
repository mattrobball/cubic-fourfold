module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.FractionRing
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.EssentialImage
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.group_extension
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_transport
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.slice_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj Obj

universe u

namespace HodgeAtoms

open Stack.StacksBridge

private lemma groth_pull_comp
    {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    (s : C ⥤ D) (P : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1})
    {a₁ a₂ a₃ : C} (f₁ : a₁ ⟶ a₂) (f₂ : a₂ ⟶ a₃) (z : P.obj ⟨s.obj a₁⟩) :
    let F₁ := s.toPseudofunctor.comp P
    let X₀ : P.Grothendieck := ⟨s.obj a₁, z⟩
    let X₁ : P.Grothendieck := ⟨s.obj a₂, (F₁.map f₁.toLoc).toFunctor.obj z⟩
    let X₂ : P.Grothendieck := ⟨s.obj a₃, (F₁.map (f₁ ≫ f₂).toLoc).toFunctor.obj z⟩
    let r₁ : X₀ ⟶ X₁ := ⟨s.map f₁, 𝟙 _⟩
    let q₂ : X₁ ⟶ X₂ := ⟨s.map f₂, (F₁.mapComp f₁.toLoc f₂.toLoc).inv.toNatTrans.app z⟩
    let r₁₂ : X₀ ⟶ X₂ := ⟨s.map (f₁ ≫ f₂), 𝟙 _⟩
    r₁ ≫ q₂ = r₁₂ := by
  intro F₁ X₀ X₁ X₂ r₁ q₂ r₁₂
  have hbm : s.map f₁ ≫ s.map f₂ = s.map (f₁ ≫ f₂) := (s.map_comp f₁ f₂).symm
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ hbm ?_
  have hr₁ : r₁.fiber = 𝟙 _ := rfl
  have hq₂ : q₂.fiber = (F₁.mapComp f₁.toLoc f₂.toLoc).inv.toNatTrans.app z := rfl
  have hr₁₂ : r₁₂.fiber = 𝟙 _ := rfl
  rw [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, hr₁, hq₂, hr₁₂]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  have map₂Iso_app : ∀ {x₁ x₂ : LocallyDiscrete D} {φ ψ : x₁ ⟶ x₂} (e : φ ≅ ψ)
      (y : P.obj x₁),
      (P.map₂Iso e).hom.toNatTrans.app y =
        eqToHom (congrArg (fun k => (P.map k).toFunctor.obj y)
          (LocallyDiscrete.eq_of_hom e.hom)) := by
    intro x₁ x₂ φ ψ e y
    have h : φ = ψ := LocallyDiscrete.eq_of_hom e.hom
    subst h
    have he : e.hom = 𝟙 φ := Subsingleton.elim _ _
    rw [PrelaxFunctor.map₂Iso_hom, he, PrelaxFunctor.map₂_id, eqToHom_refl]
    rfl
  have h0 : (F₁.mapComp f₁.toLoc f₂.toLoc).hom.toNatTrans.app z =
      (P.map₂Iso (s.toPseudofunctor.mapComp f₁.toLoc f₂.toLoc)).hom.toNatTrans.app z ≫
        (P.mapComp (s.map f₁).toLoc (s.map f₂).toLoc).hom.toNatTrans.app z := by
    rw [Pseudofunctor.comp_mapComp]
    rfl
  erw [map₂Iso_app] at h0
  have h1 := Cat.Hom.hom_inv_id_toNatTrans_app (F₁.mapComp f₁.toLoc f₂.toLoc) z
  rw [h0] at h1
  erw [Category.assoc] at h1
  exact h1

private def grothVertHom {B : Type (u + 1)} [Category.{u} B]
    (P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1})
    {b₀ : B} {x y : P.obj ⟨b₀⟩} (w : x ⟶ y) :
    (⟨b₀, x⟩ : P.Grothendieck) ⟶ ⟨b₀, y⟩ :=
  ⟨𝟙 b₀, (P.mapId ⟨b₀⟩).hom.toNatTrans.app x ≫ w⟩

private def grothToW {B : Type (u + 1)} [Category.{u} B]
    (P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1})
    {b₀ : B} {x y : P.obj ⟨b₀⟩}
    (v : (⟨b₀, x⟩ : P.Grothendieck) ⟶ ⟨b₀, y⟩) (hv : v.base = 𝟙 b₀) : x ⟶ y :=
  (P.mapId ⟨b₀⟩).inv.toNatTrans.app x ≫ eqToHom (hv ▸ rfl) ≫ v.fiber

private lemma grothVertHom_toW {B : Type (u + 1)} [Category.{u} B]
    (P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1})
    {b₀ : B} {x y : P.obj ⟨b₀⟩}
    (v : (⟨b₀, x⟩ : P.Grothendieck) ⟶ ⟨b₀, y⟩) (hv : v.base = 𝟙 b₀) :
    grothVertHom P (grothToW P v hv) = v := by
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ hv.symm ?_
  dsimp only [grothVertHom, grothToW]
  have h2 : eqToHom (congrArg (fun k => (P.map k.toLoc).toFunctor.obj x) hv) ≫
      ((P.mapId ⟨b₀⟩).hom.toNatTrans.app x ≫ (P.mapId ⟨b₀⟩).inv.toNatTrans.app x) ≫
      eqToHom (congrArg (fun k => (P.map k.toLoc).toFunctor.obj x) hv.symm) = 𝟙 _ := by
    erw [Cat.Hom.hom_inv_id_toNatTrans_app, Category.id_comp, eqToHom_trans, eqToHom_refl]
  have h3 := congrArg (· ≫ v.fiber) h2
  erw [Category.assoc, Category.assoc, Category.assoc] at h3
  exact h3.trans (Category.id_comp _)

private lemma grothToW_vertHom {B : Type (u + 1)} [Category.{u} B]
    (P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1})
    {b₀ : B} {x y : P.obj ⟨b₀⟩} (w : x ⟶ y) :
    grothToW P (grothVertHom P w) rfl = w := by
  dsimp only [grothToW, grothVertHom]
  erw [eqToHom_refl, Category.id_comp, ← Category.assoc,
    Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp]

private lemma grothVertHom_comp_mk {B : Type (u + 1)} [Category.{u} B]
    (P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1})
    {b₀ c₀ : B} {x y : P.obj ⟨b₀⟩} {z : P.obj ⟨c₀⟩}
    (w : x ⟶ y) (g : b₀ ⟶ c₀) (ξ : (P.map g.toLoc).toFunctor.obj y ⟶ z) :
    grothVertHom P w ≫ (⟨g, ξ⟩ : (⟨b₀, y⟩ : P.Grothendieck) ⟶ ⟨c₀, z⟩) =
      (⟨g, (P.map g.toLoc).toFunctor.map w ≫ ξ⟩ : (⟨b₀, x⟩ : P.Grothendieck) ⟶ ⟨c₀, z⟩) := by
  have hid : 𝟙 (⟨b₀, x⟩ : P.Grothendieck) ≫
      (⟨g, 𝟙 _⟩ : (⟨b₀, x⟩ : P.Grothendieck) ⟶ ⟨c₀, (P.map g.toLoc).toFunctor.obj x⟩) =
      ⟨g, 𝟙 _⟩ := Category.id_comp _
  obtain ⟨_, hid_fib⟩ := (Pseudofunctor.Grothendieck.Hom.ext_iff _ _).mp hid
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.Grothendieck.categoryStruct_id_fiber,
    Pseudofunctor.Grothendieck.categoryStruct_id_base, Category.comp_id] at hid_fib
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.id_comp g) ?_
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, grothVertHom]
  erw [CategoryTheory.Functor.map_comp, Category.assoc]
  have h1 := congrArg (· ≫ (P.map g.toLoc).toFunctor.map w ≫ ξ) hid_fib
  erw [Category.assoc, Category.assoc] at h1
  exact h1.trans (Category.id_comp _)

private lemma grothMk_comp_vertHom {B : Type (u + 1)} [Category.{u} B]
    (P : LocallyDiscrete B ⥤ᵖ Cat.{u, u + 1})
    {b₀ c₀ : B} {x : P.obj ⟨b₀⟩} {y z : P.obj ⟨c₀⟩}
    (g : b₀ ⟶ c₀) (ξ : (P.map g.toLoc).toFunctor.obj x ⟶ y) (w : y ⟶ z) :
    (⟨g, ξ⟩ : (⟨b₀, x⟩ : P.Grothendieck) ⟶ ⟨c₀, y⟩) ≫ grothVertHom P w =
      (⟨g, ξ ≫ w⟩ : (⟨b₀, x⟩ : P.Grothendieck) ⟶ ⟨c₀, z⟩) := by
  have hid : (⟨g, ξ⟩ : (⟨b₀, x⟩ : P.Grothendieck) ⟶ ⟨c₀, y⟩) ≫
      𝟙 (⟨c₀, y⟩ : P.Grothendieck) = ⟨g, ξ⟩ := Category.comp_id _
  obtain ⟨_, hid_fib⟩ := (Pseudofunctor.Grothendieck.Hom.ext_iff _ _).mp hid
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber,
    Pseudofunctor.Grothendieck.categoryStruct_id_fiber,
    Pseudofunctor.Grothendieck.categoryStruct_id_base] at hid_fib
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ (Category.comp_id g) ?_
  simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, grothVertHom]
  have h1 := congrArg (· ≫ w) hid_fib
  erw [Category.assoc, Category.assoc, Category.assoc] at h1
  exact h1

private theorem actionLoop_toFibre_normalized
    {S : Scheme.{u}} {T : Grp (Over S)}
    (act : LocallyDiscrete
      (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1})
    (hActGrp : ∀ x, IsGroupoid (act.obj x))
    {U : Scheme.{u}} (b : U ⟶ S) (H : Grp (Over U))
    (zFib : ∀ D : Over U,
      act.obj ⟨(yonedaGrp.obj T).singleObjSection.toFunctor.obj (op ((Over.map b).obj D))⟩)
    (zMap : ∀ {D E : Over U} (_f : E ⟶ D),
      (⟨(yonedaGrp.obj T).singleObjSection.toFunctor.obj (op ((Over.map b).obj D)), zFib D⟩ :
          act.Grothendieck) ⟶
        ⟨(yonedaGrp.obj T).singleObjSection.toFunctor.obj (op ((Over.map b).obj E)), zFib E⟩)
    (hzMap_comp : ∀ {C D E : Over U} (g : C ⟶ D) (f : D ⟶ E), zMap f ≫ zMap g = zMap (g ≫ f))
    (hzMap_base : ∀ {D E : Over U} (f : E ⟶ D),
      (zMap f).base = (yonedaGrp.obj T).singleObjSection.toFunctor.map ((Over.map b).map f).op)
    (label' : ∀ D : Over U, (D ⟶ H.X) →
      ((yonedaGrp.obj T).singleObjSection.toFunctor.obj (op ((Over.map b).obj D)) ⟶
        (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op ((Over.map b).obj D))))
    (hnat' : ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
      label' D a ≫ (zMap f).base = (zMap f).base ≫ label' E (f ≫ a)) :
    let sec := (yonedaGrp.obj T).singleObjSection.toFunctor
    let F₀ := sec.toPseudofunctor.comp act
    let bH : H.X.left ⟶ S := H.X.hom ≫ b
    ∃ (y_fib z_fib : F₀.obj ⟨op (Over.mk bH)⟩)
      (eMW : ∀ (D : Over U) (a : D ⟶ H.X),
        {m : (⟨sec.obj (op ((Over.map b).obj D)), zFib D⟩ : act.Grothendieck) ⟶
            ⟨sec.obj (op ((Over.map b).obj D)), zFib D⟩ //
          m.base = label' D a} ≃
        ((F₀.map ((Over.map b).map a).op.toLoc).toFunctor.obj y_fib ⟶
          (F₀.map ((Over.map b).map a).op.toLoc).toFunctor.obj z_fib)),
      ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X) (m' n'),
        (F₀.map ((Over.map b).map f).op.toLoc).toFunctor.map (eMW D a m') ≫
          (F₀.mapComp ((Over.map b).map a).op.toLoc
            ((Over.map b).map f).op.toLoc).inv.toNatTrans.app z_fib =
        (F₀.mapComp ((Over.map b).map a).op.toLoc
            ((Over.map b).map f).op.toLoc).inv.toNatTrans.app y_fib ≫
          eMW E (f ≫ a) n' ↔
        m'.val ≫ zMap f = zMap f ≫ n'.val := by
  classical
  intro sec F₀ bH
  let zObj (D : Over U) : act.Grothendieck := ⟨sec.obj (op ((Over.map b).obj D)), zFib D⟩
  let z₀ : act.Grothendieck := zObj H.X
  let z_fib : F₀.obj ⟨op (Over.mk bH)⟩ := zFib H.X
  let ℓ₀ : z₀.base ⟶ z₀.base := label' H.X (𝟙 H.X)
  let y_fib : F₀.obj ⟨op (Over.mk bH)⟩ := (act.map ℓ₀.toLoc).toFunctor.obj z_fib
  let Y₀ : act.Grothendieck := ⟨sec.obj (op (Over.mk bH)), y_fib⟩
  let u₀ : z₀ ⟶ Y₀ := ⟨ℓ₀, 𝟙 y_fib⟩
  let ab {D : Over U} (a : D ⟶ H.X) : (Over.map b).obj D ⟶ Over.mk bH := (Over.map b).map a
  let yD (D : Over U) (a : D ⟶ H.X) : F₀.obj ⟨op ((Over.map b).obj D)⟩ :=
    (F₀.map (ab a).op.toLoc).toFunctor.obj y_fib
  let zD (D : Over U) (a : D ⟶ H.X) : F₀.obj ⟨op ((Over.map b).obj D)⟩ :=
    (F₀.map (ab a).op.toLoc).toFunctor.obj z_fib
  let YD (D : Over U) (a : D ⟶ H.X) : act.Grothendieck :=
    ⟨sec.obj (op ((Over.map b).obj D)), yD D a⟩
  let ZD (D : Over U) (a : D ⟶ H.X) : act.Grothendieck :=
    ⟨sec.obj (op ((Over.map b).obj D)), zD D a⟩
  let rY (D : Over U) (a : D ⟶ H.X) : Y₀ ⟶ YD D a := ⟨sec.map (ab a).op, 𝟙 (yD D a)⟩
  let rZ (D : Over U) (a : D ⟶ H.X) : z₀ ⟶ ZD D a := ⟨sec.map (ab a).op, 𝟙 (zD D a)⟩
  have hκ_ex (D : Over U) (a : D ⟶ H.X) :
      ∃! k : ZD D a ⟶ zObj D, k.base = 𝟙 _ ∧ rZ D a ≫ k = zMap a :=
    Stack.groth_existsUnique_factor (rZ D a) (zMap a) (𝟙 _)
      ((Category.comp_id _).trans (hzMap_base a).symm)
  unfold ExistsUnique at hκ_ex
  choose κ hκ using hκ_ex
  have hκ_base (D : Over U) (a : D ⟶ H.X) : (κ D a).base = 𝟙 _ := (hκ D a).1.1
  have hκ_fac (D : Over U) (a : D ⟶ H.X) : rZ D a ≫ κ D a = zMap a := (hκ D a).1.2
  have hκ_iso (D : Over U) (a : D ⟶ H.X) : IsIso (κ D a) :=
    Stack.groth_isIso_of_vertical act (κ D a) rfl ((hκ_base D a).trans (eqToHom_refl _ _).symm)
  let qY {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X) : YD D a ⟶ YD E (f ≫ a) :=
    ⟨sec.map ((Over.map b).map f).op,
      (F₀.mapComp (ab a).op.toLoc ((Over.map b).map f).op.toLoc).inv.toNatTrans.app y_fib⟩
  let qZ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X) : ZD D a ⟶ ZD E (f ≫ a) :=
    ⟨sec.map ((Over.map b).map f).op,
      (F₀.mapComp (ab a).op.toLoc ((Over.map b).map f).op.toLoc).inv.toNatTrans.app z_fib⟩
  have hrY {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X) : rY D a ≫ qY f a = rY E (f ≫ a) :=
    groth_pull_comp sec act (ab a).op ((Over.map b).map f).op y_fib
  have hrZ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X) : rZ D a ≫ qZ f a = rZ E (f ≫ a) :=
    groth_pull_comp sec act (ab a).op ((Over.map b).map f).op z_fib
  have hκ_nat {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X) :
      κ D a ≫ zMap f = qZ f a ≫ κ E (f ≫ a) := by
    apply groth_cancel (rZ D a)
    · simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hκ_base,
        Category.id_comp, Category.comp_id, hzMap_base]
      rfl
    · rw [← Category.assoc, hκ_fac, hzMap_comp, ← Category.assoc, hrZ, hκ_fac]
  have hu_base (D : Over U) (a : D ⟶ H.X) :
      (u₀ ≫ rY D a).base = (zMap a).base ≫ label' D a := by
    change ℓ₀ ≫ sec.map (ab a).op = _
    rw [← hzMap_base a]
    have h1 := hnat' a (𝟙 H.X)
    simpa only [Category.comp_id] using h1
  let M' (D : Over U) (a : D ⟶ H.X) := {m : zObj D ⟶ zObj D // m.base = label' D a}
  have hToVert_ex (D : Over U) (a : D ⟶ H.X) (m : M' D a) :
      ∃! v : YD D a ⟶ ZD D a, v.base = 𝟙 _ ∧ (u₀ ≫ rY D a) ≫ v = zMap a ≫ m.val ≫ inv (κ D a) := by
    apply Stack.groth_existsUnique_factor
    have hinv_base : (inv (κ D a)).base = 𝟙 _ := by
      have h1 := congrArg Pseudofunctor.Grothendieck.Hom.base (IsIso.hom_inv_id (κ D a))
      rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base,
        Pseudofunctor.Grothendieck.categoryStruct_id_base, hκ_base] at h1
      dsimp only [ZD, zObj] at h1 ⊢
      rw [Category.id_comp] at h1
      exact h1
    simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hinv_base, m.property]
    dsimp only [YD, ZD, zObj]
    rw [Category.comp_id, Category.comp_id]
    exact hu_base D a
  have hFromVert_ex (D : Over U) (a : D ⟶ H.X) (w : yD D a ⟶ zD D a) :
      ∃! m : zObj D ⟶ zObj D,
        m.base = label' D a ∧ zMap a ≫ m = u₀ ≫ rY D a ≫ grothVertHom act w ≫ κ D a := by
    apply Stack.groth_existsUnique_factor
    simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hκ_base]
    have hv : (grothVertHom act w).base = 𝟙 _ := rfl
    rw [hv]
    dsimp only [YD, ZD, zObj]
    rw [Category.comp_id, Category.comp_id]
    exact (hu_base D a).symm
  unfold ExistsUnique at hToVert_ex hFromVert_ex
  choose toVert ht using hToVert_ex
  choose fromVert hf using hFromVert_ex
  let eMW (D : Over U) (a : D ⟶ H.X) : M' D a ≃ (yD D a ⟶ zD D a) :=
    { toFun := fun m => grothToW act (toVert D a m) (ht D a m).1.1
      invFun := fun w => ⟨(fromVert D a w), (hf D a w).1.1⟩
      left_inv := fun m => by
        apply Subtype.ext
        have hspec := (ht D a m).1
        have hEq : zMap a ≫ m.val =
            u₀ ≫ rY D a ≫ grothVertHom act (grothToW act (toVert D a m) hspec.1) ≫ κ D a := by
          calc zMap a ≫ m.val
              = zMap a ≫ m.val ≫ inv (κ D a) ≫ κ D a := by
                rw [IsIso.inv_hom_id, Category.comp_id]
            _ = (zMap a ≫ m.val ≫ inv (κ D a)) ≫ κ D a := by
                simp only [Category.assoc]
            _ = ((u₀ ≫ rY D a) ≫ (toVert D a m)) ≫ κ D a :=
                congrArg (· ≫ κ D a) hspec.2.symm
            _ = u₀ ≫ rY D a ≫ grothVertHom act (grothToW act (toVert D a m) hspec.1) ≫ κ D a := by
                rw [grothVertHom_toW act (toVert D a m) hspec.1]; simp only [Category.assoc]
        exact ((hf D a (grothToW act (toVert D a m) hspec.1)).2 m.val ⟨m.property, hEq⟩).symm
      right_inv := fun w => by
        have hspec := (hf D a w).1
        have hEq : (u₀ ≫ rY D a) ≫ grothVertHom act w =
            zMap a ≫ (fromVert D a w) ≫ inv (κ D a) := by
          calc (u₀ ≫ rY D a) ≫ grothVertHom act w
              = u₀ ≫ rY D a ≫ grothVertHom act w ≫ κ D a ≫ inv (κ D a) := by
                rw [IsIso.hom_inv_id, Category.comp_id, Category.assoc]
            _ = (u₀ ≫ rY D a ≫ grothVertHom act w ≫ κ D a) ≫ inv (κ D a) := by
                simp only [Category.assoc]
            _ = (zMap a ≫ (fromVert D a w)) ≫ inv (κ D a) :=
                congrArg (· ≫ inv (κ D a)) hspec.2.symm
            _ = zMap a ≫ (fromVert D a w) ≫ inv (κ D a) := by
                simp only [Category.assoc]
        have hv : (toVert D a ⟨(fromVert D a w), hspec.1⟩) = grothVertHom act w :=
          ((ht D a ⟨fromVert D a w, hspec.1⟩).2 (grothVertHom act w) ⟨rfl, hEq⟩).symm
        have h1 : grothToW act (toVert D a ⟨(fromVert D a w), hspec.1⟩)
            (ht D a ⟨(fromVert D a w), hspec.1⟩).1.1 =
            grothToW act (grothVertHom act w) rfl := by
          congr 1
        exact h1.trans (grothToW_vertHom act w) }
  have heMW_eq (D : Over U) (a : D ⟶ H.X) (m : M' D a) :
      zMap a ≫ m.val = u₀ ≫ rY D a ≫ grothVertHom act (eMW D a m) ≫ κ D a := by
    have hspec := (ht D a m).1
    change zMap a ≫ m.val =
      u₀ ≫ rY D a ≫ grothVertHom act (grothToW act (toVert D a m) hspec.1) ≫ κ D a
    calc zMap a ≫ m.val
        = zMap a ≫ m.val ≫ inv (κ D a) ≫ κ D a := by
          rw [IsIso.inv_hom_id, Category.comp_id]
      _ = (zMap a ≫ m.val ≫ inv (κ D a)) ≫ κ D a := by
          simp only [Category.assoc]
      _ = ((u₀ ≫ rY D a) ≫ (toVert D a m)) ≫ κ D a :=
          congrArg (· ≫ κ D a) hspec.2.symm
      _ = u₀ ≫ rY D a ≫ grothVertHom act (grothToW act (toVert D a m) hspec.1) ≫ κ D a := by
          rw [grothVertHom_toW act (toVert D a m) hspec.1]; simp only [Category.assoc]
  have hmain : ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X) (m' : M' D a) (n' : M' E (f ≫ a)),
      (F₀.map ((Over.map b).map f).op.toLoc).toFunctor.map (eMW D a m') ≫
        (F₀.mapComp ((Over.map b).map a).op.toLoc
          ((Over.map b).map f).op.toLoc).inv.toNatTrans.app z_fib =
      (F₀.mapComp ((Over.map b).map a).op.toLoc
          ((Over.map b).map f).op.toLoc).inv.toNatTrans.app y_fib ≫
        eMW E (f ≫ a) n' ↔
      m'.val ≫ zMap f = zMap f ≫ n'.val := by
    intro D E f a m' n'
    have h2 : (F₀.map ((Over.map b).map f).op.toLoc).toFunctor.map (eMW D a m') ≫
          (F₀.mapComp (ab a).op.toLoc ((Over.map b).map f).op.toLoc).inv.toNatTrans.app z_fib =
        (F₀.mapComp (ab a).op.toLoc ((Over.map b).map f).op.toLoc).inv.toNatTrans.app y_fib ≫
          eMW E (f ≫ a) n' ↔
        grothVertHom act (eMW D a m') ≫ qZ f a = qY f a ≫ grothVertHom act (eMW E (f ≫ a) n') := by
      dsimp only [qZ, qY]
      erw [grothVertHom_comp_mk act (eMW D a m') (sec.map ((Over.map b).map f).op)
        ((F₀.mapComp (ab a).op.toLoc ((Over.map b).map f).op.toLoc).inv.toNatTrans.app z_fib),
        grothMk_comp_vertHom act (sec.map ((Over.map b).map f).op)
        ((F₀.mapComp (ab a).op.toLoc ((Over.map b).map f).op.toLoc).inv.toNatTrans.app y_fib)
        (eMW E (f ≫ a) n')]
      constructor
      · intro h
        exact Pseudofunctor.Grothendieck.Hom.ext _ _ rfl (by rw [eqToHom_refl, Category.id_comp]; exact h)
      · intro h
        have h' := (Pseudofunctor.Grothendieck.Hom.ext_iff _ _).mp h
        obtain ⟨_, hfib⟩ := h'
        erw [eqToHom_refl, Category.id_comp] at hfib
        exact hfib
    rw [h2]
    constructor
    · intro hv
      apply groth_cancel (zMap a)
      · simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base, m'.property, n'.property]
        exact hnat' f a
      · rw [← Category.assoc, heMW_eq, Category.assoc, Category.assoc, Category.assoc, hκ_nat,
          ← Category.assoc (grothVertHom act (eMW D a m')), hv, Category.assoc, ← Category.assoc (rY D a),
          hrY, ← Category.assoc (zMap a), hzMap_comp, heMW_eq]
    · intro hm
      have hL : (u₀ ≫ rY D a) ≫ grothVertHom act (eMW D a m') ≫ qZ f a ≫ κ E (f ≫ a) =
          (u₀ ≫ rY D a) ≫ qY f a ≫ grothVertHom act (eMW E (f ≫ a) n') ≫ κ E (f ≫ a) := by
        calc (u₀ ≫ rY D a) ≫ grothVertHom act (eMW D a m') ≫ qZ f a ≫ κ E (f ≫ a)
            = (u₀ ≫ rY D a ≫ grothVertHom act (eMW D a m') ≫ κ D a) ≫ zMap f := by
              rw [← hκ_nat]; simp only [Category.assoc]
          _ = zMap a ≫ m'.val ≫ zMap f := by
              rw [← heMW_eq]; simp only [Category.assoc]
          _ = zMap a ≫ zMap f ≫ n'.val := by rw [hm]
          _ = zMap (f ≫ a) ≫ n'.val := by
              rw [← Category.assoc, hzMap_comp]
          _ = u₀ ≫ rY E (f ≫ a) ≫ grothVertHom act (eMW E (f ≫ a) n') ≫ κ E (f ≫ a) := heMW_eq _ _ _
          _ = (u₀ ≫ rY D a) ≫ qY f a ≫ grothVertHom act (eMW E (f ≫ a) n') ≫ κ E (f ≫ a) := by
              rw [← hrY]; simp only [Category.assoc]
      have hbaseEq : (grothVertHom act (eMW D a m') ≫ qZ f a ≫ κ E (f ≫ a)).base =
          (qY f a ≫ grothVertHom act (eMW E (f ≫ a) n') ≫ κ E (f ≫ a)).base := by
        simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hκ_base]
        dsimp only [grothVertHom, qZ, qY, YD, ZD, zObj]
        rw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
      have h3 := groth_cancel (u₀ ≫ rY D a) _ _ hbaseEq hL
      rw [← Category.assoc (grothVertHom act (eMW D a m')), ← Category.assoc (qY f a)] at h3
      exact (cancel_mono (κ E (f ≫ a))).mp h3
  exact ⟨y_fib, z_fib, eMW, hmain⟩

/-- For a restriction diagram in the action category over the unlabelled section, let group points determine vertical labels naturally under restriction. Loops over each prescribed label are naturally in bijection with lifts of that point to the pointwise isomorphism space of two maps over the same base. -/
theorem actionLoop_isomPointwise
    {S : Scheme.{u}} {T : Grp (Over S)} (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    {U : Scheme.{u}} (b : U ⟶ S) (H : Grp (Over U))
    (Z : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
    (label : ∀ D : Over U, (D ⟶ H.X) →
      ((Z.obj (op D)).base ⟶ (Z.obj (op D)).base))
    (hbase : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
        (Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor)
    (hvert : ∀ D a, (label D a).base = 𝟙 _)
    (hnat : ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
        label D a ≫ (Z.map f.op).base = (Z.map f.op).base ≫ label E (f ≫ a)) :
    let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
    ∃ (p t : StackInGroupoids.Hom (Stack.schemeStack H.X.left) X₀.X),
      Pseudofunctor.StrongTrans.vcomp p X₀.toBase =
        Pseudofunctor.StrongTrans.vcomp t X₀.toBase ∧
      let I := isomPointwise p t
      let q := isomPointwiseToBase p t
    let L (D : Over U) (a : D ⟶ H.X) :=
      {m : yoneda.obj D.left ⟶ I // m ≫ q = yoneda.map a.left}
    let M (D : Over U) (a : D ⟶ H.X) :=
      {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a}
    ∃ φ : ∀ D a, M D a ≃ L D a,
      ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X) (m : M D a) (n : M E (f ≫ a)),
        yoneda.map f.left ≫ (φ D a m).val = (φ E _ n).val ↔
          m.val ≫ Z.map f.op = Z.map f.op ≫ n.val := by
  classical
  rcases X with ⟨F, hG, hS⟩
  rcases A with ⟨act, hrestrict⟩
  dsimp only at Z hbase hrestrict ⊢
  subst hrestrict
  let sec := (yonedaGrp.obj T).singleObjSection.toFunctor
  let F₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} := sec.toPseudofunctor.comp act
  have hActGrp : ∀ x, IsGroupoid (act.obj x) := fun ⟨x⟩ =>
    action_fiber_isGroupoid ⟨act, rfl⟩ hG x
  have hb : ∀ D : Over U, (Z.obj (op D)).base = sec.obj (op ((Over.map b).obj D)) :=
    fun D => Functor.congr_obj hbase (op D)
  let zFib (D : Over U) : act.obj ⟨sec.obj (op ((Over.map b).obj D))⟩ :=
    hb D ▸ (Z.obj (op D)).fiber
  let zObj (D : Over U) : act.Grothendieck := ⟨sec.obj (op ((Over.map b).obj D)), zFib D⟩
  have hObj_eq : ∀ (x : act.Grothendieck) {b' : _} (h : x.base = b'),
      x = ⟨b', h ▸ x.fiber⟩ := by
    intro x b' h
    rcases x with ⟨b₀, fib⟩
    dsimp only at h
    subst h
    rfl
  have hObj (D : Over U) : Z.obj (op D) = zObj D := hObj_eq (Z.obj (op D)) (hb D)
  have eqToHom_base : ∀ {x y : act.Grothendieck} (h : x = y),
      (eqToHom h).base = eqToHom (congrArg (Pseudofunctor.Grothendieck.forget act).obj h) := by
    intro x y h
    subst h
    rfl
  let zMap {D E : Over U} (f : E ⟶ D) : zObj D ⟶ zObj E :=
    eqToHom (hObj D).symm ≫ Z.map f.op ≫ eqToHom (hObj E)
  have hzMap_comp {C D E : Over U} (g : C ⟶ D) (f : D ⟶ E) :
      zMap f ≫ zMap g = zMap (g ≫ f) := by
    dsimp only [zMap]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (Z.map f.op), ← Z.map_comp, ← op_comp]
  have hzMap_base {D E : Over U} (f : E ⟶ D) :
      (zMap f).base = sec.map ((Over.map b).map f).op := by
    have hcongr := Functor.congr_hom hbase f.op
    change (Z.map f.op).base =
      eqToHom (hb D) ≫ sec.map ((Over.map b).map f).op ≫ eqToHom (hb E).symm at hcongr
    dsimp only [zMap]
    simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base, eqToHom_base]
    change eqToHom (hb D).symm ≫ (Z.map f.op).base ≫ eqToHom (hb E) = _
    rw [hcongr]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  let label' (D : Over U) (a : D ⟶ H.X) :
      sec.obj (op ((Over.map b).obj D)) ⟶ sec.obj (op ((Over.map b).obj D)) :=
    eqToHom (hb D).symm ≫ label D a ≫ eqToHom (hb D)
  have hnat' {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X) :
      label' D a ≫ (zMap f).base = (zMap f).base ≫ label' E (f ≫ a) := by
    have hZb : (zMap f).base = eqToHom (hb D).symm ≫ (Z.map f.op).base ≫ eqToHom (hb E) := by
      dsimp only [zMap]
      simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base, eqToHom_base]
      rfl
    rw [hZb]
    dsimp only [label']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (label D a) (Z.map f.op).base, hnat f a, Category.assoc]
  obtain ⟨y_fib, z_fib, eMW, heMW⟩ :=
    actionLoop_toFibre_normalized act hActGrp b H zFib zMap hzMap_comp hzMap_base label' hnat'
  obtain ⟨p, t, hpt, ψ, hψ⟩ := Stack.slice_isomPointwise_equiv F₀ hG hS (H.X.hom ≫ b) y_fib z_fib
  let M (D : Over U) (a : D ⟶ H.X) :=
    {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a}
  let M' (D : Over U) (a : D ⟶ H.X) :=
    {m : zObj D ⟶ zObj D // m.base = label' D a}
  let eMM' (D : Over U) (a : D ⟶ H.X) : M D a ≃ M' D a :=
    { toFun := fun m =>
        ⟨eqToHom (hObj D).symm ≫ m.val ≫ eqToHom (hObj D), by
          simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base, eqToHom_base, m.property]
          rfl⟩
      invFun := fun m' =>
        ⟨eqToHom (hObj D) ≫ m'.val ≫ eqToHom (hObj D).symm, by
          simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_base, eqToHom_base, m'.property]
          change eqToHom (hb D) ≫ (eqToHom (hb D).symm ≫ label D a ≫ eqToHom (hb D)) ≫
            eqToHom (hb D).symm = label D a
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id]⟩
      left_inv := fun m => by
        apply Subtype.ext
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      right_inv := fun m' => by
        apply Subtype.ext
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id] }
  let φ (D : Over U) (a : D ⟶ H.X) :=
    (eMM' D a).trans ((eMW D a).trans (ψ ((Over.map b).obj D) ((Over.map b).map a)))
  refine ⟨p, t, hpt, φ, ?_⟩
  intro D E f a m n
  let m' := eMM' D a m
  let n' := eMM' E (f ≫ a) n
  have hMM'_iff : m.val ≫ Z.map f.op = Z.map f.op ≫ n.val ↔
      m'.val ≫ zMap f = zMap f ≫ n'.val := by
    have hm' : m'.val = eqToHom (hObj D).symm ≫ m.val ≫ eqToHom (hObj D) := rfl
    have hn' : n'.val = eqToHom (hObj E).symm ≫ n.val ≫ eqToHom (hObj E) := rfl
    rw [hm', hn']
    dsimp only [zMap]
    constructor
    · intro h
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc m.val (Z.map f.op), h, Category.assoc]
    · intro h
      have h1 := congrArg (fun k => eqToHom (hObj D) ≫ k ≫ eqToHom (hObj E).symm) h
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        eqToHom_trans, Category.comp_id] using h1
  rw [hMM'_iff]
  exact (hψ ((Over.map b).map f) ((Over.map b).map a) (eMW D a m') (eMW E (f ≫ a) n')).trans
    (heMW f a m' n')

end HodgeAtoms
