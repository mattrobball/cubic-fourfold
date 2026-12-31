module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.fixed_labels_action.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_transport
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.extract_loops
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory MonObj Obj

universe u

namespace HodgeAtoms

/-- For a coherent group-presheaf action on a groupoid-valued pseudofunctor, pulling back a fixed
object `x` over `U` along a cone `d : J ⟶ const U` assembles into a functor into the Grothendieck
category of the action lying over `J.op ⋙ G.singleObjSection.toFunctor`. -/
theorem actionFiberInclusion_restrictionDiagram
    {C : Type*} [Category* C] {G : Cᵒᵖ ⥤ GrpCat}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    (A : CoherentGroupPresheafAction G F) {U : C} (x : F.obj ⟨op U⟩)
    {I : Type*} [Category* I] (J : I ⥤ C)
    (d : ∀ i : I, J.obj i ⟶ U)
    (hd : ∀ ⦃i j : I⦄ (f : i ⟶ j), J.map f ≫ d j = d i) :
    ∃ (Z : Iᵒᵖ ⥤ A.action.Grothendieck),
      (∀ i : I, Z.obj (op i) =
        (actionFiberInclusion A (J.obj i)).obj ((F.map (d i).op.toLoc).toFunctor.obj x)) ∧
      Z ⋙ Pseudofunctor.Grothendieck.forget A.action = J.op ⋙ G.singleObjSection.toFunctor := by
  classical
  have hActGrp : ∀ c, IsGroupoid (A.action.obj c) :=
    fun ⟨c⟩ => action_fiber_isGroupoid A hF c
  let Sfun : Iᵒᵖ ⥤ Grothendieck (deloopedPresheaf G) :=
    J.op ⋙ G.singleObjSection.toFunctor
  let a0 : A.action.Grothendieck := (actionFiberInclusion A U).obj x
  let objZ (D : Iᵒᵖ) : A.action.Grothendieck :=
    (actionFiberInclusion A (J.obj D.unop)).obj ((F.map (d D.unop).op.toLoc).toFunctor.obj x)
  have hbZ (D : Iᵒᵖ) : (objZ D).base = Sfun.obj D :=
    actionFiberInclusion_obj_base A (J.obj D.unop) _
  have hr_ex (D : Iᵒᵖ) : ∃ r : a0 ⟶ objZ D,
      r.base = eqToHom (actionFiberInclusion_obj_base A U x) ≫
        G.singleObjSection.toFunctor.map (d D.unop).op ≫
        eqToHom (hbZ D).symm :=
    actionFiberInclusion_exists_restrict A (d D.unop) x
  choose rZ hrZ using hr_ex
  let kZ ⦃D E : Iᵒᵖ⦄ (h : D ⟶ E) : (objZ D).base ⟶ (objZ E).base :=
    eqToHom (hbZ D) ≫ Sfun.map h ≫ eqToHom (hbZ E).symm
  have hrZ_comp : ∀ ⦃D E : Iᵒᵖ⦄ (h : D ⟶ E), (rZ D).base ≫ kZ h = (rZ E).base := by
    intro D E h
    rw [hrZ D, hrZ E]
    dsimp only [kZ]
    rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    rw [← Category.assoc]
    change (G.singleObjSection.toFunctor.map (d D.unop).op ≫
        G.singleObjSection.toFunctor.map (J.map h.unop).op) ≫ _ = _
    rw [← G.singleObjSection.toFunctor.map_comp]
    have hop : (d D.unop).op ≫ (J.map h.unop).op = (d E.unop).op :=
      op_comp.symm.trans (congrArg Quiver.Hom.op (hd h.unop))
    rw [hop]
  have hkZ_id : ∀ D : Iᵒᵖ, kZ (𝟙 D) = 𝟙 (objZ D).base := by
    intro D
    dsimp only [kZ]
    rw [Sfun.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
  have hkZ_comp : ∀ ⦃D E L : Iᵒᵖ⦄ (h : D ⟶ E) (g : E ⟶ L),
      kZ (h ≫ g) = kZ h ≫ kZ g := by
    intro D E L h g
    dsimp only [kZ]
    rw [Sfun.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  obtain ⟨mZ, hmZ, hmZ_id, hmZ_comp⟩ :=
    Stack.groth_restriction_arrows (P := A.action) (a := a0) (I := Iᵒᵖ)
      objZ rZ kZ hrZ_comp hkZ_id hkZ_comp
  let Z : Iᵒᵖ ⥤ A.action.Grothendieck :=
    { obj := objZ
      map := fun {_ _} h => mZ h
      map_id := hmZ_id
      map_comp := fun {_ _ _} h g => hmZ_comp h g }
  refine ⟨Z, fun _ => rfl, ?_⟩
  refine CategoryTheory.Functor.ext hbZ ?_
  intro D E h
  exact (hmZ h).1

/-- Given an object `x` over `b : U ⟶ S` in a slice stack with coherent torus action and a
commutative group scheme `H` over `U` whose points identify naturally with `i.presheaf` along
`Over.map b`, there is a restriction diagram `Z` of `x` over the identity section together with
natural multiplicative vertical labels induced by `i.overTarget`. -/
theorem torusFixedStage_loopModel_diagram
    {S : Scheme.{u}} {T : Grp (Over S)} (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (i : TorusReparametrizations T) {U : Scheme.{u}} (b : U ⟶ S)
    (x : X.val.obj ⟨op (Over.mk b)⟩)
    (H : Grp (Over U)) (hH_comm : IsCommMonObj H.X)
    (pts : ∀ D : Over U, (D ⟶ H.X) ≃* i.presheaf.obj (op ((Over.map b).obj D)))
    (pts_nat : ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
      pts E (f ≫ a) = (i.presheaf.map ((Over.map b).map f).op).hom (pts D a)) :
    ∃ (Z : (Over U)ᵒᵖ ⥤ A.action.Grothendieck)
      (label : ∀ D : Over U, (D ⟶ H.X) →
        ((Z.obj (op D)).base ⟶ (Z.obj (op D)).base))
      (hbase : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
        (Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor),
      (∀ D : Over U, Z.obj (op D) =
        (actionFiberInclusion A ((Over.map b).obj D)).obj
          ((X.val.map (Over.homMk D.hom rfl : (Over.map b).obj D ⟶ Over.mk b).op.toLoc).toFunctor.obj x)) ∧
      (∀ D a, label D a =
        eqToHom (Functor.congr_obj hbase (op D)) ≫
          Stack.singleObjSectionLabel (P := yonedaGrp.obj T) (op ((Over.map b).obj D))
            ((i.overTarget.app (op ((Over.map b).obj D))).hom (pts D a)) ≫
          eqToHom (Functor.congr_obj hbase (op D)).symm) ∧
      (∀ D a, (label D a).base = 𝟙 _) ∧
      (∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
        label D a ≫ (Z.map f.op).base = (Z.map f.op).base ≫ label E (f ≫ a)) ∧
      (∀ D, label D 1 = 𝟙 _) ∧
      (∀ D a c, label D (a * c) = label D a ≫ label D c) := by
  obtain ⟨Z, hZobj, hbase⟩ := actionFiberInclusion_restrictionDiagram X.property.1 A x
    (Over.map b) (fun D => Over.homMk D.hom rfl) (fun _ _ f => Over.OverMorphism.ext (Over.w f))
  have hH_mul_comm : ∀ (D : Over U) (a c : D ⟶ H.X), a * c = c * a := fun D =>
    ((isCommMonObj_iff_isMulCommutative H.X).mp hH_comm D).is_comm.comm
  let Tp : (Over S)ᵒᵖ ⥤ GrpCat.{u} := yonedaGrp.obj T
  let lblElem (D : Over U) (a : D ⟶ H.X) : Tp.obj (op ((Over.map b).obj D)) :=
    (i.overTarget.app (op ((Over.map b).obj D))).hom (pts D a)
  let label (D : Over U) (a : D ⟶ H.X) : (Z.obj (op D)).base ⟶ (Z.obj (op D)).base :=
    eqToHom (Functor.congr_obj hbase (op D)) ≫
      Stack.singleObjSectionLabel (P := Tp) (op ((Over.map b).obj D)) (lblElem D a) ≫
      eqToHom (Functor.congr_obj hbase (op D)).symm
  have groth_conj_label_base :
      ∀ {p q : Grothendieck (deloopedPresheaf Tp)} (e : p = q) (l : q ⟶ q),
        l.base = 𝟙 q.base → (eqToHom e ≫ l ≫ eqToHom e.symm).base = 𝟙 p.base := by
    rintro p _ rfl l hl
    rw [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hl
  have conj_id :
      ∀ {p q : Grothendieck (deloopedPresheaf Tp)} (e : p = q),
        eqToHom e ≫ 𝟙 q ≫ eqToHom e.symm = 𝟙 p := by
    rintro p _ rfl
    simp
  have conj_comp :
      ∀ {p q : Grothendieck (deloopedPresheaf Tp)} (e : p = q) (l₁ l₂ : q ⟶ q),
        eqToHom e ≫ (l₁ ≫ l₂) ≫ eqToHom e.symm =
          (eqToHom e ≫ l₁ ≫ eqToHom e.symm) ≫ (eqToHom e ≫ l₂ ≫ eqToHom e.symm) := by
    rintro p _ rfl l₁ l₂
    simp
  have hvert : ∀ D a, (label D a).base = 𝟙 _ := fun D a =>
    groth_conj_label_base (Functor.congr_obj hbase (op D)) _ rfl
  have hnat_lbl : ∀ {D E : Over U} (f : E ⟶ D) (a : D ⟶ H.X),
      label D a ≫ (Z.map f.op).base = (Z.map f.op).base ≫ label E (f ≫ a) := by
    intro D E f a
    have hZmap : (Z.map f.op).base =
        eqToHom (Functor.congr_obj hbase (op D)) ≫
          Tp.singleObjSection.toFunctor.map ((Over.map b).map f).op ≫
          eqToHom (Functor.congr_obj hbase (op E)).symm :=
      Functor.congr_hom hbase f.op
    rw [hZmap]
    have hcomp_lbl :
        Stack.singleObjSectionLabel (P := Tp) (op ((Over.map b).obj D)) (lblElem D a) ≫
          Tp.singleObjSection.toFunctor.map ((Over.map b).map f).op =
        Tp.singleObjSection.toFunctor.map ((Over.map b).map f).op ≫
          Stack.singleObjSectionLabel (P := Tp) (op ((Over.map b).obj E)) (lblElem E (f ≫ a)) := by
      refine (Stack.singleObjSectionLabel_naturality (P := Tp)
        ((Over.map b).map f).op (lblElem D a)).trans ?_
      congr 2
      dsimp only [lblElem]
      rw [pts_nat f a]
      exact congrArg (fun φ : i.presheaf.obj (op ((Over.map b).obj D)) ⟶
          Tp.obj (op ((Over.map b).obj E)) => φ.hom (pts D a))
        (i.overTarget.naturality ((Over.map b).map f).op).symm
    dsimp only [label]
    have hstep :
        ∀ {x₁ x₂ y₁ y₂ : Grothendieck (deloopedPresheaf Tp)}
          (e₁ : x₁ = y₁) (e₂ : x₂ = y₂)
          (l₁ : y₁ ⟶ y₁) (l₂ : y₂ ⟶ y₂) (g : y₁ ⟶ y₂),
          l₁ ≫ g = g ≫ l₂ →
          (eqToHom e₁ ≫ l₁ ≫ eqToHom e₁.symm) ≫ (eqToHom e₁ ≫ g ≫ eqToHom e₂.symm) =
          (eqToHom e₁ ≫ g ≫ eqToHom e₂.symm) ≫ (eqToHom e₂ ≫ l₂ ≫ eqToHom e₂.symm) := by
      rintro x₁ x₂ _ _ rfl rfl l₁ l₂ g hlg
      simpa using hlg
    exact hstep _ _ _ _ _ hcomp_lbl
  have hone_lbl : ∀ D, label D 1 = 𝟙 _ := by
    intro D
    dsimp only [label, lblElem]
    rw [map_one, map_one, Stack.singleObjSectionLabel_one]
    exact conj_id (Functor.congr_obj hbase (op D))
  have hmul_lbl : ∀ D a c, label D (a * c) = label D a ≫ label D c := by
    intro D a c
    dsimp only [label, lblElem]
    rw [hH_mul_comm D a c, map_mul, map_mul, ← Stack.singleObjSectionLabel_comp]
    exact conj_comp (Functor.congr_obj hbase (op D)) _ _
  exact ⟨Z, label, hbase, hZobj, fun _ _ => rfl, hvert, hnat_lbl, hone_lbl, hmul_lbl⟩

end HodgeAtoms
