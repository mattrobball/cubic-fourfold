module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_p_datum
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_j_hom_laws
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.effective_descent.cartesian_lift_comp_cartesian_lift
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.effective_descent.cg_hom_comp_iota_map
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.effective_descent.cg_hom_map_comp_hom_comp_cartesian_lift
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison.api

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u

open Pseudofunctor.CoGrothendieck

@[blueprint "total_object_from_p_datum_component_comm_base"]
private theorem totalObjectFromPDatumComponentCommBase {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P)
        (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D)
    (M0 : P.obj ⟨op (⟨S, x⟩ : X.CoGrothendieck)⟩)
    (iso : (P.toDescentData (fun (f : R.arrows.category) => cartesianLift x f.obj.hom)).obj M0 ≅
      transportedDatum X P R D x e)
    {Y : C} (q : Y ⟶ S) (i₁ i₂ : R.arrows.category)
    (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
    (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q) :
    ((((totalStack P).map f₁.op.toLoc).toFunctor.map
        ({ base := e.hom.hom i₁, fiber := iso.hom.hom i₁ } :
          (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
            (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₁ ⟶ D.obj i₁)) ≫
      D.hom q f₁ f₂ hf₁ hf₂).base =
      ((((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
        (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).hom q f₁ f₂ hf₁ hf₂ ≫
        ((totalStack P).map f₂.op.toLoc).toFunctor.map
          ({ base := e.hom.hom i₂, fiber := iso.hom.hom i₂ } :
            (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
              (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₂ ⟶ D.obj i₂)).base := by
  have hcomm := (((totalStackProj P).toDescentDataCompMapDescentDataIso
    (fun (f : R.arrows.category) ↦ f.obj.hom)).app
    (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).hom.comm q f₁ f₂ hf₁ hf₂
  have hψ1 : ((((totalStackProj P).toDescentDataCompMapDescentDataIso
      (fun (f : R.arrows.category) ↦ f.obj.hom)).app
      (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).hom.hom i₁) = 𝟙 _ := by
    rfl
  have hψ2 : ((((totalStackProj P).toDescentDataCompMapDescentDataIso
      (fun (f : R.arrows.category) ↦ f.obj.hom)).app
      (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).hom.hom i₂) = 𝟙 _ := by
    rfl
  rw [hψ1, hψ2] at hcomm
  erw [CategoryTheory.Functor.map_id] at hcomm
  erw [CategoryTheory.Functor.map_id] at hcomm
  erw [Category.id_comp] at hcomm
  erw [Category.comp_id] at hcomm
  have hL2 : (Pseudofunctor.StrongTrans.mapPullHom (totalStackProj P))
      ((((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
        (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).hom q f₁ f₂ hf₁ hf₂) =
      ((((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
        (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).hom q f₁ f₂ hf₁ hf₂).base := by
    simp only [Pseudofunctor.StrongTrans.mapPullHom_def]
    simp [totalStackProj, NatIso.ofComponents]
    erw [Category.id_comp, Category.comp_id]
    rfl
  have hρ : ((X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x).hom
        q f₁ f₂ hf₁ hf₂ =
      ((((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
        (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).hom q f₁ f₂ hf₁ hf₂).base := by
    rw [← hL2]
    exact hcomm
  have hD : (Pseudofunctor.StrongTrans.mapPullHom (totalStackProj P)) (D.hom q f₁ f₂ hf₁ hf₂) = (D.hom q f₁ f₂ hf₁ hf₂).base := by
    simp only [Pseudofunctor.StrongTrans.mapPullHom_def]
    simp [totalStackProj, NatIso.ofComponents]
    erw [Category.id_comp, Category.comp_id]
    rfl
  change (((totalStack P).map f₁.op.toLoc).toFunctor.map
        ({ base := e.hom.hom i₁, fiber := iso.hom.hom i₁ } :
          (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
            (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₁ ⟶ D.obj i₁)).base ≫
      (D.hom q f₁ f₂ hf₁ hf₂).base =
      ((((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
        (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).hom q f₁ f₂ hf₁ hf₂).base ≫
      (((totalStack P).map f₂.op.toLoc).toFunctor.map
        ({ base := e.hom.hom i₂, fiber := iso.hom.hom i₂ } :
          (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
            (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₂ ⟶ D.obj i₂)).base
  have hb1 : (((totalStack P).map f₁.op.toLoc).toFunctor.map
        ({ base := e.hom.hom i₁, fiber := iso.hom.hom i₁ } :
          (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
            (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₁ ⟶ D.obj i₁)).base =
      (X.map f₁.op.toLoc).toFunctor.map (e.hom.hom i₁) := rfl
  have hb2 : (((totalStack P).map f₂.op.toLoc).toFunctor.map
        ({ base := e.hom.hom i₂, fiber := iso.hom.hom i₂ } :
          (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
            (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₂ ⟶ D.obj i₂)).base =
      (X.map f₂.op.toLoc).toFunctor.map (e.hom.hom i₂) := rfl
  rw [hb1, hb2]
  have he := e.hom.comm q f₁ f₂ hf₁ hf₂
  rw [show ((Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P)
        (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D).hom q f₁ f₂ hf₁ hf₂
      = (Pseudofunctor.StrongTrans.mapPullHom (totalStackProj P)) (D.hom q f₁ f₂ hf₁ hf₂) from rfl, hD] at he
  rw [← hρ]
  exact he


set_option backward.isDefEq.respectTransparency false in
/-- The transition of a descended object identifies the two composite cartesian lifts. -/
private theorem descentTransition_comp_cartesianLift {B : Type uc} [Category.{vc} B]
    {F : Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v, u}}
    {S : B} {I : Type*} {T : I → B} (g : ∀ i, T i ⟶ S) (m : F.obj ⟨op S⟩)
    {Y : B} (q : Y ⟶ S) {i j : I} (f : Y ⟶ T i) (h : Y ⟶ T j)
    (hf : f ≫ g i = q) (hh : h ≫ g j = q) :
    (Hom.mk h (((F.toDescentData g).obj m).hom q f h hf hh) :
      domainCartesianLift ((F.map (g i).op.toLoc).toFunctor.obj m) f ⟶
        domainCartesianLift m (g j)) ≫ cartesianLift m (g j) =
      cartesianLift ((F.map (g i).op.toLoc).toFunctor.obj m) f ≫ cartesianLift m (g i) := by
  rw [Pseudofunctor.DescentData.toDescentData_obj_hom, Pseudofunctor.compIso_inv,
    Pseudofunctor.compIso_hom]
  exact (cgHom_mapComp'_hom_comp_cartesianLift h (g j) q hh _).trans
    (cartesianLift_comp_cartesianLift f (g i) q hf).symm

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_object_from_p_datum_component_comm_fiber"]
private theorem totalObjectFromPDatumComponentCommFiber {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P)
        (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D)
    (M0 : P.obj ⟨op (⟨S, x⟩ : X.CoGrothendieck)⟩)
    (iso : (P.toDescentData (fun (f : R.arrows.category) => cartesianLift x f.obj.hom)).obj M0 ≅
      transportedDatum X P R D x e)
    {Y : C} (q : Y ⟶ S) (i₁ i₂ : R.arrows.category)
    (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
    (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q) :
    ((((totalStack P).map f₁.op.toLoc).toFunctor.map
        ({ base := e.hom.hom i₁, fiber := iso.hom.hom i₁ } :
          (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
            (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₁ ⟶ D.obj i₁)) ≫
      D.hom q f₁ f₂ hf₁ hf₂).fiber =
      ((((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
        (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).hom q f₁ f₂ hf₁ hf₂ ≫
        ((totalStack P).map f₂.op.toLoc).toFunctor.map
          ({ base := e.hom.hom i₂, fiber := iso.hom.hom i₂ } :
            (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
              (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₂ ⟶ D.obj i₂)).fiber ≫
        eqToHom (totalObjectFromPDatumComponentCommBase X P R D x e M0 iso q i₁ i₂ f₁ f₂ hf₁ hf₂ ▸ rfl) := by
  let M : (totalStack P).obj ⟨op S⟩ := ⟨x, M0⟩
  let A := ((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj M
  let m (i : R.arrows.category) : A.obj i ⟶ D.obj i :=
    ⟨e.hom.hom i, iso.hom.hom i⟩
  let g (i : R.arrows.category) := i.obj.hom
  let c (i : R.arrows.category) := cartesianLift x (g i)
  -- Use the iterated pullback along the first factorization as the overlap object.
  let a₁ := cartesianLift ((X.map (g i₁).op.toLoc).toFunctor.obj x) f₁
  let A₁ := domainCartesianLift (F := totalStack P) (A.obj i₁) f₁
  let A₂ : (totalStack P).CoGrothendieck := ⟨i₂.obj.left, A.obj i₂⟩
  let α : A₁ ⟶ A₂ := ⟨f₂, A.hom q f₁ f₂ hf₁ hf₂⟩
  have hα : α ≫ cartesianLift (F := totalStack P) M (g i₂) =
      cartesianLift (F := totalStack P) (A.obj i₁) f₁ ≫ cartesianLift (F := totalStack P) M (g i₁) :=
    descentTransition_comp_cartesianLift g M q f₁ f₂ hf₁ hf₂
  let K := totalStackComparison P
  let L {T U : C} (f : T ⟶ U) (d : (totalStack P).obj ⟨op U⟩) :=
    cartesianLift (F := P) d.fiber (cartesianLift d.base f)
  have mapLift {T U : C} (f : T ⟶ U) (d : (totalStack P).obj ⟨op U⟩) :
      K.map (cartesianLift (F := totalStack P) d f) = L f d := by
    change (totalStackComparison P).map _ = _
    rw [totalStackComparison_factor]
    change (coGrothendieckPrecomp (ι X T) P).map
      (𝟙 (((totalStack P).map f.op.toLoc).toFunctor.obj d)) ≫ L f d = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  let a₂ : domainCartesianLift ((X.map (g i₁).op.toLoc).toFunctor.obj x) f₁ ⟶
      domainCartesianLift x (g i₂) := ⟨f₂, (A.hom q f₁ f₂ hf₁ hf₂).base⟩
  have hαbase : (K.map α).base = a₂ := by
    change ((totalStackComparison P).map α).base = _
    rw [totalStackComparison_factor]
    exact ι_map_comp_cartesianLift f₂ (A.hom q f₁ f₂ hf₁ hf₂).base
  let b := a₁ ≫ c i₁
  have ha : a₂ ≫ c i₂ = b := by
    have h := congrArg (fun f => K.map f) hα
    simp only [Functor.map_comp, mapLift] at h
    have hbase := congrArg Hom.base h
    change (K.map α).base ≫ c i₂ = b at hbase
    rwa [hαbase] at hbase
  let AP := (P.toDescentData c).obj M0
  let β : (totalStackComparison P).obj A₁ ⟶ (totalStackComparison P).obj A₂ :=
    ⟨a₂, AP.hom b a₁ a₂ rfl ha⟩
  have hβ : β ≫ cartesianLift (F := P) M0 (c i₂) =
      cartesianLift (F := P) (AP.obj i₁) a₁ ≫ cartesianLift (F := P) M0 (c i₁) :=
    descentTransition_comp_cartesianLift c M0 b a₁ a₂ rfl ha
  have cancelP {B B' : X.CoGrothendieck} (d : P.obj ⟨op B'⟩) (f : B ⟶ B')
      {Z : P.CoGrothendieck} {p r : Z ⟶ domainCartesianLift d f}
      (hb : p.base = r.base) (h : p ≫ cartesianLift d f = r ≫ cartesianLift d f) :
      p = r := by
    let _ := isStronglyCartesian_homCartesianLift d f
    let _ : (Pseudofunctor.CoGrothendieck.forget P).IsHomLift p.base p := Functor.IsHomLift.map (p := Pseudofunctor.CoGrothendieck.forget P) p
    let _ : (Pseudofunctor.CoGrothendieck.forget P).IsHomLift p.base r := hb.symm ▸ Functor.IsHomLift.map (p := Pseudofunctor.CoGrothendieck.forget P) r
    exact Functor.IsStronglyCartesian.ext (Pseudofunctor.CoGrothendieck.forget P) f (cartesianLift d f) p.base h
  -- The comparison identifies the two transition arrows by cartesian uniqueness.
  have hcompα : K.map α = β := by
    apply cancelP M0 (c i₂)
    · exact hαbase
    · change K.map α ≫ L (g i₂) M = _
      rw [← mapLift (g i₂) M, ← K.map_comp, hα, K.map_comp, mapLift, mapLift]
      exact hβ.symm
  have hcomm :
      ((totalStack P).map f₁.op.toLoc).toFunctor.map (m i₁) ≫ D.hom q f₁ f₂ hf₁ hf₂ =
      A.hom q f₁ f₂ hf₁ hf₂ ≫ ((totalStack P).map f₂.op.toLoc).toFunctor.map (m i₂) := by
    let δ := D.hom q f₁ f₂ hf₁ hf₂
    let B₂ : (totalStack P).CoGrothendieck := ⟨i₂.obj.left, D.obj i₂⟩
    let d : domainCartesianLift (D.obj i₁) f₁ ⟶ B₂ := ⟨f₂, δ⟩
    let η (i : R.arrows.category) := (ι X i.obj.left).map (e.hom.hom i)
    let j (i : R.arrows.category) := (ι P (domainCartesianLift x (g i))).map (iso.hom.hom i)
    have hj (i : R.arrows.category) :
        j i ≫ cartesianLift (F := P) (D.obj i).fiber (η i) =
          (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.forgetComp P (ι X i.obj.left)).map (m i) :=
      ι_map_comp_cartesianLift (η i) (iso.hom.hom i)
    -- Factor the transported transition through the comparison of the first restricted object.
    obtain ⟨r, hrbase, hr₁, hr₂⟩ :=
      transportedHom_comparison_factor X P R D x e b a₁ a₂ rfl ha
    let t := transportedHom X P R D x e _ b i₁ i₂ a₁ a₂ rfl ha
    let s := (ι P (domainCartesianLift ((X.map (g i₁).op.toLoc).toFunctor.obj x) f₁)).map
      ((P.map a₁.op.toLoc).toFunctor.map (iso.hom.hom i₁))
    have hs : s ≫ cartesianLift (F := P) (transportedObj X P R D x e i₁) a₁ =
        cartesianLift (F := P) (AP.obj i₁) a₁ ≫ j i₁ :=
      (cartesianLift_comp_ι_map a₁ (iso.hom.hom i₁)).symm
    let jY := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.forgetComp P (ι X Y)
    have hr : s ≫ r = jY.map (totalStackMapHom P f₁ (m i₁)) := by
      have h : (s ≫ r) ≫ L f₁ (D.obj i₁) =
          jY.map (totalStackMapHom P f₁ (m i₁)) ≫ L f₁ (D.obj i₁) := by
        have hr₁' : r ≫ L f₁ (D.obj i₁) =
            cartesianLift (F := P) (transportedObj X P R D x e i₁) a₁ ≫
              cartesianLift (F := P) (D.obj i₁).fiber (η i₁) := by
          rw [← mapLift f₁ (D.obj i₁)]
          exact hr₁
        rw [Category.assoc, hr₁', ← Category.assoc, hs, Category.assoc, hj]
        exact (totalStackJHom_mapHom f₁ (m i₁)).symm
      apply cancelP _ _ ?_ h
      have hbase := congrArg Hom.base h
      let k := (s ≫ r).base
      let l := (jY.map (totalStackMapHom P f₁ (m i₁))).base
      have hk : k.base = 𝟙 Y := by
        change 𝟙 Y ≫ r.base.base = 𝟙 Y
        rw [hrbase, Category.id_comp]
      let _ := isStronglyCartesian_homCartesianLift (D.obj i₁).base f₁
      let _ : (Pseudofunctor.CoGrothendieck.forget X).IsHomLift (𝟙 Y) k := hk ▸ Functor.IsHomLift.map (p := Pseudofunctor.CoGrothendieck.forget X) k
      let _ : (Pseudofunctor.CoGrothendieck.forget X).IsHomLift (𝟙 Y) l := Functor.IsHomLift.map (p := Pseudofunctor.CoGrothendieck.forget X) l
      exact Functor.IsStronglyCartesian.ext (Pseudofunctor.CoGrothendieck.forget X) f₁
        (cartesianLift (D.obj i₁).base f₁) (𝟙 Y) hbase
    let τ : domainCartesianLift (F := P) (transportedObj X P R D x e i₁) a₁ ⟶
        ⟨domainCartesianLift x (g i₂), transportedObj X P R D x e i₂⟩ :=
      ⟨a₂, t⟩
    have hiso : s ≫ τ = β ≫ j i₂ := by
      dsimp only [s, τ, β, j]
      rw [ι_map_comp_cgHom, cgHom_comp_ι_map]
      exact congrArg (fun v =>
        (Hom.mk a₂ v : K.obj A₁ ⟶
          ⟨domainCartesianLift x (g i₂), transportedObj X P R D x e i₂⟩))
        (iso.hom.comm b a₁ a₂ rfl ha)
    change totalStackMapHom P f₁ (m i₁) ≫ δ =
      A.hom q f₁ f₂ hf₁ hf₂ ≫ totalStackMapHom P f₂ (m i₂)
    apply totalStackJHom_cancel f₂ (D.obj i₂)
    change jY.map (totalStackMapHom P f₁ (m i₁) ≫ δ) ≫ L f₂ (D.obj i₂) =
      jY.map (A.hom q f₁ f₂ hf₁ hf₂ ≫ totalStackMapHom P f₂ (m i₂)) ≫ L f₂ (D.obj i₂)
    calc
      _ = (s ≫ r) ≫ K.map d := by
        rw [jY.map_comp, Category.assoc, ← hr]
        exact congrArg ((s ≫ r) ≫ ·) (totalStackComparison_factor P d).symm
      _ = β ≫ (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.forgetComp P (ι X i₂.obj.left)).map (m i₂) := by
        have hδ (q' : Y ⟶ S) (h₁ : f₁ ≫ g i₁ = q') (h₂ : f₂ ≫ g i₂ = q') :
            D.hom q' f₁ f₂ h₁ h₂ = δ := by
          obtain rfl : q' = q := h₁.symm.trans hf₁
          rfl
        have hr₂' : r ≫ K.map d = τ ≫ cartesianLift (F := P) (D.obj i₂).fiber (η i₂) := by
          refine (congrArg (fun v =>
            r ≫ K.map (Hom.mk f₂ v : domainCartesianLift (D.obj i₁) f₁ ⟶ B₂))
            (hδ b.base rfl (congrArg Hom.base ha))).symm.trans ?_
          exact hr₂
        calc
          _ = s ≫ (τ ≫ cartesianLift (F := P) (D.obj i₂).fiber (η i₂)) :=
            (Category.assoc _ _ _).trans (congrArg (s ≫ ·) hr₂')
          _ = _ := by rw [← Category.assoc, hiso, Category.assoc, hj]
      _ = _ := by
        rw [← hcompα]
        change (totalStackComparison P).map α ≫ _ = _
        rw [totalStackComparison_factor, Category.assoc]
        change jY.map (A.hom q f₁ f₂ hf₁ hf₂) ≫ (L f₂ (A.obj i₂) ≫ _) = _
        rw [← totalStackJHom_mapHom f₂ (m i₂), ← Category.assoc]
        change (jY.map (A.hom q f₁ f₂ hf₁ hf₂) ≫ jY.map (totalStackMapHom P f₂ (m i₂))) ≫ _ = _
        rw [← jY.map_comp]
  exact Pseudofunctor.CoGrothendieck.Hom.congr hcomm

/-- The component arrows used to assemble the descended total object respect the descent maps. -/
private theorem totalObjectFromPDatumComponentComm {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P)
        (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D)
    (M0 : P.obj ⟨op (⟨S, x⟩ : X.CoGrothendieck)⟩)
    (iso : (P.toDescentData (fun (f : R.arrows.category) => cartesianLift x f.obj.hom)).obj M0 ≅
      transportedDatum X P R D x e)
    {Y : C} (q : Y ⟶ S) (i₁ i₂ : R.arrows.category)
    (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left)
    (hf₁ : f₁ ≫ i₁.obj.hom = q) (hf₂ : f₂ ≫ i₂.obj.hom = q) :
    (((totalStack P).map f₁.op.toLoc).toFunctor.map
      ({ base := e.hom.hom i₁, fiber := iso.hom.hom i₁ } :
        (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
          (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₁ ⟶ D.obj i₁)) ≫
        D.hom q f₁ f₂ hf₁ hf₂ =
      (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
        (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).hom q f₁ f₂ hf₁ hf₂ ≫
        ((totalStack P).map f₂.op.toLoc).toFunctor.map
          ({ base := e.hom.hom i₂, fiber := iso.hom.hom i₂ } :
            (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
              (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₂ ⟶ D.obj i₂) := by
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _
    (totalObjectFromPDatumComponentCommBase X P R D x e M0 iso q i₁ i₂ f₁ f₂ hf₁ hf₂)
    (totalObjectFromPDatumComponentCommFiber X P R D x e M0 iso q i₁ i₂ f₁ f₂ hf₁ hf₂)

/-- From an object M0 over ⟨S, x⟩ whose descent datum is the transported one, the total object ⟨x, M0⟩
descends the total datum D. -/
@[blueprint "total_object_from_p_datum"]
theorem totalObjectFromPDatum {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P) (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D)
    (M0 : P.obj ⟨op (⟨S, x⟩ : X.CoGrothendieck)⟩)
    (iso : (P.toDescentData (fun (f : R.arrows.category) => cartesianLift x f.obj.hom)).obj M0 ≅
      transportedDatum X P R D x e) :
    ∃ M : (totalStack P).obj ⟨op S⟩,
      Nonempty (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj M ≅ D) := by
  let M : (totalStack P).obj ⟨op S⟩ := ⟨x, M0⟩
  refine ⟨M, ⟨?_⟩⟩
  let h1 : ∀ i, (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj M).obj i ≅ (D.obj i) := fun i => by
    let homF : (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj M).obj i ⟶ D.obj i :=
      { base := e.hom.hom i
        fiber := iso.hom.hom i }
    have hbase_hom_inv : e.hom.hom i ≫ e.inv.hom i = 𝟙 _ := by
      simpa only [Pseudofunctor.DescentData.comp_hom,
        Pseudofunctor.DescentData.id_hom] using
        congrArg (fun φ => φ.hom i) e.hom_inv_id
    have hbase_inv_hom : e.inv.hom i ≫ e.hom.hom i = 𝟙 _ := by
      simpa only [Pseudofunctor.DescentData.comp_hom,
        Pseudofunctor.DescentData.id_hom] using
        congrArg (fun φ => φ.hom i) e.inv_hom_id
    let baseIso :
        ((X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x).obj i ≅
          ((Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P)
            (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D).obj i :=
      { hom := e.hom.hom i
        inv := e.inv.hom i
        hom_inv_id := hbase_hom_inv
        inv_hom_id := hbase_inv_hom }
    have hfiber_hom_inv : iso.hom.hom i ≫ iso.inv.hom i = 𝟙 _ := by
      simpa only [Pseudofunctor.DescentData.comp_hom,
        Pseudofunctor.DescentData.id_hom] using
        congrArg (fun φ => φ.hom i) iso.hom_inv_id
    have hfiber_inv_hom : iso.inv.hom i ≫ iso.hom.hom i = 𝟙 _ := by
      simpa only [Pseudofunctor.DescentData.comp_hom,
        Pseudofunctor.DescentData.id_hom] using
        congrArg (fun φ => φ.hom i) iso.inv_hom_id
    let fiberIso :
        ((P.toDescentData (fun (f : R.arrows.category) => cartesianLift x f.obj.hom)).obj M0).obj i ≅
          (transportedDatum X P R D x e).obj i :=
      { hom := iso.hom.hom i
        inv := iso.inv.hom i
        hom_inv_id := hfiber_hom_inv
        inv_hom_id := hfiber_inv_hom }
    have hbase : IsIso homF.base := by
      dsimp [homF]
      exact baseIso.isIso_hom
    have hfiber : IsIso homF.fiber := by
      dsimp [homF]
      exact fiberIso.isIso_hom
    letI : IsIso homF.base := hbase
    letI : IsIso homF.fiber := hfiber
    letI : IsIso homF := coGrothendieck_hom_isIso_of_components homF
    exact asIso homF
  exact Pseudofunctor.DescentData.isoMk h1 (by
    intro Y q i₁ i₂ f₁ f₂ hf₁ hf₂
    change ((totalStack P).map f₁.op.toLoc).toFunctor.map
        ({ base := e.hom.hom i₁, fiber := iso.hom.hom i₁ } :
          (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
            (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₁ ⟶ D.obj i₁) ≫
        D.hom q f₁ f₂ hf₁ hf₂ =
      (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
        (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).hom q f₁ f₂ hf₁ hf₂ ≫
        ((totalStack P).map f₂.op.toLoc).toFunctor.map
          ({ base := e.hom.hom i₂, fiber := iso.hom.hom i₂ } :
            (((totalStack P).toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj
              (⟨x, M0⟩ : (totalStack P).obj ⟨op S⟩)).obj i₂ ⟶ D.obj i₂)
    exact totalObjectFromPDatumComponentComm X P R D x e M0 iso q i₁ i₂
      f₁ f₂ hf₁ hf₂)

end HodgeAtoms.Stack
