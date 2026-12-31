module

public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparatedDiagonalTFAE
public import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
public import StacksFrontier.CategoryTheory.TwoYoneda.TautologicalValue
public import StacksFrontier.AlgebraicGeometry.Stacks.ChowChangeOfBaseCarryBack
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.RelativeDiagonalFibre
import StacksFrontier.CategoryTheory.FiberedCategory.SliceAsElements
import StacksFrontier.CategoryTheory.FiberedCategory.ElementsSection
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.Transport

/-!
Helper lemma for `separated_of_well_nigh_affine_stabilizer`: properness of the pullback of the
diagonal of a representing algebraic space along a morphism from a scheme, deduced from properness
of the relative diagonal of the stack morphism.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private lemma relDiag_cancel_eq {𝒞 : Type*} [Category 𝒞]
    {a b c d e g h₁ h₂ : 𝒞}
    (γ₁ : a ⟶ b) (fa : b ⟶ c) (hcd : c = d)
    (t₁ : a ⟶ e) (i₁ : e ⟶ d) (i₁_inv : d ⟶ e) (hi₁ : i₁ ≫ i₁_inv = 𝟙 e)
    (hγ₁ : γ₁ ≫ (fa ≫ eqToHom hcd) = t₁ ≫ i₁)
    (t_mid : e ⟶ g) (i₂ : g ⟶ h₁) (h₁₂ : h₁ = h₂) (h₂₁ : h₂ = h₁) :
    γ₁ ≫ (fa ≫ eqToHom hcd ≫ i₁_inv ≫ t_mid ≫ i₂ ≫ eqToHom h₁₂) ≫ eqToHom h₂₁ =
      (t₁ ≫ t_mid) ≫ i₂ := by
  have h1 : γ₁ ≫ (fa ≫ eqToHom hcd ≫ i₁_inv ≫ t_mid ≫ i₂ ≫ eqToHom h₁₂) ≫ eqToHom h₂₁ =
      (γ₁ ≫ (fa ≫ eqToHom hcd)) ≫ i₁_inv ≫ t_mid ≫ i₂ := by
    simp [Category.assoc]
  rw [h1, hγ₁]
  simp [Category.assoc, reassoc_of% hi₁]

private lemma catFib_mk_eq {C : Type (u + 1)} [Category.{u} C] {obj : Type (u + 1)} [i : Category.{u} obj]
    {p₁ p₂ : obj ⥤ C} (hp : p₁ = p₂)
    (h₁ : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p₁)
    (h₂ : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p₂) :
    Stacks.CategoryTheory.CatFiberedInGroupoids.mk.{u, u, u + 1, u + 1}
      { obj := obj, category := i, p := p₁ } h₁ =
    Stacks.CategoryTheory.CatFiberedInGroupoids.mk.{u, u, u + 1, u + 1}
      { obj := obj, category := i, p := p₂ } h₂ := by
  subst hp; rfl

private lemma catFib_hom_heq {C : Type (u + 1)} [Category.{u} C]
    {o₁ o₂ : Type (u + 1)} [i₁ : Category.{u} o₁] [i₂ : Category.{u} o₂]
    {p₁ p₁' : o₁ ⥤ C} {p₂ p₂' : o₂ ⥤ C}
    (hp₁ : p₁ = p₁') (hp₂ : p₂ = p₂')
    {F₁ F₂ : o₁ ⥤ o₂} (hF : F₁ = F₂)
    {h₁ : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p₁}
    {h₁' : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p₁'}
    {h₂ : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p₂}
    {h₂' : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p₂'}
    {w₁ : F₁ ⋙ p₂ = p₁} {w₂ : F₂ ⋙ p₂' = p₁'} :
    HEq (show Stacks.CategoryTheory.CatFiberedInGroupoids.mk.{u, u, u + 1, u + 1}
          { obj := o₁, category := i₁, p := p₁ } h₁ ⟶
          Stacks.CategoryTheory.CatFiberedInGroupoids.mk.{u, u, u + 1, u + 1}
          { obj := o₂, category := i₂, p := p₂ } h₂ from
        Bicategory.InducedBicategory.mkHom { toFunctor := F₁, w := w₁ })
      (show Stacks.CategoryTheory.CatFiberedInGroupoids.mk.{u, u, u + 1, u + 1}
          { obj := o₁, category := i₁, p := p₁' } h₁' ⟶
          Stacks.CategoryTheory.CatFiberedInGroupoids.mk.{u, u, u + 1, u + 1}
          { obj := o₂, category := i₂, p := p₂' } h₂' from
        Bicategory.InducedBicategory.mkHom { toFunctor := F₂, w := w₂ }) := by
  subst hp₁; subst hp₂; subst hF; rfl

private lemma transport_isProper_relativeDiagonal
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S)
    {W₁ W₂ X₁ X₂ : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1}
      (Stacks.AlgebraicGeometry.BigFppfOver B S hS)}
    {F₁ : W₁ ⟶ X₁} {F₂ : W₂ ⟶ X₂}
    (hW : W₁ = W₂) (hX : X₁ = X₂) (hF : HEq F₁ F₂)
    (hp : Stacks.AlgebraicGeometry.Stack.IsProper B S hS
      (Stacks.AlgebraicGeometry.Stack.relativeDiagonal.{u, u, u + 1} B S hS W₁ X₁ F₁)) :
    Stacks.AlgebraicGeometry.Stack.IsProper B S hS
      (Stacks.AlgebraicGeometry.Stack.relativeDiagonal.{u, u, u + 1} B S hS W₂ X₂ F₂) := by
  subst W₂; subst X₂; cases eq_of_heq hF; exact hp

private lemma reloc_eval_eq_iff {C : Type (u + 1)} [Category.{u} C] {A B₀ : C} (a : A ⟶ B₀)
    (F : (Over A)ᵒᵖ ⥤ Type u) (U₀ : Over B₀)
    (h₁ h₂ : yoneda.obj U₀ ⟶ (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor a).obj F)
    (hx : (h₁.app (op U₀) (𝟙 U₀)).val.1 = (h₂.app (op U₀) (𝟙 U₀)).val.1)
    (W : (Over B₀)ᵒᵖ) (ψ : W.unop ⟶ U₀) :
    h₁.app W ψ = h₂.app W ψ ↔
      F.map (Over.homMk ψ.left rfl : Over.mk (ψ.left ≫ (h₁.app (op U₀) (𝟙 U₀)).val.1) ⟶
          Over.mk (h₁.app (op U₀) (𝟙 U₀)).val.1).op (h₁.app (op U₀) (𝟙 U₀)).val.2 =
      F.map ((Over.homMk ψ.left rfl : Over.mk (ψ.left ≫ (h₁.app (op U₀) (𝟙 U₀)).val.1) ⟶
          Over.mk (h₁.app (op U₀) (𝟙 U₀)).val.1) ≫
          eqToHom (congrArg Over.mk hx)).op (h₂.app (op U₀) (𝟙 U₀)).val.2 := by
  let y₁ := h₁.app (op U₀) (𝟙 U₀)
  let y₂ := h₂.app (op U₀) (𝟙 U₀)
  have hnat₁ : h₁.app W ψ =
      ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor a).obj F).map ψ.op y₁ := by
    have h := NatTrans.naturality_apply h₁ ψ.op (𝟙 U₀)
    simpa [y₁] using h
  have hnat₂ : h₂.app W ψ =
      ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor a).obj F).map ψ.op y₂ := by
    have h := NatTrans.naturality_apply h₂ ψ.op (𝟙 U₀)
    simpa [y₂] using h
  have hfst : (((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor a).obj F).map ψ.op y₁).val.1 =
      (((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor a).obj F).map ψ.op y₂).val.1 :=
    congrArg (ψ.left ≫ ·) hx
  have hmap_eq_iff : ∀ {A₁ A₂ : Over A} (hA : A₁ = A₂)
      (a₁ : F.obj (op A₁)) (a₂ : F.obj (op A₂)),
      HEq a₁ a₂ ↔ a₁ = F.map (eqToHom (congrArg op hA.symm)) a₂ := by
    intro _ _ hA _ _
    subst hA
    simp
  have hstep : (Over.homMk ψ.left rfl : Over.mk (ψ.left ≫ y₂.val.1) ⟶ Over.mk y₂.val.1).op ≫
        eqToHom (congrArg op (congrArg Over.mk hfst.symm)) =
      ((Over.homMk ψ.left rfl : Over.mk (ψ.left ≫ y₁.val.1) ⟶ Over.mk y₁.val.1) ≫
        eqToHom (congrArg Over.mk hx)).op := by
    have hl : (eqToHom (congrArg Over.mk hfst) : Over.mk (ψ.left ≫ y₁.val.1) ⟶ Over.mk (ψ.left ≫ y₂.val.1)) ≫
          (Over.homMk ψ.left rfl : Over.mk (ψ.left ≫ y₂.val.1) ⟶ Over.mk y₂.val.1) =
        (Over.homMk ψ.left rfl : Over.mk (ψ.left ≫ y₁.val.1) ⟶ Over.mk y₁.val.1) ≫
          eqToHom (congrArg Over.mk hx) := by
      apply Over.OverMorphism.ext; simp
    rw [← hl, op_comp]
    congr 1
    exact (eqToHom_op _).symm
  rw [hnat₁, hnat₂]
  constructor
  · intro h
    have hsig := (Sigma.ext_iff.1 (congrArg Subtype.val h)).2
    have h1 := (hmap_eq_iff (congrArg Over.mk hfst) _ _).1 hsig
    let f₁ : Over.mk (ψ.left ≫ y₁.val.1) ⟶ Over.mk y₁.val.1 := Over.homMk ψ.left rfl
    let f₂ : Over.mk (ψ.left ≫ y₂.val.1) ⟶ Over.mk y₂.val.1 := Over.homMk ψ.left rfl
    have hres : F.map f₁.op y₁.val.2 =
        F.map (eqToHom (congrArg op (congrArg Over.mk hfst.symm))) (F.map f₂.op y₂.val.2) := h1
    have hcomp : F.map (eqToHom (congrArg op (congrArg Over.mk hfst.symm))) (F.map f₂.op y₂.val.2) =
        F.map (f₂.op ≫ eqToHom (congrArg op (congrArg Over.mk hfst.symm))) y₂.val.2 :=
      (F.map_comp_apply f₂.op (eqToHom (congrArg op (congrArg Over.mk hfst.symm))) y₂.val.2).symm
    exact hres.trans (hcomp.trans (congrArg (fun k => F.map k y₂.val.2) hstep))
  · intro h
    apply Subtype.ext
    apply Sigma.ext hfst
    apply (hmap_eq_iff (congrArg Over.mk hfst) _ _).2
    let f₁ : Over.mk (ψ.left ≫ y₁.val.1) ⟶ Over.mk y₁.val.1 := Over.homMk ψ.left rfl
    let f₂ : Over.mk (ψ.left ≫ y₂.val.1) ⟶ Over.mk y₂.val.1 := Over.homMk ψ.left rfl
    change F.map f₁.op y₁.val.2 =
      F.map (eqToHom (congrArg op (congrArg Over.mk hfst.symm))) (F.map f₂.op y₂.val.2)
    have hcomp : F.map (eqToHom (congrArg op (congrArg Over.mk hfst.symm))) (F.map f₂.op y₂.val.2) =
        F.map (f₂.op ≫ eqToHom (congrArg op (congrArg Over.mk hfst.symm))) y₂.val.2 :=
      (F.map_comp_apply f₂.op (eqToHom (congrArg op (congrArg Over.mk hfst.symm))) y₂.val.2).symm
    exact h.trans ((congrArg (fun k => F.map k y₂.val.2) hstep.symm).trans hcomp.symm)

private noncomputable def relVertHom_iso_equalizer
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S)
    {W X : Type (u + 1)} [Category.{u} W] [Category.{u} X]
    (pW : W ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (pX : X ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (hpW : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids pW)
    (hpX : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids pX)
    (f_fun : W ⥤ X) (hf_w : f_fun ⋙ pX = pW)
    (T_obj U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (u_hom : U.left ⟶ T_obj.left) (hu_comm : u_hom ≫ T_obj.hom = U.hom)
    (t_fun : Stacks.AlgebraicGeometry.BigFppfOver B T_obj.left.obj T_obj.left.property ⥤ X)
    (ht_w : t_fun ⋙ pX = Over.map T_obj.hom)
    (R_rest : (Stacks.AlgebraicGeometry.BigFppfOver B T_obj.left.obj T_obj.left.property)ᵒᵖ ⥤ Type u)
    (E_R : Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map T_obj.hom) pW pX t_fun f_fun)
      (Stacks.CategoryTheory.presheafOfCategories (R_rest ⋙ typeToCat)).p)
    (s₁ s₂ : R_rest.obj (op (Over.mk u_hom)))
    (p₀ : Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.RelProd pW pX f_fun)
    (hp₀_base : p₀.base = U)
    (hp₀_x : p₀.x = (E_R.inv.functor.obj ⟨Over.mk u_hom, Discrete.mk s₁⟩).y)
    (hp₀_y : p₀.y = (E_R.inv.functor.obj ⟨Over.mk u_hom, Discrete.mk s₂⟩).y)
    (hp₀_iso : p₀.iso.hom =
      eqToHom (congrArg f_fun.obj hp₀_x) ≫
      (E_R.inv.functor.obj ⟨Over.mk u_hom, Discrete.mk s₁⟩).iso.inv ≫
      t_fun.map (eqToHom ((Functor.congr_obj E_R.inv.w ⟨Over.mk u_hom, Discrete.mk s₁⟩).trans
        (Functor.congr_obj E_R.inv.w ⟨Over.mk u_hom, Discrete.mk s₂⟩).symm)) ≫
      (E_R.inv.functor.obj ⟨Over.mk u_hom, Discrete.mk s₂⟩).iso.hom ≫
      eqToHom (congrArg f_fun.obj hp₀_y.symm))
    (_hp_diag : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids
      (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.RelProdP pW pX f_fun))
    (y' : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
      Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.RelProd pW pX f_fun)
    (hy' : y' ⋙ Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.RelProdP pW pX f_fun =
      Over.map U.hom)
    (φ : ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property), y'.obj V ⟶ p₀)
    (hφ_lift : ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property),
      (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.RelProdP pW pX f_fun).IsHomLift
        (((Over.iteratedSliceBackward U).obj V).hom ≫ eqToHom hp₀_base.symm) (φ V)) :
    Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.relVertHomPresheaf hpX hpW hy' hf_w ≅
      { obj := fun V =>
          ULift.{u} (PLift (R_rest.map (Over.homMk V.unop.hom rfl : Over.mk (V.unop.hom ≫ u_hom) ⟶ Over.mk u_hom).op s₁ =
            R_rest.map (Over.homMk V.unop.hom rfl : Over.mk (V.unop.hom ≫ u_hom) ⟶ Over.mk u_hom).op s₂))
        map := fun {V₁ V₂} k => TypeCat.ofHom fun h =>
          ULift.up (PLift.up (by
            let kT : Over.mk (V₂.unop.hom ≫ u_hom) ⟶ Over.mk (V₁.unop.hom ≫ u_hom) :=
              Over.homMk k.unop.left (by have hk := Over.w k.unop; simp [← Category.assoc, hk])
            have hcomp : kT ≫ (Over.homMk V₁.unop.hom rfl : Over.mk (V₁.unop.hom ≫ u_hom) ⟶ Over.mk u_hom) =
                (Over.homMk V₂.unop.hom rfl : Over.mk (V₂.unop.hom ≫ u_hom) ⟶ Over.mk u_hom) :=
              Over.OverMorphism.ext (by simp [kT])
            have h1 : R_rest.map (Over.homMk V₂.unop.hom rfl : Over.mk (V₂.unop.hom ≫ u_hom) ⟶ Over.mk u_hom).op s₁ =
                R_rest.map kT.op (R_rest.map (Over.homMk V₁.unop.hom rfl : Over.mk (V₁.unop.hom ≫ u_hom) ⟶ Over.mk u_hom).op s₁) := by
              rw [← hcomp, op_comp, R_rest.map_comp]; rfl
            have h2 : R_rest.map (Over.homMk V₂.unop.hom rfl : Over.mk (V₂.unop.hom ≫ u_hom) ⟶ Over.mk u_hom).op s₂ =
                R_rest.map kT.op (R_rest.map (Over.homMk V₁.unop.hom rfl : Over.mk (V₁.unop.hom ≫ u_hom) ⟶ Over.mk u_hom).op s₂) := by
              rw [← hcomp, op_comp, R_rest.map_comp]; rfl
            rw [h1, h2, h.down.down]))
        map_id := fun _ => by ext; rfl
        map_comp := fun _ _ => by ext; rfl } := by
  let U_T : Stacks.AlgebraicGeometry.BigFppfOver B T_obj.left.obj T_obj.left.property := Over.mk u_hom
  let u₁ : (Stacks.CategoryTheory.presheafOfCategories (R_rest ⋙ typeToCat)).obj := ⟨U_T, Discrete.mk s₁⟩
  let u₂ : (Stacks.CategoryTheory.presheafOfCategories (R_rest ⋙ typeToCat)).obj := ⟨U_T, Discrete.mk s₂⟩
  let o₁ := E_R.inv.functor.obj u₁
  let o₂ := E_R.inv.functor.obj u₂
  have ho₁_x : o₁.x = U_T := Functor.congr_obj E_R.inv.w u₁
  have ho₂_x : o₂.x = U_T := Functor.congr_obj E_R.inv.w u₂
  have hUT_map : (Over.map T_obj.hom).obj U_T = U := by
    cases U; exact congrArg Over.mk hu_comm
  have ho₁_base : o₁.base = U :=
    o₁.hx.symm.trans ((congrArg (Over.map T_obj.hom).obj ho₁_x).trans hUT_map)
  have ho₂_base : o₂.base = U :=
    o₂.hx.symm.trans ((congrArg (Over.map T_obj.hom).obj ho₂_x).trans hUT_map)
  let mapToUT (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
      Stacks.AlgebraicGeometry.BigFppfOver B T_obj.left.obj T_obj.left.property :=
    Over.mk (V.hom ≫ u_hom)
  let homToUT (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
      mapToUT V ⟶ U_T :=
    Over.homMk V.hom rfl
  have hmap_base (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
      (Over.map T_obj.hom).obj (mapToUT V) = (Over.map U.hom).obj V := by
    cases V with | mk left right hom =>
    exact congrArg Over.mk (by
      change (hom ≫ u_hom) ≫ T_obj.hom = hom ≫ U.hom
      rw [Category.assoc, hu_comm])
  have hhom_map (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
      (Over.map T_obj.hom).map (homToUT V) =
        eqToHom (hmap_base V) ≫ ((Over.iteratedSliceBackward U).obj V).hom ≫ eqToHom hUT_map.symm := by
    apply Over.OverMorphism.ext; simp [homToUT, Over.iteratedSliceBackward]
  have hφ_a_lift (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
      pW.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom ((φ V).a ≫ eqToHom hp₀_x) := by
    have := hφ_lift V
    have h1 : pW.IsHomLift (((Over.iteratedSliceBackward U).obj V).hom ≫ eqToHom hp₀_base.symm) (φ V).a :=
      Stacks.CategoryTheory.Functor.isHomLift_of_base_eq (φ V).hbase (φ V).a (φ V).ha _
        (Functor.congr_obj hy' V) rfl
        (CategoryTheory.IsHomLift.fac'
          (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.RelProdP pW pX f_fun) _ (φ V)).symm
    have h2 : pW.IsHomLift (eqToHom hp₀_base) (eqToHom hp₀_x) := by
      have hgen : ∀ {x₁ x₂ : W} (hx : x₁ = x₂) {b₁ b₂ : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
          (hb : b₁ = b₂) (h₁ : pW.obj x₁ = b₁) (h₂ : pW.obj x₂ = b₂),
          pW.IsHomLift (eqToHom hb) (eqToHom hx) := by
        rintro _ _ rfl _ _ rfl h₁ h₂
        refine CategoryTheory.IsHomLift.of_fac' pW _ _ h₁ h₂ ?_; simp
      exact hgen hp₀_x hp₀_base p₀.hx (o₁.hy.trans ho₁_base)
    have hcomp := @CategoryTheory.IsHomLift.comp _ _ _ _ pW _ _ _ _ _ _ _ _ _ _ h1 h2
    simpa [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hcomp
  have hφ_b_lift (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
      pW.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom ((φ V).b ≫ eqToHom hp₀_y) := by
    have := hφ_lift V
    have h1 : pW.IsHomLift (((Over.iteratedSliceBackward U).obj V).hom ≫ eqToHom hp₀_base.symm) (φ V).b :=
      Stacks.CategoryTheory.Functor.isHomLift_of_base_eq (φ V).hbase (φ V).b (φ V).hb _
        (Functor.congr_obj hy' V) rfl
        (CategoryTheory.IsHomLift.fac'
          (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.RelProdP pW pX f_fun) _ (φ V)).symm
    have h2 : pW.IsHomLift (eqToHom hp₀_base) (eqToHom hp₀_y) := by
      have hgen : ∀ {x₁ x₂ : W} (hx : x₁ = x₂) {b₁ b₂ : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
          (hb : b₁ = b₂) (h₁ : pW.obj x₁ = b₁) (h₂ : pW.obj x₂ = b₂),
          pW.IsHomLift (eqToHom hb) (eqToHom hx) := by
        rintro _ _ rfl _ _ rfl h₁ h₂
        refine CategoryTheory.IsHomLift.of_fac' pW _ _ h₁ h₂ ?_; simp
      exact hgen hp₀_y hp₀_base p₀.hy (o₂.hy.trans ho₂_base)
    have hcomp := @CategoryTheory.IsHomLift.comp _ _ _ _ pW _ _ _ _ _ _ _ _ _ _ h1 h2
    simpa [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hcomp
  -- Helper: build a comparison iso γ : t_fun(mapToUT V) ≅ f_fun w from a morphism α : w ⟶ oi.y over V.hom.
  have lift_iso_of_hom
      (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)
      (w : W) (hw : pW.obj w = (Over.map U.hom).obj V)
      (s_i : R_rest.obj (op U_T))
      (α : w ⟶ (E_R.inv.functor.obj ⟨U_T, Discrete.mk s_i⟩).y)
      (hα : pW.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom α) :
      let oi := E_R.inv.functor.obj ⟨U_T, Discrete.mk s_i⟩
      let hoi_x : oi.x = U_T := Functor.congr_obj E_R.inv.w ⟨U_T, Discrete.mk s_i⟩
      { γ : t_fun.obj (mapToUT V) ≅ f_fun.obj w //
        pX.IsHomLift (𝟙 ((Over.map U.hom).obj V)) γ.hom ∧
        pX.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom
          (t_fun.map (homToUT V ≫ eqToHom hoi_x.symm) ≫ oi.iso.hom) ∧
        γ.hom ≫ f_fun.map α = t_fun.map (homToUT V ≫ eqToHom hoi_x.symm) ≫ oi.iso.hom } := by
    intro oi hoi_x
    have hoi_base : oi.base = U :=
      oi.hx.symm.trans ((congrArg (Over.map T_obj.hom).obj hoi_x).trans hUT_map)
    haveI := hα
    have hfα_lift : pX.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map α) :=
      Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hf_w _ α
    haveI := hfα_lift
    haveI hsc := hpX.isStronglyCartesian_homLift ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map α)
    have htarget_lift : pX.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom
        (t_fun.map (homToUT V ≫ eqToHom hoi_x.symm) ≫ oi.iso.hom) := by
      have h1 : pX.IsHomLift ((Over.map T_obj.hom).map (homToUT V ≫ eqToHom hoi_x.symm))
          (t_fun.map (homToUT V ≫ eqToHom hoi_x.symm)) :=
        Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq ht_w _ _
      have h2 : pX.IsHomLift (𝟙 oi.base) oi.iso.hom := oi.vertical
      have ha : pX.obj (t_fun.obj (mapToUT V)) = (Over.map U.hom).obj V :=
        (Functor.congr_obj ht_w _).trans (hmap_base V)
      have hb : pX.obj (f_fun.obj oi.y) = U :=
        (Functor.congr_obj hf_w _).trans (oi.hy.trans hoi_base)
      refine CategoryTheory.IsHomLift.of_fac' pX _ (t_fun.map (homToUT V ≫ eqToHom hoi_x.symm) ≫ oi.iso.hom) ha hb ?_
      rw [pX.map_comp,
        CategoryTheory.IsHomLift.fac' pX ((Over.map T_obj.hom).map (homToUT V ≫ eqToHom hoi_x.symm))
          (t_fun.map (homToUT V ≫ eqToHom hoi_x.symm)),
        CategoryTheory.IsHomLift.fac' pX (𝟙 oi.base) oi.iso.hom]
      have heq : eqToHom ha ≫ ((Over.iteratedSliceBackward U).obj V).hom ≫ eqToHom hb.symm =
          (eqToHom (Functor.congr_obj ht_w (mapToUT V)) ≫
            (Over.map T_obj.hom).map (homToUT V ≫ eqToHom hoi_x.symm) ≫
            eqToHom (Functor.congr_obj ht_w oi.x).symm) ≫
          eqToHom ((Functor.congr_obj ht_w oi.x).trans oi.hx) ≫ 𝟙 oi.base ≫
          eqToHom (oi.hy.symm.trans (Functor.congr_obj hf_w oi.y).symm) := by
        rw [Functor.map_comp, hhom_map V]
        simp only [eqToHom_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, Category.id_comp]
        congr 1
        erw [Category.assoc, eqToHom_trans]
      exact heq.symm
    haveI := htarget_lift
    let γ_hom := CategoryTheory.Functor.IsStronglyCartesian.map pX
      ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map α)
      (Category.id_comp _).symm (t_fun.map (homToUT V ≫ eqToHom hoi_x.symm) ≫ oi.iso.hom)
    have hγ_vert : pX.IsHomLift (𝟙 ((Over.map U.hom).obj V)) γ_hom := by
      have h : pX.IsHomLift (𝟙 ((Over.iteratedSliceBackward U).obj V).left) γ_hom := inferInstance
      exact h
    have hγ_iso : IsIso γ_hom := by
      have := hpX.isStronglyCartesian_homLift (𝟙 ((Over.map U.hom).obj V)) γ_hom
      exact CategoryTheory.Functor.IsStronglyCartesian.isIso_of_base_isIso
        (p := pX) (f := 𝟙 ((Over.map U.hom).obj V)) γ_hom
    have hγ_fac : γ_hom ≫ f_fun.map α = t_fun.map (homToUT V ≫ eqToHom hoi_x.symm) ≫ oi.iso.hom :=
      CategoryTheory.Functor.IsStronglyCartesian.fac pX _ (f_fun.map α)
        (Category.id_comp _).symm _
    exact ⟨@asIso _ _ _ _ γ_hom hγ_iso, hγ_vert, htarget_lift, hγ_fac⟩
  -- Helper: given a vertical morphism m : Y₁(V) ⟶ Y₂(V) over (y'.obj V).iso.hom, construct q₁, q₂, μ₁, μ₂, μm.
  have hbuild_diag_morphisms
      (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)
      (m : (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.relVertHomPresheaf hpX hpW hy' hf_w).obj (op V)) :
      ∃ (q₁ q₂ : Stacks.CategoryTheory.TwoFibreProductOver (Over.map T_obj.hom) pW pX t_fun f_fun)
        (hq₁x : q₁.x = mapToUT V) (hq₂x : q₂.x = mapToUT V)
        (μ₁ : q₁ ⟶ o₁) (μ₂ : q₂ ⟶ o₂) (μm : q₁ ⟶ q₂),
        μ₁.a = eqToHom hq₁x ≫ homToUT V ≫ eqToHom ho₁_x.symm ∧
        μ₂.a = eqToHom hq₂x ≫ homToUT V ≫ eqToHom ho₂_x.symm ∧
        μm.a = eqToHom (hq₁x.trans hq₂x.symm) := by
    have hw₁ : pW.obj ((Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.Y₁' y').obj V) =
        (Over.map U.hom).obj V :=
      Functor.congr_obj (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.h1' hy') V
    have hw₂ : pW.obj ((Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.Y₂' y').obj V) =
        (Over.map U.hom).obj V :=
      Functor.congr_obj (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.h2' hy') V
    obtain ⟨γ₁, hγ₁_v, _, hγ₁_f⟩ := lift_iso_of_hom V _ hw₁ s₁ ((φ V).a ≫ eqToHom hp₀_x) (hφ_a_lift V)
    obtain ⟨γ₂, hγ₂_v, htarget_q₂, hγ₂_f⟩ := lift_iso_of_hom V _ hw₂ s₂ ((φ V).b ≫ eqToHom hp₀_y) (hφ_b_lift V)
    let q₁ : Stacks.CategoryTheory.TwoFibreProductOver (Over.map T_obj.hom) pW pX t_fun f_fun :=
      { base := (Over.map U.hom).obj V, x := mapToUT V
        y := (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.Y₁' y').obj V
        hx := hmap_base V, hy := hw₁, iso := γ₁, vertical := hγ₁_v }
    let q₂ : Stacks.CategoryTheory.TwoFibreProductOver (Over.map T_obj.hom) pW pX t_fun f_fun :=
      { base := (Over.map U.hom).obj V, x := mapToUT V
        y := (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.Y₂' y').obj V
        hx := hmap_base V, hy := hw₂, iso := γ₂, vertical := hγ₂_v }
    let μ₁ : q₁ ⟶ o₁ :=
      { hbase := ((Over.iteratedSliceBackward U).obj V).hom ≫ eqToHom ho₁_base.symm
        a := homToUT V ≫ eqToHom ho₁_x.symm
        b := (φ V).a ≫ eqToHom hp₀_x
        ha := CategoryTheory.IsHomLift.of_fac' (Over.map T_obj.hom) _ _ (hmap_base V)
          (by rw [ho₁_x]; exact hUT_map.trans ho₁_base.symm)
          (by apply Over.OverMorphism.ext; simp [homToUT, Over.iteratedSliceBackward])
        hb := @CategoryTheory.IsHomLift.lift_comp_eqToHom _ _ _ _ pW _ _ _ _ _ _ (hφ_a_lift V) _ ho₁_base.symm
        w := hγ₁_f.symm }
    let μ₂ : q₂ ⟶ o₂ :=
      { hbase := ((Over.iteratedSliceBackward U).obj V).hom ≫ eqToHom ho₂_base.symm
        a := homToUT V ≫ eqToHom ho₂_x.symm
        b := (φ V).b ≫ eqToHom hp₀_y
        ha := CategoryTheory.IsHomLift.of_fac' (Over.map T_obj.hom) _ _ (hmap_base V)
          (by rw [ho₂_x]; exact hUT_map.trans ho₂_base.symm)
          (by apply Over.OverMorphism.ext; simp [homToUT, Over.iteratedSliceBackward])
        hb := @CategoryTheory.IsHomLift.lift_comp_eqToHom _ _ _ _ pW _ _ _ _ _ _ (hφ_b_lift V) _ ho₂_base.symm
        w := hγ₂_f.symm }
    have hμm_w : t_fun.map (𝟙 (mapToUT V)) ≫ γ₂.hom = γ₁.hom ≫ f_fun.map m.val.val := by
      rw [t_fun.map_id, Category.id_comp]
      have := hφ_b_lift V
      have hfφb_lift : pX.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map ((φ V).b ≫ eqToHom hp₀_y)) :=
        Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hf_w _ _
      have := hfφb_lift
      have := hpX.isStronglyCartesian_homLift ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map ((φ V).b ≫ eqToHom hp₀_y))
      have := htarget_q₂
      have hm_fx : pX.IsHomLift (𝟙 ((Over.map U.hom).obj V)) (f_fun.map m.val.val) := by
        have := m.val.property
        exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hf_w _ m.val.val
      have hγ₁m_v : pX.IsHomLift (𝟙 ((Over.map U.hom).obj V)) (γ₁.hom ≫ f_fun.map m.val.val) := by
        have hcomp := @CategoryTheory.IsHomLift.comp _ _ _ _ pX _ _ _ _ _ _ _ _ _ _ hγ₁_v hm_fx
        rwa [Category.id_comp] at hcomp
      have huniq := CategoryTheory.Functor.IsStronglyCartesian.map_uniq pX
        ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map ((φ V).b ≫ eqToHom hp₀_y))
        (Category.id_comp _).symm (t_fun.map (homToUT V ≫ eqToHom ho₂_x.symm) ≫ o₂.iso.hom)
      have heq₂ : (γ₁.hom ≫ f_fun.map m.val.val) ≫ f_fun.map ((φ V).b ≫ eqToHom hp₀_y) =
          t_fun.map (homToUT V ≫ eqToHom ho₂_x.symm) ≫ o₂.iso.hom := by
        have hsplit : (γ₁.hom ≫ f_fun.map m.val.val) ≫ f_fun.map ((φ V).b ≫ eqToHom hp₀_y) =
            γ₁.hom ≫ (f_fun.map m.val.val ≫ f_fun.map (φ V).b) ≫ f_fun.map (eqToHom hp₀_y) := by
          exact (Category.assoc _ _ _).trans (congrArg (γ₁.hom ≫ ·)
            ((congrArg (f_fun.map m.val.val ≫ ·) (f_fun.map_comp (φ V).b (eqToHom hp₀_y))).trans
              (Category.assoc _ _ _).symm))
        rw [hsplit, m.property]
        refine (congrArg (fun k => γ₁.hom ≫ k ≫ f_fun.map (eqToHom hp₀_y)) (φ V).w.symm).trans ?_
        have hp₀_iso' : p₀.iso.hom = eqToHom (congrArg f_fun.obj hp₀_x) ≫ o₁.iso.inv ≫
            t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm)) ≫ o₂.iso.hom ≫
            eqToHom (congrArg f_fun.obj hp₀_y).symm := hp₀_iso
        rw [hp₀_iso', eqToHom_map f_fun hp₀_y]
        have hstep : γ₁.hom ≫ (f_fun.map (φ V).a ≫ eqToHom (congrArg f_fun.obj hp₀_x)) =
            t_fun.map (homToUT V ≫ eqToHom ho₁_x.symm) ≫ o₁.iso.hom := by
          have hfmap : f_fun.map ((φ V).a ≫ eqToHom hp₀_x) =
              f_fun.map (φ V).a ≫ eqToHom (congrArg f_fun.obj hp₀_x) :=
            (f_fun.map_comp _ _).trans (congrArg (f_fun.map (φ V).a ≫ ·) (eqToHom_map f_fun hp₀_x))
          exact (congrArg (γ₁.hom ≫ ·) hfmap.symm).trans hγ₁_f
        have hcancel := relDiag_cancel_eq γ₁.hom (f_fun.map (φ V).a) (congrArg f_fun.obj hp₀_x)
          (t_fun.map (homToUT V ≫ eqToHom ho₁_x.symm)) o₁.iso.hom o₁.iso.inv o₁.iso.hom_inv_id
          hstep (t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm))) o₂.iso.hom
          (congrArg f_fun.obj hp₀_y).symm (congrArg f_fun.obj hp₀_y)
        refine hcancel.trans ?_
        rw [← t_fun.map_comp]
        congr 2; simp
      have h1 := @huniq γ₂.hom hγ₂_v hγ₂_f
      have h2 := @huniq (γ₁.hom ≫ f_fun.map m.val.val) hγ₁m_v heq₂
      exact h1.trans h2.symm
    let μm : q₁ ⟶ q₂ :=
      { hbase := 𝟙 _, a := 𝟙 _, b := m.val.val
        ha := CategoryTheory.IsHomLift.id q₁.hx
        hb := m.val.property
        w := hμm_w }
    exact ⟨q₁, q₂, rfl, rfl, μ₁, μ₂, μm, by simp [μ₁, q₁], by simp [μ₂, q₂], by simp [μm, q₁, q₂]⟩
  let RVH := Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.relVertHomPresheaf hpX hpW hy' hf_w
  have hsub_RVH (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
      Subsingleton (RVH.obj (op V)) := by
    constructor
    intro m m'
    have hw₁ : pW.obj ((Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.Y₁' y').obj V) =
        (Over.map U.hom).obj V :=
      Functor.congr_obj (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.h1' hy') V
    have hw₂ : pW.obj ((Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.Y₂' y').obj V) =
        (Over.map U.hom).obj V :=
      Functor.congr_obj (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.h2' hy') V
    obtain ⟨γ₁, hγ₁_v, _, hγ₁_f⟩ := lift_iso_of_hom V _ hw₁ s₁ ((φ V).a ≫ eqToHom hp₀_x) (hφ_a_lift V)
    obtain ⟨γ₂, hγ₂_v, htarget_q₂, hγ₂_f⟩ := lift_iso_of_hom V _ hw₂ s₂ ((φ V).b ≫ eqToHom hp₀_y) (hφ_b_lift V)
    let q₁ : Stacks.CategoryTheory.TwoFibreProductOver (Over.map T_obj.hom) pW pX t_fun f_fun :=
      { base := (Over.map U.hom).obj V, x := mapToUT V
        y := (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.Y₁' y').obj V
        hx := hmap_base V, hy := hw₁, iso := γ₁, vertical := hγ₁_v }
    let q₂ : Stacks.CategoryTheory.TwoFibreProductOver (Over.map T_obj.hom) pW pX t_fun f_fun :=
      { base := (Over.map U.hom).obj V, x := mapToUT V
        y := (Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.Y₂' y').obj V
        hx := hmap_base V, hy := hw₂, iso := γ₂, vertical := hγ₂_v }
    have hmk_w (n : RVH.obj (op V)) : t_fun.map (𝟙 (mapToUT V)) ≫ γ₂.hom = γ₁.hom ≫ f_fun.map n.val.val := by
      rw [t_fun.map_id, Category.id_comp]
      have := hφ_b_lift V
      have hfφb_lift : pX.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map ((φ V).b ≫ eqToHom hp₀_y)) :=
        Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hf_w _ _
      have := hpX.isStronglyCartesian_homLift ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map ((φ V).b ≫ eqToHom hp₀_y))
      have := htarget_q₂
      have hn_fx : pX.IsHomLift (𝟙 ((Over.map U.hom).obj V)) (f_fun.map n.val.val) := by
        have := n.val.property
        exact Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hf_w _ n.val.val
      have hγ₁n_v : pX.IsHomLift (𝟙 ((Over.map U.hom).obj V)) (γ₁.hom ≫ f_fun.map n.val.val) := by
        have hcomp := @CategoryTheory.IsHomLift.comp _ _ _ _ pX _ _ _ _ _ _ _ _ _ _ hγ₁_v hn_fx
        rwa [Category.id_comp] at hcomp
      have huniq := CategoryTheory.Functor.IsStronglyCartesian.map_uniq pX
        ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map ((φ V).b ≫ eqToHom hp₀_y))
        (Category.id_comp _).symm (t_fun.map (homToUT V ≫ eqToHom ho₂_x.symm) ≫ o₂.iso.hom)
      have heq₂ : (γ₁.hom ≫ f_fun.map n.val.val) ≫ f_fun.map ((φ V).b ≫ eqToHom hp₀_y) =
          t_fun.map (homToUT V ≫ eqToHom ho₂_x.symm) ≫ o₂.iso.hom := by
        have hsplit : (γ₁.hom ≫ f_fun.map n.val.val) ≫ f_fun.map ((φ V).b ≫ eqToHom hp₀_y) =
            γ₁.hom ≫ (f_fun.map n.val.val ≫ f_fun.map (φ V).b) ≫ f_fun.map (eqToHom hp₀_y) := by
          exact (Category.assoc _ _ _).trans (congrArg (γ₁.hom ≫ ·)
            ((congrArg (f_fun.map n.val.val ≫ ·) (f_fun.map_comp (φ V).b (eqToHom hp₀_y))).trans
              (Category.assoc _ _ _).symm))
        rw [hsplit, n.property]
        refine (congrArg (fun k => γ₁.hom ≫ k ≫ f_fun.map (eqToHom hp₀_y)) (φ V).w.symm).trans ?_
        have hp₀_iso' : p₀.iso.hom = eqToHom (congrArg f_fun.obj hp₀_x) ≫ o₁.iso.inv ≫
            t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm)) ≫ o₂.iso.hom ≫
            eqToHom (congrArg f_fun.obj hp₀_y).symm := hp₀_iso
        rw [hp₀_iso', eqToHom_map f_fun hp₀_y]
        have hstep : γ₁.hom ≫ (f_fun.map (φ V).a ≫ eqToHom (congrArg f_fun.obj hp₀_x)) =
            t_fun.map (homToUT V ≫ eqToHom ho₁_x.symm) ≫ o₁.iso.hom := by
          have hfmap : f_fun.map ((φ V).a ≫ eqToHom hp₀_x) =
              f_fun.map (φ V).a ≫ eqToHom (congrArg f_fun.obj hp₀_x) :=
            (f_fun.map_comp _ _).trans (congrArg (f_fun.map (φ V).a ≫ ·) (eqToHom_map f_fun hp₀_x))
          exact (congrArg (γ₁.hom ≫ ·) hfmap.symm).trans hγ₁_f
        have hcancel := relDiag_cancel_eq γ₁.hom (f_fun.map (φ V).a) (congrArg f_fun.obj hp₀_x)
          (t_fun.map (homToUT V ≫ eqToHom ho₁_x.symm)) o₁.iso.hom o₁.iso.inv o₁.iso.hom_inv_id
          hstep (t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm))) o₂.iso.hom
          (congrArg f_fun.obj hp₀_y).symm (congrArg f_fun.obj hp₀_y)
        refine hcancel.trans ?_
        rw [← t_fun.map_comp]
        congr 2; simp
      exact (@huniq γ₂.hom hγ₂_v hγ₂_f).trans (@huniq (γ₁.hom ≫ f_fun.map n.val.val) hγ₁n_v heq₂).symm
    let μ (n : RVH.obj (op V)) : q₁ ⟶ q₂ :=
      { hbase := 𝟙 _, a := 𝟙 _, b := n.val.val
        ha := CategoryTheory.IsHomLift.id q₁.hx, hb := n.val.property, w := hmk_w n }
    have hdisc_eq : E_R.hom.functor.map (μ m) = E_R.hom.functor.map (μ m') :=
      Stacks.CategoryTheory.PresheafOfCategories.elements_hom_ext _ _
        ((Functor.congr_hom E_R.hom.w (μ m)).trans (Functor.congr_hom E_R.hom.w (μ m')).symm)
    have hμ_eq : μ m = μ m' := E_R.toEquivalence.functor.map_injective hdisc_eq
    exact Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.RelVertHom.ext
      (congrArg Stacks.CategoryTheory.TwoFibreProductOver.Hom.b hμ_eq)
  have hto (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) (m : RVH.obj (op V)) :
      ULift.{u} (PLift (R_rest.map (homToUT V).op s₁ = R_rest.map (homToUT V).op s₂)) := by
    refine ULift.up (PLift.up ?_)
    obtain ⟨q₁, q₂, hq₁x, hq₂x, μ₁, μ₂, μm, hμ₁a, hμ₂a, hμma⟩ := hbuild_diag_morphisms V m
    let f₁ := E_R.hom.functor.map μ₁ ≫ E_R.counitIso.hom.app u₁
    let f₂ := E_R.hom.functor.map (μm ≫ μ₂) ≫ E_R.counitIso.hom.app u₂
    have hf₁_base : f₁.base = eqToHom ((Functor.congr_obj E_R.hom.w q₁).trans hq₁x) ≫ homToUT V := by
      have h1' := Functor.congr_hom E_R.hom.w μ₁
      change (E_R.hom.functor.map μ₁).base = _ at h1'
      have hc : (E_R.counitIso.hom.app u₁).base =
          eqToHom ((Functor.congr_obj E_R.hom.w o₁).trans ho₁_x) := by
        simpa using NatTrans.congr_app E_R.counit_over u₁
      change (E_R.hom.functor.map μ₁).base ≫ (E_R.counitIso.hom.app u₁).base = _
      rw [h1', hc]
      change (eqToHom _ ≫ μ₁.a ≫ eqToHom _) ≫ eqToHom _ = _
      rw [hμ₁a]
      apply Over.OverMorphism.ext
      simp [homToUT, Over.comp_left, Over.homMk_left, Over.eqToHom_left, Category.assoc]
      repeat erw [Over.eqToHom_left]
      simp [eqToHom_trans]
    have hf₂_base : f₂.base = eqToHom ((Functor.congr_obj E_R.hom.w q₁).trans hq₁x) ≫ homToUT V := by
      have h1' := Functor.congr_hom E_R.hom.w (μm ≫ μ₂)
      change (E_R.hom.functor.map (μm ≫ μ₂)).base = _ at h1'
      have hc : (E_R.counitIso.hom.app u₂).base =
          eqToHom ((Functor.congr_obj E_R.hom.w o₂).trans ho₂_x) := by
        simpa using NatTrans.congr_app E_R.counit_over u₂
      change (E_R.hom.functor.map (μm ≫ μ₂)).base ≫ (E_R.counitIso.hom.app u₂).base = _
      rw [h1', hc]
      change (eqToHom _ ≫ (μm.a ≫ μ₂.a) ≫ eqToHom _) ≫ eqToHom _ = _
      rw [hμma, hμ₂a]
      apply Over.OverMorphism.ext
      simp [homToUT, Over.comp_left, Over.homMk_left, Over.eqToHom_left, Category.assoc]
      repeat erw [Over.eqToHom_left]
      simp [eqToHom_trans]
    have h12 : R_rest.map f₁.base.op s₁ = R_rest.map f₁.base.op s₂ := by
      have h1 : (E_R.hom.functor.obj q₁).fiber.as = R_rest.map f₁.base.op s₁ := Discrete.eq_of_hom f₁.fiber
      have h2 : (E_R.hom.functor.obj q₁).fiber.as = R_rest.map f₁.base.op s₂ := by
        rw [hf₁_base, ← hf₂_base]; exact Discrete.eq_of_hom f₂.fiber
      exact h1.symm.trans h2
    rw [hf₁_base] at h12
    have hsimp : ∀ {a b c : Stacks.AlgebraicGeometry.BigFppfOver B T_obj.left.obj T_obj.left.property}
        (hab : a = b) (k : b ⟶ c) (s : R_rest.obj (op c)),
        R_rest.map (eqToHom (congrArg op hab)) (R_rest.map (eqToHom hab ≫ k).op s) = R_rest.map k.op s := by
      rintro _ _ _ rfl _ _; simp
    have hcancel := congrArg (R_rest.map (eqToHom (congrArg op ((Functor.congr_obj E_R.hom.w q₁).trans hq₁x)))) h12
    exact (hsimp ((Functor.congr_obj E_R.hom.w q₁).trans hq₁x) (homToUT V) s₁).symm.trans
      (hcancel.trans (hsimp ((Functor.congr_obj E_R.hom.w q₁).trans hq₁x) (homToUT V) s₂))
  have hfrom (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)
      (h : ULift.{u} (PLift (R_rest.map (homToUT V).op s₁ = R_rest.map (homToUT V).op s₂))) :
      RVH.obj (op V) := by
    let r : R_rest.obj (op (mapToUT V)) := R_rest.map (homToUT V).op s₁
    let q_r : (Stacks.CategoryTheory.presheafOfCategories (R_rest ⋙ typeToCat)).obj := ⟨mapToUT V, Discrete.mk r⟩
    let e₁ : q_r ⟶ u₁ := ⟨homToUT V, Discrete.eqToHom rfl⟩
    let e₂ : q_r ⟶ u₂ := ⟨homToUT V, Discrete.eqToHom h.down.down⟩
    let μ₁ := E_R.inv.functor.map e₁
    let μ₂ := E_R.inv.functor.map e₂
    haveI hφa_lift := hφ_a_lift V
    haveI hφb_lift := hφ_b_lift V
    haveI := hpW.isStronglyCartesian_homLift ((Over.iteratedSliceBackward U).obj V).hom ((φ V).a ≫ eqToHom hp₀_x)
    haveI := hpW.isStronglyCartesian_homLift ((Over.iteratedSliceBackward U).obj V).hom ((φ V).b ≫ eqToHom hp₀_y)
    have hμ₁b_lift : pW.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom μ₁.b := by
      have h1' := Functor.congr_hom E_R.inv.w e₁
      dsimp only [Functor.comp_map] at h1'
      have hq_base : (E_R.inv.functor.obj q_r).base = (Over.map U.hom).obj V :=
        (E_R.inv.functor.obj q_r).hx.symm.trans
          ((congrArg (Over.map T_obj.hom).obj (Functor.congr_obj E_R.inv.w q_r)).trans (hmap_base V))
      exact Stacks.CategoryTheory.Functor.isHomLift_of_base_eq μ₁.hbase μ₁.b μ₁.hb _ hq_base ho₁_base (Eq.symm (by
        have := μ₁.ha
        have hf := CategoryTheory.IsHomLift.fac (Over.map T_obj.hom) μ₁.hbase μ₁.a
        rw [hf, show (Over.map T_obj.hom).map μ₁.a = (Over.map T_obj.hom).map (eqToHom _ ≫ e₁.base ≫ eqToHom _) from congrArg (Over.map T_obj.hom).map h1']
        rw [Functor.map_comp, Functor.map_comp]
        apply Over.OverMorphism.ext
        simp [e₁, homToUT, Over.iteratedSliceBackward, Over.map_map_left, Over.comp_left,
          Over.homMk_left, Over.mk_hom, Over.eqToHom_left, Category.assoc]
        repeat erw [Over.eqToHom_left]
        simp [eqToHom_trans]))
    have hμ₂b_lift : pW.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom μ₂.b := by
      have h2' := Functor.congr_hom E_R.inv.w e₂
      dsimp only [Functor.comp_map] at h2'
      have hq_base : (E_R.inv.functor.obj q_r).base = (Over.map U.hom).obj V :=
        (E_R.inv.functor.obj q_r).hx.symm.trans
          ((congrArg (Over.map T_obj.hom).obj (Functor.congr_obj E_R.inv.w q_r)).trans (hmap_base V))
      exact Stacks.CategoryTheory.Functor.isHomLift_of_base_eq μ₂.hbase μ₂.b μ₂.hb _ hq_base ho₂_base (Eq.symm (by
        have := μ₂.ha
        have hf := CategoryTheory.IsHomLift.fac (Over.map T_obj.hom) μ₂.hbase μ₂.a
        rw [hf, show (Over.map T_obj.hom).map μ₂.a = (Over.map T_obj.hom).map (eqToHom _ ≫ e₂.base ≫ eqToHom _) from congrArg (Over.map T_obj.hom).map h2']
        rw [Functor.map_comp, Functor.map_comp]
        apply Over.OverMorphism.ext
        simp [e₂, homToUT, Over.iteratedSliceBackward, Over.map_map_left, Over.comp_left,
          Over.homMk_left, Over.mk_hom, Over.eqToHom_left, Category.assoc]
        repeat erw [Over.eqToHom_left]
        simp [eqToHom_trans]))
    haveI := hμ₁b_lift
    haveI := hμ₂b_lift
    let k₁ := CategoryTheory.Functor.IsStronglyCartesian.map pW
      ((Over.iteratedSliceBackward U).obj V).hom ((φ V).a ≫ eqToHom hp₀_x) (Category.id_comp _).symm μ₁.b
    let k₂ := CategoryTheory.Functor.IsStronglyCartesian.map pW
      ((Over.iteratedSliceBackward U).obj V).hom ((φ V).b ≫ eqToHom hp₀_y) (Category.id_comp _).symm μ₂.b
    have hk₁_v : pW.IsHomLift (𝟙 ((Over.map U.hom).obj V)) k₁ := by
      have h : pW.IsHomLift (𝟙 ((Over.iteratedSliceBackward U).obj V).left) k₁ := inferInstance
      exact h
    have hk₂_v : pW.IsHomLift (𝟙 ((Over.map U.hom).obj V)) k₂ := by
      have h : pW.IsHomLift (𝟙 ((Over.iteratedSliceBackward U).obj V).left) k₂ := inferInstance
      exact h
    have hk₁_iso : IsIso k₁ := by
      have := hpW.isStronglyCartesian_homLift (𝟙 ((Over.map U.hom).obj V)) k₁
      exact CategoryTheory.Functor.IsStronglyCartesian.isIso_of_base_isIso
        (p := pW) (f := 𝟙 ((Over.map U.hom).obj V)) k₁
    let m_val := @inv _ _ _ _ k₁ hk₁_iso ≫ k₂
    have hm_v : pW.IsHomLift (𝟙 ((Over.map U.hom).obj V)) m_val := by
      have := hk₁_v; have := hk₂_v
      have : IsIso (𝟙 ((Over.map U.hom).obj V)) := inferInstance
      have : IsIso k₁ := hk₁_iso
      have hinv_v : pW.IsHomLift (𝟙 ((Over.map U.hom).obj V)) (@inv _ _ _ _ k₁ hk₁_iso) := by
        simpa using @CategoryTheory.IsHomLift.inv _ _ _ _ pW _ _ _ _
          (𝟙 ((Over.map U.hom).obj V)) k₁ inferInstance hk₁_iso hk₁_v
      have : pW.IsHomLift (𝟙 ((Over.map U.hom).obj V) ≫ 𝟙 ((Over.map U.hom).obj V)) m_val := inferInstance
      simpa using this
    have hm_eq : f_fun.map m_val = (y'.obj V).iso.hom := by
      have hgoal : f_fun.map k₁ ≫ (y'.obj V).iso.hom = f_fun.map k₂ := by
        have hfφb_lift : pX.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map ((φ V).b ≫ eqToHom hp₀_y)) :=
          Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hf_w _ _
        have := hpX.isStronglyCartesian_homLift ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map ((φ V).b ≫ eqToHom hp₀_y))
        have h1_eq : (E_R.inv.functor.obj q_r).iso.hom ≫
            (f_fun.map μ₁.b ≫ o₁.iso.inv ≫ t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm)) ≫ o₂.iso.hom) =
            (E_R.inv.functor.obj q_r).iso.hom ≫ f_fun.map μ₂.b := by
          have hμa : μ₁.a ≫ eqToHom (ho₁_x.trans ho₂_x.symm) = μ₂.a := by
            have h1' : μ₁.a = eqToHom (Functor.congr_obj E_R.inv.w q_r) ≫ e₁.base ≫ eqToHom ho₁_x.symm :=
              Functor.congr_hom E_R.inv.w e₁
            have h2' : μ₂.a = eqToHom (Functor.congr_obj E_R.inv.w q_r) ≫ e₂.base ≫ eqToHom ho₂_x.symm :=
              Functor.congr_hom E_R.inv.w e₂
            rw [h1', h2']
            change (eqToHom _ ≫ homToUT V ≫ eqToHom _) ≫ eqToHom _ = eqToHom _ ≫ homToUT V ≫ eqToHom _
            rw [Category.assoc, Category.assoc, eqToHom_trans]
          rw [← Category.assoc, ← μ₁.w]
          change (t_fun.map μ₁.a ≫ o₁.iso.hom) ≫ o₁.iso.inv ≫ t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm)) ≫ o₂.iso.hom = _
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          rw [← Category.assoc (t_fun.map _), ← t_fun.map_comp, hμa, μ₂.w]
        have hβ_eq : f_fun.map μ₁.b ≫ o₁.iso.inv ≫ t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm)) ≫ o₂.iso.hom =
            f_fun.map μ₂.b := (cancel_epi (E_R.inv.functor.obj q_r).iso.hom).1 h1_eq
        have h1 : (f_fun.map k₁ ≫ (y'.obj V).iso.hom) ≫ f_fun.map ((φ V).b ≫ eqToHom hp₀_y) = f_fun.map μ₂.b := by
          have hfk₁ : k₁ ≫ (φ V).a ≫ eqToHom hp₀_x = μ₁.b :=
            CategoryTheory.Functor.IsStronglyCartesian.fac pW
              ((Over.iteratedSliceBackward U).obj V).hom ((φ V).a ≫ eqToHom hp₀_x) (Category.id_comp _).symm μ₁.b
          have hmap_k₁ : f_fun.map k₁ ≫ f_fun.map (φ V).a ≫ eqToHom (congrArg f_fun.obj hp₀_x) = f_fun.map μ₁.b := by
            have hcomp : f_fun.map (k₁ ≫ (φ V).a ≫ eqToHom hp₀_x) =
                f_fun.map k₁ ≫ f_fun.map (φ V).a ≫ eqToHom (congrArg f_fun.obj hp₀_x) := by
              rw [f_fun.map_comp, f_fun.map_comp, eqToHom_map]
            exact hcomp.symm.trans (congrArg f_fun.map hfk₁)
          have hp₀_iso' : p₀.iso.hom = eqToHom (congrArg f_fun.obj hp₀_x) ≫ o₁.iso.inv ≫
              t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm)) ≫ o₂.iso.hom ≫
              eqToHom (congrArg f_fun.obj hp₀_y).symm := hp₀_iso
          have hstep : (f_fun.map k₁ ≫ (y'.obj V).iso.hom) ≫ f_fun.map ((φ V).b ≫ eqToHom hp₀_y) =
              f_fun.map k₁ ≫ (f_fun.map (φ V).a ≫ p₀.iso.hom) ≫ f_fun.map (eqToHom hp₀_y) := by
            rw [Category.assoc, f_fun.map_comp, ← Category.assoc (y'.obj V).iso.hom, (φ V).w.symm]
          rw [hstep, hp₀_iso', eqToHom_map f_fun hp₀_y]
          have hassoc : f_fun.map k₁ ≫ (f_fun.map (φ V).a ≫ eqToHom (congrArg f_fun.obj hp₀_x) ≫
              o₁.iso.inv ≫ t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm)) ≫ o₂.iso.hom ≫
              eqToHom (congrArg f_fun.obj hp₀_y).symm) ≫ eqToHom (congrArg f_fun.obj hp₀_y) =
              (f_fun.map k₁ ≫ f_fun.map (φ V).a ≫ eqToHom (congrArg f_fun.obj hp₀_x)) ≫
                o₁.iso.inv ≫ t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm)) ≫ o₂.iso.hom := by
            simp [Category.assoc]
          exact hassoc.trans ((congrArg (· ≫ _) hmap_k₁).trans hβ_eq)
        have h2 : f_fun.map k₂ ≫ f_fun.map ((φ V).b ≫ eqToHom hp₀_y) = f_fun.map μ₂.b := by
          rw [← f_fun.map_comp]
          exact congrArg f_fun.map (CategoryTheory.Functor.IsStronglyCartesian.fac pW
            ((Over.iteratedSliceBackward U).obj V).hom ((φ V).b ≫ eqToHom hp₀_y) (Category.id_comp _).symm μ₂.b)
        have := hk₁_v; have := hk₂_v
        have hk₁_fx : pX.IsHomLift (𝟙 ((Over.map U.hom).obj V)) (f_fun.map k₁) :=
          Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hf_w _ k₁
        have hk₂_fx : pX.IsHomLift (𝟙 ((Over.map U.hom).obj V)) (f_fun.map k₂) :=
          Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hf_w _ k₂
        have hy'_v : pX.IsHomLift (𝟙 ((Over.map U.hom).obj V)) (y'.obj V).iso.hom :=
          Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.isHomLift_vertical_iso hy' V
        have hcomp_v : pX.IsHomLift (𝟙 ((Over.map U.hom).obj V)) (f_fun.map k₁ ≫ (y'.obj V).iso.hom) := by
          have hc := @CategoryTheory.IsHomLift.comp _ _ _ _ pX _ _ _ _ _ _ _ _ _ _ hk₁_fx hy'_v
          rwa [Category.id_comp] at hc
        have hμ₂_fx : pX.IsHomLift ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map μ₂.b) :=
          Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hf_w _ μ₂.b
        have huniq := CategoryTheory.Functor.IsStronglyCartesian.map_uniq pX
          ((Over.iteratedSliceBackward U).obj V).hom (f_fun.map ((φ V).b ≫ eqToHom hp₀_y))
          (Category.id_comp _).symm (f_fun.map μ₂.b)
        exact (@huniq (f_fun.map k₁ ≫ (y'.obj V).iso.hom) hcomp_v h1).trans
          (@huniq (f_fun.map k₂) hk₂_fx h2).symm
      rw [show m_val = @inv _ _ _ _ k₁ hk₁_iso ≫ k₂ from rfl, f_fun.map_comp, ← hgoal,
        ← Category.assoc, ← f_fun.map_comp, @IsIso.inv_hom_id _ _ _ _ k₁ hk₁_iso,
        f_fun.map_id, Category.id_comp]
    exact ⟨⟨m_val, hm_v⟩, hm_eq⟩
  exact NatIso.ofComponents
    (fun V =>
      { hom := TypeCat.ofHom (hto V.unop)
        inv := TypeCat.ofHom (hfrom V.unop)
        hom_inv_id := by ext m; exact (hsub_RVH V.unop).elim _ _
        inv_hom_id := by ext h; exact Subsingleton.elim _ _ })
    (fun {V₁ V₂} k => by ext m; exact Subsingleton.elim _ _)

theorem isProper_pullback_diagonal_of_isProper_relativeDiagonal
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S)
    {W_S X_S : StackOver S} (f_S : StackOver.Hom W_S X_S)
    {W_B X_B : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u + 1} B S hS}
    {f_B : W_B ⟶ X_B}
    (hW_eq : W_B.val = StacksBridge.toCatFiberedInGroupoids B S hS W_S)
    (hX_eq : X_B.val = StacksBridge.toCatFiberedInGroupoids B S hS X_S)
    (hf_heq : HEq f_B.hom (StacksBridge.toCatFiberedInGroupoidsMap B S hS f_S))
    (hf_sep : Stacks.AlgebraicGeometry.Stack.IsProper B S hS
      (Stacks.AlgebraicGeometry.Stack.relativeDiagonal.{u, u, u + 1} B S hS W_B.val X_B.val f_B.hom))
    (T_obj : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (t : (schemeStack T_obj.left.obj).toSchPseudofunctor.StrongTrans X_S.X.toSchPseudofunctor)
    (ht : ∀ (T' : Scheme.{u}) (h : T' ⟶ T_obj.left.obj),
      X_S.str ((t.app (.mk (op T'))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T_obj.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ T_obj.hom.hom)
    (R : SpaceRep f_S.left t)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T_obj.left.obj T_obj.left.property
      (StacksBridge.spaceRestriction B T_obj.left.obj T_obj.left.property R.space R.toBase).toFunctor)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (g : yoneda.obj U ⟶ Limits.pullback
      (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS T_obj
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T_obj.left.obj S T_obj.left.property hS T_obj.hom).obj
          ⟨(StacksBridge.spaceRestriction B T_obj.left.obj T_obj.left.property R.space R.toBase).toFunctor, hG⟩)).hom
      (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS T_obj
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T_obj.left.obj S T_obj.left.property hS T_obj.hom).obj
          ⟨(StacksBridge.spaceRestriction B T_obj.left.obj T_obj.left.property R.space R.toBase).toFunctor, hG⟩)).hom) :
    Stacks.AlgebraicGeometry.Space.IsProper B S hS
      (Limits.pullback.fst g (Limits.pullback.diagonal
        (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS T_obj
          ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T_obj.left.obj S T_obj.left.property hS T_obj.hom).obj
            ⟨(StacksBridge.spaceRestriction B T_obj.left.obj T_obj.left.property R.space R.toBase).toFunctor, hG⟩)).hom)) := by
  let R_rest : (Stacks.AlgebraicGeometry.BigFppfOver B T_obj.left.obj T_obj.left.property)ᵒᵖ ⥤ Type u :=
    (StacksBridge.spaceRestriction B T_obj.left.obj T_obj.left.property R.space R.toBase).toFunctor
  let q_S := (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS T_obj
    ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T_obj.left.obj S T_obj.left.property hS T_obj.hom).obj
      ⟨R_rest, hG⟩)).hom
  let i_G := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso
    B T_obj.left.obj S T_obj.left.property hS T_obj.hom).hom.app ⟨R_rest, hG⟩
  have hi_G : i_G ≫ Stacks.CategoryTheory.OverShriek.relocalizeToYoneda T_obj.hom R_rest = q_S := by
    rw [← Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B T_obj.left.obj S T_obj.left.property hS T_obj.hom ⟨R_rest, hG⟩]
    exact (Iso.hom_inv_id_app_assoc
      (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso
        B T_obj.left.obj S T_obj.left.property hS T_obj.hom) ⟨R_rest, hG⟩ _)
  let i_G_inv := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso
    B T_obj.left.obj S T_obj.left.property hS T_obj.hom).inv.app ⟨R_rest, hG⟩
  have hi_G_hom_inv : i_G ≫ i_G_inv = 𝟙 _ :=
    (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso
      B T_obj.left.obj S T_obj.left.property hS T_obj.hom).hom_inv_id_app ⟨R_rest, hG⟩
  have hi_G_inv_hom : i_G_inv ≫ i_G = 𝟙 _ :=
    (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso
      B T_obj.left.obj S T_obj.left.property hS T_obj.hom).inv_hom_id_app ⟨R_rest, hG⟩
  -- 1. Extract the common base map u : U ⟶ T_obj and the two sections s₁, s₂ ∈ R_rest(U_T).
  let g₁ := g ≫ Limits.pullback.fst q_S q_S
  let g₂ := g ≫ Limits.pullback.snd q_S q_S
  have hgg : g₁ ≫ q_S = g₂ ≫ q_S := by
    dsimp [g₁, g₂]; rw [Category.assoc, Category.assoc, Limits.pullback.condition]
  let x₁ := (g₁ ≫ i_G).app (op U) (𝟙 U)
  let x₂ := (g₂ ≫ i_G).app (op U) (𝟙 U)
  have hu_eq : x₁.val.1 = x₂.val.1 := by
    have h := congrFun (congrArg (fun η => η.app (op U)) (show (g₁ ≫ i_G) ≫
        Stacks.CategoryTheory.OverShriek.relocalizeToYoneda T_obj.hom R_rest =
        (g₂ ≫ i_G) ≫ Stacks.CategoryTheory.OverShriek.relocalizeToYoneda T_obj.hom R_rest by
      rw [Category.assoc, Category.assoc, hi_G]; exact hgg)) (𝟙 U)
    exact congrArg (fun k => k.left) h
  let u_hom : U.left ⟶ T_obj.left := x₁.val.1
  have hu_comm : u_hom ≫ T_obj.hom = U.hom := x₁.property
  let U_T : Stacks.AlgebraicGeometry.BigFppfOver B T_obj.left.obj T_obj.left.property := Over.mk u_hom
  let s₁ : R_rest.obj (op U_T) := x₁.val.2
  let s₂ : R_rest.obj (op U_T) := R_rest.map (eqToHom (congrArg op (congrArg Over.mk hu_eq.symm))) x₂.val.2
  -- 2. Define the equalizer subpresheaf P_U on BigFppfOver B U.left.obj U.left.property.
  let mapToUT (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
      Stacks.AlgebraicGeometry.BigFppfOver B T_obj.left.obj T_obj.left.property :=
    Over.mk (V.hom ≫ u_hom)
  let homToUT (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
      mapToUT V ⟶ U_T :=
    Over.homMk V.hom rfl
  let P_U : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u :=
    { obj := fun V => ULift.{u} (PLift (R_rest.map (homToUT V.unop).op s₁ = R_rest.map (homToUT V.unop).op s₂))
      map := fun {V₁ V₂} k => TypeCat.ofHom fun h =>
        ULift.up (PLift.up (by
          let kT : mapToUT V₂.unop ⟶ mapToUT V₁.unop := Over.homMk k.unop.left (by
            have hk := Over.w k.unop
            simp [mapToUT, ← Category.assoc, hk])
          have hcomp : kT ≫ homToUT V₁.unop = homToUT V₂.unop := Over.OverMorphism.ext (by simp [kT, homToUT])
          have h1 : R_rest.map (homToUT V₂.unop).op s₁ = R_rest.map kT.op (R_rest.map (homToUT V₁.unop).op s₁) := by
            rw [← hcomp, op_comp, R_rest.map_comp]; rfl
          have h2 : R_rest.map (homToUT V₂.unop).op s₂ = R_rest.map kT.op (R_rest.map (homToUT V₁.unop).op s₂) := by
            rw [← hcomp, op_comp, R_rest.map_comp]; rfl
          rw [h1, h2, h.down.down]))
      map_id := fun _ => by ext; rfl
      map_comp := fun _ _ => by ext; rfl }
  -- Helper: evaluate g₁ ≫ i_G and g₂ ≫ i_G on any ψ : W ⟶ U by naturality from 𝟙 U.
  have eval_g_eq_iff : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (ψ : W.unop ⟶ U),
      g₁.app W ψ = g₂.app W ψ ↔
        R_rest.map (homToUT (Over.mk ψ.left)).op s₁ = R_rest.map (homToUT (Over.mk ψ.left)).op s₂ := by
    intro W ψ
    have hiff := reloc_eval_eq_iff T_obj.hom R_rest U (g₁ ≫ i_G) (g₂ ≫ i_G) hu_eq W ψ
    have h_iG : g₁.app W ψ = g₂.app W ψ ↔ (g₁ ≫ i_G).app W ψ = (g₂ ≫ i_G).app W ψ := by
      constructor
      · intro h; exact congrArg (i_G.app W) h
      · intro h
        have h1 : g₁.app W ψ = i_G_inv.app W ((g₁ ≫ i_G).app W ψ) :=
          (congrFun (congrArg (fun η => η.app W) hi_G_hom_inv) (g₁.app W ψ)).symm
        have h2 : g₂.app W ψ = i_G_inv.app W ((g₂ ≫ i_G).app W ψ) :=
          (congrFun (congrArg (fun η => η.app W) hi_G_hom_inv) (g₂.app W ψ)).symm
        rw [h1, h2, h]
    rw [h_iG, hiff]
    have hs₂ : R_rest.map ((Over.homMk ψ.left rfl : Over.mk (ψ.left ≫ u_hom) ⟶ U_T) ≫
        eqToHom (congrArg Over.mk hu_eq)).op x₂.val.2 = R_rest.map (homToUT (Over.mk ψ.left)).op s₂ := by
      rw [op_comp, R_rest.map_comp_apply, eqToHom_op]
      rfl
    rw [hs₂]
    rfl
  -- 3. Identify relocalizePresheafFunctor U.hom P_U with pullback g (pullback.diagonal q_S) over yoneda.obj U.
  let P_target := Limits.pullback g (Limits.pullback.diagonal q_S)
  have hdiag_comm : Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom P_U ≫ g =
      (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom P_U ≫ g₁) ≫ Limits.pullback.diagonal q_S := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id]
    · rw [Category.assoc, Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id]
      ext W y
      exact ((eval_g_eq_iff W (Over.homMk y.val.1 y.property)).2 y.val.2.down.down).symm
  let to_P : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).obj P_U ⟶ P_target :=
    Limits.pullback.lift
      (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom P_U)
      (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom P_U ≫ g₁)
      hdiag_comm
  have hpb_fst : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (p : P_target.obj W),
      g₁.app W ((Limits.pullback.fst g (Limits.pullback.diagonal q_S)).app W p) =
      (Limits.pullback.snd g (Limits.pullback.diagonal q_S)).app W p := by
    intro W p
    have hc : g.app W ((Limits.pullback.fst g (Limits.pullback.diagonal q_S)).app W p) =
        (Limits.pullback.diagonal q_S).app W ((Limits.pullback.snd g (Limits.pullback.diagonal q_S)).app W p) :=
      congrFun (congrArg (fun η => η.app W)
        (Limits.pullback.condition (f := g) (g := Limits.pullback.diagonal q_S))) p
    have h1 := congrArg ((Limits.pullback.fst q_S q_S).app W) hc
    have hd : (Limits.pullback.fst q_S q_S).app W ((Limits.pullback.diagonal q_S).app W
        ((Limits.pullback.snd g (Limits.pullback.diagonal q_S)).app W p)) =
        (Limits.pullback.snd g (Limits.pullback.diagonal q_S)).app W p :=
      congrFun (congrArg (fun η => η.app W) (Limits.pullback.diagonal_fst q_S))
        ((Limits.pullback.snd g (Limits.pullback.diagonal q_S)).app W p)
    exact h1.trans hd
  have hpb_snd : ∀ (W : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (p : P_target.obj W),
      g₂.app W ((Limits.pullback.fst g (Limits.pullback.diagonal q_S)).app W p) =
      (Limits.pullback.snd g (Limits.pullback.diagonal q_S)).app W p := by
    intro W p
    have hc : g.app W ((Limits.pullback.fst g (Limits.pullback.diagonal q_S)).app W p) =
        (Limits.pullback.diagonal q_S).app W ((Limits.pullback.snd g (Limits.pullback.diagonal q_S)).app W p) :=
      congrFun (congrArg (fun η => η.app W)
        (Limits.pullback.condition (f := g) (g := Limits.pullback.diagonal q_S))) p
    have h2 := congrArg ((Limits.pullback.snd q_S q_S).app W) hc
    have hd : (Limits.pullback.snd q_S q_S).app W ((Limits.pullback.diagonal q_S).app W
        ((Limits.pullback.snd g (Limits.pullback.diagonal q_S)).app W p)) =
        (Limits.pullback.snd g (Limits.pullback.diagonal q_S)).app W p :=
      congrFun (congrArg (fun η => η.app W) (Limits.pullback.diagonal_snd q_S))
        ((Limits.pullback.snd g (Limits.pullback.diagonal q_S)).app W p)
    exact h2.trans hd
  have reloc_P_U_ext : ∀ {W : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ}
      {a b : ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).obj P_U).obj W},
      a.val.1 = b.val.1 → a = b := by
    intro W a b h
    cases a with | mk a ha =>
    cases b with | mk b hb =>
    cases a with | mk a₁ a₂ =>
    cases b with | mk b₁ b₂ =>
    dsimp only at h
    subst h
    congr 1; congr 1
    exact Subsingleton.elim a₂ b₂
  let from_P : P_target ⟶ (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).obj P_U :=
    { app := fun W => TypeCat.ofHom fun p =>
        let ψ : W.unop ⟶ U := (Limits.pullback.fst g (Limits.pullback.diagonal q_S)).app W p
        ⟨⟨ψ.left, ULift.up (PLift.up ((eval_g_eq_iff W ψ).1 ((hpb_fst W p).trans (hpb_snd W p).symm)))⟩, Over.w ψ⟩
      naturality := fun {W₁ W₂} k => by
        ext p
        exact reloc_P_U_ext (congrArg (fun f => f.left)
          (NatTrans.naturality_apply (Limits.pullback.fst g (Limits.pullback.diagonal q_S)) k p)) }
  let e_P : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).obj P_U ≅ P_target :=
    { hom := to_P
      inv := from_P
      hom_inv_id := by
        ext W y
        exact reloc_P_U_ext (congrArg (fun f => f.left)
          (congrFun (congrArg (fun η => η.app W)
            (Limits.pullback.lift_fst _ _ hdiag_comm)) y))
      inv_hom_id := by
        apply Limits.pullback.hom_ext
        · ext W p
          have h := congrFun (congrArg (fun η => η.app W) (Limits.pullback.lift_fst _ _ hdiag_comm)) (from_P.app W p)
          refine (congrArg (fun q => (Limits.pullback.fst g (Limits.pullback.diagonal q_S)).app W q)
            rfl).trans ?_
          exact h.trans (Over.OverMorphism.ext rfl)
        · ext W p
          have h := congrFun (congrArg (fun η => η.app W) (Limits.pullback.lift_snd _ _ hdiag_comm)) (from_P.app W p)
          exact h.trans (hpb_fst W p) }
  have hG_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T_obj.left.obj S T_obj.left.property hS T_obj.hom).obj
        ⟨R_rest, hG⟩).obj.left :=
    ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T_obj.left.obj S T_obj.left.property hS T_obj.hom).obj
      ⟨R_rest, hG⟩).property
  have hT_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS (yoneda.obj (Over.mk T_obj.hom)) :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS (Over.mk T_obj.hom)
  have hGG_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS (Limits.pullback q_S q_S) :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B S hS q_S q_S hG_alg hG_alg hT_alg
  have hP_target_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS P_target :=
    Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B S hS g (Limits.pullback.diagonal q_S)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) hG_alg hGG_alg
  have hP_U : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property P_U :=
    Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_of_isAlgebraicSpace_relocalizePresheaf
      B U.left.obj S U.left.property hS U.hom P_U
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_of_iso B S hS e_P hP_target_alg)
  -- 4. Transport hf_sep to toCatFiberedInGroupoids and obtain E_R.
  have hf_sep_S : Stacks.AlgebraicGeometry.Stack.IsProper B S hS
      (Stacks.AlgebraicGeometry.Stack.relativeDiagonal.{u, u, u + 1} B S hS
        (StacksBridge.toCatFiberedInGroupoids B S hS W_S)
        (StacksBridge.toCatFiberedInGroupoids B S hS X_S)
        (StacksBridge.toCatFiberedInGroupoidsMap B S hS f_S)) :=
    transport_isProper_relativeDiagonal hS hW_eq hX_eq hf_heq hf_sep
  obtain ⟨E_R⟩ := StacksBridge.mrNonemptyEquivalenceOver_mixed
    (B := B) (S := S) (hS := hS) (𝒳 := W_S) (𝒴 := X_S)
    (p := f_S) (U := T_obj) (τ := t) (R := R) ht
  -- 5. Apply hf_sep_S to the point y' : U ⟶ W ×_X W determined by o₁, o₂, and deduce IsProper.
  have hpr_U : Stacks.AlgebraicGeometry.Space.IsProper B S hS
      (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨P_U, hP_U⟩)).hom := by
    let pW := StacksBridge.toBigFppfProj B S hS W_S
    let pX := StacksBridge.toBigFppfProj B S hS X_S
    let f_fun := StacksBridge.toBigFppfFunctor B S hS f_S
    have hpW : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids pW :=
      StacksBridge.toBigFppfProj_isFiberedInGroupoids B S hS W_S
    have hpX : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids pX :=
      StacksBridge.toBigFppfProj_isFiberedInGroupoids B S hS X_S
    have hf_w : f_fun ⋙ pX = pW := StacksBridge.toBigFppfFunctor_comp_proj B S hS f_S
    let 𝒲 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1}
        (Stacks.AlgebraicGeometry.BigFppfOver B S hS) :=
      Stacks.CategoryTheory.CatFiberedInGroupoids.mk
        { obj := StacksBridge.ToBigFppfObj B S hS W_S, p := pW } hpW
    let 𝒳 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1}
        (Stacks.AlgebraicGeometry.BigFppfOver B S hS) :=
      Stacks.CategoryTheory.CatFiberedInGroupoids.mk
        { obj := StacksBridge.ToBigFppfObj B S hS X_S, p := pX } hpX
    let f_hom : 𝒲 ⟶ 𝒳 :=
      Bicategory.InducedBicategory.mkHom { toFunctor := f_fun, w := hf_w }
    have h𝒲_eq : StacksBridge.toCatFiberedInGroupoids B S hS W_S = 𝒲 :=
      (StacksBridge.toCatFiberedInGroupoids_def B S hS W_S).trans
        (catFib_mk_eq (StacksBridge.toBigFppfProj_def B S hS W_S).symm _ _)
    have h𝒳_eq : StacksBridge.toCatFiberedInGroupoids B S hS X_S = 𝒳 :=
      (StacksBridge.toCatFiberedInGroupoids_def B S hS X_S).trans
        (catFib_mk_eq (StacksBridge.toBigFppfProj_def B S hS X_S).symm _ _)
    have hf_hom_heq : HEq (StacksBridge.toCatFiberedInGroupoidsMap B S hS f_S) f_hom :=
      (StacksBridge.toCatFiberedInGroupoidsMap_heq B S hS f_S).trans
        (catFib_hom_heq (StacksBridge.toBigFppfProj_def B S hS W_S).symm
          (StacksBridge.toBigFppfProj_def B S hS X_S).symm
          (StacksBridge.toBigFppfFunctor_def B S hS f_S).symm)
    have hf_sep_c : Stacks.AlgebraicGeometry.Stack.IsProper B S hS
        (Stacks.AlgebraicGeometry.Stack.relativeDiagonal.{u, u, u + 1} B S hS 𝒲 𝒳 f_hom) :=
      transport_isProper_relativeDiagonal hS h𝒲_eq h𝒳_eq hf_hom_heq hf_sep_S
    let t_fun := StacksBridge.mrPointFunctor B S hS X_S T_obj.left.property T_obj.hom.hom t ht
    let o₁ := E_R.inv.functor.obj ⟨U_T, Discrete.mk s₁⟩
    let o₂ := E_R.inv.functor.obj ⟨U_T, Discrete.mk s₂⟩
    have ho₁_x : o₁.x = U_T := Functor.congr_obj E_R.inv.w ⟨U_T, Discrete.mk s₁⟩
    have ho₂_x : o₂.x = U_T := Functor.congr_obj E_R.inv.w ⟨U_T, Discrete.mk s₂⟩
    have hUT_map : (Over.map T_obj.hom).obj U_T = U := by
      cases U with
      | mk left right hom =>
        exact congrArg (Over.mk) hu_comm
    have ho₁_base : o₁.base = U :=
      o₁.hx.symm.trans ((congrArg (Over.map T_obj.hom).obj ho₁_x).trans hUT_map)
    have ho₂_base : o₂.base = U :=
      o₂.hx.symm.trans ((congrArg (Over.map T_obj.hom).obj ho₂_x).trans hUT_map)
    have hU₁ : pX.obj (f_fun.obj o₁.y) = U :=
      (Functor.congr_obj hf_w o₁.y).trans (o₁.hy.trans ho₁_base)
    have hU₂ : pX.obj (f_fun.obj o₂.y) = U :=
      (Functor.congr_obj hf_w o₂.y).trans (o₂.hy.trans ho₂_base)
    let β : f_fun.obj o₁.y ≅ f_fun.obj o₂.y :=
      o₁.iso.symm ≪≫ t_fun.mapIso (eqToIso (ho₁_x.trans ho₂_x.symm)) ≪≫ o₂.iso
    have ht_w : t_fun ⋙ pX = Over.map T_obj.hom :=
      StacksBridge.mrPointFunctor_comp_proj B S hS X_S T_obj.left.property T_obj.hom.hom t ht
    have hβ_vert : pX.IsHomLift (𝟙 U) β.hom := by
      have : pX.IsHomLift (𝟙 o₁.base) o₁.iso.hom := o₁.vertical
      have hv₁ : pX.IsHomLift (𝟙 o₁.base) o₁.iso.inv := inferInstance
      have hv₂ : pX.IsHomLift (𝟙 o₂.base) o₂.iso.hom := o₂.vertical
      have htx : pX.IsHomLift ((Over.map T_obj.hom).map (eqToHom (ho₁_x.trans ho₂_x.symm)))
          (t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm))) :=
        Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq ht_w _ _
      have := htx
      refine CategoryTheory.IsHomLift.of_fac' pX (𝟙 U) β.hom hU₁ hU₂ ?_
      dsimp only [β, Iso.trans_hom, Iso.symm_hom]
      rw [pX.map_comp, pX.map_comp,
        CategoryTheory.IsHomLift.fac' pX (𝟙 o₁.base) o₁.iso.inv,
        show (t_fun.mapIso (eqToIso (ho₁_x.trans ho₂_x.symm))).hom =
          t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm)) from rfl,
        CategoryTheory.IsHomLift.fac' pX ((Over.map T_obj.hom).map (eqToHom (ho₁_x.trans ho₂_x.symm)))
          (t_fun.map (eqToHom (ho₁_x.trans ho₂_x.symm))),
        CategoryTheory.IsHomLift.fac' pX (𝟙 o₂.base) o₂.iso.hom]
      simp [eqToHom_map]
    let p₀ : Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.RelProd pW pX f_fun :=
      { base := U
        x := o₁.y
        y := o₂.y
        hx := o₁.hy.trans ho₁_base
        hy := o₂.hy.trans ho₂_base
        iso := β
        vertical := hβ_vert }
    let p_diag := Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.RelProdP pW pX f_fun
    have hp_diag : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p_diag :=
      (Stacks.AlgebraicGeometry.Stack.twoFibreProduct B S hS 𝒳 𝒲 𝒲 f_hom.hom f_hom.hom).property
    let y' : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
        Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.RelProd pW pX f_fun :=
      Over.iteratedSliceBackward U ⋙
        Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctor p_diag hp_diag U ⟨p₀, rfl⟩
    have hy' : y' ⋙ p_diag = Over.map U.hom := by
      dsimp only [y']
      rw [Functor.assoc]
      exact (congrArg (Over.iteratedSliceBackward U ⋙ ·)
        (Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctor_w p_diag hp_diag U ⟨p₀, rfl⟩)).trans
        (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => rfl))
    let E_rel := Stacks.CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.equivalenceOver
      hpX hpW hy' hf_w
    let φ (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) : y'.obj V ⟶ p₀ :=
      (Stacks.CategoryTheory.Functor.TwoYoneda.chosenLift p_diag hp_diag U ⟨p₀, rfl⟩
        ((Over.iteratedSliceBackward U).obj V)).φ
    have hφ_lift (V : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property) :
        p_diag.IsHomLift (((Over.iteratedSliceBackward U).obj V).hom ≫ eqToHom (rfl : p₀.base = U).symm) (φ V) := by
      have h := (Stacks.CategoryTheory.Functor.TwoYoneda.chosenLift p_diag hp_diag U ⟨p₀, rfl⟩
        ((Over.iteratedSliceBackward U).obj V)).isStronglyCartesian.toIsHomLift
      rw [eqToHom_refl, Category.comp_id]
      exact h
    let iso_P := relVertHom_iso_equalizer hS pW pX hpW hpX f_fun hf_w T_obj U u_hom hu_comm
      t_fun ht_w R_rest E_R s₁ s₂ p₀ rfl rfl rfl
      (by
        dsimp only [p₀, β, o₁, o₂, U_T]
        simp only [Iso.trans_hom, Iso.symm_hom, eqToHom_refl, Category.id_comp,
          Functor.mapIso_hom, eqToIso.hom]
        exact (congrArg (fun k => _ ≫ _ ≫ k) (Category.comp_id _).symm))
      hp_diag y' hy' φ hφ_lift
    let E_pres := Stacks.CategoryTheory.PresheafOfCategories.equivalenceOverOfIso iso_P
    exact hf_sep_c U y' hy' P_U hP_U ⟨E_rel.trans E_pres⟩
  let i_P_hom := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso
    B U.left.obj S U.left.property hS U.hom).hom.app ⟨P_U, hP_U⟩
  have : IsIso (i_P_hom ≫ e_P.hom) := by
    have : IsIso i_P_hom := inferInstance
    have : IsIso e_P.hom := Iso.isIso_hom e_P
    infer_instance
  have hU_eq : Over.mk U.hom = U := by cases U; rfl
  have he_comm : (i_P_hom ≫ e_P.hom) ≫ Limits.pullback.fst g (Limits.pullback.diagonal q_S) =
      (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨P_U, hP_U⟩)).hom ≫ eqToHom (congrArg yoneda.obj hU_eq) := by
    have heq : eqToHom (congrArg yoneda.obj hU_eq) = 𝟙 _ := by cases hU_eq; rfl
    rw [heq, Category.comp_id, Category.assoc]
    change i_P_hom ≫ (to_P ≫ Limits.pullback.fst g (Limits.pullback.diagonal q_S)) = _
    rw [Limits.pullback.lift_fst]
    rw [← Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B U.left.obj S U.left.property hS U.hom ⟨P_U, hP_U⟩]
    exact Iso.hom_inv_id_app_assoc
      (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso
        B U.left.obj S U.left.property hS U.hom) ⟨P_U, hP_U⟩ _
  exact Stacks.AlgebraicGeometry.Space.isProper_of_arrowIso B S hS _ _ (i_P_hom ≫ e_P.hom)
    (eqToHom (congrArg yoneda.obj hU_eq)) he_comm hpr_U


end HodgeAtoms.Stack
