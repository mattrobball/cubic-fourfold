module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_thickening
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_etale_thickening_lifts
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Any two morphisms between the same two points of `schemeStack A` are equal. -/
private lemma uliftDiscrete_hom_eq {α : Type u} {x y : ULift.{u + 1} (Discrete α)}
    (p q : x ⟶ y) : p = q := by
  rcases p with ⟨p⟩
  rcases q with ⟨q⟩
  rfl

/-- Naturality of `(ofPresheafHom (yoneda.map f)).vcomp w` reduces to `w.naturality` up to
associativity in `Scheme`. -/
private lemma vcomp_ofPresheafHom_naturality_app {X Y : Scheme.{u}} {Z : StackInGroupoids.{u}}
    (f : X ⟶ Y) (w : StackInGroupoids.Hom (schemeStack Y) Z)
    {U₁ U₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : U₁ ⟶ U₂)
    (a : (schemeStack X).toSchPseudofunctor.obj U₁) :
    (((ofPresheafHom (yoneda.map f)).vcomp w).naturality u).hom.toNatTrans.app a =
      (w.app U₂).toFunctor.map (eqToHom (by
        change ULift.up (Discrete.mk ((u.as.unop ≫ a.down.as) ≫ f)) =
          ULift.up (Discrete.mk (u.as.unop ≫ (a.down.as ≫ f)))
        rw [Category.assoc])) ≫
      (w.naturality u).hom.toNatTrans.app
        (((ofPresheafHom (yoneda.map f)).app U₁).toFunctor.obj a) := by
  dsimp [Pseudofunctor.StrongTrans.vcomp]
  rw [Pseudofunctor.StrongTrans.mkOfOplax_naturality, Oplax.StrongTrans.vcomp_naturality_hom]
  dsimp
  change 𝟙 _ ≫ (w.app U₂).toFunctor.map _ ≫ 𝟙 _ ≫ (w.naturality u).hom.toNatTrans.app _ ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]
  exact congrArg (· ≫ _) (congrArg (w.app U₂).toFunctor.map (uliftDiscrete_hom_eq _ _))

/-- The canonical universal point `𝟙 T` of `schemeStack T` over `T`. -/
private abbrev idPt (T : Scheme.{u}) :
    (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) :=
  ULift.up (Discrete.mk (𝟙 T))

/-- Two 2-cells out of `schemeStack T` are equal iff their components at `𝟙 T` are equal. -/
theorem schemeStack_cell_ext {T : Scheme.{u}} {Z : StackInGroupoids.{u}}
    {F G : StackInGroupoids.Hom (schemeStack T) Z}
    (α β : Cell(schemeStack T, Z; F, G))
    (h : (α.hom.as.app (.mk (op T))).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T))) =
      (β.hom.as.app (.mk (op T))).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T)))) :
    α = β := by
  apply Iso.ext
  exact (Pseudofunctor.yonedaEquiv.{u + 1} Z.toSchPseudofunctor T).functor.map_injective h

/-- Scheme-morphism version of `etaleStackPoint_exists_lift`: lifts a stack morphism along an
étale scheme chart over a square-zero thickening together with its 2-cell. -/
theorem etaleStackHom_exists_lift {A : Scheme.{u}} {Z : StackInGroupoids.{u}}
    (w : StackInGroupoids.Hom (schemeStack A) Z)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    {T₀ T : Scheme.{u}} (j : T₀ ⟶ T)
    (hj : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening j)
    (f₀ : T₀ ⟶ A) (y : StackInGroupoids.Hom (schemeStack T) Z)
    (τ : Cell(schemeStack T₀, Z;
      (ofPresheafHom (yoneda.map f₀)).vcomp w,
      (ofPresheafHom (yoneda.map j)).vcomp y)) :
    ∃ (f : T ⟶ A) (hf : j ≫ f = f₀)
      (β : Cell(schemeStack T, Z; (ofPresheafHom (yoneda.map f)).vcomp w, y)),
      ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : (schemeStack T₀).toSchPseudofunctor.obj V),
        (β.hom.as.app V).toNatTrans.app
            (((ofPresheafHom (yoneda.map j)).app V).toFunctor.obj k) =
          (w.app V).toFunctor.map (eqToHom (by
            change ULift.up (Discrete.mk ((k.down.as ≫ j) ≫ f)) =
              ULift.up (Discrete.mk (k.down.as ≫ f₀))
            rw [Category.assoc, hf])) ≫
          (τ.hom.as.app V).toNatTrans.app k := by
  let x₀ : (schemeStack A).toSchPseudofunctor.obj (.mk (op T₀)) := ULift.up (Discrete.mk f₀)
  let yT : Z.toSchPseudofunctor.obj (.mk (op T)) := (y.app (.mk (op T))).toFunctor.obj (idPt T)
  have hx₀ : ((ofPresheafHom (yoneda.map f₀)).app (.mk (op T₀))).toFunctor.obj (idPt T₀) = x₀ := by
    change ULift.up (Discrete.mk (𝟙 T₀ ≫ f₀)) = ULift.up (Discrete.mk f₀)
    rw [Category.id_comp]
  have hjid : ((ofPresheafHom (yoneda.map j)).app (.mk (op T₀))).toFunctor.obj (idPt T₀) =
      ((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T) := by
    change ULift.up (Discrete.mk (𝟙 T₀ ≫ j)) = ULift.up (Discrete.mk (j ≫ 𝟙 T))
    rw [Category.id_comp, Category.comp_id]
  let τ₀ : (w.app (.mk (op T₀))).toFunctor.obj x₀ ≅
      (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj yT :=
    (w.app (.mk (op T₀))).toFunctor.mapIso (eqToIso hx₀.symm) ≪≫
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp τ (.mk (op T₀)))).app (idPt T₀) ≪≫
    (y.app (.mk (op T₀))).toFunctor.mapIso (eqToIso hjid) ≪≫
    (Cat.Hom.toNatIso (y.naturality j.op.toLoc)).app (idPt T)
  obtain ⟨x, hx, βpt, hβpt⟩ := etaleStackPoint_exists_lift w hw j hj x₀ yT τ₀
  let f : T ⟶ A := x.down.as
  have hfx : ((ofPresheafHom (yoneda.map f)).app (.mk (op T))).toFunctor.obj (idPt T) = x := by
    change ULift.up (Discrete.mk (𝟙 T ≫ f)) = x
    rw [Category.id_comp]; rfl
  have hf : j ≫ f = f₀ := by
    have h1 := congrArg (fun p : (schemeStack A).toSchPseudofunctor.obj (.mk (op T₀)) => p.down.as) hx
    exact h1
  let E := Pseudofunctor.yonedaEquiv.{u + 1} Z.toSchPseudofunctor T
  let βtarget : E.functor.obj ((ofPresheafHom (yoneda.map f)).vcomp w) ≅ E.functor.obj y :=
    (w.app (.mk (op T))).toFunctor.mapIso (eqToIso hfx) ≪≫ βpt
  let β : Cell(schemeStack T, Z; (ofPresheafHom (yoneda.map f)).vcomp w, y) :=
    E.functor.preimageIso βtarget
  have hβ_app : (β.hom.as.app (.mk (op T))).toNatTrans.app (idPt T) =
      (w.app (.mk (op T))).toFunctor.map (eqToHom hfx) ≫ βpt.hom := by
    exact E.functor.map_preimage βtarget.hom
  refine ⟨f, hf, β, fun V k => ?_⟩
  let βL : Cell(schemeStack T₀, Z;
      (ofPresheafHom (yoneda.map j)).vcomp ((ofPresheafHom (yoneda.map f)).vcomp w),
      (ofPresheafHom (yoneda.map j)).vcomp y) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (ofPresheafHom (yoneda.map j)) β
  let _ : Category ((schemeStack T₀).toSchPseudofunctor ⟶ Z.toSchPseudofunctor) :=
    Pseudofunctor.StrongTrans.homCategory
  let eqF : Cell(schemeStack T₀, Z;
      (ofPresheafHom (yoneda.map j)).vcomp ((ofPresheafHom (yoneda.map f)).vcomp w),
      (ofPresheafHom (yoneda.map f₀)).vcomp w) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun U => Cat.Hom.isoMk (NatIso.ofComponents
        (fun (a : (schemeStack T₀).toSchPseudofunctor.obj U) =>
          (w.app U).toFunctor.mapIso (eqToIso (by
            change ULift.up (Discrete.mk ((a.down.as ≫ j) ≫ f)) =
              ULift.up (Discrete.mk (a.down.as ≫ f₀))
            rw [Category.assoc, hf])))
        (fun {a b} φ => by
          have hab : a = b := ULift.ext (Discrete.ext (Discrete.eq_of_hom φ))
          subst hab
          have hφ : φ = 𝟙 a := uliftDiscrete_hom_eq φ (𝟙 a)
          subst hφ
          simp)))
      (fun {U₁ U₂} u => by
        apply Cat.Hom₂.ext
        ext (a : (schemeStack T₀).toSchPseudofunctor.obj U₁)
        have hnat := (w.naturality u).hom.toNatTrans.naturality
          (eqToHom (by
            change ULift.up (Discrete.mk ((a.down.as ≫ j) ≫ f)) =
              ULift.up (Discrete.mk (a.down.as ≫ f₀))
            rw [Category.assoc, hf]))
        dsimp at hnat
        have hL : (((ofPresheafHom (yoneda.map f₀)).vcomp w).naturality u).hom.toNatTrans.app a =
            (w.app U₂).toFunctor.map (eqToHom (by
              change ULift.up (Discrete.mk ((u.as.unop ≫ a.down.as) ≫ f₀)) =
                ULift.up (Discrete.mk (u.as.unop ≫ (a.down.as ≫ f₀)))
              rw [Category.assoc])) ≫
            (w.naturality u).hom.toNatTrans.app
              (((ofPresheafHom (yoneda.map f₀)).app U₁).toFunctor.obj a) :=
          vcomp_ofPresheafHom_naturality_app f₀ w u a
        have hR : (((ofPresheafHom (yoneda.map j)).vcomp
              ((ofPresheafHom (yoneda.map f)).vcomp w)).naturality u).hom.toNatTrans.app a =
            (w.app U₂).toFunctor.map (eqToHom (by
              change ULift.up (Discrete.mk (((u.as.unop ≫ a.down.as) ≫ j) ≫ f)) =
                ULift.up (Discrete.mk (u.as.unop ≫ ((a.down.as ≫ j) ≫ f)))
              simp only [Category.assoc])) ≫
            (w.naturality u).hom.toNatTrans.app
              (((ofPresheafHom (yoneda.map f)).app U₁).toFunctor.obj
                (((ofPresheafHom (yoneda.map j)).app U₁).toFunctor.obj a)) := by
          have h1 := vcomp_ofPresheafHom_naturality_app j
            ((ofPresheafHom (yoneda.map f)).vcomp w) u a
          have h2 := vcomp_ofPresheafHom_naturality_app f w u
            (((ofPresheafHom (yoneda.map j)).app U₁).toFunctor.obj a)
          rw [h1, h2, ← Category.assoc]
          change ((w.app U₂).toFunctor.map _ ≫ (w.app U₂).toFunctor.map _) ≫ _ = _
          rw [← Functor.map_comp]
          exact congrArg (· ≫ _) (congrArg (w.app U₂).toFunctor.map (uliftDiscrete_hom_eq _ _))
        dsimp [NatIso.ofComponents]
        rw [hL, hR]
        change (w.app U₂).toFunctor.map (eqToHom _) ≫
            (w.app U₂).toFunctor.map (eqToHom _) ≫
            (w.naturality u).hom.toNatTrans.app _ =
          ((w.app U₂).toFunctor.map (eqToHom _) ≫
            (w.naturality u).hom.toNatTrans.app _) ≫
            (Z.toSchPseudofunctor.map u).toFunctor.map ((w.app U₁).toFunctor.map (eqToHom _))
        simp only [Category.assoc]
        erw [← hnat]
        rw [← Category.assoc ((w.app U₂).toFunctor.map _),
          ← Category.assoc ((w.app U₂).toFunctor.map _),
          ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (· ≫ _) (congrArg (w.app U₂).toFunctor.map (uliftDiscrete_hom_eq _ _)))
  have hEq : βL = eqF ≪≫ τ := by
    apply schemeStack_cell_ext
    have hnat := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans (β.hom.as.naturality j.op.toLoc)) (idPt T)
    have h1 : (βL.hom.as.app (.mk (op T₀))).toNatTrans.app (idPt T₀) =
        (β.hom.as.app (.mk (op T₀))).toNatTrans.app
          (((ofPresheafHom (yoneda.map j)).app (.mk (op T₀))).toFunctor.obj (idPt T₀)) := rfl
    rw [h1]
    have hnat' : (((ofPresheafHom (yoneda.map f)).vcomp w).naturality j.op.toLoc).hom.toNatTrans.app (idPt T) ≫
        (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
          ((β.hom.as.app (.mk (op T))).toNatTrans.app (idPt T)) =
        (β.hom.as.app (.mk (op T₀))).toNatTrans.app
          (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T)) ≫
        (y.naturality j.op.toLoc).hom.toNatTrans.app (idPt T) := by
      dsimp at hnat
      exact hnat.symm
    have h2 : (β.hom.as.app (.mk (op T₀))).toNatTrans.app
        (((ofPresheafHom (yoneda.map j)).app (.mk (op T₀))).toFunctor.obj (idPt T₀)) =
      (w.app (.mk (op T₀))).toFunctor.map (eqToHom (by
        change ((ofPresheafHom (yoneda.map f)).app (.mk (op T₀))).toFunctor.obj
            (((ofPresheafHom (yoneda.map j)).app (.mk (op T₀))).toFunctor.obj (idPt T₀)) =
          ((ofPresheafHom (yoneda.map f)).app (.mk (op T₀))).toFunctor.obj
            (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T))
        rw [hjid])) ≫
      (β.hom.as.app (.mk (op T₀))).toNatTrans.app
        (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T)) ≫
      (y.app (.mk (op T₀))).toFunctor.map (eqToHom hjid.symm) := by
      have hn := (β.hom.as.app (.mk (op T₀))).toNatTrans.naturality (eqToHom hjid)
      have hn' := congrArg (· ≫ (y.app (.mk (op T₀))).toFunctor.map (eqToHom hjid.symm)) hn
      have hcancel : (y.app (.mk (op T₀))).toFunctor.map (eqToHom hjid) ≫
          (y.app (.mk (op T₀))).toFunctor.map (eqToHom hjid.symm) = 𝟙 _ := by
        rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
      rw [Category.assoc, Category.assoc, hcancel, Category.comp_id] at hn'
      have hmap : (((ofPresheafHom (yoneda.map f)).vcomp w).app (.mk (op T₀))).toFunctor.map (eqToHom hjid) =
          (w.app (.mk (op T₀))).toFunctor.map (eqToHom (by
            change ((ofPresheafHom (yoneda.map f)).app (.mk (op T₀))).toFunctor.obj
                (((ofPresheafHom (yoneda.map j)).app (.mk (op T₀))).toFunctor.obj (idPt T₀)) =
              ((ofPresheafHom (yoneda.map f)).app (.mk (op T₀))).toFunctor.obj
                (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T))
            rw [hjid])) :=
        congrArg (w.app (.mk (op T₀))).toFunctor.map (uliftDiscrete_hom_eq _ _)
      rw [hmap] at hn'
      exact hn'.symm
    rw [h2]
    apply (cancel_mono ((y.app (.mk (op T₀))).toFunctor.map (eqToHom hjid) ≫
      (y.naturality j.op.toLoc).hom.toNatTrans.app (idPt T))).mp
    have hcancel' : (y.app (.mk (op T₀))).toFunctor.map (eqToHom hjid.symm) ≫
        (y.app (.mk (op T₀))).toFunctor.map (eqToHom hjid) = 𝟙 _ := by
      rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
    rw [Category.assoc, Category.assoc,
      ← Category.assoc ((y.app (.mk (op T₀))).toFunctor.map (eqToHom hjid.symm)),
      hcancel', Category.id_comp]
    rw [← hnat', hβ_app, Functor.map_comp]
    have hwnat : (w.app (.mk (op T₀))).toFunctor.map (eqToHom (by
        change ULift.up (Discrete.mk ((𝟙 T₀ ≫ j) ≫ f)) = ULift.up (Discrete.mk ((j ≫ 𝟙 T) ≫ f))
        rw [Category.id_comp, Category.comp_id])) ≫
      (((ofPresheafHom (yoneda.map f)).vcomp w).naturality j.op.toLoc).hom.toNatTrans.app (idPt T) ≫
      (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
        ((w.app (.mk (op T))).toFunctor.map (eqToHom hfx)) =
      (w.app (.mk (op T₀))).toFunctor.map (eqToHom (by
        change ULift.up (Discrete.mk ((𝟙 T₀ ≫ j) ≫ f)) =
          ((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x
        change ULift.up (Discrete.mk ((𝟙 T₀ ≫ j) ≫ f)) = ULift.up (Discrete.mk (j ≫ f))
        rw [Category.id_comp])) ≫
      (w.naturality j.op.toLoc).hom.toNatTrans.app x := by
      have hwn : (w.app (.mk (op T₀))).toFunctor.map
            (((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.map (eqToHom hfx)) ≫
          (w.naturality j.op.toLoc).hom.toNatTrans.app x =
        (w.naturality j.op.toLoc).hom.toNatTrans.app
            (((ofPresheafHom (yoneda.map f)).app (.mk (op T))).toFunctor.obj (idPt T)) ≫
          (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
            ((w.app (.mk (op T))).toFunctor.map (eqToHom hfx)) :=
        (w.naturality j.op.toLoc).hom.toNatTrans.naturality (eqToHom hfx)
      rw [vcomp_ofPresheafHom_naturality_app f w j.op.toLoc (idPt T)]
      simp only [Category.assoc]
      rw [← hwn, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (· ≫ _) (congrArg (w.app (.mk (op T₀))).toFunctor.map (uliftDiscrete_hom_eq _ _))
    have hstep := congrArg (· ≫ (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map βpt.hom) hwnat
    simp only [Category.assoc] at hstep ⊢
    rw [hstep, hβpt]
    simp only [τ₀, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Iso.app_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    have hinv : (w.naturality j.op.toLoc).hom.toNatTrans.app x ≫
        (w.naturality j.op.toLoc).inv.toNatTrans.app x = 𝟙 _ := by
      have h := congrArg (fun k => k.toNatTrans.app x) (w.naturality j.op.toLoc).hom_inv_id
      simp
    rw [← Category.assoc ((w.naturality j.op.toLoc).hom.toNatTrans.app x), hinv]
    simp only [Category.id_comp]
    have hEqR : ((eqF ≪≫ τ).hom.as.app (.mk (op T₀))).toNatTrans.app (idPt T₀) =
        (w.app (.mk (op T₀))).toFunctor.map (eqToHom (by
          change ULift.up (Discrete.mk ((𝟙 T₀ ≫ j) ≫ f)) = ULift.up (Discrete.mk (𝟙 T₀ ≫ f₀))
          rw [Category.assoc, hf])) ≫
        (τ.hom.as.app (.mk (op T₀))).toNatTrans.app (idPt T₀) := by
      simp [eqF]
    change (w.app (.mk (op T₀))).toFunctor.map (eqToHom _) ≫
        eqToHom (congrArg (w.app (.mk (op T₀))).toFunctor.obj hx) ≫
        (w.app (.mk (op T₀))).toFunctor.map (eqToHom _) ≫ _ =
      ((eqF ≪≫ τ).hom.as.app (.mk (op T₀))).toNatTrans.app (idPt T₀) ≫ _
    rw [hEqR]
    simp only [Category.assoc, eqToHom_map, eqToHom_trans_assoc]
  have happ := NatTrans.congr_app (congrArg (fun φ => (φ.hom.as.app V).toNatTrans) hEq) k
  exact happ

/-- Scheme-morphism version of `etaleStackPoint_lift_unique`: two lifts of `y : schemeStack T ⟶ Z`
along an étale scheme chart `w : schemeStack A ⟶ Z` whose restrictions along a square-zero
thickening `j : T₀ ⟶ T` coincide together with their 2-cells are equal on `T` together with their
2-cells. -/
theorem etaleStackHom_lift_unique {A : Scheme.{u}} {Z : StackInGroupoids.{u}}
    (w : StackInGroupoids.Hom (schemeStack A) Z)
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    {T₀ T : Scheme.{u}} (j : T₀ ⟶ T)
    (hj : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening j)
    (y : StackInGroupoids.Hom (schemeStack T) Z)
    (f₁ f₂ : T ⟶ A)
    (β₁ : Cell(schemeStack T, Z; (ofPresheafHom (yoneda.map f₁)).vcomp w, y))
    (β₂ : Cell(schemeStack T, Z; (ofPresheafHom (yoneda.map f₂)).vcomp w, y))
    (hf : j ≫ f₁ = j ≫ f₂)
    (hβ : (β₁.hom.as.app (.mk (op T₀))).toNatTrans.app (ULift.up (Discrete.mk j)) =
      (w.app (.mk (op T₀))).toFunctor.map (eqToHom (by
        change ULift.up (Discrete.mk (j ≫ f₁)) = ULift.up (Discrete.mk (j ≫ f₂))
        rw [hf])) ≫
      (β₂.hom.as.app (.mk (op T₀))).toNatTrans.app (ULift.up (Discrete.mk j))) :
    ∃ h : f₁ = f₂,
      β₁ = eqToIso (by subst h; rfl) ≪≫ β₂ := by
  let x₁ : (schemeStack A).toSchPseudofunctor.obj (.mk (op T)) := ULift.up (Discrete.mk f₁)
  let x₂ : (schemeStack A).toSchPseudofunctor.obj (.mk (op T)) := ULift.up (Discrete.mk f₂)
  let yT : Z.toSchPseudofunctor.obj (.mk (op T)) := (y.app (.mk (op T))).toFunctor.obj (idPt T)
  have hx₁ : ((ofPresheafHom (yoneda.map f₁)).app (.mk (op T))).toFunctor.obj (idPt T) = x₁ := by
    change ULift.up (Discrete.mk (𝟙 T ≫ f₁)) = ULift.up (Discrete.mk f₁)
    rw [Category.id_comp]
  have hx₂ : ((ofPresheafHom (yoneda.map f₂)).app (.mk (op T))).toFunctor.obj (idPt T) = x₂ := by
    change ULift.up (Discrete.mk (𝟙 T ≫ f₂)) = ULift.up (Discrete.mk f₂)
    rw [Category.id_comp]
  let b₁ : (w.app (.mk (op T))).toFunctor.obj x₁ ≅ yT :=
    (w.app (.mk (op T))).toFunctor.mapIso (eqToIso hx₁.symm) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β₁ (.mk (op T)))).app (idPt T)
  let b₂ : (w.app (.mk (op T))).toFunctor.obj x₂ ≅ yT :=
    (w.app (.mk (op T))).toFunctor.mapIso (eqToIso hx₂.symm) ≪≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β₂ (.mk (op T)))).app (idPt T)
  have hx_res : ((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x₁ =
      ((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x₂ := by
    change ULift.up (Discrete.mk (j ≫ f₁)) = ULift.up (Discrete.mk (j ≫ f₂))
    rw [hf]
  have hcomp : ∀ (f : T ⟶ A)
      (x : (schemeStack A).toSchPseudofunctor.obj (.mk (op T)))
      (β : Cell(schemeStack T, Z; (ofPresheafHom (yoneda.map f)).vcomp w, y))
      (hx : ((ofPresheafHom (yoneda.map f)).app (.mk (op T))).toFunctor.obj (idPt T) = x),
      (w.naturality j.op.toLoc).hom.toNatTrans.app x ≫
        (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
          ((w.app (.mk (op T))).toFunctor.map (eqToHom hx.symm) ≫
            (β.hom.as.app (.mk (op T))).toNatTrans.app (idPt T)) =
      (w.app (.mk (op T₀))).toFunctor.map (eqToHom (by
        have h : ((schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x =
            ((ofPresheafHom (yoneda.map f)).app (.mk (op T₀))).toFunctor.obj
              (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T)) := by
          rw [← hx]
          change ULift.up (Discrete.mk (j ≫ (𝟙 T ≫ f))) = ULift.up (Discrete.mk ((j ≫ 𝟙 T) ≫ f))
          rw [Category.assoc]
        exact h)) ≫
      (β.hom.as.app (.mk (op T₀))).toNatTrans.app
        (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T)) ≫
      (y.naturality j.op.toLoc).hom.toNatTrans.app (idPt T) := by
    intro f x β hx
    have hnat := NatTrans.congr_app (congrArg Cat.Hom₂.toNatTrans (β.hom.as.naturality j.op.toLoc)) (idPt T)
    have hwn := (w.naturality j.op.toLoc).hom.toNatTrans.naturality (eqToHom hx.symm)
    dsimp at hwn
    rw [Functor.map_comp, ← Category.assoc, ← hwn, Category.assoc]
    have hnat' : (((ofPresheafHom (yoneda.map f)).vcomp w).naturality j.op.toLoc).hom.toNatTrans.app (idPt T) ≫
        (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
          ((β.hom.as.app (.mk (op T))).toNatTrans.app (idPt T)) =
        (β.hom.as.app (.mk (op T₀))).toNatTrans.app
          (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T)) ≫
        (y.naturality j.op.toLoc).hom.toNatTrans.app (idPt T) := by
      dsimp at hnat
      exact hnat.symm
    rw [vcomp_ofPresheafHom_naturality_app f w j.op.toLoc (idPt T), Category.assoc] at hnat'
    have hnat'' : (w.naturality j.op.toLoc).hom.toNatTrans.app
          (((ofPresheafHom (yoneda.map f)).app (.mk (op T))).toFunctor.obj (idPt T)) ≫
        (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map
          ((β.hom.as.app (.mk (op T))).toNatTrans.app (idPt T)) =
      (w.app (.mk (op T₀))).toFunctor.map (eqToHom (by
        change ULift.up (Discrete.mk (j.op.toLoc.as.unop ≫ (𝟙 T ≫ f))) =
          ULift.up (Discrete.mk ((j.op.toLoc.as.unop ≫ 𝟙 T) ≫ f))
        rw [Category.assoc])) ≫
      (β.hom.as.app (.mk (op T₀))).toNatTrans.app
        (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T)) ≫
      (y.naturality j.op.toLoc).hom.toNatTrans.app (idPt T) := by
      apply (cancel_epi ((w.app (.mk (op T₀))).toFunctor.map (eqToHom (by
        change ULift.up (Discrete.mk ((j.op.toLoc.as.unop ≫ 𝟙 T) ≫ f)) =
          ULift.up (Discrete.mk (j.op.toLoc.as.unop ≫ (𝟙 T ≫ f)))
        rw [Category.assoc])))).mp
      rw [hnat', ← Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hnat'', ← Category.assoc, ← Functor.map_comp]
    refine congrArg (· ≫ _ ≫ _) (congrArg (w.app (.mk (op T₀))).toFunctor.map (uliftDiscrete_hom_eq _ _))
  have hb_eq : (w.naturality j.op.toLoc).hom.toNatTrans.app x₁ ≫
      (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map b₁.hom =
    (w.app (.mk (op T₀))).toFunctor.map (eqToHom hx_res) ≫
      (w.naturality j.op.toLoc).hom.toNatTrans.app x₂ ≫
      (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map b₂.hom := by
    have hb1 : b₁.hom = (w.app (.mk (op T))).toFunctor.map (eqToHom hx₁.symm) ≫
        (β₁.hom.as.app (.mk (op T))).toNatTrans.app (idPt T) := by
      simp [b₁]
    have hb2 : b₂.hom = (w.app (.mk (op T))).toFunctor.map (eqToHom hx₂.symm) ≫
        (β₂.hom.as.app (.mk (op T))).toNatTrans.app (idPt T) := by
      simp [b₂]
    rw [hb1, hb2, hcomp f₁ x₁ β₁ hx₁, hcomp f₂ x₂ β₂ hx₂]
    have hjEq : ((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T) =
        ULift.up (Discrete.mk j) := by
      change ULift.up (Discrete.mk (j ≫ 𝟙 T)) = ULift.up (Discrete.mk j)
      rw [Category.comp_id]
    have hβ' : (β₁.hom.as.app (.mk (op T₀))).toNatTrans.app
          (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T)) =
        (w.app (.mk (op T₀))).toFunctor.map (eqToHom (by
          change ULift.up (Discrete.mk ((j ≫ 𝟙 T) ≫ f₁)) = ULift.up (Discrete.mk ((j ≫ 𝟙 T) ≫ f₂))
          rw [Category.comp_id, hf])) ≫
        (β₂.hom.as.app (.mk (op T₀))).toNatTrans.app
          (((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj (idPt T)) := by
      have hn₁ := (β₁.hom.as.app (.mk (op T₀))).toNatTrans.naturality (eqToHom hjEq)
      have hn₂ := (β₂.hom.as.app (.mk (op T₀))).toNatTrans.naturality (eqToHom hjEq)
      apply (cancel_mono ((y.app (.mk (op T₀))).toFunctor.map (eqToHom hjEq))).mp
      rw [← hn₁, Category.assoc, ← hn₂, ← Category.assoc, hβ, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      change (w.app (.mk (op T₀))).toFunctor.map _ ≫ (w.app (.mk (op T₀))).toFunctor.map _ =
        (w.app (.mk (op T₀))).toFunctor.map _ ≫ (w.app (.mk (op T₀))).toFunctor.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (w.app (.mk (op T₀))).toFunctor.map (uliftDiscrete_hom_eq _ _)
    rw [hβ']
    simp only [Category.assoc]
    rw [← Category.assoc ((w.app (.mk (op T₀))).toFunctor.map _),
      ← Category.assoc ((w.app (.mk (op T₀))).toFunctor.map _),
      ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg (· ≫ _ ≫ _) (congrArg (w.app (.mk (op T₀))).toFunctor.map (uliftDiscrete_hom_eq _ _))
  obtain ⟨hxEq, hβEq⟩ := etaleStackPoint_lift_unique w hw j hj yT x₁ x₂ b₁ b₂ hx_res hb_eq
  have hfEq : f₁ = f₂ := congrArg (fun p : (schemeStack A).toSchPseudofunctor.obj (.mk (op T)) => p.down.as) hxEq
  refine ⟨hfEq, ?_⟩
  subst hfEq
  simp only [eqToIso_refl, Iso.refl_trans]
  apply schemeStack_cell_ext
  have h1 : b₁.hom = b₂.hom := by simpa using hβEq
  have hb1 : b₁.hom = (w.app (.mk (op T))).toFunctor.map (eqToHom hx₁.symm) ≫
      (β₁.hom.as.app (.mk (op T))).toNatTrans.app (idPt T) := by
    simp [b₁]
  have hb2 : b₂.hom = (w.app (.mk (op T))).toFunctor.map (eqToHom hx₁.symm) ≫
      (β₂.hom.as.app (.mk (op T))).toNatTrans.app (idPt T) := by
    simp [b₂]
  rw [hb1, hb2] at h1
  exact (cancel_epi ((w.app (.mk (op T))).toFunctor.map (eqToHom hx₁.symm))).mp h1

end HodgeAtoms
