module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.MonoidalClosed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.dual_frames_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_dual_api.api

public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

local instance sliceMonoidalCategoryBridge (R : Sheaf J CommRingCat.{u}) (X : C) :
    MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  TauCeti.SheafOfModules.monoidalCategory (R.over X)

local instance sliceSymmetricCategoryBridge (R : Sheaf J CommRingCat.{u}) (X : C) :
    SymmetricCategory (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  TauCeti.SheafOfModules.symmetricCategory (R.over X)

local instance sliceMonoidalClosedBridge (R : Sheaf J CommRingCat.{u}) (X : C) :
    MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  TauCeti.SheafOfModules.monoidalClosed (R.over X)

/-- For maps `a : 1 ⟶ A` and `b : 1 ⟶ B` in sheaves of modules, the value at an object
of the canonical pure tensor `ρ_1⁻¹ ≫ (a ⊗ b)` on `1` is the image of the pure tensor
of the values of `a` and `b` under the tensor map of the forgetful functor. -/
theorem unitTensorHom_val_app
    (R : Sheaf J CommRingCat.{u})
    (A B : SheafOfModules.{u} (ringCatSheaf R))
    (a : 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)) ⟶ A)
    (b : 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)) ⟶ B)
    (W : Cᵒᵖ) :
    ((ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).inv ≫ (a ⊗ₘ b)).val.app W
        (1 : R.obj.obj W) =
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) A B).app W
        (a.val.app W (1 : R.obj.obj W) ⊗ₜ
          b.val.app W (1 : R.obj.obj W)) := by
  let F0 := SheafOfModules.forget (ringCatSheaf R)
  let x := a.val.app W (1 : R.obj.obj W)
  let y := b.val.app W (1 : R.obj.obj W)
  have hstep : (ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).inv ≫ (a ⊗ₘ b) =
      a ≫ (ρ_ A).inv ≫ (A ◁ b) := by
    rw [MonoidalCategory.tensorHom_def]
    rw [← Category.assoc, ← MonoidalCategory.rightUnitor_inv_naturality a]
    simp only [Category.assoc]
  have hval1 : ((ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).inv ≫ (a ⊗ₘ b)).val.app W
      (1 : R.obj.obj W) =
      ((A ◁ b).val.app W) ((ρ_ A).inv.val.app W x) := by
    rw [hstep]
    change ConcreteCategory.hom ((A ◁ b).val.app W)
      (ConcreteCategory.hom ((ρ_ A).inv.val.app W)
        (ConcreteCategory.hom (a.val.app W) (1 : R.obj.obj W))) = _
    rfl
  have hunit : (ρ_ A).inv.val.app W x =
      (Functor.LaxMonoidal.μ F0 A (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).app W
        (x ⊗ₜ (1 : R.obj.obj W)) := by
    have hε : Functor.LaxMonoidal.ε F0 = 𝟙 _ := by
      simpa [F0] using TauCeti.SheafOfModules.forget_ε R
    have hru' : Functor.LaxMonoidal.μ F0 A (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) ≫
        F0.map (ρ_ A).hom = (ρ_ (F0.obj A)).hom := by
      have hru := Functor.LaxMonoidal.right_unitality F0 A
      rw [hε] at hru
      rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hru
      exact hru.symm
    have hmap_inv : (F0.map (ρ_ A).hom).app W ((ρ_ A).inv.val.app W x) = x := by
      change (ρ_ A).hom.val.app W ((ρ_ A).inv.val.app W x) = x
      have h1 : (ρ_ A).inv.val.app W ≫ (ρ_ A).hom.val.app W = 𝟙 _ := by
        rw [← PresheafOfModules.comp_app]
        change ((ρ_ A).inv ≫ (ρ_ A).hom).val.app W = 𝟙 _
        rw [(ρ_ A).inv_hom_id]
        rfl
      exact congrArg (fun φ : A.val.obj W ⟶ A.val.obj W =>
        (ConcreteCategory.hom φ) x) h1
    have hright : ((ρ_ (F0.obj A)).hom.app W) (x ⊗ₜ (1 : R.obj.obj W)) = x := by
      change ((ρ_ (A.val : PresheafOfModulesOfCommRing R.obj)).hom.app W)
        (x ⊗ₜ (1 : R.obj.obj W)) = x
      show (ρ_ (ModuleCat.of ↑(R.obj.obj W) ↑(A.val.obj W))).hom
        (x ⊗ₜ[↑(R.obj.obj W)] (1 : ↑(R.obj.obj W))) = x
      exact (ModuleCat.MonoidalCategory.rightUnitor_hom_apply
        (M := ModuleCat.of ↑(R.obj.obj W) ↑(A.val.obj W))
        x (1 : ↑(R.obj.obj W))).trans (one_smul _ x)
    have hmap_mu : (F0.map (ρ_ A).hom).app W
        ((Functor.LaxMonoidal.μ F0 A (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).app W
          (x ⊗ₜ (1 : R.obj.obj W))) = x := by
      have hcomp := congrArg (fun f => f.app W
        (x ⊗ₜ (1 : R.obj.obj W))) hru'
      simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at hcomp
      rw [hcomp]
      exact hright
    have hinj : Function.Injective ((F0.map (ρ_ A).hom).app W) := by
      change Function.Injective ((ρ_ A).hom.val.app W)
      exact (ConcreteCategory.bijective_of_isIso
        ((SheafOfModules.evaluation (ringCatSheaf R) W).map (ρ_ A).hom)).injective
    exact hinj (by rw [hmap_inv, hmap_mu])
  have hfin : ((A ◁ b).val.app W)
        ((Functor.LaxMonoidal.μ F0 A (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).app W
          (x ⊗ₜ (1 : R.obj.obj W))) =
      (Functor.LaxMonoidal.μ F0 A B).app W (x ⊗ₜ y) := by
    have hnat := Functor.LaxMonoidal.μ_natural_right F0 A b
    have happ := congrArg (fun f => f.app W
      (x ⊗ₜ (1 : R.obj.obj W))) hnat
    simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at happ
    have hwhisk : ((F0.obj A ◁ F0.map b).app W)
        (x ⊗ₜ (1 : R.obj.obj W)) = x ⊗ₜ y := by
      let M0 : PresheafOfModulesOfCommRing R.obj := A.val
      change ((M0 ◁ F0.map b).app W) (x ⊗ₜ (1 : R.obj.obj W)) = x ⊗ₜ y
      erw [Stacks.PresheafOfModules.whiskerLeft_app_tmul (R₀ := R.obj) (M := M0)
        (g := F0.map b) (X := W) (m := x) (y := (1 : R.obj.obj W))]
      rfl
    rw [hwhisk] at happ
    exact happ.symm
  calc ((ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).inv ≫ (a ⊗ₘ b)).val.app W
        (1 : R.obj.obj W)
      = ((A ◁ b).val.app W) ((ρ_ A).inv.val.app W x) := hval1
    _ = ((A ◁ b).val.app W)
        ((Functor.LaxMonoidal.μ F0 A (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).app W
          (x ⊗ₜ (1 : R.obj.obj W))) := by rw [hunit]
    _ = (Functor.LaxMonoidal.μ F0 A B).app W (x ⊗ₜ y) := hfin

/-- Evaluating the slice pairing on the canonical pure tensor of sections agrees with
evaluating the original pairing on the pure tensor of sections on the base. -/
theorem overPairing_apply
    (R : Sheaf J CommRingCat.{u})
    (E' E : SheafOfModules.{u} (ringCatSheaf R))
    (P : E' ⊗ E ⟶ 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
    (X : C) (W : Over X)
    (a : 𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over X)) ⟶ E'.over X)
    (b : 𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over X)) ⟶ E.over X) :
    ((ρ_ (𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over X)))).inv ≫
        (a ⊗ₘ b) ≫ overPairing (R := R) P X).val.app (op W)
        (1 : (R.over X).obj.obj (op W)) =
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) E' E) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map P).app (op W.left)
        (a.val.app (op W) (1 : (R.over X).obj.obj (op W)) ⊗ₜ
          b.val.app (op W) (1 : (R.over X).obj.obj (op W))) := by
  classical
  let F := SheafOfModules.overFunctor (ringCatSheaf R) X
  letI : (F).Monoidal := SheafOfModules.overFunctorMonoidal (R := R) X
  letI : MonoidalCategory (SheafOfModules.{u} (ringCatSheaf (R.over X))) :=
    TauCeti.SheafOfModules.monoidalCategory (R.over X)
  letI : MonoidalCategory (PresheafOfModules.{u} ((ringCatSheaf R).over X).obj) :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf (R.over X)
  letI : (PresheafOfModules.pushforward (F := Over.forget X)
      (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget X)
        (TauCeti.SheafOfModules.ringCatSheaf R)).inv).Monoidal :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesObjFunctorOppositeRingCatIsSheafRingCatSheafOverOverObjSheafSheafPushforwardContinuousForgetPushforwardInvPushforwardRingIso
      R X
  letI : (PresheafOfModules.sheafification
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal R
  letI : (PresheafOfModules.sheafification
      (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf R).over X).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal (R.over X)
  have hOverUnitInv : (SheafOfModules.overUnitIso (R := R) X).inv = 𝟙 _ := by
    have hεR : Functor.LaxMonoidal.ε
          (PresheafOfModules.pushforward (F := Over.forget X)
            (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget X)
              (TauCeti.SheafOfModules.ringCatSheaf R)).inv) =
        𝟙 (𝟙_ (PresheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf R).over X).obj)) := by
      ext W
      rfl
    refine Eq.trans (SheafOfModules.overUnitIso_inv_eq X) ?_
    erw [Functor.LaxMonoidal.comp_ε]
    erw [TauCeti.SheafOfModules.sheafification_η R]
    erw [TauCeti.SheafOfModules.sheafificationUnitIso_hom R]
    erw [TauCeti.SheafOfModules.pushforwardSheafificationIso_inv_comp_map_counit
      (Over.forget X) (TauCeti.SheafOfModules.ringCatSheaf R)
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))]
    erw [hεR]
    erw [CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    have hεη :
        Functor.LaxMonoidal.ε
            (PresheafOfModules.sheafification
              (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf R).over X).obj)) ≫
          Functor.OplaxMonoidal.η
            (PresheafOfModules.sheafification
              (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf R).over X).obj)) =
        𝟙 _ :=
      Functor.Monoidal.ε_η _
    erw [TauCeti.SheafOfModules.sheafification_η (R.over X),
      TauCeti.SheafOfModules.sheafificationUnitIso_hom (R.over X)] at hεη
    exact hεη
  have hhom : (SheafOfModules.overUnitIso (R := R) X).hom = 𝟙 _ :=
    (Category.comp_id _).symm.trans (by
      rw [← hOverUnitInv]
      exact Iso.hom_inv_id _)
  -- rewrite LHS via unitTensorHom_val_app
  rw [← Category.assoc]
  have hμ : ((ρ_ (𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over X)))).inv ≫
      (a ⊗ₘ b)).val.app (op W) (1 : (R.over X).obj.obj (op W)) =
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf (R.over X)))
        (E'.over X) (E.over X)).app (op W)
        (a.val.app (op W) (1 : (R.over X).obj.obj (op W)) ⊗ₜ b.val.app (op W) (1 : (R.over X).obj.obj (op W))) :=
    unitTensorHom_val_app (R := R.over X) (A := E'.over X) (B := E.over X) a b (op W)
  change (overPairing (R := R) P X).val.app (op W)
      (((ρ_ (𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over X)))).inv ≫
        (a ⊗ₘ b)).val.app (op W) (1 : (R.over X).obj.obj (op W))) = _
  rw [hμ]
  let xa := a.val.app (op W) (1 : (R.over X).obj.obj (op W))
  let ya := b.val.app (op W) (1 : (R.over X).obj.obj (op W))
  have hμov := SheafOfModules.overFunctor_μ_app_tmul (R := R) (X := X) E' E (op W) xa ya
  have hOverPairMap :
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf (R.over X)))
          (E'.over X) (E.over X) ≫
        (SheafOfModules.forget (ringCatSheaf (R.over X))).map
          (overPairing (R := R) P X)).app (op W)) (xa ⊗ₜ ya) =
      P.val.app (op W.left)
        ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) E' E).app (op W.left)
          (xa ⊗ₜ ya)) := by
    rw [overPairing_def (R := R) P X]
    have hhom_map :
        (SheafOfModules.forget (ringCatSheaf (R.over X))).map
          (SheafOfModules.overUnitIso (R := R) X).hom = 𝟙 _ := by
      rw [hhom]
      exact CategoryTheory.Functor.map_id _ _
    have hμ_map :
        (SheafOfModules.forget (ringCatSheaf (R.over X))).map
          ((E'.overTensorIso E X).inv) =
        (SheafOfModules.forget (ringCatSheaf (R.over X))).map
          (Functor.LaxMonoidal.μ (SheafOfModules.overFunctor (ringCatSheaf R) X) E' E) := by
      rw [SheafOfModules.overTensorIso_inv]
    rw [Functor.map_comp, Functor.map_comp, hμ_map, hhom_map, Category.comp_id]
    simp only [Category.assoc]
    simp only [SheafOfModules.forget_map, PresheafOfModules.comp_app,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    erw [hμov]
    rfl
  change ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf (R.over X)))
      (E'.over X) (E.over X) ≫
      (SheafOfModules.forget (ringCatSheaf (R.over X))).map
        (overPairing (R := R) P X)).app (op W)) (xa ⊗ₜ ya) = _
  exact hOverPairMap

/-- Maps from the unit sheaf of modules are determined by their value at a terminal object. -/
theorem unitMap_eq_of_isTerminal
    (R : Sheaf J CommRingCat.{u})
    {X0 : C} (hX0 : Limits.IsTerminal X0)
    {M : SheafOfModules.{u} (ringCatSheaf R)}
    (f g : 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)) ⟶ M)
    (h : f.val.app (op X0) (1 : (ringCatSheaf R).obj.obj (op X0)) =
         g.val.app (op X0) (1 : (ringCatSheaf R).obj.obj (op X0))) :
    f = g := by
  have hval : (M.unitHomEquiv f).val (op X0) = (M.unitHomEquiv g).val (op X0) := by
    rw [SheafOfModules.unitHomEquiv_apply_coe, SheafOfModules.unitHomEquiv_apply_coe]
    exact h
  have hs : M.unitHomEquiv f = M.unitHomEquiv g := by
    refine PresheafOfModules.sections_ext _ _ fun Y => ?_
    have hf := PresheafOfModules.sections_property (M := M.val)
      (M.unitHomEquiv f) (hX0.from Y.unop).op
    have hg := PresheafOfModules.sections_property (M := M.val)
      (M.unitHomEquiv g) (hX0.from Y.unop).op
    have hval' : (M.unitHomEquiv f).val (op X0) = (M.unitHomEquiv g).val (op X0) := hval
    rw [← hf, ← hg, hval']
  exact M.unitHomEquiv.injective hs

end HodgeAtoms.Stack
