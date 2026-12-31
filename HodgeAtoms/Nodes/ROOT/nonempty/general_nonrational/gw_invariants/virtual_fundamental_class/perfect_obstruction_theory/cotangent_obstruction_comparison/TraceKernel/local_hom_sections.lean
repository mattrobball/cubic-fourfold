module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_curry_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.evaluation_sections

public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Functor.LaxMonoidal

universe u

set_option backward.isDefEq.respectTransparency false

private theorem coevaluation_eq_curry {A : Type*} [Category* A] [MonoidalCategory A]
    (D Y : A) [ExactPairing D Y] [Closed Y] :
    curry ((ρ_ Y).hom ≫ 𝟙 Y) ≫ (TauCeti.ihomIsoTensorLeft D Y).hom.app Y = η_ D Y := by
  rw [← Iso.app_hom, ← Iso.eq_comp_inv]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.app_inv,
    TauCeti.whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev,
    ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id]

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}

private theorem ihomObjEquiv_add (M N : SheafOfModules.{u} (ringCatSheaf R)) (U : C)
    (s t : ((ihom M).obj N).val.obj (op U)) :
    M.ihomObjEquiv N U (s + t) = M.ihomObjEquiv N U s + M.ihomObjEquiv N U t := by
  apply SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  intro V
  ext m
  exact SheafOfModules.ihomObjEquiv_add_app M N U s t V.unop.hom m

private theorem ihomObjEquiv_identity (M : SheafOfModules.{u} (ringCatSheaf R)) (U : C) :
    M.ihomObjEquiv M U ((curry ((ρ_ M).hom ≫ 𝟙 M)).val.app (op U) (1 : R.obj.obj (op U))) =
      𝟙 (M.over U) := by
  apply SheafOfModules.Hom.ext
  apply PresheafOfModules.hom_ext
  intro V
  ext m
  exact traceKernel_chart_curry_restrict (𝟙 M) V.unop.hom m

/-- If `W` is a dual of `N`, then local maps from `N` to a module `M` are the
same as local sections of `W ⊗ M`. The identity corresponds to coevaluation,
and the correspondence is natural in `M`, compatible with restriction, and
inverse to contraction with sections of `N`. -/
theorem exists_localHom_sections
    (W N : SheafOfModules.{u} (ringCatSheaf R)) [ExactPairing W N] :
    ∃ v : ∀ (M : SheafOfModules.{u} (ringCatSheaf R)) (U : C),
        (N.over U ⟶ M.over U) ≃+ (W ⊗ M).val.obj (op U),
      (∀ U : C, v N U (𝟙 _) = (η_ W N).val.app (op U) (1 : R.obj.obj (op U))) ∧
      (∀ {M M' : SheafOfModules.{u} (ringCatSheaf R)} (g : M ⟶ M') (U : C)
        (s : N.over U ⟶ M.over U),
        (W ◁ g).val.app (op U) (v M U s) = v M' U (s ≫ g.over U)) ∧
      (∀ (M : SheafOfModules.{u} (ringCatSheaf R)) {U V : C} (r : V ⟶ U)
        (s : N.over U ⟶ M.over U) (t : N.over V ⟶ M.over V),
        (∀ {Z : C} (h : Z ⟶ V) (n : N.val.obj (op Z)),
          t.val.app (op (Over.mk h)) n = s.val.app (op (Over.mk (h ≫ r))) n) →
        (W ⊗ M).val.map r.op (v M U s) = v M V t) ∧
      (∀ (M : SheafOfModules.{u} (ringCatSheaf R)) (U : C) (s : N.over U ⟶ M.over U)
        (n : N.val.obj (op U)),
        ((α_ N W M).inv ≫ ε_ W N ▷ M ≫ (λ_ M).hom).val.app (op U)
          ((μ (SheafOfModules.forget (ringCatSheaf R)) N (W ⊗ M)).app (op U)
            (n ⊗ₜ[R.obj.obj (op U)] v M U s)) =
          s.val.app (op (Over.mk (𝟙 U))) n) := by
  let θ := TauCeti.ihomIsoTensorLeft W N
  let a (M : SheafOfModules.{u} (ringCatSheaf R)) (U : C) :
      ((ihom N).obj M).val.obj (op U) ≃+ (N.over U ⟶ M.over U) :=
    AddEquiv.mk' (N.ihomObjEquiv M U) (ihomObjEquiv_add N M U)
  let b (M : SheafOfModules.{u} (ringCatSheaf R)) (U : C) :
      ((ihom N).obj M).val.obj (op U) ≃+ (W ⊗ M).val.obj (op U) :=
    ((PresheafOfModules.evaluation _ (op U)).mapIso
      ((SheafOfModules.forget _).mapIso (θ.app M))).toLinearEquiv.toAddEquiv
  have hb (M : SheafOfModules.{u} (ringCatSheaf R)) (U : C) (x : ((ihom N).obj M).val.obj (op U)) :
      b M U x = (θ.hom.app M).val.app (op U) x := rfl
  have ha (M : SheafOfModules.{u} (ringCatSheaf R)) (U : C) (s : N.over U ⟶ M.over U) :
      N.ihomObjEquiv M U ((a M U).symm s) = s := (a M U).apply_symm_apply s
  refine ⟨fun M U => (a M U).symm.trans (b M U), ?_, ?_, ?_, ?_⟩
  · intro U
    have h : (a N U).symm (𝟙 _) =
        (curry ((ρ_ N).hom ≫ 𝟙 N)).val.app (op U) (1 : R.obj.obj (op U)) :=
      (AddEquiv.symm_apply_eq _).2 (ihomObjEquiv_identity N U).symm
    refine (congrArg (b N U) h).trans ?_
    exact congrArg (fun k : 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)) ⟶ W ⊗ N =>
      k.val.app (op U) (1 : R.obj.obj (op U))) (coevaluation_eq_curry W N)
  · intro M M' g U s
    have h : (a M' U).symm (s ≫ g.over U) =
        ((ihom N).map g).val.app (op U) ((a M U).symm s) := by
      refine (AddEquiv.symm_apply_eq _).2 (Eq.symm ?_)
      exact (SheafOfModules.ihomObjEquiv_ihom_map_app N M g U _).trans
        (congrArg (fun k => k ≫ g.over U) (ha M U s))
    refine Eq.trans ?_ (congrArg (b M' U) h).symm
    exact congrArg (fun k : (ihom N).obj M ⟶ W ⊗ M' => k.val.app (op U) ((a M U).symm s))
      (θ.hom.naturality g).symm
  · intro M U V r s t hst
    have h : (a M V).symm t = ((ihom N).obj M).val.map r.op ((a M U).symm s) := by
      refine (AddEquiv.symm_apply_eq _).2 ?_
      apply SheafOfModules.Hom.ext
      apply PresheafOfModules.hom_ext
      intro Z
      ext n
      refine (hst Z.unop.hom n).trans (Eq.symm ?_)
      refine (SheafOfModules.ihomObjEquiv_map_app N M ((a M U).symm s) r Z.unop.hom n).trans ?_
      exact congrArg (fun k : N.over U ⟶ M.over U =>
        k.val.app (op (Over.mk (Z.unop.hom ≫ r))) n) (ha M U s)
    refine Eq.trans ?_ (congrArg (b M V) h).symm
    exact (PresheafOfModules.naturality_apply (θ.hom.app M).val r.op ((a M U).symm s)).symm
  · intro M U s n
    have hs : (𝟙 N ⊗ₘ θ.inv.app M) ≫ (ihom.ev N).app M =
        ((α_ N W M).inv ≫ ε_ W N ▷ M ≫ (λ_ M).hom) ≫ 𝟙 M := by
      rw [id_tensorHom, Category.comp_id]
      exact TauCeti.whiskerLeft_ihomIsoTensorLeft_inv_app_comp_ev M
    have h := chartEvaluation_on_sections (𝟙 N) (θ.inv.app M) (𝟙 M) _ hs U n
      (b M U ((a M U).symm s))
    have hi : (θ.inv.app M).val.app (op U) (b M U ((a M U).symm s)) = (a M U).symm s :=
      (b M U).symm_apply_apply _
    rw [hi] at h
    exact h.symm.trans (congrArg (fun k : N.over U ⟶ M.over U =>
      k.val.app (op (Over.mk (𝟙 U))) n) (ha M U s))

end HodgeAtoms.Stack
