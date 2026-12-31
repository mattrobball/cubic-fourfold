module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward

public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Functor.LaxMonoidal
universe u

/-- Read a comparison of evaluation pairings on a pure tensor of sections. -/
theorem chartEvaluation_on_sections
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}
    {A B D M N : SheafOfModules.{u} (ringCatSheaf R)}
    (e : A ⟶ M) (c : B ⟶ (ihom M).obj N) (j : D ⟶ N) (f : A ⊗ B ⟶ D)
    (h : (e ⊗ₘ c) ≫ (ihom.ev M).app N = f ≫ j)
    (U : C) (x : A.val.obj (op U)) (z : B.val.obj (op U)) :
    (M.ihomObjEquiv N U (c.val.app (op U) z)).val.app (op (Over.mk (𝟙 U)))
      (e.val.app (op U) x) =
    j.val.app (op U) (f.val.app (op U)
      ((μ (SheafOfModules.forget (ringCatSheaf R)) A B).app (op U)
        (x ⊗ₜ[R.obj.obj (op U)] z))) := by
  let F := SheafOfModules.forget (ringCatSheaf R)
  have t := μ_natural F e c
  have v := congrArg (fun k => k.app (op U) (x ⊗ₜ[R.obj.obj (op U)] z)) t
  rw [← SheafOfModules.ihom_ev_app_tmul]
  exact (congrArg (((ihom.ev M).app N).val.app (op U)) v).trans <|
    congrArg (fun k => k.val.app (op U) ((μ F A B).app (op U)
      (x ⊗ₜ[R.obj.obj (op U)] z))) h

/-- Evaluate a comparison after restriction along a continuous functor
by forming the pure tensor on the original site. -/
theorem chartEvaluation_pushforward
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {F : C ⥤ D} [F.IsContinuous J K]
    {S : Sheaf J CommRingCat.{u}} {R : Sheaf K CommRingCat.{u}}
    (φ : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj (ringCatSheaf R))
    {A B E : SheafOfModules.{u} (ringCatSheaf R)}
    {M N : SheafOfModules.{u} (ringCatSheaf S)}
    (f : A ⊗ B ⟶ E) :
    let G := SheafOfModules.pushforward φ
    letI : G.LaxMonoidal := SheafOfModules.pushforwardLaxMonoidal (R := R) (S := S) φ
    ∀ (e : G.obj A ⟶ M) (c : G.obj B ⟶ (ihom M).obj N) (j : G.obj E ⟶ N),
    (e ⊗ₘ c) ≫ (ihom.ev M).app N = (μ G A B ≫ G.map f) ≫ j →
    ∀ (U : C) (x : A.val.obj (F.op.obj (op U))) (z : B.val.obj (F.op.obj (op U))),
    (M.ihomObjEquiv N U (c.val.app (op U) z)).val.app (op (Over.mk (𝟙 U)))
      (e.val.app (op U) x) =
    j.val.app (op U) (f.val.app (F.op.obj (op U))
      ((μ (SheafOfModules.forget (ringCatSheaf R)) A B).app (F.op.obj (op U))
        (x ⊗ₜ[R.obj.obj (F.op.obj (op U))] z))) := by
  intro G e c j h U x z
  refine (chartEvaluation_on_sections e c j _ h U x z).trans ?_
  exact congrArg (fun t => j.val.app (op U) (f.val.app (F.op.obj (op U)) t))
    (SheafOfModules.pushforward_μ_app_tmul (R := R) (S := S) φ A B (op U) x z)

end HodgeAtoms.Stack
