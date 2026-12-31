module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

public noncomputable section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack.CotangentLocal

universe u

/-- A square of continuous functors into slices with compatible ring maps
induces the restriction square on modules, evaluated by the site comparison. -/
theorem chartOver_pushforward {C D E : Type u} [SmallCategory C] [SmallCategory D]
    [SmallCategory E] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {I : GrothendieckTopology E} {U V : C} (g : V ⟶ U) (Z : D)
    (RX : Sheaf J RingCat.{u}) (RU : Sheaf K RingCat.{u}) (RV : Sheaf I RingCat.{u})
    (T : D ⥤ Over U) (S : E ⥤ Over V) (W : E ⥤ Over Z)
    [T.IsContinuous K (J.over U)] [S.IsContinuous I (J.over V)] [W.IsContinuous I (K.over Z)]
    (p : RU ⟶ (T.sheafPushforwardContinuous RingCat K (J.over U)).obj (RX.over U))
    (q : RV ⟶ (S.sheafPushforwardContinuous RingCat I (J.over V)).obj (RX.over V))
    (r : RV ⟶ (W.sheafPushforwardContinuous RingCat I (K.over Z)).obj (RU.over Z))
    (e : S ⋙ Over.map g ≅ W ⋙ Over.forget Z ⋙ T)
    (h : ∀ Q (x : RV.obj.obj (op Q)), RX.obj.map (e.hom.app Q).left.op
        (p.hom.app (op (W.obj Q).left) (r.hom.app (op Q) x)) = q.hom.app (op Q) x) :
    ∃ a : SheafOfModules.pushforward.{u} p ⋙ SheafOfModules.overFunctor RU Z ⋙
        SheafOfModules.pushforward r ≅ SheafOfModules.overMap RX g ⋙ SheafOfModules.pushforward q,
    ∀ M Q (x : M.val.obj (op ((W ⋙ Over.forget Z ⋙ T).obj Q))),
      ((a.hom.app M).val.app (op Q)) x = M.val.map (e.hom.app Q).op x := by
  let G := Over.forget Z ⋙ T
  let L := S ⋙ Over.map g
  let R := W ⋙ G
  let : G.IsContinuous (K.over Z) (J.over U) :=
    Functor.isContinuous_comp (Over.forget Z) T _ K _
  let : L.IsContinuous I (J.over U) := Functor.isContinuous_comp _ _ _ (J.over V) _
  let : R.IsContinuous I (J.over U) := Functor.isContinuous_comp W G I (K.over Z) _
  let p₀ : RU.over Z ⟶ (G.sheafPushforwardContinuous RingCat (K.over Z) (J.over U)).obj
      (RX.over U) := 𝟙 (RU.over Z) ≫ ((Over.forget Z).sheafPushforwardContinuous RingCat
        (K.over Z) K).map p
  let φ : RV ⟶ (R.sheafPushforwardContinuous RingCat I (J.over U)).obj (RX.over U) :=
    r ≫ (W.sheafPushforwardContinuous RingCat I (K.over Z)).map p₀
  let ψ : RV ⟶ (L.sheafPushforwardContinuous RingCat I (J.over U)).obj (RX.over U) :=
    q ≫ (S.sheafPushforwardContinuous RingCat I (J.over V)).map (Sheaf.pushforwardOverMapIso RX g).inv
  have he : φ ≫ (Functor.sheafPushforwardContinuousNatTrans e.hom RingCat I (J.over U)).app
      (RX.over U) = ψ := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext Q
    apply ConcreteCategory.hom_ext
    exact h Q.unop
  let i := SheafOfModules.pushforwardComp.{u} (F := Over.forget Z) (𝟙 (RU.over Z)) p
  let j := SheafOfModules.pushforwardComp.{u} r p₀
  let k := SheafOfModules.pushforwardComp.{u} q (Sheaf.pushforwardOverMapIso RX g).inv
  refine ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i _ ≪≫ j ≪≫
    SheafOfModules.pushforwardCongr₂.{u} φ e he ≪≫ k.symm, ?_⟩
  intro M Q x
  rfl

end HodgeAtoms.Stack.CotangentLocal
