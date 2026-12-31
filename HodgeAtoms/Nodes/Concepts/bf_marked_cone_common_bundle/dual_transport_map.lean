module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_point_transport
public section
open CategoryTheory CategoryTheory.Sheaf Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false in
/-- Matching evaluations identify the dual sections on the nose under the
chosen identification of the realized modules. -/
theorem markedDualTransportMap
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    (R : Sheaf J CommRingCat.{u+1}) (S : Sheaf K CommRingCat.{u+1})
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (a : F.op ⋙ R.obj ≅ S.obj)
    (φ : RingedToposMorphism R S)
    (e : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type (u+1)) K J) :
    let t : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{u+1} K J).obj (ringCatSheaf R) :=
      ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{u+1})⟩
    let N := SheafOfModules.pushforward.{u+1} t
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    ∀ (Φ : modulePullback R S φ ≅ N),
      (∀ V z, φ.structureMap.hom.app V z =
        a.hom.app V ((e.hom.app ((sheafCompose J (forget CommRingCat.{u+1})).obj R)).hom.app V z)) →
      (∀ (adj : modulePullback R S φ ⊣ moduleDirectImage φ),
      adj = modulePullbackDirectImageAdjunction R S φ → ∀ M,
      HEq (U.map (adj.homEquiv M (N.obj M)
        (Φ.hom.app M)) ≫ (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app (N.obj M))
        (φ.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M)))) →
      letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
      ∀ (M : SheafOfModules.{u+1} (ringCatSheaf R))
        (B : SheafOfModules.{u+1} (ringCatSheaf S)) (q : N.obj M ≅ B) (V : D)
        (x : (SheafOfModules.dual M).val.obj (op (F.obj V)))
        (y : (SheafOfModules.dual B).val.obj (op V)),
        (∀ (W : D) (f : W ⟶ V) (s : M.val.obj (op (F.obj W))),
          a.inv.app (op W) (evaluateSheafDualSection S B W (q.hom.val.app (op W) s)
            ((SheafOfModules.dual B).val.map f.op y)) =
          evaluateSheafDualSection R M (F.obj W) s ((SheafOfModules.dual M).val.map (F.map f).op x)) →
        let m := monoidalInternalDualComparison (modulePullback R S φ) M ≫
          (pre (Φ.app M ≪≫ q).inv).app (𝟙_ _)
        (Φ.inv.app (SheafOfModules.dual M) ≫ m).val.app (op V) x = y := by
  intro t N U Φ ha hΦ M B q V x y h m
  let : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  have compApp : ∀ {X Y Z : SheafOfModules.{u+1} (ringCatSheaf S)} (f : X ⟶ Y) (g : Y ⟶ Z)
      (z : X.val.obj (op V)), (f ≫ g).val.app (op V) z = g.val.app (op V) (f.val.app (op V) z) := by
    intro X Y Z f g z
    rw [SheafOfModules.comp_val, PresheafOfModules.comp_app]
    rfl
  have hp : (Φ.inv.app (SheafOfModules.dual M) ≫
        monoidalInternalDualComparison (modulePullback R S φ) M ≫
        (pre (Φ.inv.app M)).app (𝟙_ _)).val.app (op V) x =
      ((pre q.hom).app (𝟙_ _)).val.app (op V) y :=
    markedDualPointTransport R S F a φ e Φ ha hΦ M B q V x y h
  have h2 := congrArg (fun z => ((pre q.inv).app (𝟙_ _)).val.app (op V) z) hp
  have hmR : ((pre q.hom).app (𝟙_ _)) ≫ ((pre q.inv).app (𝟙_ _)) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, q.inv_hom_id,
      MonoidalClosed.pre_id]
    rfl
  have hR : ((pre q.inv).app (𝟙_ _)).val.app (op V)
      (((pre q.hom).app (𝟙_ _)).val.app (op V) y) = y := by
    have hy := congrArg (fun t => t.val.app (op V) y) hmR
    rw [compApp, SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply] at hy
    exact hy
  have hmL : (Φ.inv.app (SheafOfModules.dual M) ≫
        monoidalInternalDualComparison (modulePullback R S φ) M ≫
        (pre (Φ.inv.app M)).app (𝟙_ _)) ≫ ((pre q.inv).app (𝟙_ _)) =
      Φ.inv.app (SheafOfModules.dual M) ≫
        (monoidalInternalDualComparison (modulePullback R S φ) M ≫
          (pre (Φ.app M ≪≫ q).inv).app (𝟙_ _)) := by
    rw [Iso.trans_inv]
    simp only [Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.app_inv]
  show (Φ.inv.app (SheafOfModules.dual M) ≫
      (monoidalInternalDualComparison (modulePullback R S φ) M ≫
        (pre (Φ.app M ≪≫ q).inv).app (𝟙_ _))).val.app (op V) x = y
  rw [← hmL, compApp]
  exact h2.trans hR

end HodgeAtoms.Stack
