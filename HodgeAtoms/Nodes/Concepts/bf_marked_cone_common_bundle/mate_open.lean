module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.mate_evaluation
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.open_subterminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

variable {C D C' D' : Type (u+1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  {R' : Sheaf J' CommRingCat.{u+1}} {S' : Sheaf K' CommRingCat.{u+1}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
open Opposite

set_option backward.isDefEq.respectTransparency false in
/-- In reindexed coordinates the mate takes corresponding chart sections
to one another whenever the flat comparison does so on the represented tests. -/
theorem markedMateOpen
    (G : D' ⥤ D) [G.IsContinuous K' K] (H : C' ⥤ C) [H.IsContinuous J' J]
    (u : ringCatSheaf S' ⟶ (G.sheafPushforwardContinuous RingCat.{u+1} K' K).obj (ringCatSheaf S))
    (v : ringCatSheaf R' ⟶ (H.sheafPushforwardContinuous RingCat.{u+1} J' J).obj (ringCatSheaf R))
    (M : SheafOfModules.{u+1} (ringCatSheaf S))
    (N : SheafOfModules.{u+1} (ringCatSheaf S'))
    (β : (modulePullback S S' g).obj M ≅ (SheafOfModules.pushforward u).obj M)
    (b : (SheafOfModules.pushforward u).obj M ⟶ N) :
    let T := (moduleDirectImage f).obj M
    let a := (modulePullbackCompIso f g).inv.app T ≫ (modulePullbackTwoIso e).hom.app T ≫
      (modulePullbackCompIso h f').hom.app T
    let ε := (modulePullbackDirectImageAdjunction R S f).counit.app M
    let ε' := (modulePullbackDirectImageAdjunction R' S' f').counit.app N
    ∀ (γ : (modulePullback R R' h).obj T ≅ (SheafOfModules.pushforward v).obj T)
      (c : (modulePullback R R' h).obj T ⟶ (moduleDirectImage f').obj N),
      a ≫ (modulePullback R' S' f').map c ≫ ε' = (modulePullback S S' g).map ε ≫ β.hom ≫ b →
      ∀ {A : Type*} [Category* A] {U : A} (P : D ⥤ Over U) [P.Faithful]
        {V : C} {W : D} {Y : C'} {Z : D'} [Mono (P.obj W).hom]
        (k : G.obj Z ⟶ W) (l : H.obj Y ⟶ V)
        (r : f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)) ≅
          (presheafToSheaf K (Type (u+1))).obj (yoneda.obj W))
        (s : f'.geometric.L.obj ((presheafToSheaf J' (Type (u+1))).obj (yoneda.obj Y)) ≅
          (presheafToSheaf K' (Type (u+1))).obj (yoneda.obj Z))
        (p : (g.geometric.L.obj ((presheafToSheaf K (Type (u+1))).obj (yoneda.obj (G.obj Z)))).obj.obj (op Z))
        (q : (h.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj (H.obj Y)))).obj.obj (op Y))
        (_hp : ∀ m, β.hom.val.app (op Z) (modulePullbackPointValue g M p m) = m)
        (_hq : ∀ n, γ.hom.val.app (op Y) (modulePullbackPointValue h T q n) = n)
        (x : T.val.obj (op V)) (y : ((moduleDirectImage f').obj N).val.obj (op Y)),
        b.val.app (op Z) (M.val.map k.op (chartFlatModuleSection R S f V W r M x)) =
          chartFlatModuleSection R' S' f' Y Z s N y →
        (γ.inv ≫ c).val.app (op Y) (T.val.map l.op x) = y := by
  intro T a ε ε' γ c hc A _ U P _ V W Y Z _ k l r s p q hp hq x y hx
  let q' := (h.geometric.L.map ((presheafToSheaf J (Type (u+1))).map (yoneda.map l))).hom.app (op Y) q
  have hh := markedOpenSubterminal f f' h g e P V W r Z
  have hb : (β.hom ≫ b).val.app (op Z) (modulePullbackPointValue g M p
      (M.val.map k.op (chartFlatModuleSection R S f V W r M x))) =
      chartFlatModuleSection R' S' f' Y Z s N y := by
    change b.val.app (op Z) (β.hom.val.app (op Z) _) = _
    rw [hp]
    exact hx
  have he := markedMateEvaluation f f' h g e M N (β.hom ≫ b) c hc k r s p q' hh x y hb
  have hq' := modulePullbackPointValue_map h T l q x
  rw [← hq'] at he
  change c.val.app (op Y) (γ.inv.val.app (op Y) _) = _
  have hi := ConcreteCategory.congr_hom (congrArg (fun m => (SheafOfModules.Hom.val m).app (op Y))
    γ.hom_inv_id) (modulePullbackPointValue h T q (T.val.map l.op x))
  change γ.inv.val.app (op Y) (γ.hom.val.app (op Y) _) = _ at hi
  rw [hq] at hi
  exact (congrArg (fun z => c.val.app (op Y) z) hi).trans he

end HodgeAtoms.Stack
