module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.mate_evaluation
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.open_subterminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.mate_open
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.reindex_point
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
/-- A mate along two normalized reindexings takes corresponding
sections of represented open tests to one another. -/
theorem markedNormalizedMateOpen
    [HasWeakSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    (G : D' ⥤ D) [G.IsContinuous K' K] [G.IsCocontinuous K' K]
    (H : C' ⥤ C) [H.IsContinuous J' J] [H.IsCocontinuous J' J]
    (p : G.op ⋙ S.obj ≅ S'.obj) (q : H.op ⋙ R.obj ≅ R'.obj)
    (i : g.geometric.L ≅ G.sheafPushforwardContinuous (Type (u+1)) K' K)
    (j : h.geometric.L ≅ H.sheafPushforwardContinuous (Type (u+1)) J' J) :
    let u : ringCatSheaf S' ⟶ (G.sheafPushforwardContinuous RingCat.{u+1} K' K).obj (ringCatSheaf S) :=
      ⟨Functor.whiskerRight p.inv (forget₂ CommRingCat RingCat.{u+1})⟩
    let v : ringCatSheaf R' ⟶ (H.sheafPushforwardContinuous RingCat.{u+1} J' J).obj (ringCatSheaf R) :=
      ⟨Functor.whiskerRight q.inv (forget₂ CommRingCat RingCat.{u+1})⟩
    let L := SheafOfModules.pushforward.{u+1} u
    let D₀ := SheafOfModules.pushforward.{u+1} v
    let U₀ := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u+1})
    let W₀ := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u+1})
    ∀ (β : modulePullback S S' g ≅ L) (γ : modulePullback R R' h ≅ D₀),
      (∀ V z, g.structureMap.hom.app V z =
        p.hom.app V ((i.hom.app ((sheafCompose K (forget CommRingCat.{u+1})).obj S)).hom.app V z)) →
      (∀ V z, h.structureMap.hom.app V z =
        q.hom.app V ((j.hom.app ((sheafCompose J (forget CommRingCat.{u+1})).obj R)).hom.app V z)) →
      (∀ M, HEq (modulePullbackMateOnTypes g M (L.obj M) (β.hom.app M))
        (g.geometric.adj.homEquiv (U₀.obj M) _ (i.hom.app (U₀.obj M)))) →
      (∀ M, HEq (modulePullbackMateOnTypes h M (D₀.obj M) (γ.hom.app M))
        (h.geometric.adj.homEquiv (W₀.obj M) _ (j.hom.app (W₀.obj M)))) →
    ∀ (M : SheafOfModules.{u+1} (ringCatSheaf S))
      (N : SheafOfModules.{u+1} (ringCatSheaf S')) (b : L.obj M ⟶ N),
    let T := (moduleDirectImage f).obj M
    let a := (modulePullbackCompIso f g).inv.app T ≫ (modulePullbackTwoIso e).hom.app T ≫
      (modulePullbackCompIso h f').hom.app T
    let ε := (modulePullbackDirectImageAdjunction R S f).counit.app M
    let ε' := (modulePullbackDirectImageAdjunction R' S' f').counit.app N
    ∀ (c : (modulePullback R R' h).obj T ⟶ (moduleDirectImage f').obj N),
      a ≫ (modulePullback R' S' f').map c ≫ ε' = (modulePullback S S' g).map ε ≫ β.hom.app M ≫ b →
      ∀ {A : Type*} [Category* A] {U : A} (P : D ⥤ Over U) [P.Faithful]
        {V : C} {W : D} {Y : C'} {Z : D'} [Mono (P.obj W).hom]
        (k : G.obj Z ⟶ W) (l : H.obj Y ⟶ V)
        (r : f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V)) ≅
          (presheafToSheaf K (Type (u+1))).obj (yoneda.obj W))
        (s : f'.geometric.L.obj ((presheafToSheaf J' (Type (u+1))).obj (yoneda.obj Y)) ≅
          (presheafToSheaf K' (Type (u+1))).obj (yoneda.obj Z))
        (x : T.val.obj (op V)) (y : ((moduleDirectImage f').obj N).val.obj (op Y)),
        b.val.app (op Z) (M.val.map k.op (chartFlatModuleSection R S f V W r M x)) =
          chartFlatModuleSection R' S' f' Y Z s N y →
        (γ.inv.app T ≫ c).val.app (op Y) (T.val.map l.op x) = y := by
  intro u v L D₀ U₀ W₀ β γ hp hq hβ hγ M N b T a ε ε' c hc A _ U P _ V W Y Z _ k l r s x y hxy
  obtain ⟨p₁, _, hp₁⟩ := markedReindexPoint S S' G p g i β hp (by
    rintro adj rfl X
    have hh := hβ X
    rw [modulePullbackMateOnTypes_apply] at hh
    exact hh) Z
  obtain ⟨q₁, _, hq₁⟩ := markedReindexPoint R R' H q h j γ hq (by
    rintro adj rfl X
    have hh := hγ X
    rw [modulePullbackMateOnTypes_apply] at hh
    exact hh) Y
  exact markedMateOpen f f' h g e G H u v M N (β.app M) b (γ.app T) c hc P k l r s
    p₁ q₁ (hp₁ M) (hq₁ T) x y hxy

end HodgeAtoms.Stack
