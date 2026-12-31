module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.site_match
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_cotangent_ambient_transport
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.quotient_site_value
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class.derived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

/-!
# Classes of points of a closed substack are local

Let the total category of a stack be equivalent to that of a derived Picard stack. A section of the
first homology is the class of a point of a closed substack if and only if it is the class of some
point and is, on a flat cover, a restriction of classes of points of the closed substack.
-/

public section

set_option autoImplicit false

universe w t

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A property of objects which is local for a topology on the base and is inherited along equal
classes holds for an object whose class is locally the restriction of classes of objects with the
property. -/
theorem prop_of_local_class {B X N D : Type*} [Category* B] [Category* X] [Category* N]
    [Category* D] {rX : X ⥤ B} {rN : N ⥤ B} {q : D ⥤ B} {pt : X ⥤ D} [pt.IsEquivalence]
    {n : N ⥤ D} (κ : pt ⋙ q ≅ rX) (ν : n ⋙ q ≅ rN) (J : GrothendieckTopology B)
    (G : Dᵒᵖ ⥤ AddCommGrpCat.{w}) (cl : ∀ a, G.obj (op (n.obj a)))
    (hcl : ∀ {a b : N} (m : a ⟶ b), cl a = G.map (n.map m).op (cl b)) (P : N → Prop)
    (hsieve : ∀ (a : N) (V : Sieve (rN.obj a)), V ∈ J (rN.obj a) →
      (∀ (b : N) (m : b ⟶ a), V (rN.map m) → P b) → P a)
    (hclass : ∀ (a b : N) (ρ : n.obj a ⟶ n.obj b), cl a = G.map ρ.op (cl b) → P b → P a)
    {x : X} {s : G.obj (op (pt.obj x))} {U : Sieve (rX.obj x)} (hU : U ∈ J (rX.obj x))
    (hloc : ∀ (y : X) (f : y ⟶ x), U (rX.map f) →
      ∃ (z : X) (g : y ⟶ z) (s' : G.obj (op (pt.obj z))),
        (∃ (b : N) (ρ : n.obj b ≅ pt.obj z), P b ∧ cl b = G.map ρ.hom.op s') ∧
        G.map (pt.map g).op s' = G.map (pt.map f).op s)
    {a : N} (ρ : n.obj a ≅ pt.obj x) (ha : cl a = G.map ρ.hom.op s) : P a := by
  let ψ : rN.obj a ⟶ rX.obj x := ν.inv.app a ≫ q.map ρ.hom ≫ κ.hom.app x
  refine hsieve a (U.pullback ψ) (J.pullback_stable _ hU) fun b m hm => ?_
  let y := pt.objPreimage (n.obj b)
  let j : pt.obj y ≅ n.obj b := pt.objObjPreimageIso (n.obj b)
  let f : y ⟶ x := pt.preimage (j.hom ≫ n.map m ≫ ρ.hom)
  have hf : pt.map f = j.hom ≫ n.map m ≫ ρ.hom := pt.map_preimage _
  have h₁ : q.map (pt.map f) ≫ κ.hom.app x = κ.hom.app y ≫ rX.map f := κ.hom.naturality f
  have h₂ : q.map (n.map m) ≫ ν.hom.app a = ν.hom.app b ≫ rN.map m := ν.hom.naturality m
  have hν : ν.hom.app a ≫ ν.inv.app a = 𝟙 _ := ν.hom_inv_id_app a
  have h₂' : q.map (n.map m) = ν.hom.app b ≫ rN.map m ≫ ν.inv.app a := by
    rw [← Category.assoc, ← h₂, Category.assoc, hν]
    exact (Category.comp_id _).symm
  have hb : rX.map f = (κ.inv.app y ≫ q.map j.hom ≫ ν.hom.app b) ≫ rN.map m ≫ ψ := by
    rw [← cancel_epi (κ.hom.app y), ← h₁, hf, q.map_comp, q.map_comp, h₂']
    simp [ψ]
  have hUf : U (rX.map f) := by
    rw [hb]
    exact U.downward_closed hm _
  obtain ⟨z, g, s', ⟨c, σ, hc, hσ⟩, hs⟩ := hloc y f hUf
  refine hclass b c (j.inv ≫ pt.map g ≫ σ.inv) ?_ hc
  have e₁ : G.map (j.inv ≫ pt.map g ≫ σ.inv).op (cl c) = G.map j.inv.op (G.map (pt.map g).op s') := by
    refine (congrArg (G.map _) hσ).trans ((abPresheaf_map_map G _ _ s').trans
      (Eq.trans ?_ (abPresheaf_map_map G _ _ s').symm))
    refine congrArg (fun r : n.obj b ⟶ pt.obj z => G.map r.op s') ?_
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have e₂ : cl b = G.map j.inv.op (G.map (pt.map f).op s) := by
    refine (hcl m).trans ((congrArg (G.map _) ha).trans ((abPresheaf_map_map G _ _ s).trans
      (Eq.trans ?_ (abPresheaf_map_map G _ _ s).symm)))
    refine congrArg (fun r : n.obj b ⟶ pt.obj x => G.map r.op s) ?_
    rw [hf, Iso.inv_hom_id_assoc]
  exact e₂.trans ((congrArg (G.map j.inv.op) hs.symm).trans e₁.symm)

/-- A strong transformation can be moved along equalities of its source and target. -/
theorem heq_strongTrans_of_eq {C : Type*} [Category* C]
    {a b a' b' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (h : a = a') (h' : b = b')
    (f : a' ⟶ b') : ∃ g : a ⟶ b, HEq g f := by
  subst h h'
  exact ⟨f, HEq.rfl⟩

/-- A section of the first homology of an object of the derived category is the class of a point of
its derived Picard stack if and only if its image under an isomorphism is the class of a point of the
derived Picard stack of the target. -/
theorem exists_picardPointClass_iff_of_derivedIso {C : Type*} [Category* C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{w}]
    [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {P P' : DerivedCategory (Sheaf J AddCommGrpCat.{w})} (ψ : P ≅ P')
    {Pic Pic' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hPic : IsPicardStackOf P Pic) (hPic' : IsPicardStackOf P' Pic') {U : C}
    (s : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.obj (op U)) :
    (∃ z : Pic.CoGrothendieck, ∃ ρ : z.base ≅ U, picardPointClass P hPic z =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P).obj.map ρ.hom.op s) ↔
    ∃ z : Pic'.CoGrothendieck, ∃ ρ : z.base ≅ U, picardPointClass P' hPic' z =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P').obj.map ρ.hom.op
          (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map ψ.hom).hom.app
            (op U) s) := by
  have hex := derivedPicard_assignment J
  dsimp only at hex
  obtain ⟨maps, hex⟩ := hex
  obtain ⟨chain, hA⟩ := hex
  have key := fun α hα α' hα' =>
    exists_picardPointClass_map_iso_iff hA ψ hPic hPic' α hα α' hα' s
  have k₁ := congrArg (fun q => q.1.diagram) (hA.1 (DerivedCategory.Q.objPreimage P))
  have k₂ := congrArg (fun q => q.1.diagram) (hA.1 (DerivedCategory.Q.objPreimage P'))
  dsimp only at k₁ k₂
  have g₁ := (isPicardStackOf_iff P Pic).1 hPic
  have g₂ := (isPicardStackOf_iff P' Pic').1 hPic'
  have e := by with_reducible exact g₁.trans k₁.symm
  have e' := by with_reducible exact g₂.trans k₂.symm
  obtain ⟨α, hα⟩ := heq_strongTrans_of_eq e e'
    (maps ((DerivedCategory.Q.objObjPreimageIso P).hom ≫ ψ.hom ≫
      (DerivedCategory.Q.objObjPreimageIso P').inv)).toStrongTrans
  obtain ⟨α', hα'⟩ := heq_strongTrans_of_eq e' e
    (maps ((DerivedCategory.Q.objObjPreimageIso P').hom ≫ ψ.inv ≫
      (DerivedCategory.Q.objObjPreimageIso P).inv)).toStrongTrans
  exact key α hα α' hα'

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S F)
  {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
  (hJ : J = (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
  [HasSheafify J AddCommGrpCat.{1}]
  [∀ U, HasWeakSheafify (J.over U) (Type 1)] [∀ U, (J.over U).WEqualsLocallyBijective (Type 1)]
  [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "pt(" g ")" => Pseudofunctor.CoGrothendieck.map g ⋙
  sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} F.CoGrothendieck)

include site hJ in
/-- Let the total category of a stack `N` be equivalent to that of a derived Picard stack of `P`, over
the points of `F`, and let `ι : C ⟶ N` be a closed immersion. Let `G` be a presheaf identified with the
first homology of `P`, and test points on a stack `X` equivalent to the extension of `F`. A section `s`
of `G` is the class of a point of `C` if and only if it is the class of a point of the Picard stack and
there is a flat covering sieve on which `s` is a restriction of classes of points of `C`. -/
theorem exists_closedPointClass_iff_local (P : DerivedCategory (Sheaf J AddCommGrpCat.{1}))
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat}
    (hPic : IsPicardStackOf P Pic) {X C N : StackInGroupoids.{0}}
    (g : X.toSchPseudofunctor ⟶ sliceExtension F)
    (hg : (Pseudofunctor.CoGrothendieck.map g).IsEquivalence)
    (ι : StackInGroupoids.Hom C N) (hι : IsClosedImmersion ι)
    (p : N.toSchPseudofunctor ⟶ sliceExtension F)
    (M : N.toSchPseudofunctor.CoGrothendieck ≌ Pic.CoGrothendieck)
    (hM : Nonempty (M.functor ⋙ Pseudofunctor.CoGrothendieck.forget Pic ⋙ AsSmall.down ≅
      Pseudofunctor.CoGrothendieck.map p ⋙ sliceExtensionTotalComparison F))
    {G : (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ AddCommGrpCat.{1}}
    (e : G ≅ ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj)
    (x : X.toSchPseudofunctor.CoGrothendieck) (s : G.obj (op ((pt(g)).obj x))) :
    let R := fun (x : X.toSchPseudofunctor.CoGrothendieck) (s : G.obj (op ((pt(g)).obj x))) =>
      ∃ (y : C.toSchPseudofunctor.CoGrothendieck)
        (ρ : (M.functor.obj ((Pseudofunctor.CoGrothendieck.map ι).obj y)).base ≅ (pt(g)).obj x),
        picardPointClass P hPic (M.functor.obj ((Pseudofunctor.CoGrothendieck.map ι).obj y)) =
          ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.hom.op
            (e.hom.app (op ((pt(g)).obj x)) s)
    R x s ↔ (∃ (z : Pic.CoGrothendieck) (ρ : z.base ≅ (pt(g)).obj x), picardPointClass P hPic z =
          ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.hom.op
            (e.hom.app (op ((pt(g)).obj x)) s)) ∧
      ∃ U : Sieve x.base, U ∈ Scheme.fppfTopology x.base ∧
        ∀ (y : X.toSchPseudofunctor.CoGrothendieck) (f : y ⟶ x), U f.base →
          ∃ (z : X.toSchPseudofunctor.CoGrothendieck) (h : y ⟶ z)
            (s' : G.obj (op ((pt(g)).obj z))), R z s' ∧
              G.map ((pt(g)).map h).op s' = G.map ((pt(g)).map f).op s := by
  intro R
  constructor
  · intro h
    obtain ⟨y, ρ, hy⟩ := h
    exact ⟨⟨_, ρ, hy⟩, ⊤, GrothendieckTopology.top_mem _ _, fun y' f _ => ⟨x, f, s, ⟨y, ρ, hy⟩, rfl⟩⟩
  · rintro ⟨⟨z, ρ, hz⟩, U, hU, hloc⟩
    obtain ⟨hM⟩ := hM
    let H := (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P
    obtain ⟨D, hD⟩ :=
      HodgeAtoms.IntrinsicConeDescent.closedSubstack_etale_descent_effectivity_saturated_image_closed_substack
        ι hι
    have hmem : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : N.toSchPseudofunctor.obj T),
        D.objects.prop T z ↔ (ι.app T).toFunctor.essImage z := fun T z =>
      (iff_of_eq (congrArg (fun P => P.prop T z) hD)).trans (saturatedImage_prop_iff ι T z)
    have : (pt(g)).IsEquivalence := pointsToBigFlat_isEquivalence F g hg
    let κ : pt(g) ⋙ AsSmall.down ⋙ totalProj F ≅
        Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor :=
      Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map g)
        (sliceExtensionTotalComparisonProjection F)
    let ν : (M.functor ⋙ Pseudofunctor.CoGrothendieck.forget Pic) ⋙ AsSmall.down ⋙ totalProj F ≅
        Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor :=
      Functor.isoWhiskerRight hM (totalProj F) ≪≫
        Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map p)
          (sliceExtensionTotalComparisonProjection F)
    let a := M.inverse.obj z
    let i : M.functor.obj a ≅ z := M.counitIso.app z
    let ib : (M.functor.obj a).base ≅ z.base := (Pseudofunctor.CoGrothendieck.forget Pic).mapIso i
    have ha : picardPointClass P hPic (M.functor.obj a) = H.obj.map (ib ≪≫ ρ).hom.op
        (e.hom.app (op ((pt(g)).obj x)) s) :=
      (picardPointClass_of_hom P hPic i.hom).trans ((congrArg (H.obj.map i.hom.base.op) hz).trans
        (abPresheaf_map_map H.obj _ _ _))
    have hnat : ∀ {y z : X.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ z)
        (s : G.obj (op ((pt(g)).obj z))), H.obj.map ((pt(g)).map f).op (e.hom.app _ s) =
          e.hom.app _ (G.map ((pt(g)).map f).op s) := fun f s =>
      (ConcreteCategory.congr_hom (e.hom.naturality ((pt(g)).map f).op) s).symm
    have hP : D.objects.prop ⟨op a.base⟩ a.fiber := by
      refine prop_of_local_class κ ν Scheme.fppfTopology H.obj
        (fun b => picardPointClass P hPic (M.functor.obj b))
        (fun m => picardPointClass_of_hom P hPic (M.functor.map m))
        (fun b => D.objects.prop ⟨op b.base⟩ b.fiber) ?_ ?_ hU ?_ (ib ≪≫ ρ) ha
      · intro b V hV h
        exact D.prop_of_fppf_sieve b.fiber V hV fun T' f hf =>
          h _ (Pseudofunctor.CoGrothendieck.cartesianLift b.fiber f) hf
      · intro b c σ h hc
        exact ClosedSubstack.prop_of_derivedPicardStackClass_eq site hJ D P
          ((isPicardStackOf_iff P Pic).1 hPic) M.functor ν b c σ
          ((picardPointClass_eq P hPic _).symm.trans (h.trans
            (congrArg (H.obj.map σ.op) (picardPointClass_eq P hPic _)))) hc
      · intro y f hf
        obtain ⟨z', h, s', ⟨c, σ, hc⟩, hs⟩ := hloc y f hf
        refine ⟨z', h, e.hom.app _ s', ⟨_, σ, ?_, hc⟩, ?_⟩
        · exact (hmem _ _).2 (Functor.obj_mem_essImage _ c.fiber)
        · exact (hnat h s').trans ((congrArg (e.hom.app _) hs).trans (hnat f s).symm)
    obtain ⟨c, ⟨j⟩⟩ := (hmem _ _).1 hP
    let c' : C.toSchPseudofunctor.CoGrothendieck := ⟨a.base, c⟩
    let k : (Pseudofunctor.CoGrothendieck.map ι).obj c' ≅ a :=
      (Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor a.base).mapIso j
    let kb := (Pseudofunctor.CoGrothendieck.forget Pic).mapIso (M.functor.mapIso k)
    refine ⟨c', kb ≪≫ ib ≪≫ ρ, ?_⟩
    exact (picardPointClass_of_hom P hPic (M.functor.map k.hom)).trans
      ((congrArg (H.obj.map (M.functor.map k.hom).base.op) ha).trans (abPresheaf_map_map H.obj _ _ _))

end HodgeAtoms.Stack
