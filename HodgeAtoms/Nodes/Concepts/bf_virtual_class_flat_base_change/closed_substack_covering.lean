module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_class_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.flat_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class.derived

public section

universe t

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S F)
  {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
  (hJ : J = (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
  [HasSheafify J AddCommGrpCat.{1}]
  [∀ U, HasWeakSheafify (J.over U) (Type 1)] [∀ U, (J.over U).WEqualsLocallyBijective (Type 1)]
  [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{1})]
  {E : StackInGroupoids.{0}} (D : ClosedSubstack E)
  (P : DerivedCategory (Sheaf J AddCommGrpCat.{1}))
  {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat} (hN : IsPicardStackOf P Pic)
  (M : E.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck) [M.Full]
  (hM : M ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
    Pseudofunctor.CoGrothendieck.forget E.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "H1" => ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj

include site hJ hM in
/-- Let the total category of `E` map fully to that of a Picard stack over the big flat site. The classes of the points of
a closed substack of `E` are stable under restriction. -/
theorem ClosedSubstack.exists_pointClass_restrict {W' W : AsSmall.{1} F.CoGrothendieck} (g : W' ⟶ W) (l : (H1).obj (op W))
    (h : ∃ y : E.toSchPseudofunctor.CoGrothendieck, D.objects.prop ⟨op y.base⟩ y.fiber ∧ ∃ ρ : (M.obj y).base ≅ W,
      picardPointClass P hN (M.obj y) = (H1).map ρ.hom.op l) :
    ∃ y : E.toSchPseudofunctor.CoGrothendieck, D.objects.prop ⟨op y.base⟩ y.fiber ∧ ∃ ρ : (M.obj y).base ≅ W',
      picardPointClass P hN (M.obj y) = (H1).map ρ.hom.op ((H1).map g.op l) := by
  have comp : ∀ {a b c : (AsSmall.{1} F.CoGrothendieck)} (α : a ⟶ b) (β : b ⟶ c) (s : (H1).obj (op c)),
      (H1).map (α ≫ β).op s = (H1).map α.op ((H1).map β.op s) := fun α β s =>
    ConcreteCategory.congr_hom ((H1).map_comp β.op α.op) s
  obtain ⟨y, hy, ρ, e⟩ := h
  obtain ⟨y', ρ', e'⟩ := pointClass_map P hN M hM g l ⟨y, ρ, e⟩
  refine ⟨y', ?_, ρ', e'⟩
  refine D.prop_of_derivedPicardStackClass_eq site hJ P ((isPicardStackOf_iff P Pic).mp hN) M hM y' y
    (ρ'.hom ≫ g ≫ ρ.inv) ?_ hy
  rw [← picardPointClass_eq P hN, ← picardPointClass_eq P hN, e', e, ← comp, ← comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

include site hJ hM in
/-- Let the total category of `E` map fully to that of a Picard stack over the big flat site, and let `a` be a point of `E`
whose image has the class of a section `l`. If after restriction to a covering of the site `l` is the class of the image of
a point of a closed substack, then `a` lies in this substack. -/
theorem ClosedSubstack.prop_of_covering {W : AsSmall.{1} F.CoGrothendieck} (l : (H1).obj (op W)) (U : Sieve W) (hU : U ∈ J W)
    (h : ∀ ⦃W' : AsSmall.{1} F.CoGrothendieck⦄ (g : W' ⟶ W), U g →
      ∃ y : E.toSchPseudofunctor.CoGrothendieck, D.objects.prop ⟨op y.base⟩ y.fiber ∧ ∃ ρ : (M.obj y).base ≅ W',
        picardPointClass P hN (M.obj y) = (H1).map ρ.hom.op ((H1).map g.op l))
    (a : E.toSchPseudofunctor.CoGrothendieck) (ρ : (M.obj a).base ≅ W)
    (ha : picardPointClass P hN (M.obj a) = (H1).map ρ.hom.op l) : D.objects.prop ⟨op a.base⟩ a.fiber := by
  have comp : ∀ {a b c : (AsSmall.{1} F.CoGrothendieck)} (α : a ⟶ b) (β : b ⟶ c) (s : (H1).obj (op c)),
      (H1).map (α ≫ β).op s = (H1).map α.op ((H1).map β.op s) := fun α β s =>
    ConcreteCategory.congr_hom ((H1).map_comp β.op α.op) s
  let Φ := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S
  obtain ⟨R, hR, hRU⟩ := flatSite_exists_fppf_sieve F site W U (hJ ▸ hU)
  let θ : a.base ⟶ Φ.obj W := hM.inv.app a ≫ Φ.map ρ.hom
  refine D.prop_of_fppf_sieve a.fiber (R.pullback θ) (Scheme.fppfTopology.pullback_stable θ hR) (fun T f hf => ?_)
  let a' : E.toSchPseudofunctor.CoGrothendieck := ⟨T, (E.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a.fiber⟩
  let m : a' ⟶ a := ⟨f, 𝟙 _⟩
  let g : (M.obj a').base ⟶ W := (M.map m).base ≫ ρ.hom
  have nat : Φ.map (M.map m).base ≫ hM.hom.app a = hM.hom.app a' ≫ f := hM.hom.naturality m
  have sq : ∀ {a b c d e : Scheme.{0}} (i : a ≅ b) (j : c ≅ d) (u : a ⟶ c) (v : b ⟶ d) (r : c ⟶ e),
      u ≫ j.hom = i.hom ≫ v → u ≫ r = i.hom ≫ v ≫ j.inv ≫ r := by
    intro a b c d e i j u v r h
    rw [← reassoc_of% h, j.hom_inv_id_assoc]
  have eg : Φ.map g = (hM.app a').hom ≫ f ≫ θ :=
    (Φ.map_comp _ _).trans (sq (hM.app a') (hM.app a) _ _ (Φ.map ρ.hom) nat)
  obtain ⟨y, hy, ρ', e'⟩ := h g (hRU g
    ((congrArg (fun q => R.arrows q) eg).mpr (R.downward_closed hf (hM.app a').hom)))
  refine D.prop_of_derivedPicardStackClass_eq site hJ P ((isPicardStackOf_iff P Pic).mp hN) M hM a' y ρ'.inv ?_ hy
  rw [← picardPointClass_eq P hN, ← picardPointClass_eq P hN, picardPointClass_of_hom P hN (M.map m), ha, e',
    ← comp, ← comp, Iso.inv_hom_id]
  exact (ConcreteCategory.congr_hom ((H1).map_id _) _).symm

end HodgeAtoms.Stack
