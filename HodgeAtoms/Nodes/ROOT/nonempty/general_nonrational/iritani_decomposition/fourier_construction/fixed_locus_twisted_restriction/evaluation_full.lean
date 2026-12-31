module
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_pair_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_base
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "D" => Spec (CommRingCat.of (DualNumber ℂ))
theorem seidelEvaluationFull (G : StackOver S) (hG : IsSeparatedDMFiniteType G)
    (Y : Over S) (e : StackOver.Hom G ⟨schemeStack Y.left, schemeStackMap Y.hom⟩) :
    let ev := e.left
    (∀ v v' : G.X.toSchPseudofunctor.obj ⟨op S⟩,
      ((G.toBase.app ⟨op S⟩).toFunctor.obj v).down.as = 𝟙 S →
      ((ev.app ⟨op S⟩).toFunctor.obj v).down.as = ((ev.app ⟨op S⟩).toFunctor.obj v').down.as →
      Nonempty (v ≅ v') ∧ Subsingleton (v ⟶ v')) →
    (∀ v v' : G.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of (DualNumber ℂ)))⟩,
      ((G.toBase.app ⟨op (Spec (CommRingCat.of (DualNumber ℂ)))⟩).toFunctor.obj v).down.as =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ))) →
      ((ev.app ⟨op (Spec (CommRingCat.of (DualNumber ℂ)))⟩).toFunctor.obj v).down.as =
        ((ev.app ⟨op (Spec (CommRingCat.of (DualNumber ℂ)))⟩).toFunctor.obj v').down.as →
      Nonempty (v ≅ v')) →
    ∀ W : Scheme.{0}, (ev.app ⟨op W⟩).toFunctor.Full ∧
      (ev.app ⟨op W⟩).toFunctor.Faithful := by
  intro ev hpt hd
  obtain ⟨V,r,het,hs⟩ := hG.1.exists_etale_atlas
  let C : SmoothAtlas G.X.toSchPseudofunctor := ⟨V,r,isRepresentableWith_smooth_of_etale het,hs⟩
  let U := Over.mk (G.atlasStr C)
  let p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ G :=
    Over.homMk r (vcomp_eq_schemeStackMap_atlasStr (B := G) C)
  let A := fun {W : Scheme.{0}} (a : W ⟶ V) => (r.app ⟨op W⟩).toFunctor.obj ⟨⟨a⟩⟩
  let f : V ⟶ Y.left := ((ev.app ⟨op V⟩).toFunctor.obj (A (𝟙 V))).down.as
  have hf : f ≫ Y.hom = U.hom := e.str_app V (A (𝟙 V))
  have : LocallyOfFiniteType U.hom := atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hG.2.2 C
  have : LocallyOfFiniteType f := Stacks.AlgebraicGeometry.LocallyOfFiniteType.of_comp (g := Y.hom) (by rw [hf]; infer_instance)
  have ha {W : Scheme.{0}} (a : W ⟶ V) :
      ((ev.app ⟨op W⟩).toFunctor.obj (A a)).down.as = a ≫ f := by
    have h := stackMapToScheme_restrict (r.vcomp ev) a ⟨⟨𝟙 V⟩⟩
    change ((ev.app ⟨op W⟩).toFunctor.obj (A (a ≫ 𝟙 V))).down.as = a ≫ f at h
    rwa [Category.comp_id] at h
  have hb {W : Scheme.{0}} (a : W ⟶ V) :
      ((G.toBase.app ⟨op W⟩).toFunctor.obj (A a)).down.as = a ≫ U.hom := p.str_app W ⟨⟨a⟩⟩
  have rel (W : Scheme.{0}) := seidelAtlasRelation (W := W) G hG.1 hG.2.1 U p het Y.hom f hf
    (fun a b i => (ha a).symm.trans ((stackMapToScheme_iso ev i).trans (ha b)))
    (fun a b h h' => hpt _ _ ((hb a).trans h) ((ha a).trans (h'.trans (ha b).symm)))
    (fun a b h h' => hd _ _ ((hb a).trans h) ((ha a).trans (h'.trans (ha b).symm)))
  have allIso := seidelAtlasDescent r het hs ev
    (fun W a b h => rel W a b ((ha a).symm.trans (h.trans (ha b))))
  intro W
  constructor
  · constructor
    intro x y g
    obtain ⟨i⟩ := (allIso W x y (hom_eq (yoneda.obj Y.left) g)).1
    exact ⟨i.hom,(instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (yoneda.obj Y.left) (T := W) _ _).allEq _ _⟩
  · constructor
    intro x y g g' _
    have : IsIso g := (G.X.isGroupoid W).all_isIso g
    exact (allIso W x y (stackMapToScheme_iso ev (asIso g))).2.allEq g g'
end HodgeAtoms
