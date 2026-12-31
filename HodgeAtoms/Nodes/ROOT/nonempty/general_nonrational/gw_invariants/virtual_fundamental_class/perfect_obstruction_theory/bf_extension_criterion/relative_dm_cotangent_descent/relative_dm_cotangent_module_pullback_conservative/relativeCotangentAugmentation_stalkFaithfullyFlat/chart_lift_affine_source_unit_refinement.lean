module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import Mathlib.CategoryTheory.Sites.Point.Basic
import HodgeAtoms.Nodes.«def».stack_layer.global_functions
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api
import Mathlib.CategoryTheory.Bicategory.Basic
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.GivenSectionsSlice

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- A morphism of schemes along which a global function pulls back to a unit
factors through the basic open of that function, where it restricts to a unit. -/
private theorem basicOpenLiftOfIsUnit {A B : AlgebraicGeometry.Scheme.{u}} (f : A ⟶ B)
    (x : globalFunctions (yoneda.obj B))
    (hx : IsUnit (globalFunctionsMap (yoneda.map f) x)) :
    ∃ W : B.Opens, ∃ g : A ⟶ W.toScheme, g ≫ W.ι = f ∧
      IsUnit (globalFunctionsMap (yoneda.map W.ι) x) := by
  have hnat : ∀ {U V : AlgebraicGeometry.Scheme.{u}} (h : U ⟶ V)
      (s : globalFunctions (yoneda.obj V)),
      representedGlobalSectionsEvaluation U
        (globalFunctionsMap (yoneda.map h) s)
      = h.appTop (representedGlobalSectionsEvaluation V s) := by
    intro U V h s
    have htrans : ∀ t,
        globalFunctionsMap (yoneda.map h)
          ((representedGlobalSectionsEvaluation V).symm t)
        = (representedGlobalSectionsEvaluation U).symm (h.appTop t) := by
      intro t
      apply Subtype.ext
      funext j
      rw [globalFunctionsMap_apply_val]
      change (j.val ≫ h).appTop t = j.val.appTop (h.appTop t)
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      rfl
    have hmap : h.appTop.hom (representedGlobalSectionsEvaluation V s)
        = representedGlobalSectionsEvaluation U
          (globalFunctionsMap (yoneda.map h) s) := by
      calc h.appTop.hom (representedGlobalSectionsEvaluation V s)
          = representedGlobalSectionsEvaluation U
            ((representedGlobalSectionsEvaluation U).symm
              (h.appTop.hom (representedGlobalSectionsEvaluation V s))) := by
            rw [RingEquiv.apply_symm_apply]
        _ = representedGlobalSectionsEvaluation U
            (globalFunctionsMap (yoneda.map h)
              ((representedGlobalSectionsEvaluation V).symm
                (representedGlobalSectionsEvaluation V s))) := by
            rw [← htrans]
        _ = representedGlobalSectionsEvaluation U
            (globalFunctionsMap (yoneda.map h) s) := by
            exact congrArg (fun s => representedGlobalSectionsEvaluation U
              (globalFunctionsMap (yoneda.map h) s))
              (RingEquiv.symm_apply_apply _ s)
    exact hmap.symm
  have hunit : IsUnit (f.appTop (representedGlobalSectionsEvaluation B x)) := by
    rw [← hnat f x]
    exact hx.map (representedGlobalSectionsEvaluation A).toRingHom
  have htop : A.basicOpen (f.appTop (representedGlobalSectionsEvaluation B x)) = ⊤ :=
    AlgebraicGeometry.Scheme.basicOpen_of_isUnit _ hunit
  have hmem : ∀ a : A, f.base a ∈ B.basicOpen (representedGlobalSectionsEvaluation B x) := by
    intro a
    have hpre : (TopologicalSpace.Opens.map f.base).obj
        (B.basicOpen (representedGlobalSectionsEvaluation B x)) = ⊤ := by
      rw [AlgebraicGeometry.Scheme.preimage_basicOpen_top, htop]
    have ha : a ∈ (TopologicalSpace.Opens.map f.base).obj
        (B.basicOpen (representedGlobalSectionsEvaluation B x)) := by
      rw [hpre]
      exact TopologicalSpace.Opens.mem_top a
    exact ha
  refine ⟨B.basicOpen (representedGlobalSectionsEvaluation B x),
    AlgebraicGeometry.IsOpenImmersion.lift _ f ?_,
    AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨⟨f.base a, hmem a⟩, rfl⟩
  · have h2 : IsUnit (representedGlobalSectionsEvaluation
        (B.basicOpen (representedGlobalSectionsEvaluation B x)).toScheme
        (globalFunctionsMap
          (yoneda.map (B.basicOpen (representedGlobalSectionsEvaluation B x)).ι) x)) := by
      rw [hnat]
      exact Stacks.AlgebraicGeometry.isUnit_appTop_ι_basicOpen _
    have h3 := h2.map (representedGlobalSectionsEvaluation _).symm.toRingHom
    rw [show (representedGlobalSectionsEvaluation _).symm.toRingHom
        (representedGlobalSectionsEvaluation _
          (globalFunctionsMap
            (yoneda.map (B.basicOpen (representedGlobalSectionsEvaluation B x)).ι) x))
        = globalFunctionsMap
            (yoneda.map (B.basicOpen (representedGlobalSectionsEvaluation B x)).ι) x from
      RingEquiv.symm_apply_apply _ _] at h3
    exact h3

/-- Invertibility along an affine chart-lift allows a refinement on the source. -/
@[blueprint "chart_lift_affine_source_unit_refinement"]
theorem chartLiftAffineSourceUnitRefinement (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))))
    (k : ChartLift hS f hf a p) (hk : IsAffineChartLift hS f hf a k)
    (x : (chartLiftSourceDiagram hS f hf a p).obj k)
    (hx : IsUnit (((chartLiftMap hS f hf a p).app k).hom x)) :
    ∃ (l : ChartLift hS f hf a p) (g : k ⟶ l),
      IsUnit (((chartLiftSourceDiagram hS f hf a p).map g).hom x) := by
  obtain ⟨y, hy1, hy2⟩ := chartLiftSourceDiagram_map_and_lift_apply
    (hS := hS) (f := f) (hf := hf) (a := a) (p := p) k x
  obtain ⟨hVaff, A, _hAaff, ⟨eU⟩⟩ := (isAffineChartLift_iff hS f hf a k).mp hk
  obtain ⟨B, _hBaff, ⟨eV⟩⟩ := hVaff
  let eU' : (SimplicialSpaceEtaleSite.source).obj k.U ≅ AlgSpace.ofScheme.obj A := eU
  let fsch : A ⟶ B := AlgSpace.ofScheme.preimage (eU'.inv ≫ k.lift.liftedMap ≫ eV.hom)
  have hfsch : AlgSpace.ofScheme.map fsch = eU'.inv ≫ k.lift.liftedMap ≫ eV.hom :=
    CategoryTheory.Functor.map_preimage AlgSpace.ofScheme _
  have hcomp : (AlgSpace.ofScheme.map fsch).hom ≫ eV.inv.hom
      = eU'.inv.hom ≫ k.lift.liftedMap.hom := by
    have heV : eV.hom.hom ≫ eV.inv.hom = 𝟙 (k.V.V.obj) :=
      congrArg (fun φ : k.V.V ⟶ k.V.V => φ.hom) eV.hom_inv_id
    rw [hfsch]
    change ((eU'.inv.hom ≫ k.lift.liftedMap.hom) ≫ eV.hom.hom) ≫ eV.inv.hom = _
    rw [Category.assoc, heV, Category.comp_id]
  have hx' : IsUnit (globalFunctionsMap k.lift.liftedMap.hom y) := hy1.mp hx
  have hxB : IsUnit (globalFunctionsMap (AlgSpace.ofScheme.map fsch).hom
      (globalFunctionsMap eV.inv.hom y)) := by
    have h1 : IsUnit (globalFunctionsMap eU'.inv.hom
        (globalFunctionsMap k.lift.liftedMap.hom y)) :=
      hx'.map (globalFunctionsMap eU'.inv.hom)
    have heq : globalFunctionsMap eU'.inv.hom (globalFunctionsMap k.lift.liftedMap.hom y) =
        globalFunctionsMap (AlgSpace.ofScheme.map fsch).hom
          (globalFunctionsMap eV.inv.hom y) := by
      calc globalFunctionsMap eU'.inv.hom (globalFunctionsMap k.lift.liftedMap.hom y)
          = globalFunctionsMap (eU'.inv.hom ≫ k.lift.liftedMap.hom) y :=
            globalFunctionsMap_comp_apply _ _ _
        _ = globalFunctionsMap ((AlgSpace.ofScheme.map fsch).hom ≫ eV.inv.hom) y :=
            congrArg (fun φ => globalFunctionsMap φ y) hcomp.symm
        _ = globalFunctionsMap (AlgSpace.ofScheme.map fsch).hom
              (globalFunctionsMap eV.inv.hom y) :=
            (globalFunctionsMap_comp_apply _ _ _).symm
    exact heq ▸ h1
  obtain ⟨W, gsch, hgι, hxW⟩ := basicOpenLiftOfIsUnit fsch
    (globalFunctionsMap eV.inv.hom y) hxB
  have hisoV : IsEtaleSpaceHom eV.inv := by
    refine isEtaleSpaceHom_of_isPullback eV.inv (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ eV.hom.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : AlgebraicGeometry.Etale (𝟙 T))
  let uB : (ofAlgSpace (AlgSpace.ofScheme.obj B)).toSchPseudofunctor.StrongTrans
      X.toSchPseudofunctor :=
    (ofPresheafHom eV.inv.hom) ≫ k.V.v
  have huB : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) uB :=
    compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff eV.inv).mp hisoV) k.V.isEtale
  have huW : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale)
      (ofPresheafHom (AlgSpace.ofScheme.map W.ι).hom) :=
    (isEtaleSpaceHom_iff _).mp
      ((schemeYoneda_morphism_isEtale_iff B W.toScheme W.ι).mp inferInstance)
  let V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj W.toScheme
      v := (ofPresheafHom (AlgSpace.ofScheme.map W.ι).hom) ≫ uB
      isEtale := compositionRepresentableEtale _ _ huW huB }
  let Bobj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj B
      v := uB
      isEtale := huB }
  let j1 : V' ⟶ Bobj :=
    { φ := AlgSpace.ofScheme.map W.ι
      iso := Iso.refl _ }
  let j2 : Bobj ⟶ k.V :=
    { φ := eV.inv
      iso := Iso.refl _ }
  let i : V' ⟶ k.V := j1 ≫ j2
  let liftedl : (SimplicialSpaceEtaleSite.source).obj k.U ⟶ V'.V :=
    eU'.hom ≫ AlgSpace.ofScheme.map gsch
  have hcancel : (k.lift.liftedMap ≫ eV.hom) ≫ eV.inv = k.lift.liftedMap := by
    rw [Category.assoc (f := k.lift.liftedMap) (g := eV.hom) (h := eV.inv),
      eV.hom_inv_id, Category.comp_id]
  have hsqAlg : liftedl ≫ (AlgSpace.ofScheme.map W.ι ≫ eV.inv) = k.lift.liftedMap := by
    have hmapcomp : AlgSpace.ofScheme.map gsch ≫ AlgSpace.ofScheme.map W.ι
        = AlgSpace.ofScheme.map fsch := by
      rw [← CategoryTheory.Functor.map_comp, hgι]
    change (eU'.hom ≫ AlgSpace.ofScheme.map gsch) ≫
      (AlgSpace.ofScheme.map W.ι ≫ eV.inv) = _
    rw [Category.assoc]
    rw [← Category.assoc (f := AlgSpace.ofScheme.map gsch)
      (g := AlgSpace.ofScheme.map W.ι) (h := eV.inv), hmapcomp, hfsch]
    rw [← Category.assoc (f := eU'.hom)
        (g := eU'.inv ≫ k.lift.liftedMap ≫ eV.hom) (h := eV.inv),
      eU'.hom_inv_id_assoc]
    exact hcancel
  have hsq : (SimplicialSpaceEtaleSite.source).map (𝟙 k.U) ≫ k.lift.liftedMap
      = liftedl ≫ i.φ := hsqAlg.symm
  let vStar : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor := k.V.v
  let sq : liftedl.hom ≫ i.φ.hom =
      ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom ≫ k.lift.liftedMap.hom :=
    congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj k.U ⟶ k.V.V => φ.hom) hsq.symm
  let whisker :
      (ofPresheafHom liftedl.hom ≫ ofPresheafHom i.φ.hom) ≫ vStar ≅
        (ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom ≫
          ofPresheafHom k.lift.liftedMap.hom) ≫ vStar :=
    Bicategory.whiskerRightIso
      (show ofPresheafHom liftedl.hom ≫ ofPresheafHom i.φ.hom ≅
          ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom ≫
            ofPresheafHom k.lift.liftedMap.hom from
        CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq sq)
      vStar
  let baseIso := relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 k.U) ≪≫
    Bicategory.whiskerLeftIso
      (ofPresheafHom ((SimplicialSpaceEtaleSite.source).map (𝟙 k.U)).hom)
      k.lift.comparison ≪≫
    (Bicategory.associator _ _ _).symm
  let transport := Bicategory.whiskerLeftIso (ofPresheafHom liftedl.hom) i.iso ≪≫
    (Bicategory.associator _ _ _).symm ≪≫ whisker
  let liftl : relativeCechEtaleLift hS f hf a k.U V' :=
    ⟨liftedl, baseIso ≪≫ transport.symm⟩
  let l : ChartLift hS f hf a p := ⟨k.U, k.x, V', liftl⟩
  let c : chartLiftCommaObj hS f hf a p l ⟶ chartLiftCommaObj hS f hf a p k :=
    { left := ⟨𝟙 k.U, by
        rw [p.fiber.map_id k.U, ConcreteCategory.id_apply]⟩
      right := i
      w := hsq }
  let ghom : k ⟶ l :=
    ⟨⟨c.op⟩, (Iso.trans_assoc baseIso transport.symm transport).trans
      ((congrArg (Iso.trans baseIso) (Iso.symm_self_id transport)).trans
        (Iso.trans_refl baseIso))⟩
  refine ⟨l, ghom, ?_⟩
  rw [hy2 l ghom]
  show IsUnit (globalFunctionsMap i.φ.hom y)
  have hsplit : globalFunctionsMap i.φ.hom y =
      globalFunctionsMap (yoneda.map W.ι) (globalFunctionsMap eV.inv.hom y) := by
    have hφhom : i.φ.hom = yoneda.map W.ι ≫ eV.inv.hom := rfl
    rw [hφhom]
    exact (globalFunctionsMap_comp_apply (yoneda.map W.ι) eV.inv.hom y).symm
  exact hsplit ▸ hxW

end HodgeAtoms.Stack
