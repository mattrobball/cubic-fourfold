module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category
public import Mathlib.CategoryTheory.Sites.Point.Basic
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.global_functions
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.levelwise_stalk_transfer.chart_lift_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import StacksFrontier.AlgebraicGeometry.Descent.LocallyRingedBigSites
import StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeOverZ
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.GivenSectionsSlice

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- For an affine scheme `A`, a global function `x` on `A` and a point `z` of `A`, some
open `V` of `A` and a point of `V` over `z` have one of the restrictions of `x`, `1 - x`
to a unit on `V`. -/
private theorem affineTargetUnitCoverOfPoint {A : AlgebraicGeometry.Scheme.{u}}
    [AlgebraicGeometry.IsAffine A]
    (x : globalFunctions (AlgSpace.ofScheme.obj A).obj)
    (z : Points (AlgSpace.ofScheme.obj A).obj) :
    ∃ (V : A.Opens) (y : Points (AlgSpace.ofScheme.obj V.toScheme).obj),
      Points.map (AlgSpace.ofScheme.map V.ι).hom y = z ∧
      (IsUnit (globalFunctionsMap (AlgSpace.ofScheme.map V.ι).hom x) ∨
        IsUnit (globalFunctionsMap (AlgSpace.ofScheme.map V.ι).hom (1 - x))) := by
  obtain ⟨a, rfl⟩ := Points.exists_rep z
  obtain ⟨hsub, ⟨pt0⟩⟩ := isSpecOfField_subsingleton a.isSpecOfField
  haveI := hsub
  let f : a.S ⟶ A := a.x
  set ξ : A := f pt0 with hξdef
  set s : A.presheaf.obj (op ⊤) := representedGlobalSectionsEvaluation A x with hsdef
  have hcover : ξ ∈ A.basicOpen s ∨ ξ ∈ A.basicOpen (1 - s) := by
    have h := Stacks.AlgebraicGeometry.Scheme.basicOpen_sup_basicOpen_one_sub A ⊤ s
    have hmem : ξ ∈ A.basicOpen s ⊔ A.basicOpen (1 - s) := by
      rw [h]
      exact trivial
    exact TopologicalSpace.Opens.mem_sup.mp hmem
  have key : ∀ t : globalFunctions (AlgSpace.ofScheme.obj A).obj,
      ξ ∈ A.basicOpen (representedGlobalSectionsEvaluation A t) →
      ∃ (V : A.Opens) (y : Points (AlgSpace.ofScheme.obj V.toScheme).obj),
        Points.map (AlgSpace.ofScheme.map V.ι).hom y = Points.mk a ∧
        IsUnit (globalFunctionsMap (AlgSpace.ofScheme.map V.ι).hom t) := by
    intro t ht
    set V := A.basicOpen (representedGlobalSectionsEvaluation A t) with hVdef
    have hrange : Set.range ⇑f ⊆ (V : Set A) := by
      rintro _ ⟨pt, rfl⟩
      have hpt : pt = pt0 := Subsingleton.elim pt pt0
      rw [hpt]
      exact ht
    obtain ⟨bV, hbV⟩ := Stacks.AlgebraicGeometry.exists_factorsThrough_of_range_subset V f hrange
    refine ⟨V, Points.mk ⟨a.S, a.isSpecOfField, bV⟩, ?_, ?_⟩
    · show Points.map (yoneda.map V.ι) (Points.mk ⟨a.S, a.isSpecOfField, bV⟩) = Points.mk a
      rw [Points.map_mk]
      change Points.mk ⟨a.S, a.isSpecOfField, bV ≫ V.ι⟩ = Points.mk a
      rw [hbV]
    · let t' : globalFunctions (yoneda.obj A) := t
      have heval' : representedGlobalSectionsEvaluation V.toScheme
            (globalFunctionsMap (yoneda.map V.ι) t')
          = V.ι.appTop.hom (representedGlobalSectionsEvaluation A t') := by
        rw [representedGlobalSectionsEvaluation_apply,
          representedGlobalSectionsEvaluation_apply, globalFunctionsMap_apply_val]
        have hnat := t'.2 (j := (yoneda.obj A).elementsMk (op A) (𝟙 A))
          (j' := (yoneda.obj A).elementsMk (op V.toScheme) V.ι)
          { hom := V.ι.op, map_val := by simp }
        exact hnat.symm
      have heval : representedGlobalSectionsEvaluation V.toScheme
            (globalFunctionsMap (AlgSpace.ofScheme.map V.ι).hom t)
          = V.ι.appTop.hom (representedGlobalSectionsEvaluation A t) := heval'
      have hunitΓ : IsUnit (V.ι.appTop.hom (representedGlobalSectionsEvaluation A t)) := by
        exact Stacks.AlgebraicGeometry.isUnit_appTop_ι_basicOpen
          (representedGlobalSectionsEvaluation A t)
      have hunitEval : IsUnit (representedGlobalSectionsEvaluation V.toScheme
          (globalFunctionsMap (AlgSpace.ofScheme.map V.ι).hom t)) := by
        rw [heval]
        exact hunitΓ
      have hsymm := (representedGlobalSectionsEvaluation V.toScheme).symm_apply_apply
        (globalFunctionsMap (AlgSpace.ofScheme.map V.ι).hom t)
      rw [← hsymm]
      exact hunitEval.map _
  rcases hcover with h | h
  · obtain ⟨V, y, hy, hu⟩ := key x h
    exact ⟨V, y, hy, Or.inl hu⟩
  · have h' : ξ ∈ A.basicOpen (representedGlobalSectionsEvaluation A
        ((1 - x) : globalFunctions (AlgSpace.ofScheme.obj A).obj)) := by
      have he : representedGlobalSectionsEvaluation A
          ((1 - x) : globalFunctions (AlgSpace.ofScheme.obj A).obj) = 1 - s := by
        have hsub' := map_sub (representedGlobalSectionsEvaluation A)
          (1 : globalFunctions (yoneda.obj A)) x
        rw [map_one] at hsub'
        exact hsub'
      rw [he]
      exact h
    obtain ⟨V, y, hy, hu⟩ := key (1 - x) h'
    exact ⟨V, y, hy, Or.inr hu⟩

/-- One of two complementary functions is a unit after a pointed refinement. -/
@[blueprint "chart_lift_affine_target_unit_cover"]
theorem chartLiftAffineTargetUnitCover (p : GrothendieckTopology.Point.{u + 1}
    (SimplicialSpaceEtaleSite.topology
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))))
    (k : ChartLift hS f hf a p) (hk : IsAffineChartLift hS f hf a k)
    (x : (chartLiftTargetDiagram hS f hf a p).obj k) :
    ∃ (l : ChartLift hS f hf a p) (g : k ⟶ l),
      IsUnit (((chartLiftTargetDiagram hS f hf a p).map g).hom x) ∨
      IsUnit (((chartLiftTargetDiagram hS f hf a p).map g).hom (1 - x)) := by
  obtain ⟨y, hy, hy1⟩ := chartLiftTargetDiagram_map_apply hS f hf a k x
  obtain ⟨_hVaff, A, _hAaff, ⟨eU⟩⟩ := (isAffineChartLift_iff hS f hf a k).mp hk
  let yA : globalFunctions (AlgSpace.ofScheme.obj A).obj := globalFunctionsMap eU.inv.hom y
  let s : A.presheaf.obj (op ⊤) := representedGlobalSectionsEvaluation A yA
  let VA : A.Opens := A.basicOpen s
  let VB : A.Opens := A.basicOpen (1 - s)
  have hev : representedGlobalSectionsEvaluation A
        ((1 - yA) : globalFunctions (AlgSpace.ofScheme.obj A).obj) = 1 - s := by
    let yA' : globalFunctions (yoneda.obj A) := yA
    have h : representedGlobalSectionsEvaluation A (1 - yA')
        = 1 - representedGlobalSectionsEvaluation A yA' := by
      simp only [map_sub, map_one]
    exact h
  have key : ∀ t : globalFunctions (AlgSpace.ofScheme.obj A).obj,
      IsUnit (globalFunctionsMap
        (AlgSpace.ofScheme.map (A.basicOpen (representedGlobalSectionsEvaluation A t)).ι).hom t) := by
    intro t
    set V := A.basicOpen (representedGlobalSectionsEvaluation A t) with hVdef
    let t' : globalFunctions (yoneda.obj A) := t
    have heval' : representedGlobalSectionsEvaluation V.toScheme
          (globalFunctionsMap (yoneda.map V.ι) t')
        = V.ι.appTop.hom (representedGlobalSectionsEvaluation A t') := by
      rw [representedGlobalSectionsEvaluation_apply,
        representedGlobalSectionsEvaluation_apply, globalFunctionsMap_apply_val]
      have hnat := t'.2 (j := (yoneda.obj A).elementsMk (op A) (𝟙 A))
        (j' := (yoneda.obj A).elementsMk (op V.toScheme) V.ι)
        { hom := V.ι.op, map_val := by simp }
      exact hnat.symm
    have heval : representedGlobalSectionsEvaluation V.toScheme
          (globalFunctionsMap (AlgSpace.ofScheme.map V.ι).hom t)
        = V.ι.appTop.hom (representedGlobalSectionsEvaluation A t) := heval'
    have hunitEval : IsUnit (representedGlobalSectionsEvaluation V.toScheme
          (globalFunctionsMap (AlgSpace.ofScheme.map V.ι).hom t)) := by
      rw [heval]
      exact Stacks.AlgebraicGeometry.isUnit_appTop_ι_basicOpen _
    have hsymm := (representedGlobalSectionsEvaluation V.toScheme).symm_apply_apply
      (globalFunctionsMap (AlgSpace.ofScheme.map V.ι).hom t)
    rw [← hsymm]
    exact hunitEval.map _
  have hι : ∀ V : A.Opens, IsEtaleSpaceHom (AlgSpace.ofScheme.map V.ι) := fun V =>
    (schemeYoneda_morphism_isEtale_iff A V.toScheme V.ι).mp inferInstance
  have hisoAlg : ∀ {Y Z : AlgSpace.{u}} (i : Y ≅ Z), IsEtaleSpaceHom i.hom := by
    intro Y Z i
    refine isEtaleSpaceHom_of_isPullback i.hom (fun T t => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ i.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : AlgebraicGeometry.Etale (𝟙 T))
  have hiso : IsEtaleSpaceHom eU.inv := hisoAlg eU.symm
  have hkU : IsEtaleSpaceHom k.U.obj.hom := simplicialSpaceEtaleSite_isEtaleSpaceHom_hom k.U
  let Wobj : A.Opens → SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)) := fun V =>
    ⟨{ left := AlgSpace.ofScheme.obj V.toScheme
       right := k.U.obj.right
       hom := AlgSpace.ofScheme.map V.ι ≫ eU.inv ≫ k.U.obj.hom },
     isEtaleSpaceHom_comp _ _ (hι V) (isEtaleSpaceHom_comp _ _ hiso hkU)⟩
  let θ : ∀ V : A.Opens, Wobj V ⟶ k.U := fun V =>
    InducedCategory.homMk
      { left := AlgSpace.ofScheme.map V.ι ≫ eU.inv
        right := 𝟙 k.U.obj.right
        w := by
          show (AlgSpace.ofScheme.map V.ι ≫ eU.inv) ≫ k.U.obj.hom =
            (AlgSpace.ofScheme.map V.ι ≫ eU.inv ≫ k.U.obj.hom) ≫
              (strictifyRepresentedDiagram
                (relativeCechDiagram.{u + 1, u, u, u + 1}
                  (C := AlgebraicGeometry.Scheme.{u}) f a.map)
                (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
                (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).map
                  (𝟙 k.U.obj.right)
          rw [CategoryTheory.Functor.map_id, Category.comp_id]
          exact Category.assoc _ _ _ }
  have hθleft : ∀ V : A.Opens, (SimplicialSpaceEtaleSite.source).map (θ V)
      = AlgSpace.ofScheme.map V.ι ≫ eU.inv := fun V => rfl
  have hθright : ∀ V : A.Opens, (θ V).hom.right = 𝟙 k.U.obj.right := fun V => rfl
  let Vfam : Bool → A.Opens := fun b => cond b VA VB
  let Wfam : Bool → SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)) :=
    fun b => Wobj (Vfam b)
  let θfam : ∀ b, Wfam b ⟶ k.U := fun b => θ (Vfam b)
  have hθet : ∀ b, IsEtaleSpaceHom ((SimplicialSpaceEtaleSite.source).map (θfam b)) := by
    intro b
    change IsEtaleSpaceHom ((SimplicialSpaceEtaleSite.source).map (θ (Vfam b)))
    rw [hθleft]
    exact isEtaleSpaceHom_comp _ _ (hι _) hiso
  have hRcover : Presieve.ofArrows Wfam θfam ∈
      (SimplicialSpaceEtaleSite.precoverage (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))) k.U := by
    rw [SimplicialSpaceEtaleSite.precoverage_mem_iff]
    constructor
    · intro W f hf
      cases hf with | mk b =>
      refine ⟨?_, hθet b⟩
      change IsIso (θ (Vfam b)).hom.right
      rw [hθright]
      infer_instance
    · intro z
      obtain ⟨a, ha⟩ := Points.exists_rep (Points.map eU.hom.hom z)
      obtain ⟨hsub, ⟨pt0⟩⟩ := isSpecOfField_subsingleton a.isSpecOfField
      haveI := hsub
      let fsch : a.S ⟶ A := a.x
      set ξ : A := fsch pt0 with hξdef
      have hcover : ξ ∈ VA ∨ ξ ∈ VB := by
        have h := Stacks.AlgebraicGeometry.Scheme.basicOpen_sup_basicOpen_one_sub A ⊤ s
        have hmem : ξ ∈ A.basicOpen s ⊔ A.basicOpen (1 - s) := by
          rw [h]
          exact trivial
        exact TopologicalSpace.Opens.mem_sup.mp hmem
      have keypt : ∀ t : globalFunctions (AlgSpace.ofScheme.obj A).obj,
          ξ ∈ A.basicOpen (representedGlobalSectionsEvaluation A t) →
          ∃ ypt : Points ((SimplicialSpaceEtaleSite.source).obj
              (Wobj (A.basicOpen (representedGlobalSectionsEvaluation A t)))).obj,
            Points.map ((SimplicialSpaceEtaleSite.source).map
              (θ (A.basicOpen (representedGlobalSectionsEvaluation A t)))).hom ypt = z := by
        intro t ht
        set V := A.basicOpen (representedGlobalSectionsEvaluation A t) with hVdef
        have hrange : Set.range ⇑fsch ⊆ (V : Set A) := by
          rintro _ ⟨pt, rfl⟩
          have hpt : pt = pt0 := Subsingleton.elim pt pt0
          rw [hpt]
          exact ht
        obtain ⟨bV, hbV⟩ := Stacks.AlgebraicGeometry.exists_factorsThrough_of_range_subset V fsch hrange
        refine ⟨Points.mk ⟨a.S, a.isSpecOfField, bV⟩, ?_⟩
        rw [hθleft]
        change Points.map ((AlgSpace.ofScheme.map V.ι).hom ≫ eU.inv.hom)
            (Points.mk ⟨a.S, a.isSpecOfField, bV⟩) = z
        rw [pointsMap_comp, Points.map_mk]
        change Points.map eU.inv.hom (Points.mk ⟨a.S, a.isSpecOfField, bV ≫ V.ι⟩) = z
        rw [hbV]
        show Points.map eU.inv.hom (Points.mk a) = z
        rw [ha, ← pointsMap_comp]
        have hcomp : eU.hom.hom ≫ eU.inv.hom = 𝟙 _ :=
          congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj k.U ⟶
            (SimplicialSpaceEtaleSite.source).obj k.U => φ.hom) eU.hom_inv_id
        rw [hcomp]
        exact pointsMap_id _ _
      rcases hcover with h | h
      · obtain ⟨ypt, hypt⟩ := keypt yA h
        exact ⟨Wfam true, θfam true, Presieve.ofArrows.mk true, ypt, hypt⟩
      · have h' : ξ ∈ A.basicOpen (representedGlobalSectionsEvaluation A
            ((1 - yA) : globalFunctions (AlgSpace.ofScheme.obj A).obj)) := by
          rw [hev]
          exact h
        obtain ⟨ypt, hypt⟩ := keypt ((1 - yA) : globalFunctions (AlgSpace.ofScheme.obj A).obj) h'
        exact ⟨Wfam false, θfam false, Presieve.ofArrows.mk false, ypt, hypt⟩
  have hcoverSieve : Sieve.ofArrows Wfam θfam ∈
      (SimplicialSpaceEtaleSite.topology (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))) k.U := by
    rw [SimplicialSpaceEtaleSite.topology_eq]
    exact Precoverage.generate_mem_toGrothendieck hRcover
  obtain ⟨W, θW, hθW, yW, hyW⟩ := p.jointly_surjective _ hcoverSieve k.x
  obtain ⟨b, α, hα⟩ := (Sieve.mem_ofArrows_iff Wfam θfam θW).mp hθW
  let i : k.V ⟶ k.V := 𝟙 k.V
  let lmap : (SimplicialSpaceEtaleSite.source).obj W ⟶ k.V.V :=
    (SimplicialSpaceEtaleSite.source).map θW ≫ k.lift.liftedMap
  let sq : (SimplicialSpaceEtaleSite.source).map θW ≫ k.lift.liftedMap = lmap ≫ i.φ :=
    (Category.comp_id lmap).symm
  let baseIso := relativeCechEtaleAugmentationNaturality hS f hf a θW ≪≫
    Bicategory.whiskerLeftIso
      (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map θW).hom)
      k.lift.comparison ≪≫ (Bicategory.associator _ _ _).symm
  let transport := Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom lmap.hom) i.iso ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso
      (show (HodgeAtoms.Stack.ofPresheafHom lmap.hom ≫
            HodgeAtoms.Stack.ofPresheafHom i.φ.hom) ≅
          (HodgeAtoms.Stack.ofPresheafHom ((SimplicialSpaceEtaleSite.source).map θW).hom ≫
            HodgeAtoms.Stack.ofPresheafHom k.lift.liftedMap.hom) from
        CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
          (show lmap.hom ≫ i.φ.hom =
              ((SimplicialSpaceEtaleSite.source).map θW).hom ≫ k.lift.liftedMap.hom from
            congrArg (fun φ : (SimplicialSpaceEtaleSite.source).obj W ⟶ k.V.V => φ.hom) sq.symm))
      (k.V.v : (ofAlgSpace k.V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  let liftl : relativeCechEtaleLift hS f hf a W k.V := ⟨lmap, baseIso ≪≫ transport.symm⟩
  let l : ChartLift hS f hf a p := ⟨W, yW, k.V, liftl⟩
  let c : chartLiftCommaObj hS f hf a p l ⟶ chartLiftCommaObj hS f hf a p k :=
    { left := ⟨θW, hyW⟩, right := i, w := sq }
  let ghom : k ⟶ l :=
    ⟨⟨c.op⟩, (Iso.trans_assoc baseIso transport.symm transport).trans
      ((congrArg (Iso.trans baseIso) (Iso.symm_self_id transport)).trans
        (Iso.trans_refl baseIso))⟩
  have hg : ghom.g = θW := rfl
  have hunitA : IsUnit (globalFunctionsMap
      ((SimplicialSpaceEtaleSite.source).map (θ VA)).hom y) := by
    have step : globalFunctionsMap ((SimplicialSpaceEtaleSite.source).map (θ VA)).hom y
        = globalFunctionsMap (AlgSpace.ofScheme.map VA.ι).hom yA := by
      rw [hθleft]
      exact (globalFunctionsMap_comp_apply _ _ _).symm
    rw [step]
    exact key yA
  have hunitB : IsUnit (globalFunctionsMap
      ((SimplicialSpaceEtaleSite.source).map (θ VB)).hom
        ((1 - y) : globalFunctions k.U.obj.left.obj)) := by
    have h1y : globalFunctionsMap eU.inv.hom ((1 - y) : globalFunctions k.U.obj.left.obj)
        = ((1 - yA) : globalFunctions (AlgSpace.ofScheme.obj A).obj) := by
      let y' : globalFunctions ((SimplicialSpaceEtaleSite.source).obj k.U).obj := y
      have h : globalFunctionsMap eU.inv.hom (1 - y')
          = 1 - globalFunctionsMap eU.inv.hom y' := by
        simp only [map_sub, map_one]
      exact h
    have step : globalFunctionsMap ((SimplicialSpaceEtaleSite.source).map (θ VB)).hom
          ((1 - y) : globalFunctions k.U.obj.left.obj)
        = globalFunctionsMap (AlgSpace.ofScheme.map VB.ι).hom
            ((1 - yA) : globalFunctions (AlgSpace.ofScheme.obj A).obj) := by
      rw [hθleft]
      calc globalFunctionsMap ((AlgSpace.ofScheme.map VB.ι ≫ eU.inv).hom)
            ((1 - y) : globalFunctions k.U.obj.left.obj)
          = globalFunctionsMap (AlgSpace.ofScheme.map VB.ι).hom
              (globalFunctionsMap eU.inv.hom ((1 - y) : globalFunctions k.U.obj.left.obj)) :=
            (globalFunctionsMap_comp_apply _ _ _).symm
        _ = globalFunctionsMap (AlgSpace.ofScheme.map VB.ι).hom
              ((1 - yA) : globalFunctions (AlgSpace.ofScheme.obj A).obj) := by rw [h1y]
    rw [step]
    have hk := key ((1 - yA) : globalFunctions (AlgSpace.ofScheme.obj A).obj)
    rw [hev] at hk
    exact hk
  refine ⟨l, ghom, ?_⟩
  rw [hy l ghom, hg, hα]
  cases b with
  | false =>
    right
    rw [hy1 l ghom, hg, hα, CategoryTheory.Functor.map_comp]
    have h2 := hunitB.map (globalFunctionsMap
      ((SimplicialSpaceEtaleSite.source).map α).hom)
    convert h2 using 1
    exact (globalFunctionsMap_comp_apply _ _ _).symm
  | true =>
    left
    rw [CategoryTheory.Functor.map_comp]
    have h2 := hunitA.map (globalFunctionsMap
      ((SimplicialSpaceEtaleSite.source).map α).hom)
    convert h2 using 1
    exact (globalFunctionsMap_comp_apply _ _ _).symm

end HodgeAtoms.Stack
