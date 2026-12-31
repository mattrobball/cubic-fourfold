module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_scheme_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_smooth_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.separated_of_fibrewise_fully_faithful

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
@[blueprint "represented_evaluation_open_geometry_open_locus"]
theorem representedEvaluationOpenGeometryOpenLocus
    {k : Type} [Field k]
    (M : StackOver (Spec (CommRingCat.of k))) (hM : IsSeparatedDMFiniteType M)
    (S : Over (Spec (CommRingCat.of k))) (W : S.left.Opens)
    (ev : StackOver.Hom M ⟨schemeStack S.left, schemeStackMap S.hom⟩) :
    let SStack : StackOver (Spec (CommRingCat.of k)) := ⟨schemeStack S.left, schemeStackMap S.hom⟩
    let WStack : StackOver (Spec (CommRingCat.of k)) :=
      ⟨schemeStack W.toScheme, schemeStackMap (W.ι ≫ S.hom)⟩
    let openMap : StackOver.Hom WStack SStack :=
      StackOver.Hom.mk' (schemeStackMap W.ι) (fun Q a =>
        Category.assoc (pt (yoneda.obj W.toScheme) a) W.ι S.hom)
    let U := StackOver.twoFibreProduct ev openMap
    let j := StackOver.twoFibreProductFst ev openMap
    IsSeparatedDMFiniteType U ∧
      representableOpenImmersion M.X.toSchPseudofunctor U.X.toSchPseudofunctor j.left ∧
      IsFlatMorphismDMStacks j.left ∧ IsPureRelativeDimensionDMStacks j.left 0 := by
  intro SStack WStack openMap U j
  have hopenLeft : openMap.left = HodgeAtoms.schemeStackMap W.ι := rfl
  have hJopen : representableOpenImmersion (schemeStack S.left).toSchPseudofunctor
      (schemeStack W.toScheme).toSchPseudofunctor openMap.left := by
    rw [hopenLeft, HodgeAtoms.schemeStackMap_def]
    exact representableOpenImmersion_schemeMap W.ι
  have hJ : representableOpenImmersion M.X.toSchPseudofunctor U.X.toSchPseudofunctor
      j.left := by
    have hf := twoFibreProductFst_isRepresentableWith ev.left openMap.left hJopen
    exact hf
  obtain ⟨hFlat, hPure⟩ := representableOpenImmersion_flat_pure_zero j.left hJ
  refine ⟨?_, hJ, hFlat, hPure⟩
  have hDM : IsDeligneMumford U.X :=
    product_separated_dm_stack_dm ev openMap hM.1
      (schemeStack_isDeligneMumford S.left) (schemeStack_isDeligneMumford W.toScheme)
  obtain ⟨hAlgM, A, hqcA, hlftA⟩ :=
    (dmFiniteTypeProperStacks_isFiniteTypeStack_iff M).mp hM.2.2
  let φ : A.U ⟶ S.left :=
    yoneda.preimage (homOfStrongTrans (A.map.vcomp ev.left))
  have haf : A.map.vcomp ev.left = HodgeAtoms.schemeStackMap φ := by
    apply strongTrans_eq_of_pt
    intro T x
    have hφ : yoneda.map φ = homOfStrongTrans (A.map.vcomp ev.left) :=
      yoneda.map_preimage _
    have h2 : pt (yoneda.obj S.left)
        (((HodgeAtoms.schemeStackMap φ).app (.mk (op T))).toFunctor.obj x) =
        (homOfStrongTrans (A.map.vcomp ev.left)).app (op T)
          (pt (yoneda.obj A.U) x) := by
      calc pt (yoneda.obj S.left)
            (((HodgeAtoms.schemeStackMap φ).app (.mk (op T))).toFunctor.obj x)
          = (yoneda.map φ).app (op T) (pt (yoneda.obj A.U) x) :=
            Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ x
        _ = (homOfStrongTrans (A.map.vcomp ev.left)).app (op T)
            (pt (yoneda.obj A.U) x) := by rw [hφ]
    rw [h2]
    rfl
  have hhom : homOfStrongTrans openMap.left = yoneda.map W.ι := by
    rw [hopenLeft, HodgeAtoms.schemeStackMap_def]
    ext T m
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
  have hbg : (HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp openMap.left =
      HodgeAtoms.schemeStackMap W.ι := by
    apply strongTrans_eq_of_pt
    intro T x
    have hptb : pt (yoneda.obj W.toScheme)
        (((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).app (.mk (op T))).toFunctor.obj x) =
        pt (yoneda.obj W.toScheme) x := by
      rw [HodgeAtoms.schemeStackMap_def]
      calc Pseudofunctor.ofPresheaf.objEquiv (op T)
            (((Pseudofunctor.ofPresheafMap (yoneda.map (𝟙 W.toScheme))).app
              (.mk (op T))).toFunctor.obj x)
          = (yoneda.map (𝟙 W.toScheme)).app (op T) (pt (yoneda.obj W.toScheme) x) :=
            Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ x
        _ = pt (yoneda.obj W.toScheme) x := by simp
    have hptr : pt (yoneda.obj S.left)
        (((HodgeAtoms.schemeStackMap W.ι).app (.mk (op T))).toFunctor.obj
          (((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).app (.mk (op T))).toFunctor.obj x)) =
        (yoneda.map W.ι).app (op T) (pt (yoneda.obj W.toScheme) x) := by
      rw [HodgeAtoms.schemeStackMap_def]
      calc Pseudofunctor.ofPresheaf.objEquiv (op T)
            (((Pseudofunctor.ofPresheafMap (yoneda.map W.ι)).app (.mk (op T))).toFunctor.obj
              (((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).app (.mk (op T))).toFunctor.obj x))
          = (yoneda.map W.ι).app (op T)
              (pt (yoneda.obj W.toScheme)
                (((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).app (.mk (op T))).toFunctor.obj x)) :=
            Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
        _ = (yoneda.map W.ι).app (op T) (pt (yoneda.obj W.toScheme) x) := by rw [hptb]
    calc pt (yoneda.obj S.left)
          ((((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp openMap.left).app
            (.mk (op T))).toFunctor.obj x)
        = (homOfStrongTrans openMap.left).app (op T)
            (pt (yoneda.obj W.toScheme)
              (((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).app (.mk (op T))).toFunctor.obj x)) := rfl
      _ = (yoneda.map W.ι).app (op T) (pt (yoneda.obj W.toScheme) x) := by
            rw [hhom, hptb]
      _ = pt (yoneda.obj S.left)
            (((HodgeAtoms.schemeStackMap W.ι).app (.mk (op T))).toFunctor.obj x) := by
            rw [HodgeAtoms.schemeStackMap_def]
            exact (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ x).symm
  obtain ⟨eCart, ep, -, -⟩ := schemeStackCartesianComparison φ W.ι
    (Limits.pullback.snd φ W.ι) (Limits.pullback.fst φ W.ι)
    (IsPullback.of_hasPullback φ W.ι)
  let αf : ∀ b : Scheme.{0}ᵒᵖ,
      (Functor.id _ ⋙
        (((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp openMap.left).app ⟨b⟩).toFunctor) ≅
      (((HodgeAtoms.schemeStackMap W.ι).app ⟨b⟩).toFunctor ⋙
        Functor.id _) :=
    fun b => eqToIso (by rw [hbg, Functor.id_comp]; exact (Functor.comp_id _).symm)
  let βf : ∀ b : Scheme.{0}ᵒᵖ,
      (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor ⋙
        Functor.id _) ≅
      (Functor.id _ ⋙
        ((A.map.vcomp ev.left).app ⟨b⟩).toFunctor) :=
    fun b => eqToIso (by rw [haf]; exact (Functor.comp_id _).trans (Functor.id_comp _).symm)
  let Fmap : ∀ b : Scheme.{0}ᵒᵖ,
      CategoricalPullback ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor
        ((HodgeAtoms.schemeStackMap W.ι).app ⟨b⟩).toFunctor ⥤
      CategoricalPullback ((A.map.vcomp ev.left).app ⟨b⟩).toFunctor
        ((((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp openMap.left).app ⟨b⟩).toFunctor) :=
    fun b =>
      { obj := fun c => ⟨c.fst, c.snd,
          @asIso _ _ _ _ _ (NatIso.hom_app_isIso (βf b).symm c.fst) ≪≫ c.iso ≪≫
            @asIso _ _ _ _ _ (NatIso.hom_app_isIso (αf b).symm c.snd)⟩
        map := fun {c c'} θ =>
          ⟨θ.fst, θ.snd, by
            have hβ : ((A.map.vcomp ev.left).app ⟨b⟩).toFunctor.map θ.fst ≫
                  (@asIso _ _ _ _ _ (NatIso.hom_app_isIso (βf b).symm c'.fst)).hom =
                (@asIso _ _ _ _ _ (NatIso.hom_app_isIso (βf b).symm c.fst)).hom ≫
                  ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map θ.fst :=
              (βf b).inv.naturality θ.fst
            have hα : ((HodgeAtoms.schemeStackMap W.ι).app ⟨b⟩).toFunctor.map θ.snd ≫
                  (@asIso _ _ _ _ _ (NatIso.hom_app_isIso (αf b).symm c'.snd)).hom =
                (@asIso _ _ _ _ _ (NatIso.hom_app_isIso (αf b).symm c.snd)).hom ≫
                  ((((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp
                    openMap.left).app ⟨b⟩).toFunctor.map θ.snd) :=
              (αf b).inv.naturality θ.snd
            dsimp only
            simp only [CategoryTheory.Iso.trans_hom]
            rw [← Category.assoc (((A.map.vcomp ev.left).app ⟨b⟩).toFunctor.map θ.fst)
                  ((@asIso _ _ _ _ _ (NatIso.hom_app_isIso (βf b).symm c'.fst)).hom)
                  (c'.iso.hom ≫
                    (@asIso _ _ _ _ _ (NatIso.hom_app_isIso (αf b).symm c'.snd)).hom),
              hβ,
              Category.assoc
                ((@asIso _ _ _ _ _ (NatIso.hom_app_isIso (βf b).symm c.fst)).hom)
                (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map θ.fst)
                (c'.iso.hom ≫
                  (@asIso _ _ _ _ _ (NatIso.hom_app_isIso (αf b).symm c'.snd)).hom),
              ← Category.assoc
                (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map θ.fst) c'.iso.hom
                ((@asIso _ _ _ _ _ (NatIso.hom_app_isIso (αf b).symm c'.snd)).hom),
              θ.w,
              Category.assoc c.iso.hom
                (((HodgeAtoms.schemeStackMap W.ι).app ⟨b⟩).toFunctor.map θ.snd)
                ((@asIso _ _ _ _ _ (NatIso.hom_app_isIso (αf b).symm c'.snd)).hom),
              hα, Category.assoc, Category.assoc]⟩
        map_id := fun c => CategoricalPullback.hom_ext rfl rfl
        map_comp := fun θ ψ => CategoricalPullback.hom_ext rfl rfl }
  let hR : SpaceRep (A.map.vcomp ev.left)
      ((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp openMap.left) :=
    { space := yoneda.obj (Limits.pullback φ W.ι)
      isAlgebraicSpace :=
        TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _
      equiv := fun b => (eCart.hom.app ⟨b⟩).toFunctor ⋙ Fmap b
      isEquivalence := by
        intro b
        have thinS : ∀ {x y : (schemeStack S.left).toSchPseudofunctor.obj ⟨b⟩}
            (k l : x ⟶ y), k = l := by
          intro x y k l
          let x' : ULift.{1} (Discrete (b.unop ⟶ S.left)) := x
          let y' : ULift.{1} (Discrete (b.unop ⟶ S.left)) := y
          exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
        have thinA : ∀ {x y : (schemeStack A.U).toSchPseudofunctor.obj ⟨b⟩}
            (k l : x ⟶ y), k = l := by
          intro x y k l
          let x' : ULift.{1} (Discrete (b.unop ⟶ A.U)) := x
          let y' : ULift.{1} (Discrete (b.unop ⟶ A.U)) := y
          exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
        have thinW : ∀ {x y : (schemeStack W.toScheme).toSchPseudofunctor.obj ⟨b⟩}
            (k l : x ⟶ y), k = l := by
          intro x y k l
          let x' : ULift.{1} (Discrete (b.unop ⟶ W.toScheme)) := x
          let y' : ULift.{1} (Discrete (b.unop ⟶ W.toScheme)) := y
          exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
        have thinP : ∀ {x y : (schemeStack (Limits.pullback φ W.ι)).toSchPseudofunctor.obj ⟨b⟩}
            (k l : x ⟶ y), k = l := by
          intro x y k l
          let x' : ULift.{1} (Discrete (b.unop ⟶ Limits.pullback φ W.ι)) := x
          let y' : ULift.{1} (Discrete (b.unop ⟶ Limits.pullback φ W.ι)) := y
          exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
        let Fback : CategoricalPullback ((A.map.vcomp ev.left).app ⟨b⟩).toFunctor
              ((((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp openMap.left).app ⟨b⟩).toFunctor) ⥤
            CategoricalPullback ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor
              ((HodgeAtoms.schemeStackMap W.ι).app ⟨b⟩).toFunctor :=
          { obj := fun c => ⟨c.fst, c.snd,
              asIso ((βf b).hom.app c.fst) ≪≫ c.iso ≪≫ asIso ((αf b).hom.app c.snd)⟩
            map := fun {c c'} θ =>
              ⟨θ.fst, θ.snd, by
                have hβ : ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map θ.fst ≫
                      (asIso ((βf b).hom.app c'.fst)).hom =
                    (asIso ((βf b).hom.app c.fst)).hom ≫
                      ((A.map.vcomp ev.left).app ⟨b⟩).toFunctor.map θ.fst :=
                  (βf b).hom.naturality θ.fst
                have hα : ((((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp
                      openMap.left).app ⟨b⟩).toFunctor.map θ.snd ≫
                      (asIso ((αf b).hom.app c'.snd)).hom) =
                    (asIso ((αf b).hom.app c.snd)).hom ≫
                      ((HodgeAtoms.schemeStackMap W.ι).app ⟨b⟩).toFunctor.map θ.snd :=
                  (αf b).hom.naturality θ.snd
                dsimp only
                simp only [CategoryTheory.Iso.trans_hom]
                rw [← Category.assoc (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map θ.fst)
                      ((asIso ((βf b).hom.app c'.fst)).hom)
                      (c'.iso.hom ≫ (asIso ((αf b).hom.app c'.snd)).hom),
                  hβ,
                  Category.assoc ((asIso ((βf b).hom.app c.fst)).hom)
                    (((A.map.vcomp ev.left).app ⟨b⟩).toFunctor.map θ.fst)
                    (c'.iso.hom ≫ (asIso ((αf b).hom.app c'.snd)).hom),
                  ← Category.assoc (((A.map.vcomp ev.left).app ⟨b⟩).toFunctor.map θ.fst)
                    c'.iso.hom ((asIso ((αf b).hom.app c'.snd)).hom),
                  θ.w,
                  Category.assoc c.iso.hom
                    ((((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp
                      openMap.left).app ⟨b⟩).toFunctor.map θ.snd)
                    ((asIso ((αf b).hom.app c'.snd)).hom),
                  hα, Category.assoc, Category.assoc]⟩
            map_id := fun c => CategoricalPullback.hom_ext rfl rfl
            map_comp := fun θ ψ => CategoricalPullback.hom_ext rfl rfl }
        have hBB : ∀ c : CategoricalPullback ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor
              ((HodgeAtoms.schemeStackMap W.ι).app ⟨b⟩).toFunctor,
            ((Fback).obj ((Fmap b).obj c)) ≅ c :=
          fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (thinS _ _)
        have hFF : ∀ c : CategoricalPullback ((A.map.vcomp ev.left).app ⟨b⟩).toFunctor
              ((((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp openMap.left).app ⟨b⟩).toFunctor),
            ((Fmap b).obj ((Fback).obj c)) ≅ c :=
          fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (thinS _ _)
        have hunitpt : ∀ c : (schemeStack (Limits.pullback φ W.ι)).toSchPseudofunctor.obj ⟨b⟩,
            pt (yoneda.obj (Limits.pullback φ W.ι)) c =
            pt (yoneda.obj (Limits.pullback φ W.ι))
              (((eCart.hom.app ⟨b⟩).toFunctor ⋙ (Fmap b) ⋙ Fback ⋙
                (eCart.inv.app ⟨b⟩).toFunctor).obj c) := by
          intro c
          let η := Iso.mk (eCart.unit.hom.as.app ⟨b⟩) (eCart.unit.inv.as.app ⟨b⟩)
            (congrArg (fun z => z.as.app ⟨b⟩) eCart.unit.hom_inv_id)
            (congrArg (fun z => z.as.app ⟨b⟩) eCart.unit.inv_hom_id)
          have h1 : pt (yoneda.obj (Limits.pullback φ W.ι)) c =
              pt (yoneda.obj (Limits.pullback φ W.ι))
                (((eCart.hom.app ⟨b⟩).toFunctor ⋙ (eCart.inv.app ⟨b⟩).toFunctor).obj c) :=
            hom_eq _ ((Cat.Hom.toNatIso η).hom.app c)
          have iBB := hBB (((eCart.hom.app ⟨b⟩).toFunctor).obj c)
          have h2 : pt (yoneda.obj (Limits.pullback φ W.ι))
                (((eCart.hom.app ⟨b⟩).toFunctor ⋙ (eCart.inv.app ⟨b⟩).toFunctor).obj c) =
              pt (yoneda.obj (Limits.pullback φ W.ι))
                (((eCart.inv.app ⟨b⟩).toFunctor).obj ((Fback).obj ((Fmap b).obj
                  (((eCart.hom.app ⟨b⟩).toFunctor).obj c)))) :=
            (hom_eq _ (((eCart.inv.app ⟨b⟩).toFunctor).mapIso iBB).hom).symm
          rw [h1, h2]
          rfl
        refine Functor.IsEquivalence.mk' (Fback ⋙ (eCart.inv.app ⟨b⟩).toFunctor) ?_ ?_
        · refine NatIso.ofComponents (fun c => eqToIso ?_) (fun _ => thinP _ _)
          apply ULift.ext
          apply Discrete.ext
          exact hunitpt c
        · refine NatIso.ofComponents (fun c => ?_) (fun _ =>
            CategoricalPullback.hom_ext (thinA _ _) (thinW _ _))
          let eps := Iso.mk (eCart.counit.hom.as.app ⟨b⟩) (eCart.counit.inv.as.app ⟨b⟩)
            (congrArg (fun z => z.as.app ⟨b⟩) eCart.counit.hom_inv_id)
            (congrArg (fun z => z.as.app ⟨b⟩) eCart.counit.inv_hom_id)
          exact ((Fmap b).mapIso (@asIso _ _ _ _ _
            (NatIso.hom_app_isIso (Cat.Hom.toNatIso eps) ((Fback).obj c)))) ≪≫ hFF c
      naturality := by
        intro b b' u
        have thinS' : ∀ {x y : (schemeStack S.left).toSchPseudofunctor.obj ⟨b'⟩}
            (k l : x ⟶ y), k = l := by
          intro x y k l
          let x' : ULift.{1} (Discrete (b'.unop ⟶ S.left)) := x
          let y' : ULift.{1} (Discrete (b'.unop ⟶ S.left)) := y
          exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
        have thinA' : ∀ {x y : (schemeStack A.U).toSchPseudofunctor.obj ⟨b'⟩}
            (k l : x ⟶ y), k = l := by
          intro x y k l
          let x' : ULift.{1} (Discrete (b'.unop ⟶ A.U)) := x
          let y' : ULift.{1} (Discrete (b'.unop ⟶ A.U)) := y
          exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
        have thinW' : ∀ {x y : (schemeStack W.toScheme).toSchPseudofunctor.obj ⟨b'⟩}
            (k l : x ⟶ y), k = l := by
          intro x y k l
          let x' : ULift.{1} (Discrete (b'.unop ⟶ W.toScheme)) := x
          let y' : ULift.{1} (Discrete (b'.unop ⟶ W.toScheme)) := y
          exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
        refine NatIso.ofComponents (fun c => CategoricalPullback.mkIso (eqToIso ?_)
          (eqToIso ?_) (thinS' _ _)) (fun _ =>
          CategoricalPullback.hom_ext (thinA' _ _) (thinW' _ _))
        · apply ULift.ext
          apply Discrete.ext
          exact hom_eq (yoneda.obj A.U)
            (((TauCeti.Stack.twoFiberProduct.fst (HodgeAtoms.schemeStackMap φ)
              (HodgeAtoms.schemeStackMap W.ι)).app ⟨b'⟩).toFunctor.map
              ((eCart.hom.naturality u.toLoc).hom.toNatTrans.app c))
        · apply ULift.ext
          apply Discrete.ext
          exact hom_eq (yoneda.obj W.toScheme)
            (((TauCeti.Stack.twoFiberProduct.snd (HodgeAtoms.schemeStackMap φ)
              (HodgeAtoms.schemeStackMap W.ι)).app ⟨b'⟩).toFunctor.map
              ((eCart.hom.naturality u.toLoc).hom.toNatTrans.app c)) }
  have hbSm : IsRepresentableWith (HoldsViaSome @Smooth)
      (HodgeAtoms.schemeStackMap (𝟙 W.toScheme)) := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact schemeMap_isRepresentableWith (𝟙 W.toScheme) inferInstance
  have hbSurj : IsRepresentableWith (HoldsViaSome @Surjective)
      (HodgeAtoms.schemeStackMap (𝟙 W.toScheme)) := by
    rw [HodgeAtoms.schemeStackMap_def]
    exact schemeMap_isRepresentableWith (𝟙 W.toScheme) inferInstance
  obtain ⟨c, e₁, -, -, hcSm, hcSurj⟩ :=
    twoFibreProduct_atlasComparison_smoothSurj ev.left openMap.left A.map
      (HodgeAtoms.schemeStackMap (𝟙 W.toScheme)) A.isSmooth A.isSurjective
      hbSm hbSurj hR
  let AU : SmoothAtlas U.X.toSchPseudofunctor :=
    { U := Limits.pullback φ W.ι
      map := c
      isSmooth := hcSm
      isSurjective := hcSurj }
  let mkpt : ∀ {F : TauCeti.AlgebraicGeometry.SchemePresheaf.{0}} {d : Scheme.{0}ᵒᵖ}, F.obj d →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{1} F).obj ⟨d⟩ :=
    fun x => (⟨⟨x⟩⟩ : ULift.{1} (Discrete _))
  have h_str_map : ∀ {𝒳 : StackOver (Spec (CommRingCat.of k))} {Uq : Scheme.{0}}
      (cq : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom (schemeStack Uq) 𝒳.X) {Wq : Scheme.{0}} (w : Wq ⟶ Uq),
      𝒳.str ((cq.app (.mk (op Wq))).toFunctor.obj (mkpt (F := yoneda.obj Uq) w)) =
        w ≫ 𝒳.str ((cq.app (.mk (op Uq))).toFunctor.obj
          (mkpt (F := yoneda.obj Uq) (𝟙 Uq))) := by
    intro 𝒳 Uq cq Wq w
    have hpt : pt (yoneda.obj Uq) (T := Wq) (mkpt (F := yoneda.obj Uq) w) =
        pt (yoneda.obj Uq) (T := Wq)
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj Uq)).map
            w.op.toLoc).toFunctor.obj (mkpt (F := yoneda.obj Uq) (𝟙 Uq))) :=
      (Category.comp_id w).symm.trans
        (pt_map (yoneda.obj Uq) w (mkpt (F := yoneda.obj Uq) (𝟙 Uq))).symm
    let h1 : mkpt (F := yoneda.obj Uq) w ⟶
        ((schemeStack Uq).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          (mkpt (F := yoneda.obj Uq) (𝟙 Uq)) :=
      homOfEq (yoneda.obj Uq) (T := Wq) hpt
    let h2 : (cq.app (.mk (op Wq))).toFunctor.obj (mkpt (F := yoneda.obj Uq) w) ⟶
        (𝒳.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          ((cq.app (.mk (op Uq))).toFunctor.obj (mkpt (F := yoneda.obj Uq) (𝟙 Uq))) :=
      (cq.app (.mk (op Wq))).toFunctor.map h1 ≫
        (cq.naturality w.op.toLoc).hom.toNatTrans.app (mkpt (F := yoneda.obj Uq) (𝟙 Uq))
    let h3 : (𝒳.toBase.app (.mk (op Wq))).toFunctor.obj
          ((cq.app (.mk (op Wq))).toFunctor.obj (mkpt (F := yoneda.obj Uq) w)) ⟶
        ((schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor.map
          w.op.toLoc).toFunctor.obj
          ((𝒳.toBase.app (.mk (op Uq))).toFunctor.obj
            ((cq.app (.mk (op Uq))).toFunctor.obj (mkpt (F := yoneda.obj Uq) (𝟙 Uq)))) :=
      (𝒳.toBase.app (.mk (op Wq))).toFunctor.map h2 ≫
        (𝒳.toBase.naturality w.op.toLoc).hom.toNatTrans.app
          ((cq.app (.mk (op Uq))).toFunctor.obj (mkpt (F := yoneda.obj Uq) (𝟙 Uq)))
    exact (hom_eq (yoneda.obj (Spec (CommRingCat.of k))) h3).trans
      (pt_map (yoneda.obj (Spec (CommRingCat.of k))) w _)
  have hStrAU : U.atlasStr AU =
      Limits.pullback.fst φ W.ι ≫ M.atlasStr A := by
    let x₀ : (schemeStack (Limits.pullback φ W.ι)).toSchPseudofunctor.obj
        (.mk (op (Limits.pullback φ W.ι))) :=
      mkpt (F := yoneda.obj (Limits.pullback φ W.ι)) (𝟙 _)
    show U.str ((c.app (.mk (op (Limits.pullback φ W.ι)))).toFunctor.obj x₀) = _
    have h1 : U.str ((c.app (.mk (op (Limits.pullback φ W.ι)))).toFunctor.obj x₀) =
        M.str (((c ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} ev.left
          openMap.left).app (.mk (op (Limits.pullback φ W.ι)))).toFunctor.obj x₀) :=
      rfl
    have h2 : M.str (((c ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} ev.left
          openMap.left).app (.mk (op (Limits.pullback φ W.ι)))).toFunctor.obj x₀) =
        M.str (((hR.bicategoricalEquivalence.hom ≫
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (A.map.vcomp ev.left)
            ((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp openMap.left) ≫
            A.map)).app (.mk (op (Limits.pullback φ W.ι)))).toFunctor.obj x₀) :=
      hom_eq (yoneda.obj (Spec (CommRingCat.of k)))
        ((M.toBase.app (.mk (op (Limits.pullback φ W.ι)))).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e₁
            (.mk (op (Limits.pullback φ W.ι))))).hom.app x₀))
    have h3 : M.str (((hR.bicategoricalEquivalence.hom ≫
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (A.map.vcomp ev.left)
            ((HodgeAtoms.schemeStackMap (𝟙 W.toScheme)).vcomp openMap.left) ≫
            A.map)).app (.mk (op (Limits.pullback φ W.ι)))).toFunctor.obj x₀) =
        pt (yoneda.obj A.U) ((hR.equiv (op (Limits.pullback φ W.ι))).obj x₀).fst ≫
          M.atlasStr A :=
      h_str_map A.map _
    have h4 : pt (yoneda.obj A.U)
        ((hR.equiv (op (Limits.pullback φ W.ι))).obj x₀).fst =
        Limits.pullback.fst φ W.ι := by
      have hptfst : pt (yoneda.obj A.U)
          (((eCart.hom.app ⟨op (Limits.pullback φ W.ι)⟩).toFunctor.obj x₀).fst) =
          Limits.pullback.fst φ W.ι := by
        have h := hom_eq (yoneda.obj A.U)
          ((ep.hom.as.app ⟨op (Limits.pullback φ W.ι)⟩).toNatTrans.app x₀)
        have h2 : pt (yoneda.obj A.U)
            (((HodgeAtoms.schemeStackMap (Limits.pullback.fst φ W.ι)).app
              ⟨op (Limits.pullback φ W.ι)⟩).toFunctor.obj x₀) =
            pt (yoneda.obj (Limits.pullback φ W.ι)) x₀ ≫
              Limits.pullback.fst φ W.ι := by
          rw [HodgeAtoms.schemeStackMap_def]
          exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ x₀
        exact h.trans (h2.trans (Category.id_comp _))
      exact hptfst
    rw [h1, h2, h3, h4]
  have hAlgU : IsAlgebraicStack U.X := hDM.isAlgebraicStack
  have hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack U := by
    refine (dmFiniteTypeProperStacks_isFiniteTypeStack_iff U).mpr ⟨hAlgU, AU, ?_, ?_⟩
    · rw [hStrAU]
      haveI : QuasiCompact (M.atlasStr A) := hqcA
      haveI : LocallyOfFiniteType (M.atlasStr A) := hlftA
      have : IsLocallyNoetherian A.U :=
        AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian (M.atlasStr A)
      haveI : IsLocallyNoetherian A.U := this
      infer_instance
    · rw [hStrAU]
      haveI : LocallyOfFiniteType (M.atlasStr A) := hlftA
      infer_instance
  refine ⟨hDM, ?_, hFT⟩
  have hGff : ∀ b : Scheme.{0}ᵒᵖ,
      ((openMap.left).app ⟨b⟩).toFunctor.FullyFaithful := by
    intro b
    have hpt : ∀ x : (schemeStack W.toScheme).toSchPseudofunctor.obj ⟨b⟩,
        pt (yoneda.obj S.left)
          (((HodgeAtoms.schemeStackMap W.ι).app ⟨b⟩).toFunctor.obj x) =
          pt (yoneda.obj W.toScheme) x ≫ W.ι := by
      intro x
      rw [HodgeAtoms.schemeStackMap_def]
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ x
    have hthinS : ∀ {x y : (schemeStack S.left).toSchPseudofunctor.obj ⟨b⟩}
        (k l : x ⟶ y), k = l := by
      intro x y k l
      let x' : ULift.{1} (Discrete (b.unop ⟶ S.left)) := x
      let y' : ULift.{1} (Discrete (b.unop ⟶ S.left)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    have hthinW : ∀ {x y : (schemeStack W.toScheme).toSchPseudofunctor.obj ⟨b⟩}
        (k l : x ⟶ y), k = l := by
      intro x y k l
      let x' : ULift.{1} (Discrete (b.unop ⟶ W.toScheme)) := x
      let y' : ULift.{1} (Discrete (b.unop ⟶ W.toScheme)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    have hpre : ∀ {x y : (schemeStack W.toScheme).toSchPseudofunctor.obj ⟨b⟩},
        (((openMap.left).app ⟨b⟩).toFunctor.obj x ⟶ ((openMap.left).app ⟨b⟩).toFunctor.obj y) → (x ⟶ y) := by
      intro x y α
      exact homOfEq (yoneda.obj W.toScheme) ((cancel_mono W.ι).1 (((hpt x).symm.trans ((hom_eq (yoneda.obj S.left) α).trans (hpt y)))))
    exact { preimage := hpre, map_preimage := fun α => hthinS _ _, preimage_map := fun φ => hthinW _ _ }
  have hff : ∀ b : Scheme.{0}ᵒᵖ, ((j.left).app ⟨b⟩).toFunctor.FullyFaithful := by
    intro b
    have hπ := twoFiberProduct_pi1_fullyFaithful (ev.left.app ⟨b⟩).toFunctor
      (openMap.left.app ⟨b⟩).toFunctor (hGff b)
    haveI : ((j.left).app ⟨b⟩).toFunctor.Full := hπ.1
    haveI : ((j.left).app ⟨b⟩).toFunctor.Faithful := hπ.2
    exact CategoryTheory.Functor.FullyFaithful.ofFullyFaithful ((j.left).app ⟨b⟩).toFunctor
  exact isSeparatedStack_of_fibrewiseFullyFaithful j.left hff hM.2.1 hAlgU
    (fun T x => j.str_app T x)

end HodgeAtoms
