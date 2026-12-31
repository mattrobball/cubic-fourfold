module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api

public import HodgeAtoms.Nodes.«def».stack_layer.flat_stack_hom_descent
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_tuples
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.level_closed.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

universe u


set_option backward.isDefEq.respectTransparency false in
theorem relativeCechSquareSourceMap_isTwoCartesian
    {X S : Scheme.{u}} (f : X ⟶ S)
    (hX : IsAlgebraicStack (schemeStack X)) (hS : IsAlgebraicStack (schemeStack S))
    (a : SmoothAtlas (schemeStack X).toSchPseudofunctor)
    (b : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (k : a.U ⟶ b.U) (e : ofPresheafHom (yoneda.map k) ≫ b.map ≅ a.map ≫ ofPresheafHom (yoneda.map f))
    (h : IsTwoCartesian (A := schemeStack a.U) (B := schemeStack X) (C := schemeStack b.U)
      (D := schemeStack S) a.map (schemeStackMap k) (schemeStackMap f) b.map)
    (n : SemiSimplexCategoryᵒᵖ) :
    let idX := 𝟙 (schemeStack X).toSchPseudofunctor
    let idS := 𝟙 (schemeStack S).toSchPseudofunctor
    let hIdX := stackIdentity_isRepresentable (schemeStack X)
    let hIdS := stackIdentity_isRepresentable (schemeStack S)
    let g : (schemeStack X).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := schemeStackMap f
    let cell := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let d := relativeCechSquareSourceMap hS hX idS idX hIdS hIdX g g cell b a k e
    let π := relativeCechSourceAugmentation hS idS hIdS b n
    let α := relativeCechSourceAugmentation hX idX hIdX a n
    IsTwoCartesian (A := ofAlgSpace ((relativeCechAlgebraicSpaceModels hX idX hIdX a n).1.1)) (B := schemeStack X)
      (C := ofAlgSpace ((relativeCechAlgebraicSpaceModels hS idS hIdS b n).1.1))
      (D := schemeStack S) α (ofPresheafHom (d.app n).hom) g π := by
  intro idX idS hIdX hIdS g cell d π α
  obtain ⟨c, hc⟩ := h.exists_lift_isEquivalence
  have δ := relativeCechSquareSourceAugmentationCell hS hX idS idX hIdS hIdX g g cell b a k e n
  refine isTwoCartesian_of_lift_isEquivalence _ _ _ _ δ.symm ?_
  intro W
  let P := (relativeCechAlgebraicSpaceModels hX idX hIdX a n).1.2
  let Q := (relativeCechAlgebraicSpaceModels hS idS hIdS b n).1.2
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g π α
    (ofPresheafHom (d.app n).hom) δ.symm
  let F := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g b.map a.map (schemeStackMap k) c
  have ds (T : Scheme.{u}) : IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨W⟩) :=
    Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (yoneda.obj T) ⟨W⟩
  have da (T : AlgSpace.{u}) : IsDiscrete ((ofAlgSpace T).toSchPseudofunctor.obj ⟨W⟩) :=
    Pseudofunctor.isDiscrete_ofPresheaf_obj.{u + 1} (AlgSpace.toPresheaf.obj T) ⟨W⟩
  have := ds a.U
  have := ds b.U
  have := ds X
  have := ds S
  have := da (relativeCechAlgebraicSpaceModels hX idX hIdX a n).1.1
  have := da (relativeCechAlgebraicSpaceModels hS idS hIdS b n).1.1
  refine cechTuple_isEquivalence (Fin (n.unop.len + 1)) (a.map.app ⟨W⟩).toFunctor
    (b.map.app ⟨W⟩).toFunctor (g.app ⟨W⟩).toFunctor (F.app ⟨W⟩).toFunctor (hc W)
    (P.inv.app ⟨W⟩).toFunctor (P.isEquivalence_inv_app ⟨W⟩)
    (Q.inv.app ⟨W⟩).toFunctor (Q.isEquivalence_inv_app ⟨W⟩)
    (π.app ⟨W⟩).toFunctor (L.app ⟨W⟩).toFunctor (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) ?_
  rintro ⟨⟨x⟩⟩ i
  obtain ⟨q, hq⟩ := relativeCechSquareSourceMap_hasPoints hS hX idS idX hIdS hIdX g g cell b a k e
  obtain ⟨z⟩ := relativeCechSquareSourceHasPointsAtForStacks_iff.mp
    ((relativeCechSquareHasPoints_iff.mp hq n W).1) x
  rw [relativeCechSquarePoint_eq] at z
  exact IsDiscrete.eq_of_hom (z.hom.snd i)

set_option backward.isDefEq.respectTransparency false in
theorem isLocallySurjective_chartClosedBaseChange
    {X S : Scheme.{u}} (f : X ⟶ S) [AlgebraicGeometry.IsClosedImmersion f]
    (hX : IsAlgebraicStack (schemeStack X)) (hS : IsAlgebraicStack (schemeStack S))
    (a : SmoothAtlas (schemeStack X).toSchPseudofunctor)
    (b : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (k : a.U ⟶ b.U) (e : ofPresheafHom (yoneda.map k) ≫ b.map ≅ a.map ≫ ofPresheafHom (yoneda.map f))
    (h : IsTwoCartesian (A := schemeStack a.U) (B := schemeStack X) (C := schemeStack b.U)
      (D := schemeStack S) a.map (schemeStackMap k) (schemeStackMap f) b.map) :
    let idX := 𝟙 (schemeStack X).toSchPseudofunctor
    let idS := 𝟙 (schemeStack S).toSchPseudofunctor
    let hIdX := stackIdentity_isRepresentable (schemeStack X)
    let hIdS := stackIdentity_isRepresentable (schemeStack S)
    let g : (schemeStack X).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := schemeStackMap f
    let cell := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let d := relativeCechSquareSourceMap hS hX idS idX hIdS hIdX g g cell b a k e
    Sheaf.IsLocallySurjective (SimplicialSpaceEtaleSite.ringedToposMorphism d
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)).structureMap := by
  intro idX idS hIdX hIdS g cell d
  apply isLocallySurjective_structureMap_of_levelClosed d
  intro n
  exact isClosedImmersion_top_of_isTwoCartesian
    (isTwoCartesian_swap (relativeCechSquareSourceMap_isTwoCartesian f hX hS a b k e h n))
    (schemeStackMap_isClosedImmersion f)

end HodgeAtoms.Stack
