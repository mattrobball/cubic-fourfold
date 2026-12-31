module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_levels_algebraic_space
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.strictify_represented_diagram

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- Choose the algebraic spaces representing the Čech levels, with their equivalences. -/
def relativeCechAlgebraicSpaceModels (n : SemiSimplexCategoryᵒᵖ) :
    (Σ A : AlgSpace.{u}, Bicategory.Equivalence ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj A))) ×
    (Σ B : AlgSpace.{u}, Bicategory.Equivalence ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 S.toSchPseudofunctor) a.map).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (AlgSpace.toPresheaf.obj B))) :=
  let h := relativeCechLevelsAlgebraicSpace hS f hf a n
  (⟨h.1.choose, Classical.choice h.1.choose_spec⟩,
    ⟨h.2.choose, Classical.choice h.2.choose_spec⟩)

/-- The source level maps to X by the first projection of the 2-fibre product
formed from the relative Čech diagonal and the indexed power of the atlas map. -/
def relativeCechSourceAugmentation (n : SemiSimplexCategoryᵒᵖ) :
    (ofAlgSpace (((strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map) (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1) (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))).obj n)).toSchPseudofunctor ⟶
      X.toSchPseudofunctor :=
  (relativeCechAlgebraicSpaceModels hS f hf a n).1.2.inv ≫
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (f ≫ relativeCechPowerDiagonal (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
      (relativeCechPowerHom (Fin (n.unop.len + 1)) a.map)

set_option maxHeartbeats 850000 in
/-- Each transported face map commutes with the augmentation to X. -/
@[no_expose]
def relativeCechSourceAugmentationNaturality {i j : SemiSimplexCategoryᵒᵖ} (r : i ⟶ j) :
    HodgeAtoms.Stack.ofPresheafHom
        (((strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) f a.map) (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1) (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))).map r).hom ≫
      relativeCechSourceAugmentation hS f hf a j ≅ relativeCechSourceAugmentation hS f hf a i := by
  let e := (relativeCechAlgebraicSpaceModels hS f hf a i).1.2
  let d := (relativeCechAlgebraicSpaceModels hS f hf a j).1.2
  let q := relativeCechReindex.{u + 1, u, u, u + 1} (C := Scheme.{u})
    (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k) f a.map
  let p := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (f ≫ relativeCechPowerDiagonal (Fin (j.unop.len + 1)) S.toSchPseudofunctor)
    (relativeCechPowerHom (Fin (j.unop.len + 1)) a.map)
  refine whiskerRightIso (mapNatTransHomOfStrongTransIso (e.inv ≫ q ≫ d.hom)) (d.inv ≫ p) ≪≫ ?_
  exact associator e.inv (q ≫ d.hom) (d.inv ≫ p) ≪≫
    whiskerLeftIso e.inv (associator q d.hom (d.inv ≫ p)) ≪≫
    whiskerLeftIso e.inv (whiskerLeftIso q ((associator d.hom d.inv p).symm ≪≫
      whiskerRightIso d.unit.symm p ≪≫ leftUnitor p)) ≪≫
    whiskerLeftIso e.inv (relativeCechLevelProjectionReindex.{u + 1, u, u, u + 1}
      (C := Scheme.{u})
      (fun k => (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).map r.unop k) f a.map)


end HodgeAtoms.Stack
