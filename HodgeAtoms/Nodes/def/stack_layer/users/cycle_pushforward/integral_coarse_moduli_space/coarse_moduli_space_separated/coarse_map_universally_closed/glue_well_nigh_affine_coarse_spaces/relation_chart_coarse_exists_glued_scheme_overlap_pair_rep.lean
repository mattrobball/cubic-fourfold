module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_rep_backward
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_rep_forward

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The representing step for the pairwise overlap coarse scheme: given the atlas
and the open overlap schemes `V i j` with their epi covers `q i j`, a scheme `T` maps
to `V i j` over `U i` and `U j` exactly when the given object of `O i` over `T` and
morphism to `U j` come from a common object of the double chart. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_rep"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairRep
    (X W' W'' : StackInGroupoids.{u})
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (S : Scheme.{u})
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f''))
    (hsrep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k)) (ι : ∀ k, A k ⟶ S)
    (hιopen : ∀ k, IsOpenImmersion (ι k))
    (hιcov : ∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x)
    (hsat : ∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂))
    (O : K → StackInGroupoids.{u})
    (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hcart : ∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
      (ofPresheafHom (yoneda.map (ι k))) (o k) s)
    (hopen : ∀ k (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (hfin : ∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (P : K → K → Scheme.{u}) (πi : ∀ i j, P i j ⟶ A i) (πj : ∀ i j, P i j ⟶ A j)
    (qq : ∀ k, A k ⟶ U k)
    (hqq : ∀ k, pt (yoneda.obj (U k))
        (((w k).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k)
    (hfac : ∀ i j, πi i j ≫ ι i = πj i j ≫ ι j)
    (huniv : ∀ i j (T : Scheme.{u}) (ti : T ⟶ A i) (tj : T ⟶ A j),
      ti ≫ ι i = tj ≫ ι j →
      ∃! u : T ⟶ P i j, u ≫ πi i j = ti ∧ u ≫ πj i j = tj)
    (hatlas : ∀ i j, ∃ (zi : (O i).toSchPseudofunctor.obj ⟨op (P i j)⟩)
      (zj : (O j).toSchPseudofunctor.obj ⟨op (P i j)⟩)
      (_e : ((o i).app ⟨op (P i j)⟩).toFunctor.obj zi ≅
        ((o j).app ⟨op (P i j)⟩).toFunctor.obj zj),
      pt (yoneda.obj (U i)) (((w i).app ⟨op (P i j)⟩).toFunctor.obj zi) =
        πi i j ≫ qq i ∧
      pt (yoneda.obj (U j)) (((w j).app ⟨op (P i j)⟩).toFunctor.obj zj) =
        πj i j ≫ qq j ∧
      zi = ((a i).app ⟨op (P i j)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (πi i j))) ∧
      zj = ((a j).app ⟨op (P i j)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (πj i j))))
    (V : K → K → Scheme.{u})
    (f : ∀ i j, V i j ⟶ U i) (g : ∀ i j, V i j ⟶ U j)
    (q : ∀ i j, P i j ⟶ V i j)
    (hVopen : ∀ i j, IsOpenImmersion (f i j) ∧ IsOpenImmersion (g i j))
    (hq : ∀ i j, Surjective (q i j) ∧
      (∀ x, Function.Injective ((q i j).stalkMap x)) ∧
      q i j ≫ f i j = πi i j ≫ qq i ∧ q i j ≫ g i j = πj i j ≫ qq j) :
    ∀ (i j : K) (T : Scheme.{u}) (zᵢ : (O i).toSchPseudofunctor.obj ⟨op T⟩)
        (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((o j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
        ∃ v : T ⟶ V i j,
          v ≫ f i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          v ≫ g i j = uⱼ := by
  intro i j T zᵢ uⱼ
  constructor
  · intro h
    exact glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairRepForward
      X W' W'' f' f'' S s hsrep K A hA ι hιopen hιcov hsat O o a hcart hopen hfin U w hwinit
      P πi πj qq hqq hfac huniv hatlas V f g q hVopen hq i j T zᵢ uⱼ h
  · intro hv
    exact glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairRepBackward
      X W' W'' f' f'' S s hsrep K A hA ι hιopen hιcov hsat O o a hcart hopen hfin U w hwinit
      P πi πj qq hqq hfac huniv hatlas V f g q hVopen hq i j T zᵢ uⱼ hv

end HodgeAtoms.Stack
