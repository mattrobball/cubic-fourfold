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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_initial

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The coarse scheme of a pairwise overlap `O i ×_D O j` of the saturated pieces of the
double chart: it is a scheme `V i j` openly immersing into both coarse schemes `U i` and
`U j`, with an initial morphism `wV i j` from the overlap stack, compatible with both
projections followed by the coarse maps, and representing pairs `(z_i, u_j)` coming from a
common object of the double chart. This is the pair step of
`glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlap`: the
overlap is an open substack of `O i` saturated for the presentation by
`A i ×_S A j`, so its coarse scheme is the open subscheme of `U i` cut out by saturation,
identified by the initiality of the `w k` with the corresponding open subscheme of
`U j`. The two tautological objects exist over a surjective cover of `V i j` with
injective stalk maps (the atlas of the overlap; such a cover is an epimorphism and stays
one after base change along open immersions), not over `V i j` itself: the coarse morphism
of the overlap need not have a section. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPair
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
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∃ (V : K → K → Scheme.{u})
      (f : ∀ i j, V i j ⟶ U i) (g : ∀ i j, V i j ⟶ U j)
      (wV : ∀ i j, StackInGroupoids.Hom (twoFibreProductStack (o i) (o j))
        (schemeStack (V i j))),
      (∀ i j, IsOpenImmersion (f i j) ∧ IsOpenImmersion (g i j)) ∧
      (∀ i j (A' : AlgSpace.{u})
        (h : StackInGroupoids.Hom (twoFibreProductStack (o i) (o j)) (ofAlgSpace A')),
        ∃! d : AlgSpace.ofScheme.obj (V i j) ⟶ A',
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((wV i j).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) ∧
      (∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((wV i j).vcomp (ofPresheafHom (yoneda.map (f i j))))
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (o i) (o j)).vcomp (w i)))) ∧
      (∀ i j, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((wV i j).vcomp (ofPresheafHom (yoneda.map (g i j))))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (o i) (o j)).vcomp (w j)))) ∧
      (∀ (i j : K) (T : Scheme.{u}) (zᵢ : (O i).toSchPseudofunctor.obj ⟨op T⟩)
        (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((o j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
        ∃ v : T ⟶ V i j,
          v ≫ f i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          v ≫ g i j = uⱼ) ∧
      (∀ i j, ∃ (T : Scheme.{u}) (q : T ⟶ V i j), Surjective q ∧
        (∀ x, Function.Injective (q.stalkMap x)) ∧
        ∃ (zᵢ : (O i).toSchPseudofunctor.obj ⟨op T⟩)
          (zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((o j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) = q ≫ f i j ∧
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = q ≫ g i j) := by
  obtain ⟨P, πi, πj, qq, hqq, hfac, huniv, hatlas⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairAtlas
      X W' W'' f' f'' S s hsrep K A hA ι hιopen hιcov hsat O o a hcart hopen hfin U w hwinit
  obtain ⟨V, f, g, q, hVopen, hq⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpen
      X W' W'' f' f'' S s hsrep K A hA ι hιopen hιcov hsat O o a hcart hopen hfin U w hwinit P πi πj qq hqq hfac huniv hatlas
  have hrep :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairRep
      X W' W'' f' f'' S s hsrep K A hA ι hιopen hιcov hsat O o a hcart hopen hfin U w hwinit P πi πj qq hqq hfac huniv hatlas V f g q hVopen hq
  obtain ⟨wV, hinit, hcompatf, hcompatg⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairInitial
      X W' W'' f' f'' S s hsrep K A hA ι hιopen hιcov hsat O o a hcart hopen hfin U w hwinit P πi πj qq hqq hfac huniv hatlas V f g q hVopen hq hrep
  refine ⟨V, f, g, wV, hVopen, hinit, hcompatf, hcompatg, hrep, ?_⟩
  intro i j
  obtain ⟨zi, zj, e, hzi, hzj, -, -⟩ := hatlas i j
  exact ⟨P i j, q i j, (hq i j).1, (hq i j).2.1, zi, zj, e,
    by rw [hzi, (hq i j).2.2.1], by rw [hzj, (hq i j).2.2.2]⟩

end HodgeAtoms.Stack
