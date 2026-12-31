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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_glue

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The affine coarse schemes `U k` of the saturated pieces of the double chart glue along
the coarse schemes of the overlaps `O i × O j` (open subschemes of both `U i` and `U j`,
identified by the initiality of the `w k` and the saturation of the `A k`) to a scheme `M`:
the inclusions are open immersions, jointly surjective on points, and a point of `U i`
coming from `O i` agrees with a point of `U j` in `M` exactly when it comes from a point of
`O j` over the same point of the double chart. This is the scheme glueing step of Stacks
Project, Theorem 106.13.9 (Tag 0DUT), for
`glue_wellNighAffine_coarseSpaces_relationChartCoarseExists`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedScheme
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
    ∃ (M : Scheme.{u}) (jj : ∀ k, U k ⟶ M),
      (∀ k, IsOpenImmersion (jj k)) ∧
      (∀ k, MorphismProperty.presheaf @Etale (AlgSpace.ofScheme.map (jj k)).hom) ∧
      (∀ m : Points (AlgSpace.ofScheme.obj M).obj,
        ∃ k, m ∈ Set.range (Points.map (AlgSpace.ofScheme.map (jj k)).hom)) ∧
      (∀ (i j : K) (T : Scheme.{u}) (zᵢ : (O i).toSchPseudofunctor.obj ⟨op T⟩)
        (uⱼ : T ⟶ U j),
        (AlgSpace.ofScheme.map (jj i)).hom.app (op T)
            (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) =
          (AlgSpace.ofScheme.map (jj j)).hom.app (op T) uⱼ ↔
        ∃ (zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((o j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) := by
  obtain ⟨V, f, g, hVopen, hrep, t, htf, htg, hdiag, htid, t', htfac, hcoc⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlap
      X W' W'' f' f'' S s hsrep K A hA ι hιopen hιcov hsat O o a hcart hopen hfin U w hwinit
  obtain ⟨M, jj, hjopen, hEt, hCovM, hAgree⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeGlue
      (K := K) (U := U) (V := V) (f := f) (g := g)
      hVopen t htf htg hdiag htid t' htfac hcoc
  refine ⟨M, jj, hjopen, hEt, hCovM, fun i j T zᵢ uⱼ => ?_⟩
  rw [hAgree i j T (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ)) uⱼ]
  exact (hrep i j T zᵢ uⱼ).symm

end HodgeAtoms.Stack
