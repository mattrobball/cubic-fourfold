module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_pieces
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_points_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.initial
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Existence of the coarse scheme of one double chart `W' ×_X W''`: a scheme `M` with an
initial morphism from the 2-fibre product to algebraic spaces. This is the glueing step of
Stacks Project, Theorem 106.13.9 (Tag 0DUT): the base-change scheme of `relation_chart_presentation`
is covered by saturated affine opens, the corresponding open substacks of the double chart are
well-nigh affine, their affine coarse schemes glue to `M`, and initiality is checked on the pieces.
No étale maps to the chart coarse schemes are asserted here; those are
`glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExists (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (W' W'' : StackInGroupoids.{u})
    (hW' : IsAlgebraicStack W') (hW'' : IsAlgebraicStack W'')
    (V' V'' : Scheme.{u})
    (hV' : IsAffine V') (hV'' : IsAffine V'')
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v'' : StackInGroupoids.Hom (schemeStack V'') W'')
    (hv' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
      ∃ (R : SpaceRep v' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hv'' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W''),
      ∃ (R : SpaceRep v'' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (hf'_et : IsRepresentableWith (HoldsViaSome @Etale) f')
    (hf'_sep : IsRepresentableWith IsSeparatedHom f')
    (hf'_stab : IsStabilizerPreserving f')
    (hf''_et : IsRepresentableWith (HoldsViaSome @Etale) f'')
    (hf''_sep : IsRepresentableWith IsSeparatedHom f'')
    (hf''_stab : IsStabilizerPreserving f'') :
    ∃ (M : Scheme.{u})
      (c : StackInGroupoids.Hom (twoFibreProductStack f' f'') (schemeStack M)),
      ∀ (A : AlgSpace.{u})
        (h : StackInGroupoids.Hom (twoFibreProductStack f' f'') (ofAlgSpace A)),
        ∃! d : AlgSpace.ofScheme.obj M ⟶ A,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h) := by
  obtain ⟨S, _q, _hqEt, _hqSep, s, _hmod, hsrep, K, A, hA, ι, hιopen, hιcov, hsat, O, o, a,
    hcartS, hopen, hfin, U, w, _qq, hUaff, _hqqint, _hqqmod, hwinit⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsPieces X hX W' W'' hW' hW''
      V' V'' hV' hV'' v' v'' hv' hv'' f' f'' hf'_et hf'_sep hf'_stab hf''_et hf''_sep
      hf''_stab
  obtain ⟨hpts, hf_et, hf_sep, hf_stab⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsPointsRep X W' W'' f' f'' S s
      hsrep K A ι hιcov O o a hcartS hopen
  obtain ⟨M, jj, _hjopen, hEt, hCovM, hGlue⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedScheme X W' W'' f' f'' S s
      hsrep K A hA ι hιopen hιcov hsat O o a hcartS hopen hfin U w hwinit
  have hDalg : IsAlgebraicStack (twoFibreProductStack f' f'') :=
    twoFibreProduct_isAlgebraicStack f' f'' hW' hX hW''
  have hOalg : ∀ k, IsAlgebraicStack (O k) := fun k =>
    isAlgebraicStack_of_open_substack (o k) hDalg
      ⟨(O k).isGroupoid, (twoFibreProductStack f' f'').isGroupoid, fun T t => by
        obtain ⟨R, Z, e, p, h⟩ := hopen k T t
        exact ⟨R, Z, e, p, h⟩⟩
  have hvmap : ∀ k, IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) (a k) := by
    intro k
    refine ⟨(schemeStack (A k)).isGroupoid, (O k).isGroupoid, fun T t => ?_⟩
    obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hfin k T t
    exact ⟨R, ⟨Z, T, p, ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩,
      ⟨Arrow.isoMk e (Iso.refl _) (by simp [hcomm])⟩⟩⟩
  have hf_cov : ∀ x : dmFiniteTypeProperStacks.points (twoFibreProductStack f' f''),
      ∃ k, x ∈ Set.range (Classical.choose (stackPoints_map_continuous (o k))) := by
    intro x
    obtain ⟨k, hk⟩ := hpts x
    refine ⟨k, ?_⟩
    have hfun : Classical.choose (stackPoints_map_continuous (o k)) =
        stackPointsMap (o k) := by
      funext y
      refine Quot.ind (β := fun y' =>
        Classical.choose (stackPoints_map_continuous (o k)) y' =
          stackPointsMap (o k) y') ?_ y
      intro a'
      exact ((Classical.choose_spec (stackPoints_map_continuous (o k))).2 a').trans
        (stackPointsMap_mk (o k) a'.S a'.isSpecOfField a'.x).symm
    rw [hfun]
    exact hk
  obtain ⟨c, hcart, hagree⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsCartesian
      (twoFibreProductStack f' f'') hDalg O hOalg A hA a hvmap o hf_et hf_sep hf_stab
      hf_cov U hUaff w hwinit M jj hEt hCovM hGlue
  refine ⟨M, c, ?_⟩
  intro A' h
  exact glue_wellNighAffine_coarseSpaces_initial (twoFibreProductStack f' f'') O o hf_et
    hf_cov U w hwinit (AlgSpace.ofScheme.obj M) c (fun k => AlgSpace.ofScheme.map (jj k))
    hEt hCovM hcart hagree A' h

end HodgeAtoms.Stack
