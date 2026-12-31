module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.glued_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.map_and_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.map_with_fixed_target
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.initial

/-!
# Gluing local affine coarse moduli spaces along a well-nigh affine cover

Stacks Project, Lemma 106.13.7 (Tag 0DUS) and Theorem 106.13.9 (Tag 0DUT): given a jointly
surjective family of representable, separated, étale, stabilizer-preserving morphisms from
well-nigh affine stacks `W_i` (with affine categorical moduli spaces `U_i`) to an algebraic stack
`X` (such a cover forces finite inertia of `X`, so that is not assumed), the `U_i` glue to an
algebraic space `M'` with an initial morphism `π' : X ⟶ M'`, étale jointly surjective `g_i : U_i ⟶ M'`, and for each `i` an invertible
modification between `f_i ≫ π'` and `w_i ≫ g_i` with the essential-surjectivity lifts from the
2-fibre product `X ×_{M'} U_i` to `W_i` (the essential-surjectivity part of the 2-cartesian squares).
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Gluing the affine categorical moduli spaces `U_i` of a jointly surjective well-nigh affine
étale stabilizer-preserving cover `f_i : W_i ⟶ X` of an algebraic stack `X`
(Stacks Project, Lemma 106.13.7 and Theorem 106.13.9, Tags 0DUS, 0DUT). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces"]
theorem glue_wellNighAffine_coarseSpaces (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (hW : ∀ i, IsAlgebraicStack (W i))
    (V : I → Scheme.{u})
    (hV : ∀ i, IsAffine (V i))
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) (W i))
    (hv : ∀ i, IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) yoneda q) (v i))
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_sep : ∀ i, IsRepresentableWith IsSeparatedHom (f i))
    (hf_stab : ∀ i, IsStabilizerPreserving (f i))
    (hf_cov : ∀ x : dmFiniteTypeProperStacks.points X,
      ∃ i : I, x ∈ Set.range (stackPointsMap (f i)))
    (U : I → Scheme.{u})
    (hU : ∀ i, IsAffine (U i))
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∃ (M' : AlgSpace.{u}) (π' : StackInGroupoids.Hom X (ofAlgSpace M'))
      (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M'),
      (∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom X (ofAlgSpace A)),
        ∃! d : M' ⟶ A,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (π'.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) ∧
      (∀ i, MorphismProperty.presheaf @Etale (g i).hom) ∧
      (∀ m : Points M'.obj, ∃ i : I, m ∈ Set.range (Points.map (g i).hom)) ∧
      (∀ i,
        let gSt : StackInGroupoids.Hom (schemeStack (U i)) (ofAlgSpace M') :=
          HodgeAtoms.Stack.ofPresheafHom (g i).hom
        letI : Category (StackInGroupoids.Hom (W i) (ofAlgSpace M')) :=
          Pseudofunctor.StrongTrans.homCategory
        ∃ comm : (f i).vcomp π' ≅ (w i).vcomp gSt,
          (∀ (L : Scheme.{u}) (y : X.toSchPseudofunctor.obj ⟨op L⟩) (uᵢ : L ⟶ U i),
            pt M'.obj ((π'.app ⟨op L⟩).toFunctor.obj y) = (g i).hom.app (op L) uᵢ →
            ∃ z : (W i).toSchPseudofunctor.obj ⟨op L⟩,
              ∃ _e : ((f i).app ⟨op L⟩).toFunctor.obj z ≅ y,
              pt (yoneda.obj (U i)) (((w i).app ⟨op L⟩).toFunctor.obj z) = uᵢ)) := by
  have hf_cov' : ∀ x : dmFiniteTypeProperStacks.points X,
      ∃ i : I, x ∈ Set.range (Classical.choose (stackPoints_map_continuous (f i))) := by
    intro x
    obtain ⟨i, hi⟩ := hf_cov x
    have hfun : Classical.choose (stackPoints_map_continuous (f i)) = stackPointsMap (f i) := by
      funext y
      refine Quot.ind (β := fun y' =>
        Classical.choose (stackPoints_map_continuous (f i)) y' = stackPointsMap (f i) y') ?_ y
      intro a
      exact ((Classical.choose_spec (stackPoints_map_continuous (f i))).2 a).trans
        (stackPointsMap_mk (f i) a.S a.isSpecOfField a.x).symm
    refine ⟨i, ?_⟩
    rw [hfun]
    exact hi
  have hv_exp : ∀ i (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (W i)),
      ∃ (R : SpaceRep (v i) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p := by
    intro i T t
    obtain ⟨R, hR⟩ := (hv i).2.2 T t
    obtain ⟨Z, e, p, he, hFin, hFlat, hLfp, hSurj⟩ :=
      exists_scheme_cover_of_yoneda_map hR
    exact ⟨R, Z, e, p, he, hFin, hFlat, hLfp, hSurj⟩
  obtain ⟨M', g, hEt, hCovM, hGlue⟩ :=
    glue_wellNighAffine_coarseSpaces_gluedSpace X hX W hW V hV v hv_exp f hf_et hf_sep
      hf_stab hf_cov' U hU w hw_init
  obtain ⟨π', hLocal⟩ :=
    glue_wellNighAffine_coarseSpaces_mapAndLifts X hX W hW V hV v hv f hf_et hf_sep
      hf_stab hf_cov' U hU w hw_init M' g hEt hCovM hGlue
  obtain ⟨hCart, hOverlap⟩ :=
    glueWellNighAffine_coarseSpaces_localCompatibility X hX W hW V hV v hv f hf_et hf_sep
      hf_stab hf_cov' U hU w hw_init M' π' g hEt hCovM hLocal
  refine ⟨M', π', g, ?_, hEt, hCovM, hLocal⟩
  exact glue_wellNighAffine_coarseSpaces_initial X W f hf_et hf_cov' U w hw_init M' π' g
    hEt hCovM hCart hOverlap

end HodgeAtoms.Stack
