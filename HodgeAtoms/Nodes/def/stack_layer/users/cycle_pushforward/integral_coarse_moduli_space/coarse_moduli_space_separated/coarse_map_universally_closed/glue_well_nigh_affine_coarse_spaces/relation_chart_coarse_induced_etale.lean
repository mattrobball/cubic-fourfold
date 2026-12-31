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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale_projections

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The maps induced on coarse schemes by the two projections of one double chart: given the
coarse scheme `M` of `W' ×_X W''` from
`glue_wellNighAffine_coarseSpaces_relationChartCoarseExists`, the unique maps `M ⟶ U'` and
`M ⟶ U''` supplied by initiality are étale. This is Stacks Project, Tag 0DUS, applied to the
two projections: the projections are representable étale separated by base change of `f''`
(resp. `f'`) and stabilizer-preserving because `f'` and `f''` are (the projections step), and
only the targets `W'` and `W''` need to be well-nigh affine - Tag 0DUQ alone does not apply,
since `W' ×_X W''` need not be well-nigh affine. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale (X : StackInGroupoids.{u})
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
    (hf''_stab : IsStabilizerPreserving f'')
    (U' U'' : Scheme.{u})
    (hU' : IsAffine U') (hU'' : IsAffine U'')
    (w' : StackInGroupoids.Hom W' (schemeStack U'))
    (w'' : StackInGroupoids.Hom W'' (schemeStack U''))
    (hw'_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U' ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (hw''_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W'' (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U'' ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w'').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : Scheme.{u})
    (c : StackInGroupoids.Hom (twoFibreProductStack f' f'') (schemeStack M))
    (hc_init : ∀ (A : AlgSpace.{u})
      (h : StackInGroupoids.Hom (twoFibreProductStack f' f'') (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∃ (mi : M ⟶ U') (mj : M ⟶ U''),
      Etale mi ∧ Etale mj ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((c).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mi).hom))
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'').vcomp w')) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((c).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mj).hom))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'').vcomp w'')) := by
  obtain ⟨di, hdi, -⟩ := hc_init (AlgSpace.ofScheme.obj U')
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'').vcomp w')
  obtain ⟨dj, hdj, -⟩ := hc_init (AlgSpace.ofScheme.obj U'')
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'').vcomp w'')
  let mi := AlgSpace.ofScheme.preimage di
  let mj := AlgSpace.ofScheme.preimage dj
  have hei : AlgSpace.ofScheme.map mi = di := Functor.map_preimage _ _
  have hej : AlgSpace.ofScheme.map mj = dj := Functor.map_preimage _ _
  rw [← hei] at hdi
  rw [← hej] at hdj
  obtain ⟨hfirst_et, hfirst_sep, hfirst_stab, hsecond_et, hsecond_sep, hsecond_stab⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_projections
      X W' W'' f' f''
      hf'_et hf'_sep hf'_stab hf''_et hf''_sep hf''_stab
  have hiet : Etale mi :=
    (coarseInduced_etale_of_wellNighAffineTarget (twoFibreProductStack f' f'') W'
      V' hV' v' hv' U' hU' w' hw'_init M c hc_init
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'')
      hfirst_et hfirst_sep hfirst_stab mi hdi).1
  have hjet : Etale mj :=
    (coarseInduced_etale_of_wellNighAffineTarget (twoFibreProductStack f' f'') W''
      V'' hV'' v'' hv'' U'' hU'' w'' hw''_init M c hc_init
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'')
      hsecond_et hsecond_sep hsecond_stab mj hdj).1
  exact ⟨mi, mj, hiet, hjet, hdi, hdj⟩

end HodgeAtoms.Stack
