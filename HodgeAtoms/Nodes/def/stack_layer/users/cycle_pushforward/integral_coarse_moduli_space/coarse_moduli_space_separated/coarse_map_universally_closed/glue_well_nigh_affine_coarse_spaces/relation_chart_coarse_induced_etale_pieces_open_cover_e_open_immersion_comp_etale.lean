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
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale_pieces_etale

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Step of
`glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_pieces_open_cover_e_open_immersion`:
for one saturated affine piece `O` of one double chart, in the pairwise double-chart
setting, with `Uk` affine, the piece inclusion `o` representable by open immersions of
schemes, the presentation `a` of `O` by the affine scheme `A` finite, flat, locally of
finite presentation and surjective on every represented base change, `wk` initial among
morphisms to algebraic spaces, and `ek : Uk ⟶ M` compatible with `c` through `o` and
`wk`, the composites `ek ≫ mi` and `ek ≫ mj` are etale. This is the one-piece case of
`glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesEtale`, applied
to the constant family over a one-element index type: the composite to `U'` (resp.
`U''`) is induced by the first (resp. second) projection from `O` to `W'` (resp.
`W''`), which is representable etale and stabilizer-preserving, hence etale by the
induced-etale theorem for well-nigh affine stacks. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_pieces_open_cover_e_open_immersion_comp_etale"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesOpenCover_eOpenImmersion_compEtale
    (X : StackInGroupoids.{u})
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
    (hw'_init : ∀ (A' : AlgSpace.{u}) (h : StackInGroupoids.Hom W' (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj U' ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (hw''_init : ∀ (A' : AlgSpace.{u}) (h : StackInGroupoids.Hom W'' (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj U'' ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w'').vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : Scheme.{u})
    (c : StackInGroupoids.Hom (twoFibreProductStack f' f'') (schemeStack M))
    (hc_init : ∀ (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (twoFibreProductStack f' f'') (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj M ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (mi : M ⟶ U') (mj : M ⟶ U'')
    (hmi : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mi).hom))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'').vcomp w')))
    (hmj : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp
        (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map mj).hom))
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' f'').vcomp w'')))
    (A : Scheme.{u}) (hA : IsAffine A)
    (O : StackInGroupoids.{u})
    (o : StackInGroupoids.Hom O (twoFibreProductStack f' f''))
    (a : StackInGroupoids.Hom (schemeStack A) O)
    (Uk : Scheme.{u})
    (wk : StackInGroupoids.Hom O (schemeStack Uk)) (ek : Uk ⟶ M)
    (hUk : IsAffine Uk)
    (ho_open : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep o t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (ha_fin : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) O),
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hwinit : ∀ (B : AlgSpace.{u}) (h : StackInGroupoids.Hom O (ofAlgSpace B)),
      ∃! δ : AlgSpace.ofScheme.obj Uk ⟶ B,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)) h))
    (hcompat : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((o).vcomp c)
      ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek))))) :
    Etale (ek ≫ mi) ∧ Etale (ek ≫ mj) := by
  obtain ⟨hi, hj⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesEtale
      X hX W' W'' hW' hW'' V' V'' hV' hV'' v' v'' hv' hv'' f' f''
      hf'_et hf'_sep hf'_stab hf''_et hf''_sep hf''_stab
      U' U'' hU' hU'' w' w'' hw'_init hw''_init M c hc_init mi mj hmi hmj
      (ULift.{u} Unit) (fun _ => Uk) (fun _ => ek) (fun _ => O) (fun _ => o)
      (fun _ => wk) (fun _ => A) (fun _ => hA) (fun _ => a) (fun _ => hUk)
      (fun _ => ho_open) (fun _ => ha_fin) (fun _ => hwinit) (fun _ => hcompat)
  exact ⟨hi ⟨()⟩, hj ⟨()⟩⟩

end HodgeAtoms.Stack
