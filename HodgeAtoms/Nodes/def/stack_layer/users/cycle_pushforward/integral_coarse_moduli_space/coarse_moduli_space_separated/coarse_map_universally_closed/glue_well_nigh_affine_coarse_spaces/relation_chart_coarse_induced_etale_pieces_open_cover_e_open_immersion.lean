module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale_pieces_open_cover_e_open_immersion_comp_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.induced_etale_well_nigh_affine_target
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale_projections
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_induced_etale_pieces_open_cover_e_open_immersion_universally_injective
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Step of
`glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_pieces_open_cover`:
for one saturated affine piece `O` of one double chart (in the pairwise setting of that node,
with the presentation scheme `S`, the saturated affine open `A` of `S`, the 2-cartesian square
cutting out `O`, the affine coarse scheme `Uk` of `O` with its integral surjective comparison
`qk : A ⟶ Uk`, and the comparison morphism `ek : Uk ⟶ M` compatible with `c` through `o` and
`wk`), the comparison morphism `ek` is an open immersion. The extra piece hypotheses over
mere initiality of `c` and `wk` are the well-nigh affine presentation of `O` by `A`, the
finite flat surjective presentation `s` of the double chart by `S`, the saturation of `A` for
`s`, and the compatibility of the projections and of `mi`, `mj` in the double-chart setting.
Proof route: the projections from `O` to `W'` and `W''` are representable etale and
stabilizer-preserving, so the composites of `ek` with `mi` and with `mj` are etale by the
induced-etale theorem for well-nigh affine stacks (the comp-etale step); `mi` is etale
by Tag 0DUS applied to the first projection (the well-nigh-affine-target induced-etale
step, with the projections step giving its representable etale separated
stabilizer-preserving hypotheses), so etale cancellation for `ek ≫ mi` gives etaleness of
`ek`; and `ek` is universally injective because the coarse map of a well-nigh affine
stack is injective on geometric points, with saturation of `A` for `s` identifying the
points of `S` (the universally-injective step). An etale universally injective morphism
of schemes is an open immersion. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_pieces_open_cover_e_open_immersion"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesOpenCover_eOpenImmersion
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
    (S : Scheme.{u}) (qS : S ⟶ V')
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f''))
    (A : Scheme.{u}) (hA : IsAffine A) (ι : A ⟶ S)
    (O : StackInGroupoids.{u})
    (o : StackInGroupoids.Hom O (twoFibreProductStack f' f''))
    (a : StackInGroupoids.Hom (schemeStack A) O)
    (Uk : Scheme.{u})
    (wk : StackInGroupoids.Hom O (schemeStack Uk)) (qk : A ⟶ Uk) (ek : Uk ⟶ M)
    (hqS_et : Etale qS) (hqS_sep : IsSeparated qS)
    (hmodfst : Nonempty (Pseudofunctor.StrongTrans.Modification
      (s.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f''))
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map qS)).vcomp v')))
    (hs_rep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hιopen : IsOpenImmersion ι)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A, w ≫ ι = u₁) ↔ ∃ w : T ⟶ A, w ≫ ι = u₂))
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) a
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)) o s)
    (ho_open : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep o t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (ha_fin : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) O),
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hOalg : IsAlgebraicStack O) (hUk : IsAffine Uk)
    (hwinit : ∀ (B : AlgSpace.{u}) (h : StackInGroupoids.Hom O (ofAlgSpace B)),
      ∃! δ : AlgSpace.ofScheme.obj Uk ⟶ B,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)) h))
    (hqint : IsIntegralHom qk) (hqsurj : Surjective qk)
    (hmodawq : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((a).vcomp wk) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map qk))))
    (hcompat : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((o).vcomp c)
      ((wk).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ek))))) :
    IsOpenImmersion ek := by
  obtain ⟨hcomp, -⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesOpenCover_eOpenImmersion_compEtale
      X hX W' W'' hW' hW'' V' V'' hV' hV'' v' v'' hv' hv'' f' f''
      hf'_et hf'_sep hf'_stab hf''_et hf''_sep hf''_stab
      U' U'' hU' hU'' w' w'' hw'_init hw''_init M c hc_init mi mj hmi hmj
      A hA O o a Uk wk ek hUk ho_open ha_fin hwinit hcompat
  obtain ⟨hfirst_et, hfirst_sep, hfirst_stab, -, -, -⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_projections
      X W' W'' f' f''
      hf'_et hf'_sep hf'_stab hf''_et hf''_sep hf''_stab
  have hmi_et : Etale mi :=
    (coarseInduced_etale_of_wellNighAffineTarget (twoFibreProductStack f' f'') W'
      V' hV' v' hv' U' hU' w' hw'_init M c hc_init
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' f'')
      hfirst_et hfirst_sep hfirst_stab mi hmi).1
  have huniv :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesOpenCover_eOpenImmersion_universallyInjective
      X hX W' W'' hW' hW'' V' V'' hV' hV'' v' v'' hv' hv'' f' f''
      hf'_et hf'_sep hf'_stab hf''_et hf''_sep hf''_stab
      U' U'' hU' hU'' w' w'' hw'_init hw''_init M c hc_init mi mj hmi hmj
      S qS s A hA ι O o a Uk wk qk ek
      hqS_et hqS_sep hmodfst hs_rep hιopen hsat hcart ho_open ha_fin
      hOalg hUk hwinit hqint hqsurj hmodawq hcompat
  haveI : Etale mi := hmi_et
  haveI : Etale (ek ≫ mi) := hcomp
  haveI : Etale ek := Etale.of_comp ek mi
  haveI : UniversallyInjective ek := huniv
  exact IsOpenImmersion.of_etale_of_universallyInjective ek

end HodgeAtoms.Stack
