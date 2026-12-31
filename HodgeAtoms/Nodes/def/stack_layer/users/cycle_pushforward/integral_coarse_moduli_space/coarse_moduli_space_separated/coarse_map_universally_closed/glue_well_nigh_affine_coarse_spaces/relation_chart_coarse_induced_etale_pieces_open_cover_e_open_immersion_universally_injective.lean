module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_d_open_immersion_geom_inj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_geometric_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.universally_injective_of_geometric_injective

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Step of
`glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_pieces_open_cover_e_open_immersion`:
for one saturated affine piece `O` of one double chart (in the pairwise setting, with
the presentation scheme `S`, the saturated affine open `A` of `S`, the 2-cartesian
square cutting out `O`, the affine coarse scheme `Uk` of `O` with its integral
surjective comparison `qk : A ⟶ Uk`, and the comparison morphism `ek : Uk ⟶ M`
compatible with `c` through `o` and `wk`), the comparison morphism `ek` is universally
injective. The coarse map `c` of the double chart is injective on geometric points
(`relation_chart_coarse_geometric_injective`: the two chart coarse maps are injective
on geometric points by Stacks Project, Lemma 106.13.4 and Tag 0DUR, and the
stabilizer-preserving `f'` adjusts the first component isomorphism to be compatible
over `X`); the geometric-point injectivity step for the piece `O`
(`..._d_open_immersion_geom_inj`, through the well-nigh affine presentation `a` of
`O` and the open representable `o`) then gives injectivity of `ek` on geometric
points, and geometric injectivity implies universal injectivity
(`universally_injective_of_geometric_injective`). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_induced_etale_pieces_open_cover_e_open_immersion_universally_injective"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseInducedEtale_piecesOpenCover_eOpenImmersion_universallyInjective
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
    UniversallyInjective ek := by
  have hc_inj := relationChart_coarse_geometric_injective X W' W'' hW' hW''
    V' V'' hV' hV'' v' v'' hv' hv'' f' f'' hf'_stab U' U'' hU' hU'' w' w''
    hw'_init hw''_init M c mi mj hmi hmj
  have hgeom := glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_dOpenImmersion_geomInj
    hOalg c o wk hwinit ek hcompat ho_open A hA a ha_fin hUk hc_inj
  exact universallyInjective_of_geometricInjective ek hgeom

end HodgeAtoms.Stack
