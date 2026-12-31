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
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_d_open_immersion_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_d_open_immersion_geom_inj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.etale_relation_of_slice_cover.K_point_inj_of_geom_inj
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The comparison map between the coarse scheme of an open substack and the coarse
scheme of the ambient stack is an open immersion, under the hypotheses that make this
true (Stacks Project, Lemma 106.13.5, Tag 0DUQ, and Lemma 106.13.4, Tag 0DUP, with
Tag 0DUR): `O` is algebraic and well-nigh affine over the affine scheme `AO` with affine
coarse scheme `U`, the coarse map `c` is injective on geometric points, and there is an
auxiliary well-nigh affine chart `W0` of `F` and `M` with affine coarse scheme `U0`, an
etale map `e : M ⟶ U0` compatible with `c`, and a representable etale
stabilizer-preserving map `g : O ⟶ W0` compatible with `o` and the projection
`p : F ⟶ W0`. Then Tag 0DUQ gives that the induced map `U ⟶ U0` is etale; uniqueness
identifies it with `d` followed by `e`, so `d` is etale by cancellation, and geometric
injectivity of `c` and `w` through the open immersion `o` makes `d` universally
injective, hence an open immersion (Tag 025G). Mere initiality of `c` and `w` does not
suffice. Step of
`glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_local_lift_presentation_geometric_coarse_point_lift_piece_open_cover_d_open_immersion"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_dOpenImmersion
    {F O : StackInGroupoids.{u}} {M U : Scheme.{u}}
    (hO : IsAlgebraicStack O)
    (c : Pseudofunctor.StrongTrans F.toSchPseudofunctor
      (schemeStack M).toSchPseudofunctor)
    (hc_init : ∀ (A : AlgSpace.{u})
      (ψ : Pseudofunctor.StrongTrans F.toSchPseudofunctor (ofAlgSpace A).toSchPseudofunctor),
      ∃! φ : AlgSpace.ofScheme.obj M ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) ψ))
    (o : StackInGroupoids.Hom O F)
    (w : StackInGroupoids.Hom O (schemeStack U))
    (hw_init : ∀ (B : AlgSpace.{u}) (h : StackInGroupoids.Hom O (ofAlgSpace B)),
      ∃! δ : AlgSpace.ofScheme.obj U ⟶ B,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)) h))
    (d : U ⟶ M)
    (hcompat : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((o).vcomp c) ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))))
    (ho : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) F),
      ∃ (R : SpaceRep o t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (AO : Scheme.{u}) (hAO : IsAffine AO)
    (aO : StackInGroupoids.Hom (schemeStack AO) O)
    (haO : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) O),
      ∃ (R : SpaceRep aO t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hU : IsAffine U)
    (hc_inj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (x x' : F.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) =
        pt (yoneda.obj M) ((c.app ⟨op (Spec (.of K))⟩).toFunctor.obj x') →
      Nonempty (x ≅ x'))
    (W0 : StackInGroupoids.{u}) (V0 : Scheme.{u}) (hV0 : IsAffine V0)
    (v0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (hv0 : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W0),
      ∃ (R : SpaceRep v0 t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U0 : Scheme.{u}) (hU0 : IsAffine U0)
    (w0 : StackInGroupoids.Hom W0 (schemeStack U0))
    (hw0_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W0 (ofAlgSpace A)),
      ∃! δ : AlgSpace.ofScheme.obj U0 ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w0).vcomp (HodgeAtoms.Stack.ofPresheafHom δ.hom)) h))
    (p : StackInGroupoids.Hom F W0)
    (g : StackInGroupoids.Hom O W0)
    (e : M ⟶ U0) (he : Etale e)
    (htri_c : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((c).vcomp (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map e).hom))
      ((p).vcomp w0)))
    (htri_g : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((o).vcomp p) g))
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hg_stab : IsStabilizerPreserving g) :
    IsOpenImmersion d := by
  have hd_et : Etale d :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_dOpenImmersion_etale
      c o w hw_init d hcompat AO hAO aO haO hU W0 V0 hV0 v0 hv0 U0 hU0 w0 hw0_init
      p g e he htri_c htri_g hg_et hg_stab
  have hd_geom : ∀ (K : Type u) [Field K] [IsAlgClosed K] (g₁ g₂ : Spec (.of K) ⟶ U),
      g₁ ≫ d = g₂ ≫ d → g₁ = g₂ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_localLift_presentation_geometricCoarsePointLift_pieceOpenCover_dOpenImmersion_geomInj
      hO c o w hw_init d hcompat ho AO hAO aO haO hU hc_inj
  haveI : Etale d := hd_et
  have hui : UniversallyInjective d :=
    ((tfae_universallyInjective d).out 2 1).mp (K_point_inj_of_geom_inj d hd_geom)
  haveI : UniversallyInjective d := hui
  exact IsOpenImmersion.of_etale_of_universallyInjective d

end HodgeAtoms.Stack
