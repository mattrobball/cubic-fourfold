module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_after_cover_chart_morphism_etale_local_lift_geom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_after_cover_chart_morphism_etale_local_lift_of_geom

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Etale-local fibre surjectivity at scheme points of the atlas `V`: a morphism in `X`, over an
affine scheme `B'`, between the images of two `V`-points of `W` whose images in `U` are the same
point of `U`, lifts after an etale surjective base change `Z ⟶ B'`. This is the representable
step of fibre surjectivity for the cartesian square of Stacks Project, Lemma 106.13.5
(Tag 0DUQ) and Lemma 106.13.7 (Tag 0DUS): the pullback of the Isom space of `W` along the point
of the Isom space of `X` given by the morphism is etale over `B'`, and surjectivity at geometric
points uses geometric injectivity of `w` (initiality of `U` alone does not identify geometric
points). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full_affine_lift_x_after_cover_chart_morphism_etale_local_lift"]
theorem glueWellNighAffine_localComparison_full_affine_liftX_afterCover_chartMorphism_etaleLocalLift
    (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (f : StackInGroupoids.Hom W X)
    (hf_et : IsRepresentableWith (HoldsViaSome @Etale) f)
    (hf_sep : IsRepresentableWith IsSeparatedHom f)
    (hf_stab : IsStabilizerPreserving f)
    (U : Scheme.{u})
    (hU : IsAffine U)
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hw_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (hw_inj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (x x' : W.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩),
      pt (yoneda.obj U)
          ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) =
        pt (yoneda.obj U)
          ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj x') →
      Nonempty (x ≅ x'))
    (B' : Scheme.{u})
    (hB' : IsAffine B')
    (â â' : (schemeStack V).toSchPseudofunctor.obj ⟨op B'⟩)
    (δ : (f.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â) ⟶
      (f.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â'))
    (hpt : pt (yoneda.obj U)
        ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â)) =
      pt (yoneda.obj U)
        ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â'))) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ B')
      (γZ : (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
          ((v.app ⟨op B'⟩).toFunctor.obj â) ⟶
        (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
          ((v.app ⟨op B'⟩).toFunctor.obj â')),
      Etale p ∧ Surjective p ∧
      (f.app ⟨op Z⟩).toFunctor.map γZ =
        (f.naturalityObjIso p.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â)).hom ≫
          (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map δ ≫
          (f.naturalityObjIso p.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â')).inv := by
  exact glueWellNighAffine_localComparison_full_affine_liftX_afterCover_chartMorphism_etaleLocalLift_ofGeom
    X hX W hW V v f hf_et B' hB' â â' δ
    (fun K _ _ b =>
      glueWellNighAffine_localComparison_full_affine_liftX_afterCover_chartMorphism_etaleLocalLift_geom
        X hX W hW V v f hf_et hf_sep hf_stab U hU w hw_init hw_inj B' hB' â â' δ hpt K b)

end HodgeAtoms.Stack
