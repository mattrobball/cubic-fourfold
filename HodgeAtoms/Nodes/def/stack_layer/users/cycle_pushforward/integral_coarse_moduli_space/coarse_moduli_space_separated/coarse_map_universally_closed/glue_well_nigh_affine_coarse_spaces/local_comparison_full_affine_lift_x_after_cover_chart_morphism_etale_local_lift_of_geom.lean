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
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.relative_diagonal_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.etale_local_lift_of_geom

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Etale-local lift from geometric-point lifts: if `δ` lifts to `W` at every geometric
point of `B'`, then after a single etale surjective base change `Z ⟶ B'` it lifts between
the pulled-back points. Here `f` is representable by algebraic spaces with property
`HoldsViaSome @Etale`, i.e. with `P = @Etale` (not an arbitrary property `P`): every
representing algebraic space is etale on some etale presentation, the composite from a
presenting scheme to the base scheme being etale. This is the representability step of
Stacks Project, Lemma 106.13.5 (Tag 0DUQ) and Lemma 106.13.7 (Tag 0DUS): that
representability identifies the pullback of the Isom space of `W` along the point `δ` of
the Isom space of `X` with an etale algebraic space over `B'`; the geometric-point lifts
say this etale pullback is surjective over `B'`, and an etale presentation of the pullback
by a scheme `Z` gives the cover and the lift. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full_affine_lift_x_after_cover_chart_morphism_etale_local_lift_of_geom"]
theorem glueWellNighAffine_localComparison_full_affine_liftX_afterCover_chartMorphism_etaleLocalLift_ofGeom
    (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (f : StackInGroupoids.Hom W X)
    (hf_etale : IsRepresentableWith (HoldsViaSome @Etale) f)
    (B' : Scheme.{u})
    (hB' : IsAffine B')
    (â â' : (schemeStack V).toSchPseudofunctor.obj ⟨op B'⟩)
    (δ : (f.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â) ⟶
      (f.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â'))
    (hgeo : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ B'),
      ∃ γ : (W.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((v.app ⟨op B'⟩).toFunctor.obj â) ⟶
          (W.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((v.app ⟨op B'⟩).toFunctor.obj â'),
        (f.app ⟨op (Spec (.of K))⟩).toFunctor.map γ =
          (f.naturalityObjIso b.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â)).hom ≫
            (X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map δ ≫
            (f.naturalityObjIso b.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â')).inv) :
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
  exact liftMorphism_etaleLocal_ofGeom_ofRelativeDiagonal f
    (isRepresentableEtale_relativeStackDiagonal hf_etale)
    B' ((v.app ⟨op B'⟩).toFunctor.obj â) ((v.app ⟨op B'⟩).toFunctor.obj â') δ hgeo

end HodgeAtoms.Stack
