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
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Geometric-point form of the etale-local lift: at every geometric point of `B'`
(an algebraically closed field `K` and a map `Spec K ⟶ B'`), the morphism `δ` in `X`
lifts on the nose to a morphism in `W` between the pulled-back points, given that the
two points have the same point of the coarse space `U`. This is the surjectivity input
for the pullback of the Isom space of `W` along `δ`, in Stacks Project, Lemma 106.13.5
(Tag 0DUQ) and Lemma 106.13.7 (Tag 0DUS). The hypothesis on `w` is stronger than
initiality alone (initiality does not identify geometric points): `w` is injective on
geometric points, as the constructed moduli map of a well-nigh affine stack is by
Lemma 106.13.4 (Tag 0DUP). Equality of the `U`-points at a geometric point then gives
an isomorphism in `W`, and stabilizer-preservation adjusts it to hit `δ` exactly. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full_affine_lift_x_after_cover_chart_morphism_etale_local_lift_geom"]
theorem glueWellNighAffine_localComparison_full_affine_liftX_afterCover_chartMorphism_etaleLocalLift_geom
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
        ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â')))
    (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ B') :
    ∃ γ : (W.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
          ((v.app ⟨op B'⟩).toFunctor.obj â) ⟶
        (W.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
          ((v.app ⟨op B'⟩).toFunctor.obj â'),
      (f.app ⟨op (Spec (.of K))⟩).toFunctor.map γ =
        (f.naturalityObjIso b.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â)).hom ≫
          (X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map δ ≫
          (f.naturalityObjIso b.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â')).inv := by
  have hzv : pt (yoneda.obj U)
        ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((v.app ⟨op B'⟩).toFunctor.obj â))) =
      b ≫ pt (yoneda.obj U)
        ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â)) := by
    have h2 : pt (yoneda.obj U)
          ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            ((W.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
              ((v.app ⟨op B'⟩).toFunctor.obj â))) =
        pt (yoneda.obj U) (((schemeStack U).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
          ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â))) :=
      hom_eq (yoneda.obj U)
        ((w.naturalityObjIso b.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â)).hom)
    have h3 : pt (yoneda.obj U)
          (((schemeStack U).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â))) =
        b ≫ pt (yoneda.obj U)
          ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â)) :=
      pt_map (yoneda.obj U) b _
    rw [h2, h3]
  have hzv' : pt (yoneda.obj U)
        ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((v.app ⟨op B'⟩).toFunctor.obj â'))) =
      b ≫ pt (yoneda.obj U)
        ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â')) := by
    have h2 : pt (yoneda.obj U)
          ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            ((W.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
              ((v.app ⟨op B'⟩).toFunctor.obj â'))) =
        pt (yoneda.obj U) (((schemeStack U).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
          ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â'))) :=
      hom_eq (yoneda.obj U)
        ((w.naturalityObjIso b.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â')).hom)
    have h3 : pt (yoneda.obj U)
          (((schemeStack U).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â'))) =
        b ≫ pt (yoneda.obj U)
          ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â')) :=
      pt_map (yoneda.obj U) b _
    rw [h2, h3]
  have hptK : pt (yoneda.obj U)
        ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((v.app ⟨op B'⟩).toFunctor.obj â))) =
      pt (yoneda.obj U)
        ((w.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((v.app ⟨op B'⟩).toFunctor.obj â'))) := by
    rw [hzv, hzv', hpt]
  obtain ⟨e⟩ := hw_inj K _ _ hptK
  have hbij := (isStabilizerPreserving_iff f).mp hf_stab (Spec (.of K))
    ((W.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
      ((v.app ⟨op B'⟩).toFunctor.obj â))
  obtain ⟨α, hα⟩ := hbij.surjective
    (((f.naturalityObjIso b.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â)).hom ≫
        (X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map δ ≫
        (f.naturalityObjIso b.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â')).inv) ≫
      (f.app ⟨op (Spec (.of K))⟩).toFunctor.map e.inv)
  have hα' : (f.app ⟨op (Spec (.of K))⟩).toFunctor.map α =
      ((f.naturalityObjIso b.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â)).hom ≫
        (X.toSchPseudofunctor.map b.op.toLoc).toFunctor.map δ ≫
        (f.naturalityObjIso b.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â')).inv) ≫
      (f.app ⟨op (Spec (.of K))⟩).toFunctor.map e.inv := hα
  refine ⟨α ≫ e.hom, ?_⟩
  rw [Functor.map_comp, hα']
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
  simp

end HodgeAtoms.Stack
