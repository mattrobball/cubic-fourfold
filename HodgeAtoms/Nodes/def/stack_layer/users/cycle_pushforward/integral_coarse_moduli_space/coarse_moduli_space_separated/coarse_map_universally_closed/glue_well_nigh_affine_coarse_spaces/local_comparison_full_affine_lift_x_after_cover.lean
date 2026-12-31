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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_after_cover_common
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_after_cover_chart_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_geometric_injective
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- After a finite, flat, finitely presented, surjective base change coming from
the atlas `V` of `W`, the comparison morphism lifts between the pulled-back
objects, and both pulled-back objects come from points of the scheme `V`.
This is the fibre-surjectivity at scheme points of the cartesian square in
Stacks Project, Lemma 106.13.5 (Tag 0DUQ) and Lemma 106.13.7 (Tag 0DUS):
the square `W ⟶ X` over `U ⟶ U` is cartesian, read at points of `V`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full_affine_lift_x_after_cover"]
theorem glueWellNighAffine_localComparison_full_affine_liftX_afterCover (X : StackInGroupoids.{u})
    (hX : IsAlgebraicStack X)
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u})
    (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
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
    (b : Scheme.{u}ᵒᵖ)
    (hb : IsAffine b.unop)
    (z z' : W.toSchPseudofunctor.obj ⟨b⟩)
    (α : (f.app ⟨b⟩).toFunctor.obj z ⟶ (f.app ⟨b⟩).toFunctor.obj z')
    (hpt : pt (yoneda.obj U) ((w.app ⟨b⟩).toFunctor.obj z) =
      pt (yoneda.obj U) ((w.app ⟨b⟩).toFunctor.obj z')) :
    ∃ (B' : Scheme.{u}) (p : B' ⟶ b.unop)
      (â â' : (schemeStack V).toSchPseudofunctor.obj ⟨op B'⟩),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      Nonempty ((v.app ⟨op B'⟩).toFunctor.obj â ≅
          (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z) ∧
      Nonempty ((v.app ⟨op B'⟩).toFunctor.obj â' ≅
          (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z') ∧
      ∃ γ' : (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z ⟶
          (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z',
        (f.app ⟨op B'⟩).toFunctor.map γ' =
          (f.naturalityObjIso p.op.toLoc z).hom ≫
            (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α ≫
            (f.naturalityObjIso p.op.toLoc z').inv := by
  obtain ⟨B', p, â, â', hpfin, hpflat, hplfp, hpsurj, ⟨e⟩, ⟨e'⟩⟩ :=
    glueWellNighAffine_localComparison_full_affine_liftX_afterCover_common W V v hv b z z'
  haveI : IsFinite p := hpfin
  haveI : IsAffine b.unop := hb
  have hB' : IsAffine B' := AlgebraicGeometry.isAffine_of_isAffineHom p
  have hzv : pt (yoneda.obj U)
        ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â)) =
      p ≫ pt (yoneda.obj U) ((w.app ⟨b⟩).toFunctor.obj z) := by
    have h1 : pt (yoneda.obj U)
          ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â)) =
        pt (yoneda.obj U) ((w.app ⟨op B'⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z)) :=
      hom_eq (yoneda.obj U) ((w.app ⟨op B'⟩).toFunctor.map e.hom)
    have h2 : pt (yoneda.obj U) ((w.app ⟨op B'⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z)) =
        pt (yoneda.obj U) (((schemeStack U).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
          ((w.app ⟨b⟩).toFunctor.obj z)) :=
      hom_eq (yoneda.obj U) ((w.naturalityObjIso p.op.toLoc z).hom)
    have h3 : pt (yoneda.obj U)
          (((schemeStack U).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
            ((w.app ⟨b⟩).toFunctor.obj z)) =
        p ≫ pt (yoneda.obj U) ((w.app ⟨b⟩).toFunctor.obj z) :=
      pt_map (yoneda.obj U) p _
    rw [h1, h2, h3]
  have hzv' : pt (yoneda.obj U)
        ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â')) =
      p ≫ pt (yoneda.obj U) ((w.app ⟨b⟩).toFunctor.obj z') := by
    have h1 : pt (yoneda.obj U)
          ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â')) =
        pt (yoneda.obj U) ((w.app ⟨op B'⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z')) :=
      hom_eq (yoneda.obj U) ((w.app ⟨op B'⟩).toFunctor.map e'.hom)
    have h2 : pt (yoneda.obj U) ((w.app ⟨op B'⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z')) =
        pt (yoneda.obj U) (((schemeStack U).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
          ((w.app ⟨b⟩).toFunctor.obj z')) :=
      hom_eq (yoneda.obj U) ((w.naturalityObjIso p.op.toLoc z').hom)
    have h3 : pt (yoneda.obj U)
          (((schemeStack U).toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
            ((w.app ⟨b⟩).toFunctor.obj z')) =
        p ≫ pt (yoneda.obj U) ((w.app ⟨b⟩).toFunctor.obj z') :=
      pt_map (yoneda.obj U) p _
    rw [h1, h2, h3]
  have hpt' : pt (yoneda.obj U)
        ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â)) =
      pt (yoneda.obj U)
        ((w.app ⟨op B'⟩).toFunctor.obj ((v.app ⟨op B'⟩).toFunctor.obj â')) := by
    rw [hzv, hzv', hpt]
  have hw_inj := wellNighAffine_coarse_geometric_injective W hW V hV v hv U hU w hw_init
  obtain ⟨γc, hγc⟩ :=
    glueWellNighAffine_localComparison_full_affine_liftX_afterCover_chartMorphism
      X hX W hW V v f hf_et hf_sep hf_stab U hU w hw_init hw_inj B' hB' â â'
      (((f.app ⟨op B'⟩).toFunctor.mapIso e ≪≫ (f.naturalityObjIso p.op.toLoc z)).hom ≫
        (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α ≫
        ((f.app ⟨op B'⟩).toFunctor.mapIso e' ≪≫ (f.naturalityObjIso p.op.toLoc z')).inv)
      hpt'
  refine ⟨B', p, â, â', hpfin, hpflat, hplfp, hpsurj, ⟨e⟩, ⟨e'⟩, e.inv ≫ γc ≫ e'.hom, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, hγc]
  simp [Category.assoc, ← Functor.map_comp]

end HodgeAtoms.Stack
