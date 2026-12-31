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
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_after_cover_chart_morphism_etale_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_after_cover_chart_morphism_overlap_compat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_descent
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_homs_cover_injective

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Fibre fullness at scheme points of the atlas `V`: a morphism in `X`, over an
affine scheme `B'`, between the images of two `V`-points of `W` whose images in
`U` are the same point of `U`, lifts to a morphism between the `V`-points
themselves in `W`. This is fibre surjectivity at scheme points of the cartesian
square of Stacks Project, Lemma 106.13.5 (Tag 0DUQ) and Lemma 106.13.7
(Tag 0DUS), for the comparison `W ⟶ X` over the coarse space `U`: the Isom
presheaf of the two `V`-points in `W` is identified, over the affine `B'`, with
the Isom presheaf in `X` cut down by the common point of `U`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full_affine_lift_x_after_cover_chart_morphism"]
theorem glueWellNighAffine_localComparison_full_affine_liftX_afterCover_chartMorphism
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
    ∃ γ : (v.app ⟨op B'⟩).toFunctor.obj â ⟶ (v.app ⟨op B'⟩).toFunctor.obj â',
      (f.app ⟨op B'⟩).toFunctor.map γ = δ := by
  obtain ⟨Z, p, γZ, hpEt, hpSurj, hγZ⟩ :=
    glueWellNighAffine_localComparison_full_affine_liftX_afterCover_chartMorphism_etaleLocalLift
      X hX W hW V v f hf_et hf_sep hf_stab U hU w hw_init hw_inj B' hB' â â' δ hpt
  haveI : Etale p := hpEt
  haveI : Surjective p := hpSurj
  have hpflat : Flat p := inferInstance
  have hplfp : LocallyOfFinitePresentation p := inferInstance
  have hcompat :=
    glueWellNighAffine_localComparison_full_affine_liftX_afterCover_chartMorphism_overlapCompat
      X W f hf_stab B' ((v.app ⟨op B'⟩).toFunctor.obj â)
      ((v.app ⟨op B'⟩).toFunctor.obj â') δ Z p γZ hγZ
  obtain ⟨γ, hγpull⟩ :=
    glueWellNighAffine_localComparison_full_affine_liftX_descent p hpflat hplfp hpSurj _ _ γZ
      hcompat
  refine ⟨γ, ?_⟩
  have hXpre : X.toSchPseudofunctor.IsPrestack Scheme.fppfTopology :=
    X.isStack.toIsPrestack
  have hcov : Sieve.ofArrows (fun _ : Unit => Z) (fun _ => p) ∈
      Scheme.fppfTopology B' := by
    have hpre : Presieve.ofArrows (fun _ : Unit => Z) (fun _ => p) ∈
        Scheme.fppfPrecoverage B' :=
      (Scheme.ofArrows_mem_precoverage_iff _).2
        ⟨fun t => by
          obtain ⟨y, hy⟩ := p.surjective t
          exact ⟨Unit.unit, y, hy⟩, fun _ => ⟨hpflat, hplfp⟩⟩
    exact Precoverage.generate_mem_toGrothendieck hpre
  apply hom_ext_of_cover X.toSchPseudofunctor Scheme.fppfTopology hXpre
    (fun _ : Unit => Z) (fun _ => p) hcov
  intro k
  have hnat :=
    CategoryTheory.Pseudofunctor.StrongTrans.naturalityObjIso_hom_naturality f p.op.toLoc γ
  rw [hγpull, hγZ] at hnat
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hnat
  exact (cancel_epi
    (f.naturalityObjIso p.op.toLoc ((v.app ⟨op B'⟩).toFunctor.obj â)).hom).mp hnat.symm

end HodgeAtoms.Stack
