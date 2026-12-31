module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_compare_coarse_etale_iso_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_jointly_mono_compare_coarse_etale_iso_lift

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Coarse points identify isomorphism classes over an algebraically closed field for one
well-nigh affine chart: two objects of `W` over `Spec K` (with `K` algebraically closed) that
have the same coarse point in `U` are isomorphic in the fibre of `W` over `Spec K`. This is
the single-chart geometric-point input to the comparison of double-chart objects (Stacks
Project, Theorem 106.13.9, Tag 0DUT; Lemma 106.13.5, Tag 0DTQ). Proved from the chart lift
over `Spec K` and the chart-point case, which are separate nodes. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_jointly_mono_compare_coarse_etale_iso"]
theorem glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare_coarseEtaleIso
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u})
    (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : Scheme.{u})
    (hU : IsAffine U)
    (w : StackInGroupoids.Hom W (schemeStack U))
    (hw_init : ∀ (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (z z' : W.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      pt (yoneda.obj U) (((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj z)) =
          pt (yoneda.obj U) (((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj z')) →
      Nonempty (z ≅ z') := by
  intro K _ _ z z' hpt
  obtain ⟨a, ⟨ha⟩⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare_coarseEtaleIso_lift
      W hW V hV v hv K z
  obtain ⟨a', ⟨ha'⟩⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare_coarseEtaleIso_lift
      W hW V hV v hv K z'
  have hpt_a : pt (yoneda.obj U) (((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        ((v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj a))) =
      pt (yoneda.obj U) (((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj z)) :=
    hom_eq (yoneda.obj U) (((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.mapIso ha).hom)
  have hpt_a' : pt (yoneda.obj U) (((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        ((v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj a'))) =
      pt (yoneda.obj U) (((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj z')) :=
    hom_eq (yoneda.obj U) (((w.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.mapIso ha').hom)
  obtain ⟨hiso⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartJointlyMono_compare_coarseEtaleIso_chart
      W hW V hV v hv U hU w hw_init K a a' (hpt_a.trans (hpt.trans hpt_a'.symm))
  exact ⟨ha.symm.trans (hiso.trans ha')⟩

end HodgeAtoms.Stack
