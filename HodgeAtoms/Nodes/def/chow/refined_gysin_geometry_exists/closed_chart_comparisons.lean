module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_normal_comparisons
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_push.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.terminal_etale_presentation.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.terminal_chart_descent
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.section_pair_point_square

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

/-- A small étale conormal realization gives compatible comparisons
on every closed base change with étale target. -/
theorem exists_closed_chart_conormal_comparisons {Y' Y : StackInGroupoids.{u}}
    (hY' : IsDeligneMumford Y') (hY : IsDeligneMumford Y)
    {i : StackInGroupoids.Hom Y' Y} (hi : Stack.IsClosedImmersion i)
    (N : StackFiniteLocallyFreeModule Y')
    (hNcon : (SheafOfModules.restrictScalars
        (structureSheafComparison_gen Y'.toSchPseudofunctor).inv).obj
        (dmConormalModule i hY hY') ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) :

    ∃ Q : ∀ (A : ClosedBaseChangeChart i), IsRepresentableWith (HoldsViaSome @Etale) A.t →
        ((N.pullback A.u).dual.obj ≅ A.immersion.conormal.obj),
      ∀ (B A : ClosedBaseChangeChart i)
        (hB : IsRepresentableWith (HoldsViaSome @Etale) B.t)
        (hA : IsRepresentableWith (HoldsViaSome @Etale) A.t)
        (a : B.u ⟶ A.u) (b : schemePointObject B.t ⟶ schemePointObject A.t),
        (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow = B.arrow ≫ b →
        ∀ sq : IsPullback B.immersion a.base b.base A.immersion,
          (Scheme.Modules.pullback a.base).map (Q A hA).hom ≫ conormalCartesianMap sq =
            (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫
              (Q B hB).hom := by
  let I := {A : ClosedBaseChangeChart i // IsRepresentableWith (HoldsViaSome @Etale) A.t}
  have pres := fun A : I => exists_terminal_etale_presentation hY' hY hi A.val A.property
  choose j hj p k H using pres
  let c (A : I) : RelativeDifferentialChart (f := i) (hX := hY') (hY := hY) :=
    ⟨⟨⟨AlgSpace.ofScheme.obj A.val.u.base, j A, hj A⟩, A.val.u.base, Iso.refl _⟩,
      ⟨⟨AlgSpace.ofScheme.obj A.val.T, A.val.t, A.property⟩, A.val.T, Iso.refl _⟩, p A⟩
  let y (A : I) := schemePointObject (j A)
  let δ (A : I) : (Pseudofunctor.CoGrothendieck.map i).obj (y A) ⟶ schemePointObject A.val.t :=
    (ι Y.toSchPseudofunctor A.val.u.base).map
      (((p A).2.inv.as.app ⟨op A.val.u.base⟩).toNatTrans.app
        (ULift.up (Discrete.mk (𝟙 A.val.u.base)))) ≫
      (Pseudofunctor.CoGrothendieck.map A.val.t).map (k A)
  let _ : ∀ A : I, AlgebraicGeometry.IsClosedImmersion (c A).schemeMap := by
    intro A
    have hd : (c A).schemeMap = A.val.immersion := (H A).2.1
    rw [hd]
    infer_instance
  obtain ⟨q, hn⟩ := exists_etale_normal_comparisons hY' hY hi N hNcon
  have desc := descend_terminal_conormal_comparisons i N y (fun A => (c A).schemeMap)
    δ (fun A => (H A).2.2.1) (fun A => (H A).2.2.2) (fun A => q (c A) (H A).1)
  suffices h : ∃ Q : ∀ A : I, (N.pullback A.val.u).dual.obj ≅ A.val.immersion.conormal.obj,
      ∀ (B A : I) (a : B.val.u ⟶ A.val.u) (b : schemePointObject B.val.t ⟶ schemePointObject A.val.t),
        (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.val.arrow = B.val.arrow ≫ b →
        ∀ sq : IsPullback B.val.immersion a.base b.base A.val.immersion,
          (Scheme.Modules.pullback a.base).map (Q A).hom ≫ conormalCartesianMap sq =
            (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫ (Q B).hom by
    obtain ⟨Q, hQ⟩ := h
    exact ⟨fun A hA => Q ⟨A, hA⟩, fun B A hB hA => hQ ⟨B, hB⟩ ⟨A, hA⟩⟩
  apply desc
  intro B A a b comm sq
  obtain ⟨f, l, -, -, hf, hl⟩ :=
    exists_etaleChartBaseArrow_of_schemePoint (j B) (j A) (hj B) (hj A) a
  obtain ⟨r, m, -, hr, -, hm⟩ :=
    exists_etaleChartBaseArrow_of_schemePoint B.val.t A.val.t B.property A.property b
  refine hn (c B) (c A) (H B).1 (H A).1 f r ?_ a b.base hf hr sq
  refine sectionPair_square_of_point_arrows i hY hY' (j A) (j B) A.val.t B.val.t
    (hj A) (hj B) A.property B.property (p A) (p B) (k A) (k B) f r l m ?_
  rw [hl, hm]
  exact comm

end HodgeAtoms.Stack
