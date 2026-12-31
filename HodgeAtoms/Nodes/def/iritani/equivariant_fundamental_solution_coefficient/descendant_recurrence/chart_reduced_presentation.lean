module

import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chart_saturated_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

/-- The pullback of a chart over the quotient along a reduced family in
the saturated substack has a smooth presentation. -/
theorem chart_reduced_presentation
    (Y Q : StackOver (Spec (CommRingCat.of ℂ))) (k : StackInGroupoids.Hom Y.X Q.X)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) k)
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (U : Scheme.{0}) [IsIntegral U] (u : StackInGroupoids.Hom (schemeStack U) V.W.toStack)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (B : Scheme.{0}) [IsReduced B] (b : StackInGroupoids.Hom (schemeStack B) V.W.toStack) :
    let i := (V.W.inclusionOver Y).left
    ∃ R : SpaceRep ((u.vcomp i).vcomp k) ((b.vcomp i).vcomp k),
      HoldsViaSome @Smooth R.toBase := by
  intro i
  obtain ⟨R, π, hπ⟩ := chart_saturated_smooth Y Q k hs V C hV B b
  obtain ⟨S, φ, hφ, hpb⟩ := spaceRep_vcomp_of_representable u (i.vcomp k)
    ((b.vcomp i).vcomp k) hu R
  obtain ⟨W, l, q, sq, σ, hσ⟩ := hpb π.U π.a
  have : (MorphismProperty.presheaf @Etale.{0}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : (MorphismProperty.presheaf @Surjective.{0}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : MorphismProperty.IsStableUnderComposition @Etale.{0} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @Surjective.{0} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{0}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{0})
  have : (MorphismProperty.presheaf @Surjective.{0}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{0})
  have ha : EtaleAtlas (σ.a ≫ l) :=
    ⟨(MorphismProperty.presheaf @Etale.{0}).comp_mem _ _ σ.isEtaleAtlas.etale
        ((MorphismProperty.presheaf @Etale.{0}).of_isPullback sq.flip π.isEtaleAtlas.etale),
      (MorphismProperty.presheaf @Surjective.{0}).comp_mem _ _ σ.isEtaleAtlas.surjective
        ((MorphismProperty.presheaf @Surjective.{0}).of_isPullback sq.flip π.isEtaleAtlas.surjective)⟩
  rw [strongTrans_vcomp_assoc u i k]
  refine ⟨S, ⟨σ.U, σ.a ≫ l, ha⟩, ?_⟩
  have eq : yoneda.preimage ((σ.a ≫ l) ≫ S.toBase) =
      yoneda.preimage (σ.a ≫ q) ≫ yoneda.preimage (π.a ≫ R.toBase) := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage,
      hφ, Category.assoc, ← Category.assoc l, sq.w]
    simp only [Category.assoc]
    rfl
  change Smooth (yoneda.preimage ((σ.a ≫ l) ≫ S.toBase))
  rw [eq]
  have : Etale (yoneda.preimage (σ.a ≫ q)) := hσ
  have : Smooth (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  infer_instance

end HodgeAtoms.Stack
