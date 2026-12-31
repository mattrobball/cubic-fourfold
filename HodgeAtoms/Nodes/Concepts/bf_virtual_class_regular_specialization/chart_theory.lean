module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_criterion
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.compatible_theory_termwise
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

/-- A representable étale change of source admits a compatible theory
with the same ranks on its two terms. -/
theorem regularSpecialization_chartTheory
    {K : Type} [Field K]
    {X Y B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (g : StackOver.Hom Y X)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) (hr : E.HasRanks r₁ r₀) :
    ∃ F : RelativePerfectObstructionTheory (g.left.vcomp p.left) hY.1 hB.1,
      F.HasRanks r₁ r₀ ∧
      E.IsBaseChangeCompatible F g.left (𝟙 B.X.toSchPseudofunctor)
        (Bicategory.rightUnitor (a := Y.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) (g.left.vcomp p.left)).symm := by
  obtain ⟨a⟩ := hB.1.nonempty_smoothAtlas
  let A : RelativeDmCotangentPresentation (g.left.vcomp p.left) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hY.1 hB.1 a
  have mapIso {C D : Type 2} [Category.{1} C] [Category.{1} D] (L : C ⥤ D) {a b : C}
      (f : a ⟶ b) (hf : IsIso f) : IsIso (L.map f) := by infer_instance
  have mapEpi {C D : Type 2} [Category.{1} C] [Category.{1} D] (L : C ⥤ D) {a b : C}
      (f : a ⟶ b) (hf : IsIso f) : Epi (L.map f) := by infer_instance
  have hi := relativeDmCotangent_etale_isIso hX.1 hY.1 hB.1 p.left g.left hg E.presentation A
  obtain ⟨F, _, hc, hrank, _⟩ :=
    E.exists_compatibleBaseChange_termwise_of_comparison (hX' := hY.1) (hB' := hB.1)
      (p' := g.left.vcomp p.left) g.left (𝟙 B.X.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := Y.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) (g.left.vcomp p.left)).symm A
      (mapIso _ _ hi) (mapEpi _ _ hi)
  exact ⟨F, hrank r₁ r₀ hr, hc⟩

end HodgeAtoms.Stack
