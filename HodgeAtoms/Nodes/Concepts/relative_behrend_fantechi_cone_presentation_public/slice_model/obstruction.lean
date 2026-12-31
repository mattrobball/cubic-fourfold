module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.pot_perfect_amplitude_of_has_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_iso.api
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- The obstruction arrow of `E`, pulled back along an equivalence `e : M ≃ X` and composed
with the cotangent comparison, is again a perfect obstruction theory: it is invertible on
`H⁰`, surjective on `H⁻¹`, and its source has perfect amplitude `[-1, 0]`. -/
theorem sliceModel_pulledObstructionArrow {X B M : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (hR : E.HasRanks r₁ r₀) (hM : DM M)
    (e : Bicategory.Equivalence M.X.toSchPseudofunctor X.X.toSchPseudofunctor)
    (he : StackInGroupoids.Hom.IsFiberwiseEquiv (X := M.X) (Y := X.X) e.hom)
    (hw : (Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp e.hom p.left)
      B.toBase) = M.toBase)
    (A : RelativeDmCotangentPresentation
      (show StackInGroupoids.Hom M.X B.X from e.hom ≫ p.left)) :
    let Kobj := (dmStackDerivedPullback e.hom hX.1 hM.1).obj (DerivedCategory.Q.obj E.resolution)
    let φ : Kobj ⟶ A.cotangentObject hM.1 hB.1 :=
      (dmStackDerivedPullback e.hom hX.1 hM.1).map E.morphism ≫
        (RelativeDmCotangentDescent hX.1 hM.1 hB.1 hB.1 p.left (e.hom ≫ p.left) e.hom
          (𝟙 B.X.toSchPseudofunctor)
          (Bicategory.rightUnitor (a := M.X.toSchPseudofunctor)
            (b := B.X.toSchPseudofunctor) (e.hom ≫ p.left)).symm
          E.presentation A).val
    IsIso ((DerivedCategory.homologyFunctor _ 0).map φ) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ) ∧
      PerfectAmplitudeComplex M.X hM.1 Kobj := by
  intro Kobj φ
  have hidFib : StackInGroupoids.Hom.IsFiberwiseEquiv (𝟙 B.X) := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    change (𝟭 _).IsEquivalence
    infer_instance
  have hrep : IsRepresentableWith (fun _ _ _ => True) (F := B.X.toSchPseudofunctor)
      (G := B.X.toSchPseudofunctor) (𝟙 B.X.toSchPseudofunctor) :=
    IsRepresentableWith.of_fiberwiseEquiv (𝟙 B.X) hidFib _ (fun _ => trivial)
  have hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
      (F := B.X.toSchPseudofunctor) (G := B.X.toSchPseudofunctor)
      (𝟙 B.X.toSchPseudofunctor) :=
    isRepresentableWith_holdsViaSome_of_app_isEquivalence B.X.isGroupoid B.X.isGroupoid
      (𝟙 B.X.toSchPseudofunctor)
      (fun b => (StackInGroupoids.Hom.isFiberwiseEquiv_iff (𝟙 B.X)).mp hidFib b.unop)
      @AlgebraicGeometry.Flat (fun _ => inferInstance)
  have hdesc : IsIso (RelativeDmCotangentDescent hX.1 hM.1 hB.1 hB.1 p.left (e.hom ≫ p.left)
      e.hom (𝟙 B.X.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := M.X.toSchPseudofunctor)
        (b := B.X.toSchPseudofunctor) (e.hom ≫ p.left)).symm
      E.presentation A).val := by
    obtain ⟨_, _, _, _, hiso⟩ :=
      HodgeAtoms.stackCotangentFlatBaseChange hX.1 hB.1 hB.1 p.left (e.hom ≫ p.left) (𝟙 B.X.toSchPseudofunctor) hrep e.hom
        (Bicategory.rightUnitor (a := M.X.toSchPseudofunctor)
          (b := B.X.toSchPseudofunctor) (e.hom ≫ p.left)).symm
        (.inr hflat) (by
          intro T
          have hG : ((Pseudofunctor.StrongTrans.app (𝟙 B.X.toSchPseudofunctor)
              ⟨op T⟩).toFunctor).IsEquivalence :=
            (StackInGroupoids.Hom.isFiberwiseEquiv_iff (𝟙 B.X)).mp hidFib T
          have hF : ((e.hom.app ⟨op T⟩).toFunctor).IsEquivalence :=
            (StackInGroupoids.Hom.isFiberwiseEquiv_iff (X := M.X) (Y := X.X) e.hom).mp he T
          refine @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _
            (Limits.CategoricalPullback.π₁ (p.left.app ⟨op T⟩).toFunctor
              ((Pseudofunctor.StrongTrans.app (𝟙 B.X.toSchPseudofunctor) ⟨op T⟩).toFunctor))
            inferInstance ?_
          exact hF)
    exact hiso E.presentation A inferInstance inferInstance
  have hK : (DerivedCategory.Q.obj E.resolution).IsLE 0 := by
    have := E.boundedAbove
    infer_instance
  have hL := relativeDmCotangent_isLE E.presentation hX.1 hB.1
  obtain ⟨h0, hm1⟩ := HodgeAtoms.dmStackDerivedPullback_homology_iso_epi e.hom hX.1 hM.1
    E.morphism hK hL E.isoH0 E.epiHMinus1
  have h0' : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ) := by
    dsimp only [φ]
    rw [Functor.map_comp]
    infer_instance
  have hm1' : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ) := by
    dsimp only [φ]
    rw [Functor.map_comp]
    exact epi_comp _ _
  refine ⟨h0', hm1', ?_⟩
  obtain ⟨R', hge, hle, hf1, hf0, comparison, hrank⟩ := E.exists_pulledBackResolution e.hom
  let E' : RelativePerfectObstructionTheory (X := M.X) (Y := B.X) (e.hom ≫ p.left)
      hM.1 hB.1 :=
    { presentation := A
      resolution := R'
      boundedBelow := hge
      boundedAbove := hle
      finiteLocallyFreeMinusOne := hf1
      finiteLocallyFreeZero := hf0
      morphism := comparison.inv ≫ φ
      isoH0 := by
        rw [Functor.map_comp]
        infer_instance
      epiHMinus1 := by
        rw [Functor.map_comp]
        exact epi_comp _ _ }
  have hperf : PerfectAmplitudeComplex M.X hM.1 (DerivedCategory.Q.obj R') :=
    pot_perfectAmplitudeComplex_of_hasRanks hM hB (Over.homMk (e.hom ≫ p.left) hw) E'
      (r₁ := r₁) (r₀ := r₀) (hrank r₁ r₀ hR)
  exact HodgeAtoms.perfectAmplitudeComplex_of_iso comparison.symm hperf

end HodgeAtoms.Stack
