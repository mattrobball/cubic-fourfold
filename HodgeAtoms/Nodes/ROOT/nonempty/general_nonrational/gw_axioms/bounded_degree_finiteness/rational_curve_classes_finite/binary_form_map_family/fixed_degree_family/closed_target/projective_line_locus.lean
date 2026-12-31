module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A closed subscheme of a projective-line family determines a closed locus of fibres it
contains, with the expected lifting property for maps from reduced schemes. -/
@[blueprint "binary_form_closed_target_projective_line_locus"]
theorem binaryFormClosedTargetProjectiveLineLocus {B Z : Scheme.{0}}
    (ι : Z ⟶ ℙ(Fin 2; B)) (hι : IsClosedImmersion ι)
    (baseMap : ∀ {D E : Scheme.{0}} (_t : D ⟶ E),
      ℙ(Fin 2; D) ⟶ ℙ(Fin 2; E))
    (hbaseMap : ∀ {D E : Scheme.{0}} (t : D ⟶ E),
      baseMap t =
        (pullback.map (terminal.from D) (terminal.from _) (terminal.from E) (terminal.from _)
          t (𝟙 _) (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _) :
          ℙ(Fin 2; D) ⟶ ℙ(Fin 2; E))) :
    ∃ (T : Scheme.{0}) (i : T ⟶ B) (_ : IsClosedImmersion i)
      (u : ℙ(Fin 2; T) ⟶ Z),
      u ≫ ι = baseMap i ∧
      ∀ (S : Scheme.{0}) [IsReduced S] (b : S ⟶ B) (v : ℙ(Fin 2; S) ⟶ Z),
        v ≫ ι = baseMap b →
          ∃ t : S ⟶ T, t ≫ i = b ∧ v = baseMap t ≫ u := by
  haveI := hι
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) :=
    MvPolynomial.gradedAlgebra
  -- The range of `baseMap t` is the preimage under the projection of the range of `t`.
  have range_baseMap : ∀ {D E : Scheme.{0}} (t : D ⟶ E),
      Set.range (baseMap t) = ProjectiveSpace.toBase (Fin 2) E ⁻¹' Set.range t := by
    intro D E t
    rw [hbaseMap t]
    have h := AlgebraicGeometry.Scheme.Pullback.range_map
      (f := terminal.from D) (g := terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))
      (f' := terminal.from E) (g' := terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))
      t (𝟙 _) (𝟙 _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    have h2 : pullback.fst (terminal.from E)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) ⁻¹' Set.range t ∩
        pullback.snd (terminal.from E)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) ⁻¹'
          Set.range (𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) =
        ProjectiveSpace.toBase (Fin 2) E ⁻¹' Set.range t := by
      rw [show Set.range (⇑(𝟙 (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))) =
        Set.univ from by simp]
      rw [Set.preimage_univ, Set.inter_univ]
      rfl
    exact h.trans h2
  -- `baseMap` is functorial.
  have baseMap_comp : ∀ {D E F : Scheme.{0}} (t : D ⟶ E) (s : E ⟶ F),
      baseMap (t ≫ s) = baseMap t ≫ baseMap s := by
    intro D E F t s
    have h : baseMap t ≫ baseMap s = baseMap (t ≫ s) := by
      rw [hbaseMap t, hbaseMap s, hbaseMap (t ≫ s)]
      exact pullback.map_comp _ _ _ _ _ _ _ _ _ _
    exact h.symm
  -- The closed locus of the base over which the whole fibre lies in `Z`.
  let C : Set B := (ProjectiveSpace.toBase (Fin 2) B '' (Set.range ι)ᶜ)ᶜ
  have hC : IsClosed C := by
    haveI : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) B) :=
      projective_space_smooth_relative_dimension 1
    haveI : Smooth (ProjectiveSpace.toBase (Fin 2) B) :=
      SmoothOfRelativeDimension.smooth 1 _
    have hopen : IsOpenMap (ProjectiveSpace.toBase (Fin 2) B) :=
      AlgebraicGeometry.Scheme.Hom.isOpenMap _
    exact (hopen _ hι.isClosedEmbedding.isClosed_range.isOpen_compl).isClosed_compl
  -- The reduced closed subscheme on it.
  obtain ⟨T, i, hi, hred, hrange⟩ :
      ∃ (T : Scheme.{0}) (i : T ⟶ B), IsClosedImmersion i ∧ IsReduced T ∧ Set.range i = C :=
    ⟨reducedClosedSubscheme ⟨C, hC⟩, reducedClosedSubschemeι ⟨C, hC⟩, inferInstance,
      inferInstance, range_reducedClosedSubschemeι _⟩
  haveI := hi
  haveI := hred
  -- Projective space over it is reduced.
  haveI hPTred : IsReduced (ℙ(Fin 2; T)) := by
    haveI : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) T) :=
      projective_space_smooth_relative_dimension 1
    haveI : Smooth (ProjectiveSpace.toBase (Fin 2) T) :=
      SmoothOfRelativeDimension.smooth 1 _
    exact isReduced_of_smooth (S := T) (ProjectiveSpace.toBase (Fin 2) T)
  -- The projection of `ℙ(Fin 2; T)` lands in `Z`.
  have hsub : Set.range (baseMap i) ⊆ Set.range ι := by
    rw [range_baseMap i, hrange]
    intro x hx
    by_contra hxι
    exact hx ⟨x, hxι, rfl⟩
  -- Hence the map to `Z`: a surjective closed immersion into the reduced `ℙ(Fin 2; T)`.
  have hu_exists : ∃ u : ℙ(Fin 2; T) ⟶ Z, u ≫ ι = baseMap i := by
    have hrange_fst : Set.range (pullback.fst (baseMap i) ι) = Set.univ := by
      rw [AlgebraicGeometry.Scheme.Pullback.range_fst]
      exact Set.eq_univ_of_forall fun x => hsub ⟨x, rfl⟩
    haveI : Surjective (pullback.fst (baseMap i) ι) := ⟨Set.range_eq_univ.mp hrange_fst⟩
    have hiso : IsIso (pullback.fst (baseMap i) ι) :=
      isIso_of_isClosedImmersion_of_surjective _
    refine ⟨inv (pullback.fst (baseMap i) ι) ≫ pullback.snd (baseMap i) ι, ?_⟩
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  obtain ⟨u, hu⟩ := hu_exists
  refine ⟨T, i, hi, u, hu, ?_⟩
  intro S hS b v hv
  haveI := hS
  -- The image of `b` lies in the locus.
  have hsub_b : Set.range (baseMap b) ⊆ Set.range ι := by
    rw [← hv]
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨v x, (Scheme.Hom.comp_apply v ι x).symm⟩
  have hb : Set.range b ⊆ Set.range i := by
    rw [hrange]
    intro s hs
    rintro ⟨x, hxι, hxs⟩
    have hx : x ∈ Set.range (baseMap b) := by
      rw [range_baseMap b, Set.mem_preimage, hxs]
      exact hs
    exact hxι (hsub_b hx)
  -- Hence the lift of `b`.
  obtain ⟨t, ht⟩ : ∃ t : S ⟶ T, t ≫ i = b := by
    have hrange_fst : Set.range (pullback.fst b i) = Set.univ := by
      rw [AlgebraicGeometry.Scheme.Pullback.range_fst]
      exact Set.eq_univ_of_forall fun x => hb ⟨x, rfl⟩
    haveI : Surjective (pullback.fst b i) := ⟨Set.range_eq_univ.mp hrange_fst⟩
    have hiso : IsIso (pullback.fst b i) := isIso_of_isClosedImmersion_of_surjective _
    refine ⟨inv (pullback.fst b i) ≫ pullback.snd b i, ?_⟩
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  refine ⟨t, ht, ?_⟩
  -- The two maps to `Z` agree after composing with the monomorphism `ι`.
  have hmono : Mono ι :=
    SurjectiveOnStalks.mono_of_injective (f := ι) hι.isClosedEmbedding.injective
  haveI := hmono
  refine (cancel_mono ι).mp ?_
  rw [hv, ← ht, baseMap_comp t i, ← hu, Category.assoc]

end HodgeAtoms
