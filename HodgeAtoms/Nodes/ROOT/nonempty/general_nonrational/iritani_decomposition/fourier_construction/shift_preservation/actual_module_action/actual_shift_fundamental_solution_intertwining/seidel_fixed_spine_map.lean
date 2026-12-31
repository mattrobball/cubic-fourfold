module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_quotient

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.coordinates
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.puncturedPlaneCoordinate.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicGeometry.ComplexProjectiveSpace
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

open SeidelVarietyHelpers

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

attribute [local instance high] SubMulAction.mulAction
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A fixed point defines an algebraic section by pairing with each homogeneous vector. -/
@[blueprint "HodgeAtoms.seidelFixedSpineMap"]
theorem seidelFixedSpineMap {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (w : ComplexPoint Y.over) (hw : ∀ t : ℂˣ, t • w = w) :
    ∃ s : P₁ ⟶ E.variety.over, ∀ v : SeidelVector,
      Point.map s (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v w) := by
  let q : (P₁).left ⟶ Proj (UniversalGrading 1) :=
    Limits.pullback.snd (Limits.terminal.from S) (Limits.terminal.from _)
  let U : Fin 2 → (P₁).left.Opens := fun i =>
    q ⁻¹ᵁ Proj.basicOpen (UniversalGrading 1) (MvPolynomial.X i)
  let inc : ∀ i, openScheme P₁ (U i) ⟶ P₁ := fun i => openInclusion _ _
  have hinc : ∀ i, IsOpenImmersion (inc i).left := fun i =>
    inferInstanceAs (IsOpenImmersion (U i).ι)
  have hcover : Set.range (inc 0).left ∪ Set.range (inc 1).left = Set.univ := by
    change Set.range (U 0).ι ∪ Set.range (U 1).ι = _
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    apply Set.eq_univ_of_forall
    intro x
    have hx : q x ∈ (⊤ : (Proj (UniversalGrading 1)).Opens) := trivial
    rw [← iSup_coordinateBasicOpen_eq_top 1, TopologicalSpace.Opens.mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  let V := fun v : SeidelVector => vectorToComplexPoint (n := 1) v.val v.property
  let A := fun v : SeidelVector => E.points (seidelMk k v w)
  have hA : ∀ u v, V u = V v → A u = A v := by
    intro u v h
    obtain ⟨e, he⟩ := projectiveLineCoordinateHomeomorph 1
    have heq : Projectivization.mk ℂ u.val u.property =
        Projectivization.mk ℂ v.val v.property := by
      apply e.injective
      rw [he, he]
      exact h
    obtain ⟨s, hs⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp heq
    rw [← show s • v = u from Subtype.ext hs]
    apply congrArg E.points
    simpa only [hw] using seidelMk_smul k s v w
  have charts (i : Fin 2) : ∃ r : openScheme P₁ (U i) ⟶ E.variety.over,
      ∀ x : ComplexPoint (openScheme P₁ (U i)), ∃ v, V v = x ≫ inc i ∧ A v = x ≫ r := by
    let D := openScheme P₁ (U i)
    let e := Proj.awayι (UniversalGrading 1) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
    have : IsOpenImmersion e := Proj.instIsOpenImmersionAwayι (UniversalGrading 1) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
    have he : Set.range ((U i).ι ≫ q) ⊆ Set.range e := by
      change Set.range ((U i).ι ≫ q) ⊆ e.opensRange
      have hopen : e.opensRange = Proj.basicOpen (UniversalGrading 1) (MvPolynomial.X i) :=
        Proj.opensRange_awayι (UniversalGrading 1) (MvPolynomial.X i)
          (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
      rw [hopen]
      rintro _ ⟨x, rfl⟩
      exact x.property
    let l := IsOpenImmersion.lift e ((U i).ι ≫ q) he
    have hl : l ≫ e = (U i).ι ≫ q := IsOpenImmersion.lift_fac _ _ _
    let R := CommRingCat.of (HomogeneousLocalization.Away (UniversalGrading 1)
      (MvPolynomial.X i))
    let c : ULift.{0} (Fin 2) → Γ(D.left, ⊤) := fun j =>
      l.appTop ((Scheme.ΓSpecIso R).inv (chartCoordinate i j.down))
    let a := AffineSpace.homOfVector D.hom c
    have ha : Set.range a ⊆ Set.range puncturedPlaneOpen.ι := by
      have hp : a ⁻¹ᵁ (𝔸(ULift.{0} (Fin 2); S)).basicOpen
          (AffineSpace.coord S (ULift.up i)) = ⊤ := by
        rw [Scheme.preimage_basicOpen_top, show a.appTop _ = c (ULift.up i) from
          AffineSpace.homOfVector_appTop_coord _ _ _]
        apply Scheme.basicOpen_of_isUnit
        simp [c, chartCoordinate_self]
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y, rfl⟩
      apply le_iSup (fun j : ULift.{0} (Fin 2) =>
        (𝔸(ULift.{0} (Fin 2); S)).basicOpen (AffineSpace.coord S j)) (ULift.up i)
      change y ∈ (a ⁻¹ᵁ (𝔸(ULift.{0} (Fin 2); S)).basicOpen (AffineSpace.coord S (ULift.up i)) : Set D.left)
      rw [hp]
      trivial
    let b := IsOpenImmersion.lift puncturedPlaneOpen.ι a ha
    have hb : b ≫ puncturedPlaneOpen.ι = a := IsOpenImmersion.lift_fac _ _ _
    let u : D ⟶ puncturedPlane := Over.homMk b (by
      change b ≫ (puncturedPlaneOpen.ι ≫ _) = _
      rw [← Category.assoc, hb, AffineSpace.homOfVector_over])
    refine ⟨lift u (toUnit D ≫ w) ≫ E.quotient, ?_⟩
    intro x
    let φ := (Spec.preimage (x.left ≫ l)).hom
    let v : SeidelVector := ⟨vectorOfAwayRingHom i φ, vectorOfAwayRingHom_ne_zero i φ⟩
    refine ⟨v, ?_, ?_⟩
    · apply Over.OverMorphism.ext
      change vectorToProjectiveSpace v.val v.property = (x ≫ inc i).left
      apply Limits.pullback.hom_ext
      · exact (vectorToProjectiveSpace_toBase _ _).trans (Over.w (x ≫ inc i)).symm
      · refine (vectorToProjectiveSpace_toProj (n := 1) v.val v.property).trans ?_
        refine (chartIntegralProj_eq_chartIntegralProjAt (n := 1) v.val v.property i
          ((vectorOfAwayRingHom_self i φ).trans_ne one_ne_zero)).trans ?_
        change chartIntegralProjAt (vectorOfAwayRingHom i φ) i _ = (x.left ≫ (U i).ι) ≫ q
        unfold chartIntegralProjAt
        rw [awayCoordinateEvaluation_vectorOfAwayRingHom]
        change Spec.map (Spec.preimage (x.left ≫ l)) ≫ e = _
        rw [Spec.map_preimage, Category.assoc, hl, Category.assoc]
    · have hv : ∀ j, v.val j = puncturedPlaneCoordinate (x ≫ u) j := by
        intro j
        rw [puncturedPlaneCoordinate_def]
        change (Spec.preimage (x.left ≫ l)).hom (chartCoordinate i j) =
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
            (((x.left ≫ b) ≫ puncturedPlaneOpen.ι).appTop (AffineSpace.coord S ⟨j⟩))
        rw [specPreimage_apply, Category.assoc, hb, Scheme.Hom.comp_appTop,
          Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
          AffineSpace.homOfVector_appTop_coord]
      refine (E.quotient_points (x ≫ u) w v hv).symm.trans ?_
      change lift (x ≫ u) w ≫ E.quotient = _
      rw [← Category.assoc, comp_lift, ← Category.assoc x (toUnit D),
        show x ≫ toUnit D = 𝟙 _ from Subsingleton.elim _ _, Category.id_comp]
  have : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
  have : Smooth (P₁).hom := SmoothOfRelativeDimension.smooth (n := 1) (f := (P₁).hom)
  have : IsProjective E.variety.over.hom := E.variety.projective
  have := hinc 0
  have := hinc 1
  obtain ⟨r, hr⟩ := charts 0
  obtain ⟨s, hs⟩ := charts 1
  obtain ⟨f, hf, hg⟩ := exists_hom_of_immersions (inc 0) (inc 1) hcover r s (by
    intro a b hab
    obtain ⟨u, hu, hu'⟩ := hr a
    obtain ⟨v, hv, hv'⟩ := hs b
    exact hu'.symm.trans ((hA u v (hu.trans (hab.trans hv.symm))).trans hv'))
  refine ⟨f, fun v => ?_⟩
  let z : S := ⟨⊥, inferInstance⟩
  have hx : (V v).left z ∈ Set.range (inc 0).left ∪ Set.range (inc 1).left := by
    rw [hcover]; trivial
  change V v ≫ f = A v
  rcases hx with hx | hx
  · obtain ⟨a, ha⟩ := exists_factor_point (inc 0) (V v) z hx
    obtain ⟨u, hu, hu'⟩ := hr a
    rw [← ha, Category.assoc, hf, ← hu']
    exact hA u v (hu.trans ha)
  · obtain ⟨a, ha⟩ := exists_factor_point (inc 1) (V v) z hx
    obtain ⟨u, hu, hu'⟩ := hs a
    rw [← ha, Category.assoc, hg, ← hu']
    exact hA u v (hu.trans ha)

end HodgeAtoms
