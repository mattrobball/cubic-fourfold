module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.CategoryTheory.Subobject.Lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild5
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild6
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real

public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicTopology.Singular
open HodgeAtoms.CircleAction HodgeAtoms.TwistInvariance HodgeAtoms.Offline
open scoped DirectSum TensorProduct

/-- Let H be a finite-dimensional rational vector space carrying a rational Hodge structure D, in
the sense of `hodgeGroup`: a finite bigrading of `ℂ ⊗[ℚ] H` with conjugate symmetry.
For `m : ℤ`, the Tate twist `D(m)` is `tateTwist D m`: the same rational vector space, with bidegree `(p, q)` equal to
the bidegree `(p + m, q + m)` of `D`. Then `D(m)` is a rational Hodge structure, its circle action
equals the circle action of `D`, and `hodgeGroup` of the twist equals `hodgeGroup` of `D` as closed
subgroup schemes of the same general linear group, acting identically on `H`.

Let `X` be a smooth projective scheme over `Spec ℂ` and let `l` be a natural number.
Write `D_X` for the canonical Hodge structure on total rational singular cohomology, whose
pieces are given by restriction to the connected components of `X`. The Tate twist of `D_X`
by `-(l + 1)` places a class of type `(a, b)` in type `(a + l + 1, b + l + 1)`, and its
Hodge group is the Hodge group of `D_X` on the same underlying rational vector space.

For `X = ℙⁿ_ℂ`, every nonzero piece of this canonical structure has `p = q`, so the circle action
of `D_X` and of every Tate twist is the trivial homomorphism, and every such Hodge group is the
trivial closed subgroup. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invariance"]
lemma twist_invariance :
    (∀ {H : Type} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
        (D : RationalHodgeStructure H) (m : ℤ),
      (∀ pq : ℤ × ℤ, (tateTwist D m).piece pq = D.piece (pq.1 + m, pq.2 + m)) ∧
        circle_action (tateTwist D m) = circle_action D ∧
        hodgeGroup H (tateTwist D m) = hodgeGroup H D) ∧
    (∀ (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom]
        [IsProjective X.hom] (l : ℕ) (a b : ℤ),
      let H := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X)) k : Type)
      letI : FiniteDimensional ℚ H := (componentwiseBettiHodgeFacts X).1
      let D : RationalHodgeStructure H := smoothProjectiveBettiHodgeStructure X
      let m : ℤ := -((l : ℤ) + 1)
      (tateTwist D m).piece (a + (l : ℤ) + 1, b + (l : ℤ) + 1) = D.piece (a, b) ∧
        hodgeGroup H (tateTwist D m) = hodgeGroup H D) ∧
    (∀ n : ℕ,
      let Xn := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))
      let hP : IsProjective Xn.hom := ((geometricHodgeFacts).2 n).2
      let hS : Smooth Xn.hom := by
        have hdim : SmoothOfRelativeDimension n Xn.hom :=
          HodgeAtoms.projective_space_smooth_relative_dimension n
        exact SmoothOfRelativeDimension.smooth n Xn.hom
      letI : Smooth Xn.hom := hS
      letI : IsProjective Xn.hom := hP
      let H := ⨁ k : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint Xn)) k : Type)
      letI : FiniteDimensional ℚ H := (componentwiseBettiHodgeFacts Xn).1
      let D : RationalHodgeStructure H := smoothProjectiveBettiHodgeStructure Xn
      (∀ pq : ℤ × ℤ, D.piece pq ≠ ⊥ → pq.1 = pq.2) ∧
        circle_action D = 1 ∧
        (∀ m : ℤ, circle_action (tateTwist D m) = 1) ∧
        (hodgeGroup H D).1 = ⊥ ∧
        ∀ m : ℤ, (hodgeGroup H (tateTwist D m)).1 = ⊥) := by
  have hCircle {H : Type} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
      (D : RationalHodgeStructure H) (m : ℤ) :
      circle_action (tateTwist D m) = circle_action D := by
    apply MonoidHom.ext
    intro z
    apply LinearEquiv.ext
    intro x
    simp only [circle_action_eq_realPart]
    congr 1
    have hx : (rationalRealFormEquiv H x : ℂ ⊗[ℚ] H) ∈ ⨆ pq, D.piece pq := by
      rw [D.isInternal.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction D.piece
      (motive := fun v => (tateTwist D m).complexWeightAction z v = D.complexWeightAction z v)
      hx (fun pq v hv => ?_) (by simp) (fun u v hu hv => by simp [hu, hv])
    have hvTwist : v ∈ (tateTwist D m).piece (pq.1 - m, pq.2 - m) := by
      change v ∈ D.piece (pq.1 - m + m, pq.2 - m + m)
      simpa only [sub_add_cancel] using hv
    rw [Bigrading.complexWeightAction_apply_of_mem _ _ hvTwist,
      Bigrading.complexWeightAction_apply_of_mem _ _ hv]
    have hExponent : pq.1 - m - (pq.2 - m) = pq.1 - pq.2 := by omega
    rw [hExponent]
  have hGroup {H : Type} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
      (D : RationalHodgeStructure H) (m : ℤ) :
      hodgeGroup H (tateTwist D m) = hodgeGroup H D := by
    let n := Module.finrank ℚ H
    let basis := Module.finBasis ℚ H
    have hPoints : circleActionRealSchemePoint H n basis (tateTwist D m) =
        circleActionRealSchemePoint H n basis D := by
      funext z
      unfold circleActionRealSchemePoint
      rw [hCircle D m]
    have hContained (P : TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ n)) :
        circleImageContained H n basis (tateTwist D m) P ↔
          circleImageContained H n basis D P := by
      unfold circleImageContained
      rw [hPoints]
    have hTwist := (Classical.choose_spec
      (HodgeAtoms.exists_unique_smallest_rational_subgroup H (tateTwist D m))).1
    have hOriginal := (Classical.choose_spec
      (HodgeAtoms.exists_unique_smallest_rational_subgroup H D)).1
    apply Subtype.ext
    exact le_antisymm
      (hTwist.2 _ ((hContained _).2 hOriginal.1))
      (hOriginal.2 _ ((hContained _).1 hTwist.1))
  refine ⟨fun D m => ⟨fun _ => rfl, hCircle D m, hGroup D m⟩, ?_, ?_⟩
  · intro X _ _ l a b
    let finite := (componentwiseBettiHodgeFacts X).1
    refine ⟨?_, hGroup _ _⟩
    change (smoothProjectiveBettiHodgeStructure X).piece
      (a + (l : ℤ) + 1 + -((l : ℤ) + 1), b + (l : ℤ) + 1 + -((l : ℤ) + 1)) = _
    congr 2 <;> omega
  · intro n Xn hP hS H D
    let finite := (componentwiseBettiHodgeFacts Xn).1
    have hDiag : ∀ pq : ℤ × ℤ, D.piece pq ≠ ⊥ → pq.1 = pq.2 := projectiveDiagonal n
    have hWeight : D.complexWeightAction = 1 := by
      apply MonoidHom.ext
      intro z
      apply LinearEquiv.ext
      intro v
      have hv : v ∈ ⨆ pq, D.piece pq := by
        rw [D.isInternal.submodule_iSup_eq_top]
        exact Submodule.mem_top
      refine Submodule.iSup_induction D.piece
        (motive := fun v => D.complexWeightAction z v = v)
        hv (fun pq v hv => ?_) (by simp) (fun u v hu hv => by simp [hu, hv])
      by_cases hbot : D.piece pq = ⊥
      · rw [hbot] at hv
        have hv0 : v = 0 := (Submodule.mem_bot ℂ).1 hv
        simp [hv0]
      · have hpp := hDiag pq hbot
        rw [Bigrading.complexWeightAction_apply_of_mem _ _ hv]
        have hexp : pq.1 - pq.2 = 0 := by rw [hpp]; simp
        rw [hexp]
        simp
    have hCircleTriv : circle_action D = 1 := by
      apply MonoidHom.ext
      intro z
      apply LinearEquiv.ext
      intro x
      simp only [circle_action_eq_realPart]
      have hact : D.complexWeightAction z (rationalRealFormEquiv H x : ℂ ⊗[ℚ] H) =
          (rationalRealFormEquiv H x : ℂ ⊗[ℚ] H) := by
        rw [hWeight]
        simp
      rw [hact]
      exact rationalRealPart_realForm H x
    refine ⟨hDiag, hCircleTriv, ?_, ?_, ?_⟩
    · intro m
      rw [hCircle D m, hCircleTriv]
    · exact HodgeAtoms.groupTrivialOfCircle D hCircleTriv
    · intro m
      exact HodgeAtoms.groupTrivialOfCircle (tateTwist D m) (by rw [hCircle D m, hCircleTriv])

end
