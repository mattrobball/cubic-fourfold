module

public import StacksFrontier.AlgebraicGeometry.InvertibleFiniteDescent.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A one-step contraction of a prestable map over an algebraically closed field that is already
a stable fibre, and which contracts precisely the contracted components of nonpositive
log-canonical degree (and is an isomorphism over every open disjoint from the images of those
components), is an isomorphism: the set of those components is empty, so the step condition
applied to the whole curve makes the underlying morphism of total spaces an isomorphism. -/
theorem isIso_curve_hom_of_isStableFiber_step {K : Type u} [Field K] [IsAlgClosed K]
    {V : Scheme.{u}} {qK : V ⟶ Spec (.of K)} {n : ℕ} {X Y : PrestableMap qK n}
    (d : X ⟶ Y) (hstable : X.IsStableFiber)
    (hiso : ∀ Z : Y.curve.total.Opens, Disjoint (Z : Set Y.curve.total)
        (d.curve.hom '' ⋃₀ {W : Set X.curve.total | ∃ v : X.curve.dualGraph.Vertex,
          X.IsContractedVertex v ∧ X.curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
          W = (X.curve.total.singularLocus K).blowupToBase ''
            (X.curve.total.dualGraphVertexEquiv X.curve.markingPoint v : Set _)}) →
        IsIso (d.curve.hom ∣_ Z)) :
    IsIso d.curve.hom := by
  have hE : {W : Set X.curve.total | ∃ v : X.curve.dualGraph.Vertex,
      X.IsContractedVertex v ∧ X.curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
      W = (X.curve.total.singularLocus K).blowupToBase ''
        (X.curve.total.dualGraphVertexEquiv X.curve.markingPoint v : Set _)} = ∅ := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨v, hv, hle, -⟩
    have hpos : 0 < X.curve.dualGraph.logCanonicalDegree v :=
      (PrestableMap.isStableFiber_iff X).mp hstable v hv
    omega
  have htop : IsIso (d.curve.hom ∣_ (⊤ : Y.curve.total.Opens)) := by
    apply hiso
    rw [hE]
    simp
  exact Stacks.AlgebraicGeometry.InvertibleFiniteDescent.isIso_of_isIso_morphismRestrict_top
    d.curve.hom

/-- A one-step contraction of a prestable map over an algebraically closed field that is already
a stable fibre is an isomorphism of prestable maps. -/
theorem isIso_of_isStableFiber_step {K : Type u} [Field K] [IsAlgClosed K]
    {V : Scheme.{u}} {qK : V ⟶ Spec (.of K)} {n : ℕ} {X Y : PrestableMap qK n}
    (d : X ⟶ Y) (hstable : X.IsStableFiber)
    (hiso : ∀ Z : Y.curve.total.Opens, Disjoint (Z : Set Y.curve.total)
        (d.curve.hom '' ⋃₀ {W : Set X.curve.total | ∃ v : X.curve.dualGraph.Vertex,
          X.IsContractedVertex v ∧ X.curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
          W = (X.curve.total.singularLocus K).blowupToBase ''
            (X.curve.total.dualGraphVertexEquiv X.curve.markingPoint v : Set _)}) →
        IsIso (d.curve.hom ∣_ Z)) :
    IsIso d :=
  (PrestableMap.isIso_iff_isIso_hom d).mpr (isIso_curve_hom_of_isStableFiber_step d hstable hiso)

/-- A one-step contraction of a prestable map over an algebraically closed field that is already
a stable fibre has a stable-fibre target. -/
theorem isStableFiber_target_of_isStableFiber_step {K : Type u} [Field K] [IsAlgClosed K]
    {V : Scheme.{u}} {qK : V ⟶ Spec (.of K)} {n : ℕ} {X Y : PrestableMap qK n}
    (d : X ⟶ Y) (hstable : X.IsStableFiber)
    (hiso : ∀ Z : Y.curve.total.Opens, Disjoint (Z : Set Y.curve.total)
        (d.curve.hom '' ⋃₀ {W : Set X.curve.total | ∃ v : X.curve.dualGraph.Vertex,
          X.IsContractedVertex v ∧ X.curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
          W = (X.curve.total.singularLocus K).blowupToBase ''
            (X.curve.total.dualGraphVertexEquiv X.curve.markingPoint v : Set _)}) →
        IsIso (d.curve.hom ∣_ Z)) :
    Y.IsStableFiber := by
  have hIso : IsIso d := isIso_of_isStableFiber_step d hstable hiso
  exact (PrestableMap.isStableFiber_iff_of_iso (asIso d)).mp hstable

/-- After a stable stage of an iteration, all later steps are isomorphisms and remain stable:
if step `j0` of the iteration is already stable, then every later stage is isomorphic to stage
`j0` under the iteration map and is stable. -/
theorem TAIL {K : Type u} [Field K] [IsAlgClosed K]
    {V : Scheme.{u}} {qK : V ⟶ Spec (.of K)} {n : ℕ} {m : ℕ}
    (X : Fin (m + 1) → PrestableMap qK n)
    (d : ∀ j : Fin m, X j.castSucc ⟶ X j.succ)
    (p : ∀ j : Fin (m + 1), X 0 ⟶ X j)
    (hs : ∀ j : Fin m, p j.succ = p j.castSucc ≫ d j)
    (hiso : ∀ j : Fin m, ∀ U : (X j.succ).curve.total.Opens,
      Disjoint (U : Set (X j.succ).curve.total)
        ((d j).curve.hom '' ⋃₀ {W : Set (X j.castSucc).curve.total |
          ∃ v : (X j.castSucc).curve.dualGraph.Vertex,
            (X j.castSucc).IsContractedVertex v ∧
            (X j.castSucc).curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
            W = ((X j.castSucc).curve.total.singularLocus K).blowupToBase ''
              ((X j.castSucc).curve.total.dualGraphVertexEquiv
                (X j.castSucc).curve.markingPoint v : Set _)}) →
      IsIso ((d j).curve.hom ∣_ U))
    (j0 : Fin (m + 1)) (h0 : (X j0).IsStableFiber) :
    ∀ j : Fin (m + 1), j0 ≤ j →
      ∃ t : X j0 ⟶ X j, IsIso t ∧ p j = p j0 ≫ t ∧ (X j).IsStableFiber := by
  refine Fin.induction (motive := fun j : Fin (m + 1) => j0 ≤ j →
      ∃ t : X j0 ⟶ X j, IsIso t ∧ p j = p j0 ≫ t ∧ (X j).IsStableFiber) ?_ ?_
  · intro hle
    have hj0 : j0 = 0 := by
      apply Fin.ext
      have h : (j0 : ℕ) ≤ 0 := by simpa using Fin.le_def.mp hle
      simpa using Nat.eq_zero_of_le_zero h
    subst j0
    refine ⟨𝟙 (X 0), inferInstance, ?_, h0⟩
    rw [Category.comp_id]
  · intro i ih hle
    by_cases hjeq : j0 = i.succ
    · subst j0
      refine ⟨𝟙 (X i.succ), inferInstance, ?_, h0⟩
      rw [Category.comp_id]
    · have hlei : j0 ≤ i.castSucc := by
        apply Fin.le_def.mpr
        have hleval : (j0 : ℕ) ≤ (i.succ : ℕ) := Fin.le_def.mp hle
        have hne : (j0 : ℕ) ≠ (i.succ : ℕ) := by
          intro h
          exact hjeq (Fin.ext h)
        simp only [Fin.val_succ, Fin.val_castSucc] at hleval hne ⊢
        omega
      obtain ⟨t, htIso, hp, hstab⟩ := ih hlei
      haveI : IsIso t := htIso
      haveI : IsIso (d i) := isIso_of_isStableFiber_step (d i) hstab (hiso i)
      refine ⟨t ≫ d i, inferInstance, ?_,
        isStableFiber_target_of_isStableFiber_step (d i) hstab (hiso i)⟩
      rw [hs i, hp, Category.assoc]

end HodgeAtoms.Stack
