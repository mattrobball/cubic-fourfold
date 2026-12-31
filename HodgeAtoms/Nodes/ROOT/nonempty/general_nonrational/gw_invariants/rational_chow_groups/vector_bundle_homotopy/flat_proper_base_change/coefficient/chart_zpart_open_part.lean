module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.FibreRankSemicontinuity
import StacksFrontier.RingTheory.Length.RingEquiv
import Hironaka.Scheme.Smooth.ExceptionalBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The open part of the scheme-theoretic fibre of a finite morphism over a
point, cut out by an arbitrary subset of its points: the fibre is finite over
the residue field, hence discrete, so every subset of its points is open. The
open part has the same points (exactly the chosen subset), the same local
lengths and residue degrees as the fibre at those points, is finite and flat
over the residue field, and its finrank is the weighted sum of local length
times residue degree over the chosen points. Step of `chart_zpart_rep`. -/
@[blueprint "chart_zpart_open_part"]
theorem cartesianChartFiberOpenPartFinrank {A C : Scheme.{u}} (a : A) (f : C ⟶ A)
    (hf : IsFinite f) {α : Type (u + 1)} (branch : f.fiber a → α) (Z : α)
    [Fintype (f.fiber a)] :
    ∃ (FZ : Scheme.{u}) (ι : FZ ⟶ f.fiber a)
        (π : FZ ⟶ Spec (CommRingCat.of (A.residueField a))),
      IsOpenImmersion ι ∧ π = ι ≫ (f.fiberToSpecResidueField a) ∧
      IsFinite π ∧ Flat π ∧ Function.Injective ι.base ∧
      (∀ y : FZ, branch (ι.base y) = Z) ∧
      (∀ x : f.fiber a, branch x = Z → ∃ y : FZ, ι.base y = x) ∧
      (∀ y : FZ, ((Module.length (FZ.presheaf.stalk y)
            (FZ.presheaf.stalk y)).toNat : ℚ) =
          ((Module.length ((f.fiber a).presheaf.stalk (ι.base y))
            ((f.fiber a).presheaf.stalk (ι.base y))).toNat : ℚ)) ∧
      (∀ y : FZ, π.residueDegree y =
        (f.fiberToSpecResidueField a).residueDegree (ι.base y)) ∧
      (π.finrank (IsLocalRing.closedPoint _) : ℚ) =
        ∑ x : f.fiber a, if branch x = Z then
          ((Module.length ((f.fiber a).presheaf.stalk x)
            ((f.fiber a).presheaf.stalk x)).toNat : ℚ) *
          ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0 := by
  haveI : IsFinite f := hf
  haveI hfin : IsFinite (f.fiberToSpecResidueField a) :=
    Stacks.AlgebraicGeometry.isFinite_fiberToSpecResidueField f a
  haveI : DiscreteTopology (f.fiber a) :=
    Stacks.AlgebraicGeometry.discreteTopology_of_isFinite_over_field (A.residueField a)
      (f.fiberToSpecResidueField a)
  let U : (f.fiber a).Opens := ⟨{x | branch x = Z}, isOpen_discrete _⟩
  haveI hclosed : IsClosedImmersion U.ι :=
    (AlgebraicGeometry.Scheme.Opens.isClosedImmersion_ι_iff U).mpr (isClosed_discrete _)
  haveI hπfin : IsFinite (U.ι ≫ (f.fiberToSpecResidueField a)) := by infer_instance
  have hinj : Function.Injective U.ι.base := fun y₁ y₂ h => Subtype.ext h
  have hlen : ∀ y : (U : Scheme.{u}),
      ((Module.length ((U : Scheme.{u}).presheaf.stalk y)
          ((U : Scheme.{u}).presheaf.stalk y)).toNat : ℚ) =
        ((Module.length ((f.fiber a).presheaf.stalk (U.ι.base y))
          ((f.fiber a).presheaf.stalk (U.ι.base y))).toNat : ℚ) := by
    intro y
    have e : (f.fiber a).presheaf.stalk (U.ι.base y) ≃+*
        (U : Scheme.{u}).presheaf.stalk y :=
      RingEquiv.ofBijective (U.ι.stalkMap y).hom (ConcreteCategory.bijective_of_isIso _)
    rw [Stacks.Module.length_eq_of_ringEquiv e]
  have hdeg : ∀ y : (U : Scheme.{u}),
      (U.ι ≫ (f.fiberToSpecResidueField a)).residueDegree y =
        (f.fiberToSpecResidueField a).residueDegree (U.ι.base y) := by
    intro y
    rw [Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks U.ι y, mul_one]
  have hfinrank :
      ((U.ι ≫ (f.fiberToSpecResidueField a)).finrank (IsLocalRing.closedPoint _) : ℚ) =
        ∑ x : f.fiber a, if branch x = Z then
          ((Module.length ((f.fiber a).presheaf.stalk x)
            ((f.fiber a).presheaf.stalk x)).toNat : ℚ) *
          ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0 := by
    haveI : Fintype (U : Scheme.{u}) := Fintype.ofInjective U.ι.base hinj
    have hfin2 : ((U.ι ≫ (f.fiberToSpecResidueField a)).finrank
          (IsLocalRing.closedPoint (A.residueField a)) : ℚ) =
        ∑ y : (U : Scheme.{u}),
          ((U.ι ≫ (f.fiberToSpecResidueField a)).residueDegree y : ℚ) *
          ((Module.length ((U : Scheme.{u}).presheaf.stalk y)
            ((U : Scheme.{u}).presheaf.stalk y)).toNat : ℚ) := by
      have h := @Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length _ _ _
        (U.ι ≫ (f.fiberToSpecResidueField a)) hπfin
        (IsLocalRing.closedPoint (A.residueField a))
      rw [finsum_eq_sum_of_fintype] at h
      have hcast : ((U.ι ≫ (f.fiberToSpecResidueField a)).finrank
            (IsLocalRing.closedPoint (A.residueField a)) : ℚ) =
          ((∑ y : (U : Scheme.{u}),
            (U.ι ≫ (f.fiberToSpecResidueField a)).residueDegree y *
            (Module.length ((U : Scheme.{u}).presheaf.stalk y)
              ((U : Scheme.{u}).presheaf.stalk y)).toNat : ℕ) : ℚ) := by
        exact_mod_cast h
      rw [hcast, Nat.cast_sum]
      simp only [Nat.cast_mul]
    rw [hfin2]
    have hterm : ∀ y : (U : Scheme.{u}),
        ((U.ι ≫ (f.fiberToSpecResidueField a)).residueDegree y : ℚ) *
          ((Module.length ((U : Scheme.{u}).presheaf.stalk y)
            ((U : Scheme.{u}).presheaf.stalk y)).toNat : ℚ) =
        ((Module.length ((f.fiber a).presheaf.stalk (U.ι.base y))
            ((f.fiber a).presheaf.stalk (U.ι.base y))).toNat : ℚ) *
          ((f.fiberToSpecResidueField a).residueDegree (U.ι.base y) : ℚ) := by
      intro y
      rw [hlen y, hdeg y, mul_comm]
    rw [Finset.sum_congr rfl (fun y _ => hterm y)]
    let e : (U : Scheme.{u}) ≃ {x : f.fiber a // branch x = Z} :=
      Equiv.ofBijective (fun y => ⟨U.ι.base y, y.2⟩)
        ⟨fun {y₁ y₂} h => hinj (congrArg Subtype.val h),
          fun ⟨x, hx⟩ => ⟨⟨x, hx⟩, Subtype.ext rfl⟩⟩
    rw [Fintype.sum_equiv e
      (fun y => ((Module.length ((f.fiber a).presheaf.stalk (U.ι.base y))
          ((f.fiber a).presheaf.stalk (U.ι.base y))).toNat : ℚ) *
        ((f.fiberToSpecResidueField a).residueDegree (U.ι.base y) : ℚ))
      (fun x => ((Module.length ((f.fiber a).presheaf.stalk x.val)
          ((f.fiber a).presheaf.stalk x.val)).toNat : ℚ) *
        ((f.fiberToSpecResidueField a).residueDegree x.val : ℚ)) (fun y => rfl)]
    rw [← Finset.sum_filter]
    exact (Finset.sum_congr (s₁ := (Finset.univ : Finset {x : f.fiber a // branch x = Z}))
      (s₂ := Finset.subtype (fun x : f.fiber a => branch x = Z) Finset.univ)
      (by ext ⟨x, hx⟩; simp) (fun x _ => rfl)).trans
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
        (p := fun x : f.fiber a => branch x = Z)
        (fun x => ((Module.length ((f.fiber a).presheaf.stalk x)
          ((f.fiber a).presheaf.stalk x)).toNat : ℚ) *
          ((f.fiberToSpecResidueField a).residueDegree x : ℚ)))
  refine ⟨(U : Scheme.{u}), U.ι, U.ι ≫ (f.fiberToSpecResidueField a), inferInstance, rfl,
    hπfin, AlgebraicGeometry.flat_of_field _, hinj, fun y => y.2,
    fun x hx => ⟨⟨x, hx⟩, rfl⟩, hlen, hdeg, hfinrank⟩

end HodgeAtoms.Stack
