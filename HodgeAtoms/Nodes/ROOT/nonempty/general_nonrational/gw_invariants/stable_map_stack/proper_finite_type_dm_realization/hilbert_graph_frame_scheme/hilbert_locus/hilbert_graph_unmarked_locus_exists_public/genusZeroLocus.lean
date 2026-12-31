module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.api
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.fibre_betti_unit_eq_zero_iff_subsingleton_cohomology_one
import StacksFrontier.AlgebraicGeometry.Flatness.ExtendingFromOpen.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Perfect.FibreBettiNumbersCohomologyBaseChange

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.HilbertGraph

universe u

/-- A point of the base lifts to a geometric point over the algebraic closure of its residue
field. -/
theorem exists_isAlgClosed_point {T : Scheme.{u}} (t : T) :
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (s : Spec (.of K) ⟶ T),
      s (IsLocalRing.closedPoint K) = t := by
  refine ⟨AlgebraicClosure (T.residueField t), inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap (T.residueField t) _)) ≫
      T.fromSpecResidueField t, ?_⟩
  exact (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply t _)

/-- For a proper flat family of finite presentation of genus zero, the first cohomology of the
structure sheaf vanishes on the fibre over every point, not only on geometric fibres. -/
theorem subsingleton_cohomology_fiber_of_genusZero {X S : Scheme.{u}} (π : X ⟶ S)
    [IsProper π] [Flat π] [LocallyOfFinitePresentation π] (h : Stack.GenusZero π) (s : S) :
    Subsingleton (Cohomology (SheafOfModules.unit (π.fiber s).ringCatSheaf) 1) := by
  have hfp : Stacks.AlgebraicGeometry.FinitePresentation π :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨K, _, _, y, hy⟩ := exists_isAlgClosed_point s
  have h0 := (Stack.fibreBetti_unit_eq_zero_iff_subsingleton_cohomology_one hfp inferInstance K
    (IsPullback.of_hasPullback π y)).mpr (h.cohomology_fiber K y)
  rw [hy] at h0
  have hs : S.fromSpecResidueField s (IsLocalRing.closedPoint (S.residueField s)) = s :=
    Scheme.fromSpecResidueField_apply s _
  rw [← hs] at h0
  exact (Stack.fibreBetti_unit_eq_zero_iff_subsingleton_cohomology_one hfp inferInstance
    (S.residueField s) (IsPullback.of_hasPullback π (S.fromSpecResidueField s))).mp h0

/-- The genus-zero locus of a proper flat family of finite presentation: an open of the base
through which a test morphism factors exactly when the pulled-back family has genus zero. -/
theorem exists_opens_genusZero_pullback_iff {X S : Scheme.{u}} (π : X ⟶ S)
    [IsProper π] [Flat π] [LocallyOfFinitePresentation π] :
    ∃ U : S.Opens, ∀ {T : Scheme.{u}} (a : T ⟶ S),
      (∃ b : T ⟶ U.toScheme, b ≫ U.ι = a) ↔ Stack.GenusZero (pullback.snd π a) := by
  have hfp : Stacks.AlgebraicGeometry.FinitePresentation π :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  let β := Stacks.AlgebraicGeometry.FibreBetti.fibreBetti π
    (SheafOfModules.unit X.ringCatSheaf) 1
  have hβ : UpperSemicontinuous β :=
    (Stacks.AlgebraicGeometry.FibreBetti.fibreBetti_baseChange_upperSemicontinuous_isLocallyConstructible
      π hfp (SheafOfModules.unit X.ringCatSheaf)
      (Stacks.AlgebraicGeometry.isFlatOver_unit_of_flat π) 1).2.1
  have hopen : IsOpen {s : S | β s < 1} := hβ.isOpen_preimage 1
  -- vanishing of the Betti number at the image of a geometric point of `T`
  have key : ∀ {T : Scheme.{u}} (a : T ⟶ S) (K : Type u) [Field K] (y : Spec (.of K) ⟶ T),
      β (a (y (IsLocalRing.closedPoint K))) < 1 ↔
        Subsingleton (Cohomology
          (SheafOfModules.unit (pullback (pullback.snd π a) y).ringCatSheaf) 1) := by
    intro T a K _ y
    have h := Stack.fibreBetti_unit_eq_zero_iff_subsingleton_cohomology_one hfp inferInstance K
      ((IsPullback.of_hasPullback (pullback.snd π a) y).paste_horiz
        (IsPullback.of_hasPullback π a))
    rw [Nat.lt_one_iff]
    exact h
  refine ⟨⟨_, hopen⟩, fun {T} a => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨b, rfl⟩ K _ _ y
    exact (key _ K y).mp (b (y (IsLocalRing.closedPoint K))).2
  · have hrange : Set.range a ⊆ Set.range (Scheme.Opens.ι ⟨_, hopen⟩) := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      obtain ⟨K, _, _, y, rfl⟩ := exists_isAlgClosed_point t
      exact (key a K y).mpr (h.cohomology_fiber K y)
    exact ⟨IsOpenImmersion.lift _ a hrange, IsOpenImmersion.lift_fac _ a hrange⟩

end HodgeAtoms.HilbertGraph
