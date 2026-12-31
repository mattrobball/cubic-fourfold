module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import Other.AlgebraicGeometry.Cycle.Component.GenericPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_stalk_length_fibre
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.Algebra.Module.Equiv.Length
import TauCeti.AlgebraicGeometry.Fibers.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Coefficients of the flat pullback of cycles (Stacks 02RB)

Let `k` be a field and `f : X ⟶ Y` a flat morphism over `k`, of pure relative dimension `r`,
between schemes locally of finite type over `k`. The flat pullback of `n`-cycles
`f^* : Z_n(Y) →+ Z_{n+r}(X)` (TauCeti's `Chow.cyclesPullback`) sends `Σ a_y [closure {y}]` to the locally finite sum
`Σ a_y [f⁻¹(closure {y})]_{n+r}`, where `[f⁻¹(W)]_{n+r}` is the cycle of the scheme-theoretic
inverse image `X ×_Y W` (`HodgeAtoms.Chow.closedSubschemeCycle` of the first projection).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/Gysin42/FlatPullback.lean, Apache-2.0. Modified: restated
on TauCeti's Chow carrier, as a formula for the coefficients of its pullback of cycles.
-/

@[expose] public section

open AlgebraicGeometry Order CategoryTheory Limits TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- The reduced closed subscheme on the closure of a point `y` has generic point mapping to `y`. -/
lemma cycleComponentι_genericPoint {Y : Scheme.{u}} (y : Y) :
    AlgebraicGeometry.cycleComponentι Y y (genericPoint (AlgebraicGeometry.cycleComponent Y y)) =
      y := by
  rw [(genericPoint_spec (AlgebraicGeometry.cycleComponent Y y)).eq
    (AlgebraicGeometry.cycleComponentGenericPoint_isGeneric Y y)]
  rfl

/-- The cycle `[f⁻¹(closure {y})]_m` of the scheme-theoretic inverse image of the reduced closure
of `y` is supported in `f⁻¹(closure {y})`. -/
lemma support_closedSubschemeCycle_pullback_subset {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (f : X ⟶ Y) (y : Y) (m : ℤ) :
    (closedSubschemeCycle (pullback.fst f (AlgebraicGeometry.cycleComponentι Y y)) m :
      AlgebraicCycle X ℤ).support ⊆ f ⁻¹' closure {y} := by
  intro x hx
  rw [closedSubschemeCycle, coe_cyclesPushforward] at hx
  obtain ⟨p, rfl⟩ := AlgebraicCycle.support_map_subset_range _ _ _ _ hx
  rw [Set.mem_preimage, ← AlgebraicGeometry.range_cycleComponentι, ← Scheme.Hom.comp_apply, pullback.condition,
    Scheme.Hom.comp_apply]
  exact ⟨_, rfl⟩

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- The coefficient of a flat pullback at `x` is the (finite) sum over the points `y` of `Y` of the
coefficient of the cycle at `y` times the coefficient at `x` of `[f⁻¹(closure {y})]_{n+r}`. -/
lemma cyclesFlatPullback_apply (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Flat f] (r : ℕ)
    [TauCeti.AlgebraicGeometry.PureRelativeDimension r f] {n : ℤ} (α : cyclesOfDimension Y n)
    (x : X) :
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    (cyclesPullback k f r α : AlgebraicCycle X ℤ) x =
      ∑ᶠ y, (α : AlgebraicCycle Y ℤ) y *
        (closedSubschemeCycle (pullback.fst f (AlgebraicGeometry.cycleComponentι Y y)) (n + r) :
          AlgebraicCycle X ℤ) x := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  rw [cyclesPullback_apply]
  classical
  have hcoefficient {A B : Scheme.{u}} [IsLocallyNoetherian B]
      (j : A ⟶ B) [IsClosedImmersion j] (d : ℤ) (a : A) :
      letI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian j
      (closedSubschemeCycle j d : AlgebraicCycle B ℤ) (j a) =
        if a ∈ pointsOfDimension A d ∧ a ∈ genericPoints A then
          ((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℤ)
        else 0 := by
    let : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian j
    rw [closedSubschemeCycle, cyclesPushforward_apply]
    change (if a ∈ pointsOfDimension A d then
      SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a else 0) = _
    simp only [SchemeFundamentalCyclePreparation.genericComponentLengthCycle]
    by_cases ha : a ∈ pointsOfDimension A d <;> by_cases hg : a ∈ genericPoints A <;> simp [ha, hg]
  have hzero {A B : Scheme.{u}} [IsLocallyNoetherian B]
      (j : A ⟶ B) [IsClosedImmersion j] (d : ℤ) {b : B} (hb : b ∉ Set.range j) :
      (closedSubschemeCycle j d : AlgebraicCycle B ℤ) b = 0 := by
    rw [closedSubschemeCycle]
    exact cyclesPushforward_apply_of_notMem_range _ hb
  -- Genericity in a closed inverse image consists of genericity on the base
  -- and maximality for generization within the fibre.
  let FibreGeneric (a : X) := ∀ a' : X, f a' = f a → a' ⤳ a → a' = a
  have hcomm {A : Scheme.{u}} (j : A ⟶ Y) (p : (pullback f j : Scheme.{u})) :
      f (pullback.fst f j p) = j (pullback.snd f j p) := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
  have hgeneric {A : Scheme.{u}} (j : A ⟶ Y) [IsClosedImmersion j] (p : (pullback f j : Scheme.{u})) :
      p ∈ genericPoints (pullback f j : Scheme.{u}) ↔
        pullback.snd f j p ∈ genericPoints A ∧ FibreGeneric (pullback.fst f j p) := by
    rw [TauCeti.mem_genericPoints_iff, TauCeti.mem_genericPoints_iff]
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · intro a ha
        obtain ⟨p', hp', he⟩ := Flat.generalizingMap (pullback.snd f j) ha
        rw [hp p' hp'] at he
        exact he.symm
      · intro a ha hsp
        obtain ⟨p', hp', -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := j)
          a (pullback.snd f j p) (ha.trans (hcomm j p))
        have hsp' := (pullback.fst f j).isClosedEmbedding.isInducing.specializes_iff.mp
          (hp' ▸ hsp)
        exact hp'.symm.trans (congrArg (pullback.fst f j) (hp p' hsp'))
    · rintro ⟨ha, hfibre⟩ p' hp'
      have he := ha _ (hp'.map (pullback.snd f j).continuous)
      apply (pullback.fst f j).isClosedEmbedding.injective
      apply hfibre _ _ (hp'.map (pullback.fst f j).continuous)
      rw [hcomm, he, ← hcomm]
  have hvanish (y : Y) (hy : y ≠ f x) :
      (α : AlgebraicCycle Y ℤ) y *
        (closedSubschemeCycle (pullback.fst f (AlgebraicGeometry.cycleComponentι Y y))
          (n + r) : AlgebraicCycle X ℤ) x = 0 := by
    apply mul_eq_zero.mpr
    right
    let j := AlgebraicGeometry.cycleComponentι Y y
    change (closedSubschemeCycle (pullback.fst f j) (n + r) : AlgebraicCycle X ℤ) x = 0
    by_cases hx : x ∈ Set.range (pullback.fst f j)
    · obtain ⟨p, rfl⟩ := hx
      rw [hcoefficient]
      apply ite_eq_right
      intro ⟨_, hp⟩
      have hgen := ((hgeneric j p).mp hp).1
      rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hgen
      apply hy
      rw [hcomm, hgen]
      exact (cycleComponentι_genericPoint y).symm
    · exact hzero _ _ hx
  rw [finsum_eq_single _ (f x) hvanish]
  -- A closed base change preserves the residue field, hence the fibre stalk length.
  have hlength {A : Scheme.{u}} (j' : A ⟶ Y) [IsClosedImmersion j']
      (p' : (pullback f j' : Scheme.{u})) (x' : X) (hx' : pullback.fst f j' p' = x')
      (y : Y) (hy : j' (pullback.snd f j' p') = y) (hxy : f x' = y) :
      Module.length ((pullback f j' : Scheme.{u}).presheaf.stalk p')
        ((pullback f j' : Scheme.{u}).presheaf.stalk p') =
        Module.length (A.presheaf.stalk (pullback.snd f j' p'))
          (A.presheaf.stalk (pullback.snd f j' p')) *
        Module.length ((f.fiber y).presheaf.stalk ((f.fiberHomeo y).symm ⟨x', hxy⟩))
          ((f.fiber y).presheaf.stalk ((f.fiberHomeo y).symm ⟨x', hxy⟩)) := by
    subst y
    subst x'
    let g := pullback.snd f j'
    let a := g p'
    let b := g.asFiber p'
    let π : g.fiber a ⟶ f.fiber (j' a) :=
      pullback.map _ _ _ _ (pullback.fst f j') (Spec.map (j'.residueFieldMap a)) j'
        pullback.condition.symm (by simp)
    have hPB := isPullback_fiberToSpecResidueField_of_isPullback
      (IsPullback.of_hasPullback f j') a
    have : IsIso π := hPB.isIso_fst_of_isIso
    have hπ : π ≫ f.fiberι (j' a) = g.fiberι a ≫ pullback.fst f j' := by
      dsimp only [π, Scheme.Hom.fiberι, pullback.map]
      exact pullback.lift_fst ..
    have hpoint : π b = (f.fiberHomeo (j' a)).symm ⟨pullback.fst f j' p', hxy⟩ :=
      (f.fiberι (j' a)).isEmbedding.injective (by
        rw [← Scheme.Hom.comp_apply, hπ, Scheme.Hom.comp_apply,
          Scheme.Hom.fiberι_fiberHomeo_symm]
        rw [show g.fiberι a b = p' from g.fiberι_asFiber p'])
    have hlen := RingEquiv.length_self_eq
      (asIso (π.stalkMap b)).commRingCatIsoToRingEquiv
    rw [hpoint] at hlen
    have h := HodgeAtoms.Stack.flatSchemeStalkLengthFibre g a b
    change Module.length ((pullback f j' : Scheme.{u}).presheaf.stalk (g.fiberι a b))
      ((pullback f j' : Scheme.{u}).presheaf.stalk (g.fiberι a b)) = _ at h
    have hb : g.fiberι a b = p' := g.fiberι_asFiber p'
    rw [hb] at h
    exact h.trans (congrArg (_ * ·) hlen.symm)
  let j := AlgebraicGeometry.cycleComponentι Y (f x)
  let w := genericPoint (AlgebraicGeometry.cycleComponent Y (f x))
  have hw : j w = f x := cycleComponentι_genericPoint (f x)
  obtain ⟨q, hqx, hqw⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := f) (g := j) x w hw.symm
  have hq := hcoefficient (pullback.fst f j) (n + r) q
  rw [hqx] at hq
  change _ = (α : AlgebraicCycle Y ℤ) (f x) *
    (closedSubschemeCycle (pullback.fst f j) (n + r) : AlgebraicCycle X ℤ) x
  by_cases hα : (α : AlgebraicCycle Y ℤ) (f x) = 0
  · rw [hα, zero_mul, zero_mul]
  congr 1
  rw [hq]
  have hqgen : q ∈ genericPoints (pullback f j : Scheme.{u}) ↔ f.IsFiberGenericPoint x := by
    rw [hgeneric, hqx, hqw, f.isFiberGenericPoint_iff_forall_specializes]
    simp [w, genericPoints_eq_singleton, FibreGeneric]
  by_cases hmax : f.IsFiberGenericPoint x
  · obtain ⟨m, hm, hmn⟩ :=
      mem_pointsOfDimension.mp (mem_cyclesOfDimension_iff.mp α.2 hα)
    have hd : q ∈ pointsOfDimension (pullback f j) (n + r) := by
      refine mem_pointsOfDimension.mpr ⟨m + r, ?_, by push_cast; omega⟩
      rw [← Scheme.Hom.height_apply_eq_height (pullback.fst f j), hqx,
        TauCeti.AlgebraicGeometry.height_eq_height_add_of_isFiberGenericPoint k f r hmax, hm]
      norm_cast
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hd, hqgen.mpr hmax⟩),
      AlgebraicCycle.pullbackMultiplicity_of_isFiberGenericPoint f hmax]
    have hqLen := hlength j q x hqx (f x) (by rw [hqw]; exact hw) rfl
    have hone : Module.length ((AlgebraicGeometry.cycleComponent Y (f x)).presheaf.stalk w)
        ((AlgebraicGeometry.cycleComponent Y (f x)).presheaf.stalk w) = 1 := by
      change Module.length (Scheme.functionField (AlgebraicGeometry.cycleComponent Y (f x)))
        (Scheme.functionField (AlgebraicGeometry.cycleComponent Y (f x))) = 1
      rw [Module.length_eq_one_iff]
      infer_instance
    rw [hqw, hone, one_mul] at hqLen
    rw [hqLen]
    -- The local ring of the fibre at `x` is the quotient of the local ring of `X` at `x`.
    obtain ⟨_, e, _⟩ := HodgeAtoms.fiber_stalk_quotient f x
    have hquot {S : Type u} [CommRing S] (J : Ideal S) :
        Module.length S (S ⧸ J) = Module.length (S ⧸ J) (S ⧸ J) :=
      Module.length_eq_of_surjective (Ideal.Quotient.mk_surjective (I := J))
    exact congrArg (fun l : ℕ∞ ↦ (l.toNat : ℤ)) ((hquot _).trans (RingEquiv.length_self_eq e))
  · rw [AlgebraicCycle.pullbackMultiplicity_of_not_isFiberGenericPoint f hmax,
      ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hmax (hqgen.mp h.2)), Nat.cast_zero]

end HodgeAtoms.Chow
