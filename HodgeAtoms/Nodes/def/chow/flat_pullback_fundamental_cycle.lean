module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.flat_pullback_cycles
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_stalk_length_fibre
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.Algebra.Module.Equiv.Length
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback

/-!
# Flat pullback of the cycle of a closed subscheme (Stacks 02RE, part 1)

Statement after AxiomMath/Stacks
(https://github.com/AxiomMath/Stacks), commit c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/FlatPullback/InverseImageCycle.lean and
ExteriorProductAssociativity.lean, Apache-2.0. Modified: restated on TauCeti's Chow carrier.
-/

public section

open AlgebraicGeometry Order CategoryTheory Limits TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- **Stacks 02RE, part 1.** Let `f : X ⟶ Y` be flat of pure relative dimension `r` over a field
`k`, between schemes locally of finite type over `k`, and let `i : Z ⟶ Y` be a closed subscheme
all of whose points have dimension at most `n`. Then the flat pullback of `[Z]_n` is the cycle
`[f⁻¹(Z)]_{n+r}` of the scheme-theoretic inverse image `f⁻¹(Z) = X ×_Y Z`. -/
@[blueprint "def.chow.flat_pullback_fundamental_cycle", stacks 02RE]
theorem cyclesFlatPullback_closedSubschemeCycle (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Flat f]
    (r : ℕ) [TauCeti.AlgebraicGeometry.PureRelativeDimension r f] {Z : Scheme.{u}} (i : Z ⟶ Y)
    [IsClosedImmersion i] {n : ℤ} (hZ : ∀ z : Z, ∃ m : ℕ, height z = m ∧ (m : ℤ) ≤ n) :
    haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
    haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
    cyclesPullback k f r (closedSubschemeCycle i n) =
      closedSubschemeCycle (pullback.fst f i) (n + r) := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  apply Subtype.ext
  ext x
  rw [cyclesFlatPullback_apply]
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
      (closedSubschemeCycle i n : AlgebraicCycle Y ℤ) y *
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
  -- Compare the two local coefficients at the same point of the fibre of f.
  by_cases hx : x ∈ Set.range (pullback.fst f i)
  · obtain ⟨p, hpx⟩ := hx
    let z := pullback.snd f i p
    have hz : f x = i z := hpx ▸ hcomm i p
    let j := AlgebraicGeometry.cycleComponentι Y (f x)
    let w := genericPoint (AlgebraicGeometry.cycleComponent Y (f x))
    have hw : j w = f x := cycleComponentι_genericPoint (f x)
    obtain ⟨q, hqx, hqw⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := f) (g := j) x w hw.symm
    have hleft := hcoefficient i n z
    rw [← hz] at hleft
    have hfibre := hcoefficient (pullback.fst f j) (n + r) q
    rw [hqx] at hfibre
    have hright := hcoefficient (pullback.fst f i) (n + r) p
    rw [hpx] at hright
    change (closedSubschemeCycle i n : AlgebraicCycle Y ℤ) (f x) *
      (closedSubschemeCycle (pullback.fst f j) (n + r) : AlgebraicCycle X ℤ) x = _
    rw [hleft, hfibre, hright]
    have hpgen : p ∈ genericPoints (pullback f i : Scheme.{u}) ↔
        z ∈ genericPoints Z ∧ FibreGeneric x := by
      simpa only [hpx] using hgeneric i p
    have hqgen : q ∈ genericPoints (pullback f j : Scheme.{u}) ↔ FibreGeneric x := by
      rw [hgeneric, hqx, hqw]
      simp [w, genericPoints_eq_singleton]
    rw [hpgen, hqgen]
    by_cases hmax : FibreGeneric x
    · obtain ⟨m, hm, _⟩ := hZ z
      have hheight := height_eq_height_add_of_maximal_in_fiber k f r x hmax
      have hxheight : height x = (m + r : ℕ) := by
        rw [hheight, hz, Scheme.Hom.height_apply_eq_height, hm, Nat.cast_add]
      have hpheight : height p = (m + r : ℕ) := by
        rw [← Scheme.Hom.height_apply_eq_height (pullback.fst f i), hpx, hxheight]
      have hqheight : height q = (m + r : ℕ) := by
        rw [← Scheme.Hom.height_apply_eq_height (pullback.fst f j), hqx, hxheight]
      have hpd : p ∈ pointsOfDimension (pullback f i) (n + r) ↔ z ∈ pointsOfDimension Z n := by
        rw [mem_pointsOfDimension, mem_pointsOfDimension, hpheight, hm]
        constructor
        · rintro ⟨s, hs, hs'⟩
          have he : m + r = s := by exact_mod_cast hs
          exact ⟨m, rfl, by omega⟩
        · rintro ⟨s, hs, hs'⟩
          have he : m = s := by exact_mod_cast hs
          exact ⟨s + r, by rw [← he], by omega⟩
      have hqd : q ∈ pointsOfDimension (pullback f j) (n + r) ↔ z ∈ pointsOfDimension Z n := by
        simpa only [mem_pointsOfDimension, hpheight, hqheight] using hpd
      rw [hpd, hqd]
      by_cases hd : z ∈ pointsOfDimension Z n
      · by_cases hg : z ∈ genericPoints Z
        · simp only [hmax, hd, hg, and_self, ↓reduceIte]
          have hpLen := hlength i p x hpx (f x) hz.symm rfl
          have hqLen := hlength j q x hqx (f x) (by rw [hqw]; exact hw) rfl
          have hone : Module.length ((AlgebraicGeometry.cycleComponent Y (f x)).presheaf.stalk w)
              ((AlgebraicGeometry.cycleComponent Y (f x)).presheaf.stalk w) = 1 := by
            change Module.length (Scheme.functionField (AlgebraicGeometry.cycleComponent Y (f x)))
              (Scheme.functionField (AlgebraicGeometry.cycleComponent Y (f x))) = 1
            rw [Module.length_eq_one_iff]
            infer_instance
          rw [hqw, hone, one_mul] at hqLen
          rw [hpLen, hqLen, ENat.toNat_mul, Nat.cast_mul]
        · simp [hmax, hd, hg]
      · simp [hmax, hd]
    · simp [hmax]
  · have hy : f x ∉ Set.range i := by
      rintro ⟨z, hz⟩
      obtain ⟨p, hp, -⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := f) (g := i) x z hz.symm
      exact hx ⟨p, hp⟩
    rw [hzero i n hy, zero_mul, hzero _ _ hx]

end HodgeAtoms.Chow
