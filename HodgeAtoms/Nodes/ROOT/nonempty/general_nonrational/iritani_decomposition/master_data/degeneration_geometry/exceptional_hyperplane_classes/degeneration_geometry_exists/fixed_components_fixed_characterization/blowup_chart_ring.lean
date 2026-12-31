module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineAlgebra
public import Mathlib.RingTheory.Ideal.Span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_ring

public section

open AlgebraicGeometry

namespace HodgeAtoms

variable {R : Type*} [CommRing R] {J : Ideal R} {g : R}

/-- Two ring homomorphisms out of a blowup chart ring that agree on the base
ring and on all fractions `x / g` are equal. -/
theorem affineBlowUpAlgebra_ringHom_ext {S : Type*} [CommRing S]
    {Φ Ψ : affineBlowUpAlgebra J g →+* S}
    (hmap : ∀ r : R, Φ (algebraMap R (affineBlowUpAlgebra J g) r) =
      Ψ (algebraMap R (affineBlowUpAlgebra J g) r))
    (hfrac : ∀ x (hx : x ∈ J),
      Φ (affineBlowUpAlgebra.frac (I := J) (a := g) hx) =
        Ψ (affineBlowUpAlgebra.frac (I := J) (a := g) hx)) :
    Φ = Ψ := by
  apply RingHom.ext
  intro z
  obtain ⟨z, hz⟩ := z
  induction hz using affineBlowUpAlgebra.induction_on with
  | mem x hx => exact hfrac x hx
  | algebraMap r => exact hmap r
  | add y z _ _ ihy ihz =>
      change Φ (⟨y, ‹_›⟩ + ⟨z, ‹_›⟩) = Ψ (⟨y, ‹_›⟩ + ⟨z, ‹_›⟩)
      rw [map_add, map_add, ihy, ihz]
  | mul y z _ _ ihy ihz =>
      change Φ (⟨y, ‹_›⟩ * ⟨z, ‹_›⟩) = Ψ (⟨y, ‹_›⟩ * ⟨z, ‹_›⟩)
      rw [map_mul, map_mul, ihy, ihz]

/-- Two ring homomorphisms out of a blowup chart ring that agree on the base
ring and on the fractions of a generating set of the ideal are equal. -/
theorem affineBlowUpAlgebra_ringHom_ext_of_span {S : Type*} [CommRing S]
    {Φ Ψ : affineBlowUpAlgebra J g →+* S} {G : Set R}
    (hJ : J = Ideal.span G)
    (hmap : ∀ r : R, Φ (algebraMap R (affineBlowUpAlgebra J g) r) =
      Ψ (algebraMap R (affineBlowUpAlgebra J g) r))
    (hG : ∀ x ∈ G, ∀ hx : x ∈ J,
      Φ (affineBlowUpAlgebra.frac (I := J) (a := g) hx) =
        Ψ (affineBlowUpAlgebra.frac (I := J) (a := g) hx)) :
    Φ = Ψ := by
  apply affineBlowUpAlgebra_ringHom_ext hmap
  intro x hx
  have hx' : x ∈ Submodule.span R G := by
    rw [hJ] at hx
    exact hx
  have hexp : ∀ y : R, y ∈ Submodule.span R G → y ∈ J := by
    intro y hy
    rw [hJ]
    exact hy
  refine Submodule.span_induction (p := fun y hy =>
    Φ (affineBlowUpAlgebra.frac (I := J) (a := g) (hexp y hy)) =
      Ψ (affineBlowUpAlgebra.frac (I := J) (a := g) (hexp y hy))) ?_ ?_ ?_ ?_ hx'
  · intro y hy
    exact hG y hy _
  · have hz : ∀ h : (0 : R) ∈ J,
        affineBlowUpAlgebra.frac (I := J) (a := g) h = 0 :=
      fun h => affineBlowUpFracZero h
    rw [hz, map_zero, map_zero]
  · intro x y hx hy ihx ihy
    have e : ∀ h : x + y ∈ J,
        affineBlowUpAlgebra.frac (I := J) (a := g) h =
          affineBlowUpAlgebra.frac (I := J) (a := g) (hexp x hx) +
            affineBlowUpAlgebra.frac (I := J) (a := g) (hexp y hy) :=
      fun h => (affineBlowUpFracAdd (hexp x hx) (hexp y hy)).symm
    rw [e, map_add, map_add, ihx, ihy]
  · intro r x hx ih
    have e : ∀ h : r • x ∈ J,
        affineBlowUpAlgebra.frac (I := J) (a := g) h =
          algebraMap R (affineBlowUpAlgebra J g) r *
            affineBlowUpAlgebra.frac (I := J) (a := g) (hexp x hx) :=
      fun h => (affineBlowUpFracAlgebraMapMul r (hexp x hx)).symm
    rw [e, map_mul, map_mul, hmap, ih]

/-- Transport of blowup chart rings along a ring isomorphism carrying the
ideal to the target ideal. -/
theorem affineBlowUpAlgebra_ringEquivOfRingEquiv {R' : Type*} [CommRing R']
    (φ : R ≃+* R') {J' : Ideal R'} (hJ : J.map φ.toRingHom = J')
    {a : R} (ha : a ∈ J) :
    ∃ e : affineBlowUpAlgebra J a ≃+* affineBlowUpAlgebra J' (φ a),
      ∀ x : R, e (algebraMap R (affineBlowUpAlgebra J a) x) =
        algebraMap R' (affineBlowUpAlgebra J' (φ a)) (φ x) := by
  have ha' : φ a ∈ J' := by
    rw [← hJ]
    exact Ideal.mem_map_of_mem φ ha
  have hβJ : J.map ((algebraMap R' (affineBlowUpAlgebra J' (φ a))).comp φ.toRingHom) =
      Ideal.span {(algebraMap R' (affineBlowUpAlgebra J' (φ a))).comp φ.toRingHom a} := by
    rw [← Ideal.map_map, hJ, affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha']
    rfl
  have hβa : ((algebraMap R' (affineBlowUpAlgebra J' (φ a))).comp φ.toRingHom) a ∈
      nonZeroDivisors (affineBlowUpAlgebra J' (φ a)) :=
    affineBlowUpGenMemNonZeroDivisors J' (φ a)
  let δ := affineBlowUpAlgebra.lift
    ((algebraMap R' (affineBlowUpAlgebra J' (φ a))).comp φ.toRingHom) ha hβa hβJ
  have hJsymm : J'.map φ.symm.toRingHom = J := by
    rw [← hJ, Ideal.map_map]
    have hid : φ.symm.toRingHom.comp φ.toRingHom = RingHom.id R := by
      apply RingHom.ext
      intro x
      simp
    rw [hid, Ideal.map_id]
  have hβJ' : J'.map ((algebraMap R (affineBlowUpAlgebra J a)).comp φ.symm.toRingHom) =
      Ideal.span {(algebraMap R (affineBlowUpAlgebra J a)).comp φ.symm.toRingHom (φ a)} := by
    rw [← Ideal.map_map, hJsymm,
      affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha]
    simp
  have hβa' : ((algebraMap R (affineBlowUpAlgebra J a)).comp φ.symm.toRingHom) (φ a) ∈
      nonZeroDivisors (affineBlowUpAlgebra J a) := by
    have h := affineBlowUpGenMemNonZeroDivisors J a
    simpa using h
  let δ' := affineBlowUpAlgebra.lift
    ((algebraMap R (affineBlowUpAlgebra J a)).comp φ.symm.toRingHom) ha' hβa' hβJ'
  have hδmap : ∀ x : R, δ (algebraMap R (affineBlowUpAlgebra J a) x) =
      algebraMap R' (affineBlowUpAlgebra J' (φ a)) (φ x) := by
    intro x
    have h := affineBlowUpAlgebra.lift_comp_algebraMap
      ((algebraMap R' (affineBlowUpAlgebra J' (φ a))).comp φ.toRingHom) ha hβa hβJ
    have := RingHom.congr_fun h x
    exact this
  have hδ'map : ∀ x : R', δ' (algebraMap R' (affineBlowUpAlgebra J' (φ a)) x) =
      algebraMap R (affineBlowUpAlgebra J a) (φ.symm x) := by
    intro x
    have h := affineBlowUpAlgebra.lift_comp_algebraMap
      ((algebraMap R (affineBlowUpAlgebra J a)).comp φ.symm.toRingHom) ha' hβa' hβJ'
    have := RingHom.congr_fun h x
    exact this
  have hδfrac : ∀ x (hx : x ∈ J), ∀ hx' : φ x ∈ J',
      δ (affineBlowUpAlgebra.frac (I := J) (a := a) hx) =
        affineBlowUpAlgebra.frac (I := J') (a := φ a) hx' := by
    intro x hx hx'
    apply affineBlowUpEqOfGenMulEq (J := J') (g := φ a)
    calc algebraMap R' (affineBlowUpAlgebra J' (φ a)) (φ a) *
          δ (affineBlowUpAlgebra.frac (I := J) (a := a) hx)
        = δ (algebraMap R (affineBlowUpAlgebra J a) a *
            affineBlowUpAlgebra.frac (I := J) (a := a) hx) := by
          rw [map_mul, hδmap]
      _ = algebraMap R' (affineBlowUpAlgebra J' (φ a)) (φ x) := by
          rw [affineBlowUpGenMulFrac hx, hδmap]
      _ = algebraMap R' (affineBlowUpAlgebra J' (φ a)) (φ a) *
            affineBlowUpAlgebra.frac (I := J') (a := φ a) hx' := by
          rw [affineBlowUpGenMulFrac hx']
  have hδ'frac : ∀ x' (hx' : x' ∈ J'), ∀ hx : φ.symm x' ∈ J,
      δ' (affineBlowUpAlgebra.frac (I := J') (a := φ a) hx') =
        affineBlowUpAlgebra.frac (I := J) (a := a) hx := by
    intro x' hx' hx
    apply affineBlowUpEqOfGenMulEq (J := J) (g := a)
    calc algebraMap R (affineBlowUpAlgebra J a) a *
          δ' (affineBlowUpAlgebra.frac (I := J') (a := φ a) hx')
        = δ' (algebraMap R' (affineBlowUpAlgebra J' (φ a)) (φ a) *
            affineBlowUpAlgebra.frac (I := J') (a := φ a) hx') := by
          rw [map_mul, hδ'map]
          simp
      _ = algebraMap R (affineBlowUpAlgebra J a) (φ.symm x') := by
          rw [affineBlowUpGenMulFrac hx', hδ'map]
      _ = algebraMap R (affineBlowUpAlgebra J a) a *
            affineBlowUpAlgebra.frac (I := J) (a := a) hx := by
          rw [affineBlowUpGenMulFrac hx]
  have hinv1 : δ'.comp δ = RingHom.id (affineBlowUpAlgebra J a) := by
    apply affineBlowUpAlgebra_ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [hδmap, hδ'map]
      simp
    · intro x hx
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [hδfrac x hx (by rw [← hJ]; exact Ideal.mem_map_of_mem φ hx),
        hδ'frac (φ x) _ (by simpa using hx)]
      congr 1
      simp
  have hinv2 : δ.comp δ' = RingHom.id (affineBlowUpAlgebra J' (φ a)) := by
    apply affineBlowUpAlgebra_ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [hδ'map, hδmap]
      simp
    · intro x' hx'
      simp only [RingHom.comp_apply, RingHom.id_apply]
      have hx : φ.symm x' ∈ J := by
        rw [← hJsymm]
        exact Ideal.mem_map_of_mem φ.symm hx'
      rw [hδ'frac x' hx' hx, hδfrac (φ.symm x') hx (by simpa using hx')]
      congr 1
      simp
  have hbij : Function.Bijective δ :=
    Function.bijective_iff_has_inverse.mpr ⟨δ',
      fun x => by have h := RingHom.congr_fun hinv1 x; simpa using h,
      fun x => by have h := RingHom.congr_fun hinv2 x; simpa using h⟩
  exact ⟨RingEquiv.ofBijective δ hbij, fun x => hδmap x⟩

end HodgeAtoms
