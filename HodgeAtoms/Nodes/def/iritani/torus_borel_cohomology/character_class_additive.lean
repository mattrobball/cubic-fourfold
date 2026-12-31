module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusAction
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage_kunneth
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.weight_power_ne_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.fixed_center_degree_two_specialization.connected_h0_unit
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
import SymplecticGeometry.AlgebraicTopology.Singular.Nullhomotopic

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- A fixed nonzero vector in `ℂ^(n+1)`, the first standard basis vector. -/
def stageUnitVector (n : ℕ) : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) :=
  ⟨fun j => if j = ⟨0, Nat.succ_pos n⟩ then 1 else 0, by
    intro h
    have h0 := congrFun h ⟨0, Nat.succ_pos n⟩
    simp at h0⟩

/-- The inclusion of the one-coordinate torus as the `i`-th coordinate factor of the
two-coordinate torus. -/
def boolTorusInclusion (i : Bool) : (Unit → ℂˣ) →* (Bool → ℂˣ) :=
  MonoidHom.pi fun j => if j = i then Pi.evalMonoidHom (fun _ : Unit => ℂˣ) () else 1

/-- The inclusion of a coordinate factor of the two-coordinate torus is continuous. -/
theorem boolTorusInclusion_continuous (i : Bool) : Continuous (boolTorusInclusion i) := by
  apply continuous_pi
  intro j
  show Continuous fun u : Unit → ℂˣ =>
    (if j = i then Pi.evalMonoidHom (fun _ : Unit => ℂˣ) () else (1 : (Unit → ℂˣ) →* ℂˣ)) u
  by_cases hj : j = i
  · rw [if_pos hj]
    exact continuous_apply ()
  · rw [if_neg hj]
    exact continuous_const

/-- A family of nonzero vectors for the two-coordinate torus, with a given vector in
coordinate `i` and a fixed vector in the other coordinate. -/
def stageBoolVec {n : ℕ} (i : Bool) (w : TorusVectors Unit n)
    (v0 : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) : TorusVectors Bool n :=
  fun j => if j = i then w () else v0

/-- The coordinate inclusion of tori sends the family with vector `w` in coordinate `i`
to the scalar-twisted family. -/
theorem stageBoolVec_smul {n : ℕ} (i : Bool) (u : Unit → ℂˣ) (w : TorusVectors Unit n)
    (v0 : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) :
    stageBoolVec i (u • w) v0 = boolTorusInclusion i u • stageBoolVec i w v0 := by
  funext j
  by_cases hj : j = i
  · show (if j = i then (u • w) () else v0) =
      ((boolTorusInclusion i u • stageBoolVec i w v0) j)
    rw [if_pos hj]
    change u () • w () = boolTorusInclusion i u j • stageBoolVec i w v0 j
    have hψ : boolTorusInclusion i u j = u () := by simp [boolTorusInclusion, MonoidHom.pi_apply, hj]
    have hbv : stageBoolVec i w v0 j = w () := by simp [stageBoolVec, hj]
    rw [hψ, hbv]
  · show (if j = i then (u • w) () else v0) =
      ((boolTorusInclusion i u • stageBoolVec i w v0) j)
    rw [if_neg hj]
    change v0 = boolTorusInclusion i u j • stageBoolVec i w v0 j
    have hψ : boolTorusInclusion i u j = 1 := by simp [boolTorusInclusion, MonoidHom.pi_apply, hj]
    have hbv : stageBoolVec i w v0 j = v0 := by simp [stageBoolVec, hj]
    rw [hψ, hbv, one_smul]

/-- The constant family of the first standard basis vector, indexed by `Unit`. -/
def stageUnitVecFamily (n : ℕ) : TorusVectors Unit n :=
  fun _ => stageUnitVector n

/-- The first cup power of the weight-one Chern class is the class itself. -/
theorem weightOneChernClass_cupPower_one (n : ℕ) :
    (singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n)) (K := ℂ)
      (weightOneChernClass n)).1 1 = weightOneChernClass n := by
  have h0 : (singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
      (K := ℂ) (weightOneChernClass n)).1 0 =
      TopCat.singularCohomologyZeroOne (TopCat.of (TauCeti.ComplexProjectiveSpace n)) := by
    rw [(singularCohomologyCupPower _ (weightOneChernClass n)).2.1]
    exact (TopCat.singularCohomologyZeroOne_def _).symm
  rw [singularCohomologyCupPower_succ, h0]
  exact TopCat.singularCup_singularCohomologyZeroOne_left _ rfl _

/-- The weight-one Chern class is nonzero in positive projective dimension. -/
theorem weightOneChernClass_ne_zero {n : ℕ} (hn : 1 ≤ n) : weightOneChernClass n ≠ 0 := by
  rw [← weightOneChernClass_cupPower_one n]
  exact weightOneChernClass_cupPower_ne_zero n 1 hn

/-- The constant degree-zero class, placed in degree zero, is the ring unit. -/
theorem stageCoh_of_zeroOne_eq_one (X : TopCat) :
    DirectSum.of (fun k => stageCoh X k) 0 (TopCat.singularCohomologyZeroOne X) =
      (1 : DirectSum ℕ (fun k => stageCoh X k)) := by
  rw [DirectSum.one_def, TopCat.singularCohomologyZeroOne_def]
  rfl

/-- Degree-two singular cohomology of a point vanishes. -/
theorem stageCoh_punit_two_eq_zero (a : stageCoh (TopCat.of PUnit.{1}) 2) : a = 0 := by
  have hconst : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.const PUnit.unit :
        TopCat.of PUnit.{1} ⟶ TopCat.of PUnit.{1}) 2 = 0 :=
    TopCat.singularCohomologyMap_const_eq_zero _ two_ne_zero
  have hid : (TopCat.const PUnit.unit : TopCat.of PUnit.{1} ⟶ TopCat.of PUnit.{1}) = 𝟙 _ := by
    ext x
  rw [hid, TopCat.singularCohomologyMap_id] at hconst
  have h2 := congrArg (fun F => F.hom a) hconst
  simpa using h2

/-- The coordinate class in degree two on a finite Borel model of a point, given by
pullback of the weight-one class along the `i`-th projective projection. -/
def stageCoordClass (i : Bool) (n : ℕ) :
    stageCoh (torusBorelApproximation Bool PUnit.{1} n) 2 :=
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
    (TopCat.ofHom (stageProjCP PUnit.{1} i n)) 2).hom (weightOneChernClass n)

/-- The weight-one class pulled back to the one-coordinate finite Borel model of a point
along the unit comparison and the projective projection. -/
def unitStageClass (n : ℕ) :
    stageCoh (torusBorelApproximation Unit PUnit.{1} n) 2 :=
  letI : MulAction ℂˣ PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
    (unitTorusBorelMap PUnit.{1} n ≫
      TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) 2).hom
    (weightOneChernClass n)

/-- Every degree-two class on a finite two-coordinate Borel model of a point is a linear
combination of the two coordinate classes. -/
theorem stageCoh_bool_two_decomp (n : ℕ)
    (u : stageCoh (torusBorelApproximation Bool PUnit.{1} n) 2) :
    ∃ α β : ℂ, u = α • stageCoordClass true n + β • stageCoordClass false n := by
  have htriv : ∀ (t : Bool → ℂˣ) (y : PUnit.{1}), t • y = y :=
    fun t y => Subsingleton.elim _ _
  obtain ⟨e, he⟩ := connectedSingularH0UnitEquiv (TopCat.of PUnit.{1})
  have hcup0 : (singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
      (K := ℂ) (weightOneChernClass n)).1 0 =
      TopCat.singularCohomologyZeroOne (TopCat.of (TauCeti.ComplexProjectiveSpace n)) := by
    rw [(singularCohomologyCupPower _ (weightOneChernClass n)).2.1]
    exact (TopCat.singularCohomologyZeroOne_def _).symm
  obtain ⟨u', rfl⟩ := (stageKunnethEquiv PUnit.{1} htriv n 2).surjective u
  induction u' using DirectSum.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | add u' v' ih1 ih2 =>
    obtain ⟨α1, β1, h1⟩ := ih1
    obtain ⟨α2, β2, h2⟩ := ih2
    refine ⟨α1 + α2, β1 + β2, ?_⟩
    rw [map_add, h1, h2, add_smul, add_smul]
    abel
  | of p a =>
    obtain ⟨⟨a1, a2⟩, ha1, ha2, hab⟩ := p
    have hcases : (a1 = 0 ∧ a2 = 0) ∨ (a1 = 1 ∧ a2 = 0) ∨ (a1 = 0 ∧ a2 = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨0, 0, ?_⟩
      have ha0 : a = 0 := stageCoh_punit_two_eq_zero a
      rw [stageKunnethEquiv_of, ha0]
      simp only [map_zero, zero_mul, mul_zero, DFinsupp.zero_apply, zero_smul, add_zero]
    · refine ⟨e.symm a, 0, ?_⟩
      have ha : a = e.symm a • TopCat.singularCohomologyZeroOne (TopCat.of PUnit.{1}) :=
        (e.apply_symm_apply a).symm.trans
          ((he _).trans (congrArg _ (TopCat.singularCohomologyZeroOne_def _).symm))
      have hmapY : (TopCat.singularCohomologyMap (stageProjY PUnit.{1} htriv n) 0).hom a =
          e.symm a • TopCat.singularCohomologyZeroOne
            (torusBorelApproximation Bool PUnit.{1} n) := by
        calc (TopCat.singularCohomologyMap (stageProjY PUnit.{1} htriv n) 0).hom a =
              (TopCat.singularCohomologyMap (stageProjY PUnit.{1} htriv n) 0).hom
                (e.symm a • TopCat.singularCohomologyZeroOne (TopCat.of PUnit.{1})) :=
              congrArg _ ha
          _ = e.symm a • (TopCat.singularCohomologyMap (stageProjY PUnit.{1} htriv n) 0).hom
                (TopCat.singularCohomologyZeroOne (TopCat.of PUnit.{1})) :=
              map_smul _ _ _
          _ = e.symm a • TopCat.singularCohomologyZeroOne
                (torusBorelApproximation Bool PUnit.{1} n) :=
              congrArg _ (TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ) _)
      have hmapF : (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat ℂ)) (k := ℂ)
            (M := 𝟙_ (ModuleCat ℂ)) (TopCat.ofHom (stageProjCP PUnit.{1} false n)) 0).hom
          ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
            (K := ℂ) (weightOneChernClass n)).1 0) =
          TopCat.singularCohomologyZeroOne (torusBorelApproximation Bool PUnit.{1} n) := by
        rw [hcup0]
        exact TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ) _
      rw [stageKunnethEquiv_of]
      show (((DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool PUnit.{1} n) t) 0
            ((TopCat.singularCohomologyMap (stageProjY PUnit.{1} htriv n) 0).hom a)) *
          (DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool PUnit.{1} n) t) 0
            ((TopCat.singularCohomologyMap
              (TopCat.ofHom (stageProjCP PUnit.{1} false n)) 0).hom
              ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
                (K := ℂ) (weightOneChernClass n)).1 0)))) *
        (DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool PUnit.{1} n) t) 2
          ((TopCat.singularCohomologyMap
            (TopCat.ofHom (stageProjCP PUnit.{1} true n)) 2).hom
            ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
              (K := ℂ) (weightOneChernClass n)).1 1)))) 2 =
        e.symm a • stageCoordClass true n + 0 • stageCoordClass false n
      rw [hmapY, hmapF, weightOneChernClass_cupPower_one]
      simp only [stageCoordClass, DirectSum.of_smul, stageCoh_of_zeroOne_eq_one, smul_mul_assoc,
        mul_one, one_mul, zero_smul, add_zero, DFinsupp.smul_apply, DirectSum.of_eq_same]
      rfl
    · refine ⟨0, e.symm a, ?_⟩
      have ha : a = e.symm a • TopCat.singularCohomologyZeroOne (TopCat.of PUnit.{1}) :=
        (e.apply_symm_apply a).symm.trans
          ((he _).trans (congrArg _ (TopCat.singularCohomologyZeroOne_def _).symm))
      have hmapY : (TopCat.singularCohomologyMap (stageProjY PUnit.{1} htriv n) 0).hom a =
          e.symm a • TopCat.singularCohomologyZeroOne
            (torusBorelApproximation Bool PUnit.{1} n) := by
        calc (TopCat.singularCohomologyMap (stageProjY PUnit.{1} htriv n) 0).hom a =
              (TopCat.singularCohomologyMap (stageProjY PUnit.{1} htriv n) 0).hom
                (e.symm a • TopCat.singularCohomologyZeroOne (TopCat.of PUnit.{1})) :=
              congrArg _ ha
          _ = e.symm a • (TopCat.singularCohomologyMap (stageProjY PUnit.{1} htriv n) 0).hom
                (TopCat.singularCohomologyZeroOne (TopCat.of PUnit.{1})) :=
              map_smul _ _ _
          _ = e.symm a • TopCat.singularCohomologyZeroOne
                (torusBorelApproximation Bool PUnit.{1} n) :=
              congrArg _ (TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ) _)
      have hmapT : (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat ℂ)) (k := ℂ)
            (M := 𝟙_ (ModuleCat ℂ)) (TopCat.ofHom (stageProjCP PUnit.{1} true n)) 0).hom
          ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
            (K := ℂ) (weightOneChernClass n)).1 0) =
          TopCat.singularCohomologyZeroOne (torusBorelApproximation Bool PUnit.{1} n) := by
        rw [hcup0]
        exact TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ) _
      rw [stageKunnethEquiv_of]
      show (((DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool PUnit.{1} n) t) 0
            ((TopCat.singularCohomologyMap (stageProjY PUnit.{1} htriv n) 0).hom a)) *
          (DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool PUnit.{1} n) t) 2
            ((TopCat.singularCohomologyMap
              (TopCat.ofHom (stageProjCP PUnit.{1} false n)) 2).hom
              ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
                (K := ℂ) (weightOneChernClass n)).1 1)))) *
        (DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool PUnit.{1} n) t) 0
          ((TopCat.singularCohomologyMap
            (TopCat.ofHom (stageProjCP PUnit.{1} true n)) 0).hom
            ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
              (K := ℂ) (weightOneChernClass n)).1 0)))) 2 =
        0 • stageCoordClass true n + e.symm a • stageCoordClass false n
      rw [hmapY, hmapT, weightOneChernClass_cupPower_one]
      simp only [stageCoordClass, DirectSum.of_smul, stageCoh_of_zeroOne_eq_one, smul_mul_assoc,
        mul_one, one_mul, zero_smul, zero_add, DFinsupp.smul_apply, DirectSum.of_eq_same]
      rfl

/-- The unit stage class is nonzero in positive projective dimension. -/
theorem unitStageClass_ne_zero {n : ℕ} (hn : 1 ≤ n) : unitStageClass n ≠ 0 := by
  letI : MulAction ℂˣ PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  haveI : IsIso (unitTorusBorelMap PUnit.{1} n) := isIso_unitTorusBorelMap PUnit.{1} n
  haveI : IsIso (TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) :=
    (TopCat.isIso_iff_isHomeomorph _).mpr (finiteModelProjectiveProjection_point_isHomeomorph n)
  haveI : IsIso (unitTorusBorelMap PUnit.{1} n ≫
      TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) := inferInstance
  have hinj : Function.Injective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (unitTorusBorelMap PUnit.{1} n ≫
          TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) 2).hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  intro hh
  have hh' : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (unitTorusBorelMap PUnit.{1} n ≫
          TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) 2).hom
      (weightOneChernClass n) = 0 := hh
  exact weightOneChernClass_ne_zero hn (hinj (hh'.trans (map_zero _).symm))

end HodgeAtoms
