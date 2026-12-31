module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.character_class_additive
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.character_class_additive
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
import all TauCeti.Topology.Covering.BalancedProduct.Basic
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import SymplecticGeometry.AlgebraicTopology.Singular.Nullhomotopic
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The map of finite Borel models induced by a coordinate inclusion of tori, keeping
a fixed vector in the other coordinate. -/
def torusBorelSubgroupStageMap (i : Bool) (n : ℕ) :
    letI := unitTorusAction PUnit.{1}
    torusBorelApproximation Unit PUnit.{1} n ⟶ torusBorelApproximation Bool PUnit.{1} n :=
  letI := unitTorusAction PUnit.{1}
  torusBorelDescend (boolTorusInclusion i)
    ⟨fun w => stageBoolVec i w (stageUnitVector n), by
      apply continuous_pi
      intro j
      by_cases hj : j = i
      · show Continuous fun w : TorusVectors Unit n =>
          (if j = i then w () else stageUnitVector n)
        simp only [if_pos hj]
        exact continuous_apply ()
      · show Continuous fun w : TorusVectors Unit n =>
          (if j = i then w () else stageUnitVector n)
        simp only [if_neg hj]
        exact continuous_const⟩
    (fun t v => stageBoolVec_smul i t v _)
    (ContinuousMap.id PUnit.{1}) (fun _ _ => Subsingleton.elim _ _)

/-- The subgroup stage map on a representative. -/
theorem torusBorelSubgroupStageMap_mk (i : Bool) (n : ℕ) (w : TorusVectors Unit n)
    (y : PUnit.{1}) :
    letI := unitTorusAction PUnit.{1}
    (torusBorelSubgroupStageMap i n).hom (TauCeti.BalancedProduct.mk (Unit → ℂˣ) w y) =
      TauCeti.BalancedProduct.mk (Bool → ℂˣ) (stageBoolVec i w (stageUnitVector n)) y := by
  change TauCeti.BalancedProduct.mk (Bool → ℂˣ) (stageBoolVec i w (stageUnitVector n)) y =
    TauCeti.BalancedProduct.mk (Bool → ℂˣ) (stageBoolVec i w (stageUnitVector n)) y
  rfl

/-- The diagonal map from the one-coordinate finite model into the common cover for a
coordinate inclusion, keeping a fixed vector in the other coordinate. -/
def torusBorelSubgroupRoofSection (i : Bool) (n : ℕ) :
    letI := unitTorusAction PUnit.{1}
    torusBorelApproximation Unit PUnit.{1} n ⟶ torusBorelRoof (boolTorusInclusion i) PUnit.{1} n :=
  letI := unitTorusAction PUnit.{1}
  letI := torusRoofAction (Y := PUnit.{1}) (boolTorusInclusion i) n
  torusBorelRoofDiagonal PUnit.{1} n ≫ TopCat.ofHom
    ⟨TauCeti.BalancedProduct.mapRight (G := Unit → ℂˣ) (E := TorusVectors Unit n)
      (fun p : TorusVectors Unit n × PUnit.{1} =>
        (stageBoolVec i p.1 (stageUnitVector n), p.2))
      (fun t p => by
        obtain ⟨w, y⟩ := p
        change (stageBoolVec i (t • w) (stageUnitVector n), t • y) =
          ((boolTorusInclusion i) t • stageBoolVec i w (stageUnitVector n), t • y)
        rw [stageBoolVec_smul]),
    TauCeti.BalancedProduct.continuous_mapRight _ _ (by
      apply Continuous.prodMk
      · apply continuous_pi
        intro j
        by_cases hj : j = i
        · show Continuous fun a : TorusVectors Unit n × PUnit.{1} =>
            (if j = i then a.1 () else stageUnitVector n)
          simp only [if_pos hj]
          exact (continuous_apply ()).comp continuous_fst
        · show Continuous fun a : TorusVectors Unit n × PUnit.{1} =>
            (if j = i then a.1 () else stageUnitVector n)
          simp only [if_neg hj]
          exact continuous_const
      · exact continuous_snd)⟩

/-- The diagonal section followed by the source projection is the identity. -/
theorem torusBorelSubgroupRoofSection_source (i : Bool) (n : ℕ) :
    letI := unitTorusAction PUnit.{1}
    letI := torusRoofAction (Y := PUnit.{1}) (boolTorusInclusion i) n
    torusBorelSubgroupRoofSection i n ≫ torusBorelRoofSource (boolTorusInclusion i) PUnit.{1} n =
      𝟙 _ := by
  letI := unitTorusAction PUnit.{1}
  letI := torusRoofAction (Y := PUnit.{1}) (boolTorusInclusion i) n
  ext p
  refine TauCeti.BalancedProduct.ind (G := Unit → ℂˣ)
    (motive := fun p => (torusBorelRoofSource (boolTorusInclusion i) PUnit.{1} n).hom
      ((torusBorelSubgroupRoofSection i n).hom p) = p) (fun v y => ?_) p
  change TauCeti.BalancedProduct.mapRight (G := Unit → ℂˣ) (E := TorusVectors Unit n)
      (Prod.snd : TorusVectors Bool n × PUnit.{1} → PUnit.{1}) (fun _ _ => rfl)
      (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v (stageBoolVec i v (stageUnitVector n), y)) =
    TauCeti.BalancedProduct.mk (Unit → ℂˣ) v y
  rw [TauCeti.BalancedProduct.mapRight_mk]

/-- The diagonal section followed by the target projection is the subgroup stage map. -/
theorem torusBorelSubgroupRoofSection_target (i : Bool) (n : ℕ) :
    letI := unitTorusAction PUnit.{1}
    letI := torusRoofAction (Y := PUnit.{1}) (boolTorusInclusion i) n
    torusBorelSubgroupRoofSection i n ≫
        torusBorelRoofTarget (boolTorusInclusion i) (ContinuousMap.const PUnit.{1} PUnit.unit)
          (fun _ _ => Subsingleton.elim _ _) n =
      torusBorelSubgroupStageMap i n := by
  letI := unitTorusAction PUnit.{1}
  letI := torusRoofAction (Y := PUnit.{1}) (boolTorusInclusion i) n
  ext p
  refine TauCeti.BalancedProduct.ind (G := Unit → ℂˣ)
    (motive := fun p => (torusBorelRoofTarget (boolTorusInclusion i)
        (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) n).hom
      ((torusBorelSubgroupRoofSection i n).hom p) =
      (torusBorelSubgroupStageMap i n).hom p) (fun v y => ?_) p
  rw [torusBorelSubgroupStageMap_mk]
  rfl

/-- The map from a finite Borel model into the common cover for the trivial character,
keeping a fixed vector in the one-coordinate family. -/
def torusBorelTrivialRoofSection (ι : Type) [Finite ι] (n : ℕ) :
    torusBorelApproximation ι PUnit.{1} n ⟶
      torusBorelRoof (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ)) PUnit.{1} n :=
  letI : MulAction (ι → ℂˣ) (TorusVectors Unit n) :=
    MulAction.compHom (TorusVectors Unit n)
      (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ))
  torusBorelDescend (MonoidHom.id (ι → ℂˣ))
    (ContinuousMap.id (TorusVectors ι n)) (fun t v => rfl)
    ⟨fun y => (stageUnitVecFamily n, y), continuous_const.prodMk continuous_id⟩
    (fun t y => by
      have hφ1 : (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ)) t = 1 := by
        ext j
        simp [MonoidHom.pi_apply]
      simp only [ContinuousMap.coe_mk, Prod.smul_mk, MulAction.compHom_smul_def, MonoidHom.id_apply,
        hφ1, one_smul])

/-- The trivial-character section followed by the source projection is the identity. -/
theorem torusBorelTrivialRoofSection_source (ι : Type) [Finite ι] (n : ℕ) :
    torusBorelTrivialRoofSection ι n ≫
        torusBorelRoofSource (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ)) PUnit.{1} n =
      𝟙 _ := by
  letI := torusRoofAction (Y := PUnit.{1})
    (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ)) n
  ext p
  refine TauCeti.BalancedProduct.ind (G := ι → ℂˣ)
    (motive := fun p => (torusBorelRoofSource
        (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ)) PUnit.{1} n).hom
      ((torusBorelTrivialRoofSection ι n).hom p) = p) (fun v y => ?_) p
  change TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
      (Prod.snd : TorusVectors Unit n × PUnit.{1} → PUnit.{1}) (fun _ _ => rfl)
      (TauCeti.BalancedProduct.mk (ι → ℂˣ) v (stageUnitVecFamily n, y)) =
    TauCeti.BalancedProduct.mk (ι → ℂˣ) v y
  rw [TauCeti.BalancedProduct.mapRight_mk]

/-- The trivial-character section followed by the target projection is constant. -/
theorem torusBorelTrivialRoofSection_target (ι : Type) [Finite ι] (n : ℕ) :
    torusBorelTrivialRoofSection ι n ≫
        torusBorelRoofTarget (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ))
          (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) n =
      TopCat.const (TauCeti.BalancedProduct.mk (Unit → ℂˣ) (stageUnitVecFamily n)
        PUnit.unit) := by
  letI := torusRoofAction (Y := PUnit.{1})
    (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ)) n
  ext p
  induction p using TauCeti.BalancedProduct.ind with
  | h v y => rfl

/-- The character class of the trivial character is zero. -/
theorem torusBorelCharacterClass_one {ι Y : Type} [Finite ι] [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y]
    (hχ : Continuous (1 : (ι → ℂˣ) →* ℂˣ)) :
    torusBorelCharacterClass ι Y 1 hχ = 0 := by
  letI : ContinuousSMul (ι → ℂˣ) PUnit.{1} := ⟨continuous_const⟩
  letI : MulAction ℂˣ PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  have hpt : ∀ (hχ' : Continuous (1 : (ι → ℂˣ) →* ℂˣ)),
      torusBorelCharacterClass ι PUnit.{1} 1 hχ' = 0 := by
    intro hχ'
    letI := unitTorusAction PUnit.{1}
    letI : ContinuousSMul (Unit → ℂˣ) PUnit.{1} :=
      ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    have hφ1cont : Continuous (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ)) :=
      continuous_pi fun _ => continuous_const
    have h2 := borelToTorusPullback_eq (ι := ι) (Y := PUnit.{1}) 1 hχ'
      (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => rfl)
    have h3 : ((torusBorelPullback (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ))
          (continuous_pi fun _ => hχ') (ContinuousMap.const PUnit.{1} PUnit.unit)
          (fun _ _ => rfl)).comp
        (unitTorusBorelComparison_existsUnique PUnit.{1}).choose.toAlgHom)
        (borelLambda PUnit.{1} ℂ) =
        torusBorelPullback (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ)) hφ1cont
          (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
          ((unitTorusBorelComparison_existsUnique PUnit.{1}).choose (borelLambda PUnit.{1} ℂ)) := by
      simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    have hclass : torusBorelCharacterClass ι PUnit.{1} 1 hχ' =
        torusBorelPullback (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ)) hφ1cont
          (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
          ((unitTorusBorelComparison_existsUnique PUnit.{1}).choose (borelLambda PUnit.{1} ℂ)) := by
      calc torusBorelCharacterClass ι PUnit.{1} 1 hχ' =
            borelToTorusPullback 1 hχ' (ContinuousMap.const PUnit.{1} PUnit.unit)
              (fun _ _ => rfl) (borelLambda PUnit.{1} ℂ) :=
          torusBorelCharacterClass_eq 1 hχ'
        _ = torusBorelPullback (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ)) hφ1cont
              (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
              ((unitTorusBorelComparison_existsUnique PUnit.{1}).choose
                (borelLambda PUnit.{1} ℂ)) :=
          (congrArg (fun F => F (borelLambda PUnit.{1} ℂ)) h2).trans h3
    have hmain : ∀ n : ℕ, 2 ≤ n →
        ((torusBorelCharacterClass ι PUnit.{1} 1 hχ').val n) 2 = 0 := by
      intro n hn
      have hspec := torusBorelPullback_spec
        (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ)) hφ1cont
        (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
        ((unitTorusBorelComparison_existsUnique PUnit.{1}).choose (borelLambda PUnit.{1} ℂ)) n
      rw [← hclass] at hspec
      have h2' := congrArg (fun z => z 2) hspec
      simp only [Stack.ordinaryCohomologyPullback_apply] at h2'
      rw [unitBorelLambda_component_two hn] at h2'
      have h2'' : (TopCat.singularCohomologyMap
            (torusBorelRoofSource (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ))
              PUnit.{1} n) 2).hom
            (((torusBorelCharacterClass ι PUnit.{1} 1 hχ').val n) 2) =
          (TopCat.singularCohomologyMap
            (torusBorelRoofTarget (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ))
              (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) n) 2).hom
            ((TopCat.singularCohomologyMap
              (unitTorusBorelMap PUnit.{1} n ≫
                TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) 2).hom
              (weightOneChernClass n)) := h2'
      have hconst3 : ((TopCat.const (X := torusBorelApproximation ι PUnit.{1} n)
            (Y := torusBorelApproximation Unit PUnit.{1} n)
            (TauCeti.BalancedProduct.mk (Unit → ℂˣ) (stageUnitVecFamily n) PUnit.unit)) ≫
          (unitTorusBorelMap PUnit.{1} n ≫
            TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n))) =
          TopCat.const (X := torusBorelApproximation ι PUnit.{1} n)
            (Y := TopCat.of (TauCeti.ComplexProjectiveSpace n))
            (((unitTorusBorelMap PUnit.{1} n ≫
              TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)).hom
              (TauCeti.BalancedProduct.mk (Unit → ℂˣ) (stageUnitVecFamily n) PUnit.unit))) := by
        ext p
        rfl
      calc ((torusBorelCharacterClass ι PUnit.{1} 1 hχ').val n) 2 =
            (TopCat.singularCohomologyMap (torusBorelTrivialRoofSection ι n) 2).hom
              ((TopCat.singularCohomologyMap
                (torusBorelRoofSource (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ))
                  PUnit.{1} n) 2).hom
                (((torusBorelCharacterClass ι PUnit.{1} 1 hχ').val n) 2)) := by
            rw [← TopCat.singularCohomologyMap_comp_apply,
              torusBorelTrivialRoofSection_source]
            simp [TopCat.singularCohomologyMap_id]
        _ = (TopCat.singularCohomologyMap (torusBorelTrivialRoofSection ι n) 2).hom
              ((TopCat.singularCohomologyMap
                (torusBorelRoofTarget (MonoidHom.pi fun _ : Unit => (1 : (ι → ℂˣ) →* ℂˣ))
                  (ContinuousMap.const PUnit.{1} PUnit.unit)
                  (fun _ _ => Subsingleton.elim _ _) n) 2).hom
                ((TopCat.singularCohomologyMap
                  (unitTorusBorelMap PUnit.{1} n ≫
                    TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) 2).hom
                  (weightOneChernClass n))) :=
            congrArg _ h2''
        _ = 0 := by
            rw [← TopCat.singularCohomologyMap_comp_apply,
              ← TopCat.singularCohomologyMap_comp_apply,
              torusBorelTrivialRoofSection_target, hconst3,
              TopCat.singularCohomologyMap_const_eq_zero _ two_ne_zero]
            exact LinearMap.zero_apply _
    apply Subtype.ext
    funext n
    ext k
    by_cases hk : k = 2
    · subst hk
      by_cases hn : 2 ≤ n
      · show ((torusBorelCharacterClass ι PUnit.{1} 1 hχ').val n) 2 = 0
        exact hmain n hn
      · have hcomp := torusBorelCohomology_pullback_inclusion
          (torusBorelCharacterClass ι PUnit.{1} 1 hχ') (show n ≤ 2 by omega)
        have hk2 := congrArg (fun z => z 2) hcomp
        rw [Stack.ordinaryCohomologyPullback_apply, hmain 2 (le_refl 2), map_zero] at hk2
        show ((torusBorelCharacterClass ι PUnit.{1} 1 hχ').val n) 2 = 0
        exact hk2.symm
    · have hk2 : (k : ℤ) ≠ 2 := by exact_mod_cast hk
      have hdeg := (torusBorelDegree_mem_iff ι PUnit.{1}).mp
        (torusBorelCharacterClass_mem_degree ι PUnit.{1} 1 hχ') n k hk2
      show ((torusBorelCharacterClass ι PUnit.{1} 1 hχ').val n) k = 0
      exact hdeg
  have hp := torusBorelPullback_characterClass (MonoidHom.id (ι → ℂˣ)) continuous_id
    (ContinuousMap.const Y PUnit.unit) (fun _ _ => Subsingleton.elim _ _) 1 hχ
  have e1 : (1 : (ι → ℂˣ) →* ℂˣ).comp (MonoidHom.id (ι → ℂˣ)) = 1 := by
    ext t
    simp
  simp only [e1] at hp
  calc torusBorelCharacterClass ι Y 1 hχ =
        torusBorelPullback (MonoidHom.id (ι → ℂˣ)) continuous_id
          (ContinuousMap.const Y PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
          (torusBorelCharacterClass ι PUnit.{1} 1 hχ) := hp.symm
    _ = 0 := by
        rw [hpt hχ]
        exact map_zero _

/-- Pulling the `i`-th coordinate class back along the `i`-th subgroup stage map gives
the unit stage class. -/
theorem subgroupStageMap_pullback_self (i : Bool) (n : ℕ) :
    (TopCat.singularCohomologyMap (torusBorelSubgroupStageMap i n) 2).hom
        (stageCoordClass i n) =
      unitStageClass n := by
  letI : MulAction ℂˣ PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  have hmap : torusBorelSubgroupStageMap i n ≫ TopCat.ofHom (stageProjCP PUnit.{1} i n) =
      unitTorusBorelMap PUnit.{1} n ≫
        TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n) := by
    ext p
    induction p using TauCeti.BalancedProduct.ind with
    | h w y =>
      change (stageProjCP PUnit.{1} i n)
          ((torusBorelSubgroupStageMap i n).hom (TauCeti.BalancedProduct.mk (Unit → ℂˣ) w y)) =
        finiteModelProjectiveProjection PUnit.{1} n
          ((unitTorusBorelMap PUnit.{1} n).hom (TauCeti.BalancedProduct.mk (Unit → ℂˣ) w y))
      rw [torusBorelSubgroupStageMap_mk, stageProjCP_mk, unitTorusBorelMap_mk,
        finiteModelProjectiveProjection_mk_normVec]
      have hbv : stageBoolVec i w (stageUnitVector n) i = w () := by simp [stageBoolVec]
      rw [hbv]
  calc (TopCat.singularCohomologyMap (torusBorelSubgroupStageMap i n) 2).hom
        (stageCoordClass i n) =
      (TopCat.singularCohomologyMap
        (torusBorelSubgroupStageMap i n ≫ TopCat.ofHom (stageProjCP PUnit.{1} i n)) 2).hom
        (weightOneChernClass n) := by
        simp only [stageCoordClass]
        rw [← TopCat.singularCohomologyMap_comp_apply]
        rfl
    _ = unitStageClass n := by
        erw [hmap]
        rfl

/-- Pulling the other coordinate class back along a subgroup stage map gives zero. -/
theorem subgroupStageMap_pullback_other (i : Bool) (n : ℕ) :
    (TopCat.singularCohomologyMap (torusBorelSubgroupStageMap i n) 2).hom
        (stageCoordClass (!i) n) =
      0 := by
  have hmap : torusBorelSubgroupStageMap i n ≫ TopCat.ofHom (stageProjCP PUnit.{1} (!i) n) =
      TopCat.const (TauCeti.ComplexProjectiveSpace.mk n (normVec (stageUnitVector n))) := by
    ext p
    induction p using TauCeti.BalancedProduct.ind with
    | h w y =>
      change (stageProjCP PUnit.{1} (!i) n)
          ((torusBorelSubgroupStageMap i n).hom (TauCeti.BalancedProduct.mk (Unit → ℂˣ) w y)) =
        TauCeti.ComplexProjectiveSpace.mk n (normVec (stageUnitVector n))
      rw [torusBorelSubgroupStageMap_mk, stageProjCP_mk]
      have hbv : stageBoolVec i w (stageUnitVector n) (!i) = stageUnitVector n := by
        cases i <;> simp [stageBoolVec]
      rw [hbv]
  calc (TopCat.singularCohomologyMap (torusBorelSubgroupStageMap i n) 2).hom
        (stageCoordClass (!i) n) =
      (TopCat.singularCohomologyMap
        (torusBorelSubgroupStageMap i n ≫ TopCat.ofHom (stageProjCP PUnit.{1} (!i) n)) 2).hom
        (weightOneChernClass n) := by
        simp only [stageCoordClass]
        rw [← TopCat.singularCohomologyMap_comp_apply]
        rfl
    _ = 0 := by
        erw [hmap, TopCat.singularCohomologyMap_const_eq_zero _ two_ne_zero]
        exact LinearMap.zero_apply _

/-- The degree-two stage component of a subgroup pullback is the pullback along the
subgroup stage map. -/
theorem torusBorelSubgroupPullback_stage_two (i : Bool)
    (w : torusBorelCohomology Bool PUnit.{1}) (n : ℕ) :
    letI := unitTorusAction PUnit.{1}
    letI : ContinuousSMul (Unit → ℂˣ) PUnit.{1} :=
      ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    ((torusBorelPullback (boolTorusInclusion i) (boolTorusInclusion_continuous i)
        (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) w).val n) 2 =
      (TopCat.singularCohomologyMap (torusBorelSubgroupStageMap i n) 2).hom ((w.val n) 2) := by
  letI := unitTorusAction PUnit.{1}
  letI : ContinuousSMul (Unit → ℂˣ) PUnit.{1} :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  letI := torusRoofAction (Y := PUnit.{1}) (boolTorusInclusion i) n
  have hspec := torusBorelPullback_spec (boolTorusInclusion i) (boolTorusInclusion_continuous i)
    (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) w n
  have h2 := congrArg (fun z => z 2) hspec
  simp only [Stack.ordinaryCohomologyPullback_apply] at h2
  have h4 := congrArg
    (fun z => (TopCat.singularCohomologyMap (torusBorelSubgroupRoofSection i n) 2).hom z) h2
  rw [← TopCat.singularCohomologyMap_comp_apply,
    ← TopCat.singularCohomologyMap_comp_apply,
    torusBorelSubgroupRoofSection_source, torusBorelSubgroupRoofSection_target] at h4
  simpa using h4

/-- A degree-two class over a point whose two subgroup pullbacks vanish is zero. -/
theorem torusBorelDegreeTwo_eq_zero_of_subgroupPullback
    {w : torusBorelCohomology Bool PUnit.{1}}
    (hw : w ∈ torusBorelDegree Bool PUnit.{1} 2)
    (hwT : torusBorelPullback (boolTorusInclusion true) (boolTorusInclusion_continuous true)
        (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) w = 0)
    (hwF : torusBorelPullback (boolTorusInclusion false) (boolTorusInclusion_continuous false)
        (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) w = 0) :
    w = 0 := by
  apply Subtype.ext
  funext n
  ext k
  by_cases hk : k = 2
  · subst hk
    obtain ⟨α, β, hαβ⟩ := stageCoh_bool_two_decomp n ((w.val n) 2)
    have hotherT : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (torusBorelSubgroupStageMap true n) 2).hom
          (stageCoordClass false n) = 0 :=
      subgroupStageMap_pullback_other true n
    have hσT : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (torusBorelSubgroupStageMap true n) 2).hom
          ((w.val n) 2) =
        α • unitStageClass n := by
      rw [hαβ, map_add, map_smul, map_smul, subgroupStageMap_pullback_self, hotherT, smul_zero,
        add_zero]
    have hotherF : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (torusBorelSubgroupStageMap false n) 2).hom
          (stageCoordClass true n) = 0 :=
      subgroupStageMap_pullback_other false n
    have hselfF : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (torusBorelSubgroupStageMap false n) 2).hom
          (stageCoordClass false n) =
        unitStageClass n :=
      subgroupStageMap_pullback_self false n
    have hσF : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (torusBorelSubgroupStageMap false n) 2).hom
          ((w.val n) 2) =
        β • unitStageClass n := by
      rw [hαβ, map_add, map_smul, map_smul, hotherF, hselfF, smul_zero, zero_add]
    have hα : α • unitStageClass n = 0 := by
      calc α • unitStageClass n =
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (torusBorelSubgroupStageMap true n) 2).hom
              ((w.val n) 2) := hσT.symm
        _ = ((torusBorelPullback (boolTorusInclusion true)
              (boolTorusInclusion_continuous true)
              (ContinuousMap.const PUnit.{1} PUnit.unit)
              (fun _ _ => Subsingleton.elim _ _) w).val n) 2 :=
            (torusBorelSubgroupPullback_stage_two true w n).symm
        _ = 0 := by rw [hwT]; rfl
    have hβ : β • unitStageClass n = 0 := by
      calc β • unitStageClass n =
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (torusBorelSubgroupStageMap false n) 2).hom
              ((w.val n) 2) := hσF.symm
        _ = ((torusBorelPullback (boolTorusInclusion false)
              (boolTorusInclusion_continuous false)
              (ContinuousMap.const PUnit.{1} PUnit.unit)
              (fun _ _ => Subsingleton.elim _ _) w).val n) 2 :=
            (torusBorelSubgroupPullback_stage_two false w n).symm
        _ = 0 := by rw [hwF]; rfl
    by_cases hn : n = 0
    · subst hn
      have hz : ∀ i : Bool, stageCoordClass i 0 = 0 := by
        intro i
        have h0 : weightOneChernClass 0 = 0 := by
          have hiso := TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt
            (n := 0) (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (m := 2) (by norm_num)
          have hsub := ModuleCat.subsingleton_of_isZero hiso
          exact Subsingleton.elim _ _
        show (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP PUnit.{1} i 0)) 2).hom
            (weightOneChernClass 0) = 0
        rw [h0, map_zero]
      rw [hαβ, hz true, hz false]
      simp
    · have hn1 : 1 ≤ n := by omega
      have hα0 : α = 0 := by
        rcases smul_eq_zero.mp hα with h | h
        · exact h
        · exact absurd h (unitStageClass_ne_zero hn1)
      have hβ0 : β = 0 := by
        rcases smul_eq_zero.mp hβ with h | h
        · exact h
        · exact absurd h (unitStageClass_ne_zero hn1)
      rw [hαβ, hα0, hβ0]
      simp
  · have hk2 : (k : ℤ) ≠ 2 := by exact_mod_cast hk
    have hdeg := (torusBorelDegree_mem_iff Bool PUnit.{1}).mp hw n k hk2
    simpa using hdeg

/-- The character class of the product of the two coordinate characters of the
two-coordinate torus over a point is the sum of the coordinate classes. -/
theorem torusBorelCharacterClass_bool_eval_mul
    (hmul : Continuous (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
      Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)) :
    torusBorelCharacterClass Bool PUnit.{1}
        (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
          Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) hmul =
      torusBorelCharacterClass Bool PUnit.{1} (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
          (continuous_apply true) +
        torusBorelCharacterClass Bool PUnit.{1} (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
          (continuous_apply false) := by
  set Lp := torusBorelCharacterClass Bool PUnit.{1}
    (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
      Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) hmul with hLp
  have hcontT : Continuous (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true) :=
    continuous_apply true
  have hcontF : Continuous (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) :=
    continuous_apply false
  set Ls := torusBorelCharacterClass Bool PUnit.{1} (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
        hcontT +
      torusBorelCharacterClass Bool PUnit.{1} (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
        hcontF with hLs
  have hzdeg : Lp + (-1 : ℂ) • Ls ∈ torusBorelDegree Bool PUnit.{1} 2 := by
    rw [hLp, hLs]
    exact add_mem (torusBorelCharacterClass_mem_degree _ _ _ _)
      (Submodule.smul_mem _ _
        (add_mem (torusBorelCharacterClass_mem_degree _ _ _ _)
          (torusBorelCharacterClass_mem_degree _ _ _ _)))
  have hcompT : ∀ (χ : (Bool → ℂˣ) →* ℂˣ) (hχ : Continuous χ),
      torusBorelPullback (boolTorusInclusion true) (boolTorusInclusion_continuous true)
          (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
          (torusBorelCharacterClass Bool PUnit.{1} χ hχ) =
        torusBorelCharacterClass Unit PUnit.{1} (χ.comp (boolTorusInclusion true))
          (hχ.comp (boolTorusInclusion_continuous true)) :=
    fun χ hχ => torusBorelPullback_characterClass _ _ _ _ χ hχ
  have hcompF : ∀ (χ : (Bool → ℂˣ) →* ℂˣ) (hχ : Continuous χ),
      torusBorelPullback (boolTorusInclusion false) (boolTorusInclusion_continuous false)
          (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
          (torusBorelCharacterClass Bool PUnit.{1} χ hχ) =
        torusBorelCharacterClass Unit PUnit.{1} (χ.comp (boolTorusInclusion false))
          (hχ.comp (boolTorusInclusion_continuous false)) :=
    fun χ hχ => torusBorelPullback_characterClass _ _ _ _ χ hχ
  have eT1 : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
        Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion true) =
      Pi.evalMonoidHom (fun _ : Unit => ℂˣ) () := by
    ext u
    simp [boolTorusInclusion, MonoidHom.pi_apply]
  have eT2 : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp (boolTorusInclusion true) =
      Pi.evalMonoidHom (fun _ : Unit => ℂˣ) () := by
    ext u
    simp [boolTorusInclusion, MonoidHom.pi_apply]
  have eT3 : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion true) =
      1 := by
    ext u
    simp [boolTorusInclusion, MonoidHom.pi_apply]
  have eF1 : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
        Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion false) =
      Pi.evalMonoidHom (fun _ : Unit => ℂˣ) () := by
    ext u
    simp [boolTorusInclusion, MonoidHom.pi_apply]
  have eF2 : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp (boolTorusInclusion false) =
      1 := by
    ext u
    simp [boolTorusInclusion, MonoidHom.pi_apply]
  have eF3 : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion false) =
      Pi.evalMonoidHom (fun _ : Unit => ℂˣ) () := by
    ext u
    simp [boolTorusInclusion, MonoidHom.pi_apply]
  have hzT : torusBorelPullback (boolTorusInclusion true) (boolTorusInclusion_continuous true)
        (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
        (Lp + (-1 : ℂ) • Ls) = 0 := by
    have step1 : torusBorelPullback (boolTorusInclusion true) (boolTorusInclusion_continuous true)
          (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
          (Lp + (-1 : ℂ) • Ls) =
        torusBorelPullback (boolTorusInclusion true) (boolTorusInclusion_continuous true)
            (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) Lp +
          (-1 : ℂ) • torusBorelPullback (boolTorusInclusion true)
            (boolTorusInclusion_continuous true)
            (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) Ls := by
      rw [map_add, map_smul]
    have step2 : torusBorelPullback (boolTorusInclusion true) (boolTorusInclusion_continuous true)
            (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) Lp +
          (-1 : ℂ) • torusBorelPullback (boolTorusInclusion true)
            (boolTorusInclusion_continuous true)
            (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) Ls =
        torusBorelCharacterClass Unit PUnit.{1}
            ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
              Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion true))
            (hmul.comp (boolTorusInclusion_continuous true)) +
          (-1 : ℂ) • (torusBorelCharacterClass Unit PUnit.{1}
              ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp (boolTorusInclusion true))
              (hcontT.comp (boolTorusInclusion_continuous true)) +
            torusBorelCharacterClass Unit PUnit.{1}
              ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion true))
              (hcontF.comp (boolTorusInclusion_continuous true))) := by
      rw [hLp, hLs, map_add]
      exact congrArg₂ _ (hcompT _ _) (congrArg ((-1 : ℂ) • ·) (congrArg₂ _ (hcompT _ _) (hcompT _ _)))
    have step3 : torusBorelCharacterClass Unit PUnit.{1}
            ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
              Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion true))
            (hmul.comp (boolTorusInclusion_continuous true)) +
          (-1 : ℂ) • (torusBorelCharacterClass Unit PUnit.{1}
              ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp (boolTorusInclusion true))
              (hcontT.comp (boolTorusInclusion_continuous true)) +
            torusBorelCharacterClass Unit PUnit.{1}
              ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion true))
              (hcontF.comp (boolTorusInclusion_continuous true))) =
        0 := by
      simp only [eT1, eT2, eT3]
      rw [torusBorelCharacterClass_one, add_zero]
      nth_rewrite 1 [← one_smul ℂ (torusBorelCharacterClass Unit PUnit.{1}
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) _)]
      rw [← add_smul, add_neg_cancel, zero_smul]
    exact (step1.trans step2).trans step3
  have hzF : torusBorelPullback (boolTorusInclusion false) (boolTorusInclusion_continuous false)
        (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
        (Lp + (-1 : ℂ) • Ls) = 0 := by
    have step1 : torusBorelPullback (boolTorusInclusion false) (boolTorusInclusion_continuous false)
          (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
          (Lp + (-1 : ℂ) • Ls) =
        torusBorelPullback (boolTorusInclusion false) (boolTorusInclusion_continuous false)
            (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) Lp +
          (-1 : ℂ) • torusBorelPullback (boolTorusInclusion false)
            (boolTorusInclusion_continuous false)
            (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) Ls := by
      rw [map_add, map_smul]
    have step2 : torusBorelPullback (boolTorusInclusion false) (boolTorusInclusion_continuous false)
            (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) Lp +
          (-1 : ℂ) • torusBorelPullback (boolTorusInclusion false)
            (boolTorusInclusion_continuous false)
            (ContinuousMap.const PUnit.{1} PUnit.unit) (fun _ _ => Subsingleton.elim _ _) Ls =
        torusBorelCharacterClass Unit PUnit.{1}
            ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
              Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion false))
            (hmul.comp (boolTorusInclusion_continuous false)) +
          (-1 : ℂ) • (torusBorelCharacterClass Unit PUnit.{1}
              ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp (boolTorusInclusion false))
              (hcontT.comp (boolTorusInclusion_continuous false)) +
            torusBorelCharacterClass Unit PUnit.{1}
              ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion false))
              (hcontF.comp (boolTorusInclusion_continuous false))) := by
      rw [hLp, hLs, map_add]
      exact congrArg₂ _ (hcompF _ _) (congrArg ((-1 : ℂ) • ·) (congrArg₂ _ (hcompF _ _) (hcompF _ _)))
    have step3 : torusBorelCharacterClass Unit PUnit.{1}
            ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
              Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion false))
            (hmul.comp (boolTorusInclusion_continuous false)) +
          (-1 : ℂ) • (torusBorelCharacterClass Unit PUnit.{1}
              ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp (boolTorusInclusion false))
              (hcontT.comp (boolTorusInclusion_continuous false)) +
            torusBorelCharacterClass Unit PUnit.{1}
              ((Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp (boolTorusInclusion false))
              (hcontF.comp (boolTorusInclusion_continuous false))) =
        0 := by
      simp only [eF1, eF2, eF3]
      rw [torusBorelCharacterClass_one, zero_add]
      nth_rewrite 1 [← one_smul ℂ (torusBorelCharacterClass Unit PUnit.{1}
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) _)]
      rw [← add_smul, add_neg_cancel, zero_smul]
    exact (step1.trans step2).trans step3
  have hz0 : Lp + (-1 : ℂ) • Ls = 0 :=
    torusBorelDegreeTwo_eq_zero_of_subgroupPullback hzdeg hzT hzF
  calc Lp = (Lp + (-1 : ℂ) • Ls) + Ls := by
        nth_rewrite 2 [← one_smul ℂ Ls]
        rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    _ = Ls := by rw [hz0, zero_add]

/-- The character class of a product of characters is the sum of the character classes. -/
theorem torusBorelCharacterClass_mul {ι Y : Type} [Finite ι] [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y]
    (χ1 χ2 : (ι → ℂˣ) →* ℂˣ) (h1 : Continuous χ1) (h2 : Continuous χ2)
    (hmul : Continuous (χ1 * χ2)) :
    torusBorelCharacterClass ι Y (χ1 * χ2) hmul =
      torusBorelCharacterClass ι Y χ1 h1 + torusBorelCharacterClass ι Y χ2 h2 := by
  have hmulBool : Continuous (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
      Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) := by
    apply Continuous.mul
    · exact continuous_apply true
    · exact continuous_apply false
  have hΦcont : Continuous (MonoidHom.pi fun i : Bool => if i then χ1 else χ2) := by
    apply continuous_pi
    intro i
    cases i with
    | false => exact h2
    | true => exact h1
  have eprod : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
        Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp
        (MonoidHom.pi fun i : Bool => if i then χ1 else χ2) = χ1 * χ2 := by
    ext t
    simp [MonoidHom.pi_apply]
  have e1 : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp
        (MonoidHom.pi fun i : Bool => if i then χ1 else χ2) = χ1 := by
    ext t
    simp [MonoidHom.pi_apply]
  have e2 : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp
        (MonoidHom.pi fun i : Bool => if i then χ1 else χ2) = χ2 := by
    ext t
    simp [MonoidHom.pi_apply]
  have hp := torusBorelPullback_characterClass
    (MonoidHom.pi fun i : Bool => if i then χ1 else χ2) hΦcont
    (ContinuousMap.const Y PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
    (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true * Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
    hmulBool
  simp only [eprod] at hp
  have hp1 := torusBorelPullback_characterClass
    (MonoidHom.pi fun i : Bool => if i then χ1 else χ2) hΦcont
    (ContinuousMap.const Y PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
    (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true) (continuous_apply true)
  simp only [e1] at hp1
  have hp2 := torusBorelPullback_characterClass
    (MonoidHom.pi fun i : Bool => if i then χ1 else χ2) hΦcont
    (ContinuousMap.const Y PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
    (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) (continuous_apply false)
  simp only [e2] at hp2
  calc torusBorelCharacterClass ι Y (χ1 * χ2) hmul =
        torusBorelPullback (MonoidHom.pi fun i : Bool => if i then χ1 else χ2) hΦcont
          (ContinuousMap.const Y PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
          (torusBorelCharacterClass Bool PUnit.{1}
            (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true *
              Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) hmulBool) := hp.symm
    _ = torusBorelPullback (MonoidHom.pi fun i : Bool => if i then χ1 else χ2) hΦcont
          (ContinuousMap.const Y PUnit.unit) (fun _ _ => Subsingleton.elim _ _)
          (torusBorelCharacterClass Bool PUnit.{1}
              (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true) (continuous_apply true) +
            torusBorelCharacterClass Bool PUnit.{1}
              (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) (continuous_apply false)) := by
        rw [torusBorelCharacterClass_bool_eval_mul hmulBool]
    _ = torusBorelCharacterClass ι Y χ1 h1 + torusBorelCharacterClass ι Y χ2 h2 :=
        (map_add _ _ _).trans (congrArg₂ _ hp1 hp2)

/-- The character class of an integer power of a character is the corresponding integer
multiple of the character class. -/
theorem torusBorelCharacterClass_zpow {ι Y : Type} [Finite ι] [TopologicalSpace Y]
    [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y]
    (χ : (ι → ℂˣ) →* ℂˣ) (hχ : Continuous χ) (n : ℤ)
    (hn : Continuous (χ ^ n)) :
    torusBorelCharacterClass ι Y (χ ^ n) hn =
      ((n : ℤ) : ℂ) • torusBorelCharacterClass ι Y χ hχ := by
  have hpow : ∀ (m : ℕ) (hm : Continuous (χ ^ m)),
      torusBorelCharacterClass ι Y (χ ^ m) hm =
        (m : ℂ) • torusBorelCharacterClass ι Y χ hχ := by
    intro m
    induction m with
    | zero =>
      intro hm
      simp only [pow_zero, Nat.cast_zero, zero_smul]
      exact torusBorelCharacterClass_one hm
    | succ m ih =>
      intro hm
      have hcontm : Continuous (χ ^ m) := (continuous_pow m).comp hχ
      have hmulcont : Continuous (χ ^ m * χ) := by
        apply Continuous.mul
        · exact hcontm
        · exact hχ
      calc torusBorelCharacterClass ι Y (χ ^ (m + 1)) hm =
            torusBorelCharacterClass ι Y (χ ^ m * χ) hmulcont := by
              congr 1
              exact pow_succ χ m
        _ = torusBorelCharacterClass ι Y (χ ^ m) hcontm +
              torusBorelCharacterClass ι Y χ hχ :=
            torusBorelCharacterClass_mul _ _ hcontm hχ hmulcont
        _ = ((m : ℂ) + 1) • torusBorelCharacterClass ι Y χ hχ := by
            rw [ih hcontm, add_smul, one_smul]
        _ = (((m + 1 : ℕ)) : ℂ) • torusBorelCharacterClass ι Y χ hχ := by
            congr 1 <;> simp
  have hinvadd : ∀ (ψ : (ι → ℂˣ) →* ℂˣ) (hψ : Continuous ψ) (hψinv : Continuous ⇑(ψ⁻¹)),
      torusBorelCharacterClass ι Y (ψ⁻¹) hψinv + torusBorelCharacterClass ι Y ψ hψ = 0 := by
    intro ψ hψ hψinv
    have hmulcont : Continuous (ψ * ψ⁻¹) := by
      apply Continuous.mul
      · exact hψ
      · exact hψinv
    have hmul : torusBorelCharacterClass ι Y (ψ * ψ⁻¹) hmulcont =
        torusBorelCharacterClass ι Y ψ hψ + torusBorelCharacterClass ι Y (ψ⁻¹) hψinv :=
      torusBorelCharacterClass_mul ψ (ψ⁻¹) hψ hψinv hmulcont
    have hclass_congr : ∀ {χ θ : (ι → ℂˣ) →* ℂˣ} (hχ : Continuous ⇑χ) (hθ : Continuous ⇑θ),
        χ = θ → torusBorelCharacterClass ι Y χ hχ = torusBorelCharacterClass ι Y θ hθ := by
      intro χ θ hχ hθ e
      cases e
      rfl
    have h1 : torusBorelCharacterClass ι Y (ψ * ψ⁻¹) hmulcont = 0 :=
      (hclass_congr hmulcont continuous_const (mul_inv_cancel ψ)).trans
        (torusBorelCharacterClass_one _)
    rw [add_comm, ← hmul]
    exact h1
  cases n with
  | ofNat m =>
    exact hpow m hn
  | negSucc m =>
    have hcontpow : Continuous (χ ^ (m + 1)) := (continuous_pow _).comp hχ
    have hsum : torusBorelCharacterClass ι Y ((χ ^ (m + 1))⁻¹) hn +
        ((m : ℂ) + 1) • torusBorelCharacterClass ι Y χ hχ = 0 := by
      have h1 := hinvadd (χ ^ (m + 1)) hcontpow hn
      rw [hpow (m + 1) hcontpow] at h1
      push_cast at h1
      exact h1
    have hgoal : torusBorelCharacterClass ι Y ((χ ^ (m + 1))⁻¹) hn =
        ((Int.negSucc m : ℤ) : ℂ) • torusBorelCharacterClass ι Y χ hχ := by
      calc torusBorelCharacterClass ι Y ((χ ^ (m + 1))⁻¹) hn =
            (torusBorelCharacterClass ι Y ((χ ^ (m + 1))⁻¹) hn +
              ((m : ℂ) + 1) • torusBorelCharacterClass ι Y χ hχ) +
              (-((m : ℂ) + 1)) • torusBorelCharacterClass ι Y χ hχ := by
            rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
        _ = (-((m : ℂ) + 1)) • torusBorelCharacterClass ι Y χ hχ := by
            rw [hsum, zero_add]
        _ = ((Int.negSucc m : ℤ) : ℂ) • torusBorelCharacterClass ι Y χ hχ := by
            congr 1 <;> simp [Int.negSucc_eq]
    exact hgoal

end HodgeAtoms
