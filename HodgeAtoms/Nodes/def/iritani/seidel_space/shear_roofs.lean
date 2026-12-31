module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap_maps
import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart_cohomology
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_overlap
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.low_degree_sphere
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom
import TauCeti.AlgebraicTopology.Cohomology.Point
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

attribute [local instance] seidelFibreActionZero seidelFibreActionZero_continuousSMul

/-- The projection-like map `(y, c) ↦ c^(-k) • y` from `Y × ℂˣ` to `Y`. -/
@[blueprint "seidel_prod_shear_proj_map"]
def seidelProdShearProjMap : C(Y × ℂˣ, Y) :=
  ⟨fun p => (p.2) ^ (-k) • p.1, by
    have hzpow : Continuous fun p : Y × ℂˣ => (p.2) ^ (-k) := by fun_prop
    exact hzpow.smul continuous_fst⟩

/-- The shear projection map at a point. -/
@[blueprint "seidel_prod_shear_proj_map_apply"]
theorem seidelProdShearProjMap_apply (p : Y × ℂˣ) :
    seidelProdShearProjMap k Y p = (p.2) ^ (-k) • p.1 := by
  simp only [seidelProdShearProjMap]
  rfl

/-- The shear projection map is equivariant for the Seidel torus shear. -/
@[blueprint "seidel_prod_shear_proj_map_equivariant"]
theorem seidelProdShearProjMap_equivariant (t : Bool → ℂˣ) (p : Y × ℂˣ) :
    seidelProdShearProjMap k Y
        (@HSMul.hSMul (Bool → ℂˣ) (Y × ℂˣ) (Y × ℂˣ)
          (@instHSMul (Bool → ℂˣ) (Y × ℂˣ) (@SemigroupAction.toSMul (Bool → ℂˣ) (Y × ℂˣ) _
            (seidelProdBoolAction Y).toSemigroupAction)) t p) =
      (seidelTorusShear k t) • seidelProdShearProjMap k Y p := by
  have hchar : seidelFibreCharacter 0 (seidelTorusShear k t) = t true * t false ^ (-k) := by
    rw [seidelFibreCharacter_zero_shear, seidelFibreCharacter_apply]
  simp only [seidelProdShearProjMap_apply]
  show ((t false * p.2) ^ (-k)) • (t true • p.1) =
    seidelFibreCharacter 0 (seidelTorusShear k t) • ((p.2) ^ (-k) • p.1)
  rw [hchar]
  simp only [mul_zpow, smul_smul]
  congr 1
  ac_rfl

/-- Forgetting the middle vector family and the second factor coordinate: the map from the
iterated roof for `(id, shear)` to the identity roof of the fibre. -/
@[blueprint "seidel_prod_roof_alpha_map"]
def seidelProdRoofAlphaMap (m : ℕ) :
    letI := torusRoofAction (Y := Y × ℂˣ) ((seidelTorusShear k).comp (MonoidHom.id _)) m
    torusBorelRoof (MonoidHom.id (Bool → ℂˣ)) (TorusVectors Bool m × (Y × ℂˣ)) m ⟶
      @torusBorelRoof Bool Bool (MonoidHom.id (Bool → ℂˣ)) Y _ (seidelFibreAction 0 Y) m :=
  letI := torusRoofAction (Y := Y × ℂˣ) ((seidelTorusShear k).comp (MonoidHom.id _)) m
  letI := torusRoofAction (Y := TorusVectors Bool m × (Y × ℂˣ)) (MonoidHom.id (Bool → ℂˣ)) m
  letI := seidelFibreAction 0 Y
  letI := torusRoofAction (Y := Y) (MonoidHom.id (Bool → ℂˣ)) m
  torusBorelRoofMapRight (MonoidHom.id (Bool → ℂˣ)) m
    (fun p => (p.1, p.2.2.1) : (TorusVectors Bool m × (TorusVectors Bool m × (Y × ℂˣ))) →
      (TorusVectors Bool m × Y))
    (fun t p => Prod.ext rfl (by
      show t true • p.2.2.1 = seidelFibreCharacter 0 t • p.2.2.1
      have hchar : seidelFibreCharacter 0 t = t true := by
        change t true * t false ^ (-(0 : ℤ)) = t true
        simp
      rw [hchar]))
    (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd)))

/-- The twisted forgetful map from the iterated roof for `(id, shear)` to the identity roof
of the fibre, twisting the remaining vector family by the ratio coordinate. -/
@[blueprint "seidel_prod_roof_beta_map"]
def seidelProdRoofBetaMap (m : ℕ) :
    letI := torusRoofAction (Y := Y × ℂˣ) ((seidelTorusShear k).comp (MonoidHom.id _)) m
    torusBorelRoof (MonoidHom.id (Bool → ℂˣ)) (TorusVectors Bool m × (Y × ℂˣ)) m ⟶
      @torusBorelRoof Bool Bool (MonoidHom.id (Bool → ℂˣ)) Y _ (seidelFibreAction 0 Y) m :=
  letI := torusRoofAction (Y := Y × ℂˣ) ((seidelTorusShear k).comp (MonoidHom.id _)) m
  letI := torusRoofAction (Y := TorusVectors Bool m × (Y × ℂˣ)) (MonoidHom.id (Bool → ℂˣ)) m
  letI := seidelFibreAction 0 Y
  letI := torusRoofAction (Y := Y) (MonoidHom.id (Bool → ℂˣ)) m
  torusBorelRoofMapRight (MonoidHom.id (Bool → ℂˣ)) m
    (fun p => ((fun i => if i then (p.2.2.2) ^ k • p.2.1 true else p.2.1 false), p.2.2.1) :
      (TorusVectors Bool m × (TorusVectors Bool m × (Y × ℂˣ))) → (TorusVectors Bool m × Y))
    (fun t (p : TorusVectors Bool m × (TorusVectors Bool m × (Y × ℂˣ))) => Prod.ext (by
      funext i
      cases i
      · rfl
      · show ((t false * p.2.2.2) ^ k) • ((t true * t false ^ (-k)) • p.2.1 true) =
          t true • ((p.2.2.2) ^ k • p.2.1 true)
        simp only [mul_zpow, smul_smul]
        congr 1
        rw [zpow_neg (t false) k,
          show (t false ^ k) * (p.2.2.2 ^ k) * (t true * (t false ^ k)⁻¹) =
            t true * (p.2.2.2 ^ k) * ((t false ^ k) * (t false ^ k)⁻¹) from by ac_rfl,
          mul_inv_cancel, mul_one]) (by
      show t true • p.2.2.1 = seidelFibreCharacter 0 t • p.2.2.1
      have hchar : seidelFibreCharacter 0 t = t true := by
        change t true * t false ^ (-(0 : ℤ)) = t true
        simp
      rw [hchar]))
    (by
      apply Continuous.prodMk
      · apply continuous_pi
        intro i
        cases i
        · exact (continuous_apply false).comp (continuous_fst.comp continuous_snd)
        · have hzpow : Continuous fun p : TorusVectors Bool m × (TorusVectors Bool m × (Y × ℂˣ)) =>
              (p.2.2.2) ^ k := by fun_prop
          exact (nonZeroSubMul_continuous_smul m).comp
            (Continuous.prodMk hzpow
              ((continuous_apply true).comp (continuous_fst.comp continuous_snd)))
      · exact continuous_fst.comp (continuous_snd.comp continuous_snd))

/-- The diagonal-like map from the identity roof of `Y × ℂˣ` to the iterated roof, inserting
the twisted vector family. -/
@[blueprint "seidel_prod_roof_delta_map"]
def seidelProdRoofDeltaMap (m : ℕ) :
    torusBorelRoof (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) m ⟶
      letI := torusRoofAction (Y := Y × ℂˣ) ((seidelTorusShear k).comp (MonoidHom.id _)) m
      torusBorelRoof (MonoidHom.id (Bool → ℂˣ)) (TorusVectors Bool m × (Y × ℂˣ)) m :=
  letI := torusRoofAction (Y := Y × ℂˣ) ((seidelTorusShear k).comp (MonoidHom.id _)) m
  letI := torusRoofAction (Y := TorusVectors Bool m × (Y × ℂˣ)) (MonoidHom.id (Bool → ℂˣ)) m
  torusBorelRoofMapRight (MonoidHom.id (Bool → ℂˣ)) m
    (fun p => (p.1, ((fun i => if i then (p.2.2) ^ (-k) • p.1 true else p.1 false), p.2)) :
      (TorusVectors Bool m × (Y × ℂˣ)) → (TorusVectors Bool m × (TorusVectors Bool m × (Y × ℂˣ))))
    (fun t p => Prod.ext rfl (Prod.ext (by
      funext i
      cases i
      · rfl
      · show ((t false * p.2.2) ^ (-k)) • (t true • p.1 true) =
          (t true * t false ^ (-k)) • ((p.2.2) ^ (-k) • p.1 true)
        simp only [mul_zpow, smul_smul]
        congr 1
        ac_rfl) rfl))
    (by
      apply Continuous.prodMk
      · exact continuous_fst
      · apply Continuous.prodMk
        · apply continuous_pi
          intro i
          cases i
          · exact (continuous_apply false).comp continuous_fst
          · have hzpow : Continuous fun p : TorusVectors Bool m × (Y × ℂˣ) =>
                (p.2.2) ^ (-k) := by fun_prop
            exact (nonZeroSubMul_continuous_smul m).comp
              (Continuous.prodMk hzpow ((continuous_apply true).comp continuous_fst))
        · exact continuous_snd)

/-- The alpha and beta roof maps agree after the source projection. -/
@[blueprint "seidel_prod_roof_alpha_beta_source"]
theorem seidelProdRoofAlpha_beta_source (m : ℕ) :
    (seidelProdRoofAlphaMap k Y m) ≫
        @torusBorelRoofSource Bool Bool (MonoidHom.id (Bool → ℂˣ)) Y _ (seidelFibreAction 0 Y) m =
      (seidelProdRoofBetaMap k Y m) ≫
        @torusBorelRoofSource Bool Bool (MonoidHom.id (Bool → ℂˣ)) Y _ (seidelFibreAction 0 Y) m := by
  ext p
  letI := torusRoofAction (Y := Y × ℂˣ) ((seidelTorusShear k).comp (MonoidHom.id _)) m
  obtain ⟨v, p2, rfl⟩ := torusBorelRoof_exists_rep (MonoidHom.id (Bool → ℂˣ)) m p
  obtain ⟨w, v2, y, c⟩ := p2
  simp only [ConcreteCategory.comp_apply, seidelProdRoofAlphaMap, seidelProdRoofBetaMap,
    torusBorelRoofMapRight_cast_mk, torusBorelRoofSource_cast_mk]
  rfl

/-- The composite of the middle roof map with the identity target for the first projection is
the alpha roof map followed by the identity target for the fibre identity. -/
@[blueprint "seidel_prod_roof_comp_mid_target"]
theorem seidelProdRoofCompMid_target (m : ℕ) :
    (torusBorelRoofCompMid (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k) m) ≫
        @torusBorelRoofTarget Bool Bool (Y × ℂˣ) Y inferInstance (seidelProdBoolAction Y) inferInstance (seidelFibreAction 0 Y)
          (MonoidHom.id (Bool → ℂˣ)) ContinuousMap.fst (seidelProdFst_equivariant Y) m =
      (seidelProdRoofAlphaMap k Y m) ≫
        @torusBorelRoofTarget Bool Bool Y Y _ (seidelFibreAction 0 Y) _ (seidelFibreAction 0 Y)
          (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) m := by
  ext p
  letI := torusRoofAction (Y := Y × ℂˣ) ((seidelTorusShear k).comp (MonoidHom.id _)) m
  obtain ⟨v, p2, rfl⟩ := torusBorelRoof_exists_rep (MonoidHom.id (Bool → ℂˣ)) m p
  obtain ⟨w, v2, y, c⟩ := p2
  simp only [ConcreteCategory.comp_apply, torusBorelRoofCompMid_cast_mk,
    torusBorelRoofTarget_cast_mk, seidelProdRoofAlphaMap, torusBorelRoofMapRight_cast_mk,
    ContinuousMap.fst_apply, ContinuousMap.id_apply]
  erw [torusBorelRoofTarget_cast_mk, ContinuousMap.id_apply]

/-- The composite of the right roof map with the shear target for the shear projection is the
beta roof map followed by the identity target for the fibre identity. -/
@[blueprint "seidel_prod_roof_comp_right_target"]
theorem seidelProdRoofCompRight_target (m : ℕ) :
    (torusBorelRoofCompRight (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k)
        (ContinuousMap.id _) (fun t p => rfl) m) ≫
        @torusBorelRoofTarget Bool Bool (Y × ℂˣ) Y inferInstance (seidelProdBoolAction Y) inferInstance (seidelFibreAction 0 Y)
          (seidelTorusShear k) (seidelProdShearProjMap k Y)
          (seidelProdShearProjMap_equivariant k Y) m =
      (seidelProdRoofBetaMap k Y m) ≫
        @torusBorelRoofTarget Bool Bool Y Y _ (seidelFibreAction 0 Y) _ (seidelFibreAction 0 Y)
          (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) m := by
  ext p
  letI := torusRoofAction (Y := Y × ℂˣ) ((seidelTorusShear k).comp (MonoidHom.id _)) m
  obtain ⟨v, p2, rfl⟩ := torusBorelRoof_exists_rep (MonoidHom.id (Bool → ℂˣ)) m p
  obtain ⟨w, v2, y, c⟩ := p2
  simp only [ConcreteCategory.comp_apply, seidelProdRoofBetaMap]
  refine ((congrArg _ (torusBorelRoofCompRight_cast_mk (MonoidHom.id (Bool → ℂˣ))
    (seidelTorusShear k) (ContinuousMap.id (Y × ℂˣ)) (fun _ _ => rfl) m v
    (w, v2, y, c))).trans (torusBorelRoofTarget_cast_mk (seidelTorusShear k)
      (seidelProdShearProjMap k Y) (seidelProdShearProjMap_equivariant k Y) m w
      (v2, y, c))).trans (Eq.trans ?_ ((congrArg _ (torusBorelRoofMapRight_cast_mk
        (MonoidHom.id (Bool → ℂˣ)) m _ _ _ v (w, v2, y, c))).trans
          (torusBorelRoofTarget_cast_mk (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id Y)
            (fun _ _ => rfl) m v _)).symm)
  apply TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
  refine ⟨fun i => if i then c ^ (-k) else 1, ?_, ?_⟩
  · funext i
    cases i
    · show (1 : ℂˣ) • v2 false = v2 false
      exact one_smul _ _
    · show c ^ (-k) • (c ^ k • v2 true) = v2 true
      simp only [smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
  · show seidelFibreCharacter 0 (fun i => if i then c ^ (-k) else 1) • y = c ^ (-k) • y
    have hchar : seidelFibreCharacter 0 (fun i => if i then c ^ (-k) else 1) = c ^ (-k) := by
      change (c ^ (-k)) * (1 : ℂˣ) ^ (-(0 : ℤ)) = c ^ (-k)
      simp
    rw [hchar]

/-- The delta roof map followed by the middle roof map is the identity. -/
@[blueprint "seidel_prod_roof_delta_comp_mid"]
theorem seidelProdRoofDelta_compMid (m : ℕ) :
    (seidelProdRoofDeltaMap k Y m) ≫
        (torusBorelRoofCompMid (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k) m) = 𝟙 _ := by
  ext p
  obtain ⟨v, p2, rfl⟩ := torusBorelRoof_exists_rep (MonoidHom.id (Bool → ℂˣ)) m p
  obtain ⟨w, y, c⟩ := p2
  simp only [ConcreteCategory.comp_apply, seidelProdRoofDeltaMap, torusBorelRoofMapRight_cast_mk,
    torusBorelRoofCompMid_cast_mk, ConcreteCategory.id_apply]

/-- The two composites from the iterated roof to the fibre model induce equal pullbacks in
degrees at most `2m`. -/
@[blueprint "seidel_prod_roof_ab_eq"]
theorem seidelProdRoofAB_eq (m d : ℕ) (hd : d ≤ 2 * m) (b : SeidelFibreCohomology 0 Y) :
    (TopCat.singularCohomologyMap
        ((torusBorelRoofCompMid (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k) m) ≫
          @torusBorelRoofTarget Bool Bool (Y × ℂˣ) Y inferInstance (seidelProdBoolAction Y) inferInstance (seidelFibreAction 0 Y) (MonoidHom.id (Bool → ℂˣ)) ContinuousMap.fst (seidelProdFst_equivariant Y) m) d).hom
        ((b.val m) d) =
      (TopCat.singularCohomologyMap
        ((torusBorelRoofCompRight (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k)
            (ContinuousMap.id _) (fun t p => rfl) m) ≫
          @torusBorelRoofTarget Bool Bool (Y × ℂˣ) Y inferInstance (seidelProdBoolAction Y) inferInstance (seidelFibreAction 0 Y) (seidelTorusShear k) (seidelProdShearProjMap k Y) (seidelProdShearProjMap_equivariant k Y) m) d).hom
        ((b.val m) d) := by
  have hSTd : (TopCat.singularCohomologyMap
        (@torusBorelRoofTarget Bool Bool Y Y _ (seidelFibreAction 0 Y) _ (seidelFibreAction 0 Y) (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) m) d).hom ((b.val m) d) =
      (TopCat.singularCohomologyMap
        (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) Y m) d).hom ((b.val m) d) :=
by
    have h2 := congrArg (fun w => w d) (torusBorelRoof_id_pullback_eq b m)
    rw [Stack.ordinaryCohomologyPullback_apply,
      Stack.ordinaryCohomologyPullback_apply] at h2
    exact h2.symm
  calc (TopCat.singularCohomologyMap
        ((torusBorelRoofCompMid (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k) m) ≫
          @torusBorelRoofTarget Bool Bool (Y × ℂˣ) Y inferInstance (seidelProdBoolAction Y) inferInstance (seidelFibreAction 0 Y) (MonoidHom.id (Bool → ℂˣ)) ContinuousMap.fst (seidelProdFst_equivariant Y) m) d).hom
        ((b.val m) d)
      = (TopCat.singularCohomologyMap (seidelProdRoofAlphaMap k Y m) d).hom
          ((TopCat.singularCohomologyMap
            (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) Y m) d).hom ((b.val m) d)) := by
        rw [seidelProdRoofCompMid_target, TopCat.singularCohomologyMap_comp_apply, hSTd]
    _ = (TopCat.singularCohomologyMap (seidelProdRoofBetaMap k Y m) d).hom
          ((TopCat.singularCohomologyMap
            (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) Y m) d).hom ((b.val m) d)) := by
        rw [← TopCat.singularCohomologyMap_comp_apply, seidelProdRoofAlpha_beta_source,
          TopCat.singularCohomologyMap_comp_apply]
    _ = (TopCat.singularCohomologyMap (seidelProdRoofBetaMap k Y m) d).hom
          ((TopCat.singularCohomologyMap
            (@torusBorelRoofTarget Bool Bool Y Y _ (seidelFibreAction 0 Y) _ (seidelFibreAction 0 Y) (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) m) d).hom ((b.val m) d)) := by
        rw [← hSTd]
    _ = (TopCat.singularCohomologyMap
          ((seidelProdRoofBetaMap k Y m) ≫
            @torusBorelRoofTarget Bool Bool Y Y _ (seidelFibreAction 0 Y) _ (seidelFibreAction 0 Y) (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id Y) (fun _ _ => rfl) m) d).hom
        ((b.val m) d) := by
        rw [← TopCat.singularCohomologyMap_comp_apply]
    _ = (TopCat.singularCohomologyMap
          ((torusBorelRoofCompRight (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k)
              (ContinuousMap.id _) (fun t p => rfl) m) ≫
            torusBorelRoofTarget (seidelTorusShear k) (seidelProdShearProjMap k Y)
              (seidelProdShearProjMap_equivariant k Y) m) d).hom
        ((b.val m) d) := by
        rw [seidelProdRoofCompRight_target]

end

end HodgeAtoms
