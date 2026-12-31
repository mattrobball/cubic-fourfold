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
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.shear_roofs
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pullback_two_step

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

attribute [local instance] seidelFibreActionZero seidelFibreActionZero_continuousSMul

/-- Pullback along the shear map after pullback along the first projection is pullback along
the shear projection map. -/
@[blueprint "seidel_prod_shear_pullback_proj1_comp"]
theorem seidelProdShearPullback_proj1_comp (b : SeidelFibreCohomology 0 Y) :
    torusBorelPullback (seidelTorusShear k) (seidelTorusShear_continuous k)
        (seidelProdShearMap k Y) (seidelProdShearMap_equivariant k Y)
        (torusBorelPullback (MonoidHom.id _) continuous_id ContinuousMap.fst
          (seidelProdFst_equivariant Y) b) =
      torusBorelPullback (seidelTorusShear k) (seidelTorusShear_continuous k)
        (seidelProdShearProjMap k Y) (seidelProdShearProjMap_equivariant k Y) b := by
  exact torusBorelPullback_pullback (seidelTorusShear k) (seidelTorusShear_continuous k)
    (MonoidHom.id _) continuous_id (seidelProdShearMap k Y) (seidelProdShearMap_equivariant k Y)
    ContinuousMap.fst (seidelProdFst_equivariant Y) (seidelTorusShear k)
    (seidelTorusShear_continuous k) (seidelProdShearProjMap k Y)
    (seidelProdShearProjMap_equivariant k Y) (fun _ => rfl) (fun p => by
      rw [seidelProdShearMap_apply, seidelProdShearProjMap_apply]
      rfl) b

/-- The middle-cover stage computation for the shear pullback of a first-projection pullback. -/
@[blueprint "seidel_prod_shear_pullback_proj1_stage_aux"]
theorem seidelProdShearPullback_proj1_stage_aux (m d : ℕ) (hd : d ≤ 2 * m)
    (b : SeidelFibreCohomology 0 Y) :
    (ordinaryCohomologyPullback ℂ
        (torusBorelRoofCompMid (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k) m).hom
        (ordinaryCohomologyPullback ℂ
          (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) m).hom
          ((torusBorelPullback (seidelTorusShear k) (seidelTorusShear_continuous k)
            (seidelProdShearProjMap k Y) (seidelProdShearProjMap_equivariant k Y) b).val m))) d =
      (ordinaryCohomologyPullback ℂ
        (torusBorelRoofCompMid (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k) m).hom
        (ordinaryCohomologyPullback ℂ
          (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) m).hom
          ((torusBorelPullback (MonoidHom.id _) continuous_id ContinuousMap.fst
            (seidelProdFst_equivariant Y) b).val m))) d := by
  have h1 := congrArg (fun w => w d) (torusBorelRoofCompMid_pullback_right (seidelTorusShear k)
    (seidelTorusShear_continuous k) (seidelProdShearProjMap k Y)
    (seidelProdShearProjMap_equivariant k Y) m b)
  have h2 := congrArg (fun w => w d) (torusBorelRoofCompMid_pullback_mid
    (MonoidHom.id (Bool → ℂˣ)) continuous_id (seidelTorusShear k) ContinuousMap.fst
    (seidelProdFst_equivariant Y) m b)
  have h3 := seidelProdRoofAB_eq k Y m d hd b
  rw [← Stack.ordinaryCohomologyPullback_apply, ← Stack.ordinaryCohomologyPullback_apply] at h3
  exact h1.trans (h3.symm.trans h2.symm)

/-- The key stage computation for the shear pullback of a first-projection pullback: after the
identity roof source at stage `m`, the two classes agree in degrees at most `2m`. -/
@[blueprint "seidel_prod_shear_pullback_proj1_stage"]
theorem seidelProdShearPullback_proj1_stage (m d : ℕ) (hd : d ≤ 2 * m)
    (b : SeidelFibreCohomology 0 Y) :
    (ordinaryCohomologyPullback ℂ
        (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) m).hom
        ((torusBorelPullback (seidelTorusShear k) (seidelTorusShear_continuous k)
          (seidelProdShearMap k Y) (seidelProdShearMap_equivariant k Y)
          (torusBorelPullback (MonoidHom.id _) continuous_id ContinuousMap.fst
            (seidelProdFst_equivariant Y) b)).val m)) d =
      (ordinaryCohomologyPullback ℂ
        (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) m).hom
        ((torusBorelPullback (MonoidHom.id _) continuous_id ContinuousMap.fst
          (seidelProdFst_equivariant Y) b).val m)) d := by
  rw [seidelProdShearPullback_proj1_comp]
  have hΔinv : ∀ z : OrdinaryCohomologyRing
        (torusBorelRoof (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) m) ℂ,
      ordinaryCohomologyPullback ℂ (seidelProdRoofDeltaMap k Y m).hom
          (ordinaryCohomologyPullback ℂ
            (torusBorelRoofCompMid (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k) m).hom z) =
        z := by
    intro z
    rw [← ordinaryCohomologyPullback_comp_stage, seidelProdRoofDelta_compMid]
    ext e
    rw [Stack.ordinaryCohomologyPullback_apply, singularCohomologyMap_id_apply]
  have hCM := seidelProdShearPullback_proj1_stage_aux k Y m d hd b
  calc (ordinaryCohomologyPullback ℂ
        (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) m).hom
        ((torusBorelPullback (seidelTorusShear k) (seidelTorusShear_continuous k)
          (seidelProdShearProjMap k Y) (seidelProdShearProjMap_equivariant k Y) b).val m)) d
      = (ordinaryCohomologyPullback ℂ (seidelProdRoofDeltaMap k Y m).hom
          (ordinaryCohomologyPullback ℂ
            (torusBorelRoofCompMid (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k) m).hom
            (ordinaryCohomologyPullback ℂ
              (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) m).hom
              ((torusBorelPullback (seidelTorusShear k) (seidelTorusShear_continuous k)
                (seidelProdShearProjMap k Y) (seidelProdShearProjMap_equivariant k Y) b).val m)))) d :=
        (congrArg (fun w => w d) (hΔinv _)).symm
    _ = (ordinaryCohomologyPullback ℂ (seidelProdRoofDeltaMap k Y m).hom
          (ordinaryCohomologyPullback ℂ
            (torusBorelRoofCompMid (MonoidHom.id (Bool → ℂˣ)) (seidelTorusShear k) m).hom
            (ordinaryCohomologyPullback ℂ
              (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) m).hom
              ((torusBorelPullback (MonoidHom.id _) continuous_id ContinuousMap.fst
                (seidelProdFst_equivariant Y) b).val m)))) d := by
        rw [Stack.ordinaryCohomologyPullback_apply, hCM, ← Stack.ordinaryCohomologyPullback_apply]
    _ = (ordinaryCohomologyPullback ℂ
          (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) m).hom
          ((torusBorelPullback (MonoidHom.id _) continuous_id ContinuousMap.fst
            (seidelProdFst_equivariant Y) b).val m)) d :=
        congrArg (fun w => w d) (hΔinv _)

/-- Pullback along the shear map of a first-projection pullback is the first-projection
pullback. -/
@[blueprint "seidel_prod_shear_pullback_proj1"]
theorem seidelProdShearPullback_proj1 (b : SeidelFibreCohomology 0 Y) :
    torusBorelPullback (seidelTorusShear k) (seidelTorusShear_continuous k)
        (seidelProdShearMap k Y) (seidelProdShearMap_equivariant k Y)
        (torusBorelPullback (MonoidHom.id _) continuous_id ContinuousMap.fst
          (seidelProdFst_equivariant Y) b) =
      torusBorelPullback (MonoidHom.id _) continuous_id ContinuousMap.fst
        (seidelProdFst_equivariant Y) b := by
  apply torusBorelCohomology_eq_of_roofSource_id
  intro m
  ext d
  by_cases hd : d ≤ 2 * m
  · exact seidelProdShearPullback_proj1_stage k Y m d hd b
  · have hcompat : ∀ z : torusBorelCohomology Bool (Y × ℂˣ),
        (ordinaryCohomologyPullback ℂ
          (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) m).hom (z.val m)) d =
        (ordinaryCohomologyPullback ℂ
          (torusBorelRoofInclusion (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) (le_max_left m d)).hom
          (ordinaryCohomologyPullback ℂ
            (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) (Y × ℂˣ) (max m d)).hom
            (z.val (max m d)))) d :=
      fun z => congrArg (fun w => w d)
        (torusBorelRoofSource_pullback_inclusion_apply z (le_max_left m d))
    have hstage' := seidelProdShearPullback_proj1_stage k Y (max m d) d (by omega) b
    rw [Stack.ordinaryCohomologyPullback_apply,
      Stack.ordinaryCohomologyPullback_apply] at hstage'
    rw [hcompat, hcompat]
    simp only [Stack.ordinaryCohomologyPullback_apply]
    rw [hstage']

end

end HodgeAtoms
