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
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom
import TauCeti.AlgebraicTopology.Cohomology.Point
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.loop_character_vanishing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.shear_pullback

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

attribute [local instance] seidelFibreActionZero seidelFibreActionZero_continuousSMul

-- The torus acts on `Y × ℂˣ` by `seidelProdBoolAction`, not by the product action.
attribute [-instance] Prod.instSMul

/-- Restriction of the zero-chart class to `Y × ℂˣ` is the first-projection pullback. -/
@[blueprint "seidel_overlap_zero_pullback"]
theorem seidelOverlapZero_pullback (g : C(Y × ℂˣ, SeidelOverlap k Y))
    (hg : ∀ p, g p = (seidelOverlapHomeomorph k Y).symm p)
    (hgt : ∀ (t : Bool → ℂˣ) (p : Y × ℂˣ), g (t • p) = (MonoidHom.id (Bool → ℂˣ)) t • g p)
    (hi : ∀ (t : Bool → ℂˣ) (x : SeidelOverlap k Y), seidelOverlapChartZeroInclMap k Y (t • x) =
      (MonoidHom.id (Bool → ℂˣ)) t • seidelOverlapChartZeroInclMap k Y x)
    (a : SeidelFibreCohomology 0 Y) :
    torusBorelPullback (MonoidHom.id _) continuous_id g hgt
        (torusBorelPullback (MonoidHom.id _) continuous_id (seidelOverlapChartZeroInclMap k Y) hi
          (seidelChartProjZeroPullback k Y a)) =
      torusBorelPullback (MonoidHom.id _) continuous_id ContinuousMap.fst
        (seidelProdFst_equivariant Y) a := by
  rw [seidelChartProjZeroPullback_eq]
  refine (torusBorelPullback_pullback (MonoidHom.id _) continuous_id (MonoidHom.id _) continuous_id
    g hgt (seidelOverlapChartZeroInclMap k Y) hi (MonoidHom.id _) continuous_id
    ((seidelOverlapChartZeroInclMap k Y).comp g)
    (fun t p => (congrArg (seidelOverlapChartZeroInclMap k Y) (hgt t p)).trans (hi t (g p)))
    (fun _ => rfl) (fun _ => rfl) _).trans ?_
  refine torusBorelPullback_pullback (MonoidHom.id _) continuous_id (MonoidHom.id _) continuous_id
    _ _ (seidelChartProjZeroMap k Y) _ (MonoidHom.id _) continuous_id ContinuousMap.fst
    (seidelProdFst_equivariant Y) (fun _ => rfl) (fun p => ?_) a
  rw [ContinuousMap.comp_apply, seidelOverlapChartZeroInclMap_apply, hg,
    seidelChartProjZeroMap_apply, ← seidelOverlapProjZeroMap_apply]
  exact seidelOverlapProjZeroMap_homeomorph_symm k Y p

/-- Restriction of the transported infinity-chart class to `Y × ℂˣ` is the pullback along the
shear projection. -/
@[blueprint "seidel_overlap_infinity_pullback"]
theorem seidelOverlapInfinity_pullback (g : C(Y × ℂˣ, SeidelOverlap k Y))
    (hg : ∀ p, g p = (seidelOverlapHomeomorph k Y).symm p)
    (hgt : ∀ (t : Bool → ℂˣ) (p : Y × ℂˣ), g (t • p) = (MonoidHom.id (Bool → ℂˣ)) t • g p)
    (hi : ∀ (t : Bool → ℂˣ) (x : SeidelOverlap k Y),
      seidelOverlapChartInfinityInclMap k Y (t • x) =
        (MonoidHom.id (Bool → ℂˣ)) t • seidelOverlapChartInfinityInclMap k Y x)
    (w : SeidelFibreCohomology 0 Y) :
    torusBorelPullback (MonoidHom.id _) continuous_id g hgt
        (torusBorelPullback (MonoidHom.id _) continuous_id
          (seidelOverlapChartInfinityInclMap k Y) hi
          (seidelChartProjInfinityPullback k Y (seidelTransport k Y w))) =
      torusBorelPullback (seidelTorusShear k) (seidelTorusShear_continuous k)
        (seidelProdShearProjMap k Y) (seidelProdShearProjMap_equivariant k Y) w := by
  have hT : seidelTransport k Y w = seidelTransportHom k Y w := by
    rw [seidelTransport, AlgEquiv.ofBijective_apply]
  have hc : ∀ (t : Bool → ℂˣ) (p : Y × ℂˣ),
      ((seidelOverlapChartInfinityInclMap k Y).comp g) (t • p) =
        (MonoidHom.id (Bool → ℂˣ)) t • ((seidelOverlapChartInfinityInclMap k Y).comp g) p :=
    fun t p => (congrArg (seidelOverlapChartInfinityInclMap k Y) (hgt t p)).trans (hi t (g p))
  have hq : ∀ (t : Bool → ℂˣ) (x : ↥(seidelChartInfinity k Y)),
      seidelChartProjInfinityMap k Y (t • x) =
        seidelFibreCharacter k t • seidelChartProjInfinityMap k Y x := fun t x => by
    rw [seidelChartProjInfinityMap_apply, seidelChartProjInfinityMap_apply]
    exact seidelChartProjInfinity_equivariant k Y t x
  rw [hT, seidelTransportHom_def, seidelChartProjInfinityPullback_eq]
  refine (torusBorelPullback_pullback (MonoidHom.id _) continuous_id (MonoidHom.id _) continuous_id
    g hgt (seidelOverlapChartInfinityInclMap k Y) hi (MonoidHom.id _) continuous_id
    ((seidelOverlapChartInfinityInclMap k Y).comp g) hc (fun _ => rfl) (fun _ => rfl) _).trans ?_
  refine (torusBorelPullback_pullback (aW := seidelFibreAction k Y)
    (cW := seidelFibreAction_continuousSMul k Y)
    (MonoidHom.id _) continuous_id (MonoidHom.id _) continuous_id
    ((seidelOverlapChartInfinityInclMap k Y).comp g) hc (seidelChartProjInfinityMap k Y) _
    (MonoidHom.id _) continuous_id
    ((seidelChartProjInfinityMap k Y).comp ((seidelOverlapChartInfinityInclMap k Y).comp g))
    (fun t p => (congrArg (seidelChartProjInfinityMap k Y) (hc t p)).trans (hq t _))
    (fun _ => rfl) (fun _ => rfl) _).trans ?_
  refine torusBorelPullback_pullback (aZ := seidelFibreAction k Y)
    (cZ := seidelFibreAction_continuousSMul k Y)
    (MonoidHom.id _) continuous_id (seidelTorusShear k) (seidelTorusShear_continuous k)
    _ _ (ContinuousMap.id Y) _ (seidelTorusShear k) (seidelTorusShear_continuous k)
    (seidelProdShearProjMap k Y) (seidelProdShearProjMap_equivariant k Y)
    (fun _ => rfl) (fun p => ?_) w
  rw [ContinuousMap.id_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    seidelOverlapChartInfinityInclMap_apply, hg, seidelChartProjInfinityMap_apply,
    ← seidelOverlapProjInfinityMap_apply, seidelProdShearProjMap_apply]
  exact seidelOverlapProjInfinityMap_homeomorph_symm k Y p

/-- The loop parameter pulls back to zero on `Y × ℂˣ`. -/
@[blueprint "seidel_prod_fst_pullback_loop_parameter"]
theorem seidelProdFst_pullback_loopParameter :
    torusBorelPullback (MonoidHom.id _) continuous_id ContinuousMap.fst
      (seidelProdFst_equivariant Y) (seidelFibreLoopParameter 0 Y) = 0 := by
  rw [seidelFibreLoopParameter_def]
  exact (torusBorelPullback_characterClass (MonoidHom.id _) continuous_id ContinuousMap.fst
    (seidelProdFst_equivariant Y) _ _).trans (seidelProdCharacterClass_false_eq_zero Y)

/-- On `Y × ℂˣ` the shear pullback of `a + z e` is the first-projection pullback of `a`. -/
@[blueprint "seidel_prod_shear_proj_pullback_add_loop"]
theorem seidelProdShearProj_pullback_add_loop (a e : SeidelFibreCohomology 0 Y) :
    torusBorelPullback (seidelTorusShear k) (seidelTorusShear_continuous k)
        (seidelProdShearProjMap k Y) (seidelProdShearProjMap_equivariant k Y)
        (a + seidelFibreLoopParameter 0 Y * e) =
      torusBorelPullback (MonoidHom.id _) continuous_id ContinuousMap.fst
        (seidelProdFst_equivariant Y) a := by
  have gen : ∀ {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (F : A →ₐ[ℂ] B)
      (z a e : A), F z = 0 → F (a + z * e) = F a := by
    intro A B _ _ _ _ F z a e hz
    rw [map_add, map_mul, hz, zero_mul, add_zero]
  exact ((seidelProdShearPullback_proj1_comp k Y _).symm.trans
    (seidelProdShearPullback_proj1 k Y _)).trans
      (gen _ _ a e (seidelProdFst_pullback_loopParameter Y))

/-- Agreement on the overlap: the two chart classes attached to `a` and `Φ_k(a + z e)` agree
on the overlap. -/
@[blueprint "seidel_overlap_agreement"]
theorem seidelOverlapAgreement (a e : SeidelFibreCohomology 0 Y) :
    torusBorelPullback (MonoidHom.id _) continuous_id (seidelOverlapChartZeroInclMap k Y)
        (fun t x => Subtype.ext (by simp only [seidelOverlapChartZeroInclMap_apply, seidelOverlapChartInfinityInclMap_apply, seidelChartZero_smul_val, seidelChartInfinity_smul_val, seidelOverlap_smul_val, MonoidHom.id_apply]))
        (seidelChartProjZeroPullback k Y a) =
      torusBorelPullback (MonoidHom.id _) continuous_id (seidelOverlapChartInfinityInclMap k Y)
        (fun t x => Subtype.ext (by simp only [seidelOverlapChartZeroInclMap_apply, seidelOverlapChartInfinityInclMap_apply, seidelChartZero_smul_val, seidelChartInfinity_smul_val, seidelOverlap_smul_val, MonoidHom.id_apply]))
        (seidelChartProjInfinityPullback k Y
          (seidelTransport k Y (a + seidelFibreLoopParameter 0 Y * e))) := by
  have hgt : ∀ (t : Bool → ℂˣ) (p : Y × ℂˣ),
      (⟨⇑(seidelOverlapHomeomorph k Y).symm, (seidelOverlapHomeomorph k Y).symm.continuous⟩ :
        C(Y × ℂˣ, SeidelOverlap k Y)) (t • p) =
        (MonoidHom.id (Bool → ℂˣ)) t •
          (⟨⇑(seidelOverlapHomeomorph k Y).symm, (seidelOverlapHomeomorph k Y).symm.continuous⟩ :
        C(Y × ℂˣ, SeidelOverlap k Y)) p := by
    intro t p
    refine (Homeomorph.symm_apply_eq _).mpr ?_
    refine Eq.trans ?_ (seidelOverlapHomeomorph_equivariant k Y t _).symm
    exact congrArg (t • ·) ((seidelOverlapHomeomorph k Y).apply_symm_apply p).symm
  have hinj := (torusBorelPullback_leftInverse (MonoidHom.id _) continuous_id
    (⟨⇑(seidelOverlapHomeomorph k Y).symm, (seidelOverlapHomeomorph k Y).symm.continuous⟩ :
        C(Y × ℂˣ, SeidelOverlap k Y)) hgt
    (MonoidHom.id _) continuous_id
    (⟨⇑(seidelOverlapHomeomorph k Y), (seidelOverlapHomeomorph k Y).continuous⟩ :
      C(SeidelOverlap k Y, Y × ℂˣ))
    (fun t x => seidelOverlapHomeomorph_equivariant k Y t x)
    (fun _ => rfl) (fun x => (seidelOverlapHomeomorph k Y).symm_apply_apply x)).injective
  apply hinj
  exact (seidelOverlapZero_pullback k Y _ (fun _ => rfl) hgt _ a).trans
    ((seidelProdShearProj_pullback_add_loop k Y a e).symm.trans
      (seidelOverlapInfinity_pullback k Y _ (fun _ => rfl) hgt _ _).symm)

end

end HodgeAtoms
