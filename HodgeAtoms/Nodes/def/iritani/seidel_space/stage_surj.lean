module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_overlap
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap_stage_map
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.low_degree_sphere
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- Pullback along the identity morphism of topological spaces is the identity on classes. -/
@[blueprint "singular_cohomology_map_id_apply"]
theorem singularCohomologyMap_id_apply {X : TopCat.{0}} (j : ℕ)
    (x : ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j)) :
    (TopCat.singularCohomologyMap (𝟙 X) j).hom x = x :=
  ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_id X j) x

/-- Pullback along a homeomorphism and then along its inverse, in the direction back to the
source, is the identity. -/
@[blueprint "singular_cohomology_map_homeomorph_symm_apply"]
theorem singularCohomologyMap_homeomorph_symm_apply {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (j : ℕ)
    (x : ↥((TopCat.of X).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j)) :
    (TopCat.singularCohomologyMap (TopCat.ofHom ⟨⇑h, h.continuous_toFun⟩) j).hom
        ((TopCat.singularCohomologyMap (TopCat.ofHom ⟨⇑h.symm, h.continuous_invFun⟩) j).hom x) =
      x := by
  rw [← TopCat.singularCohomologyMap_comp_apply]
  have heq : (TopCat.ofHom ⟨⇑h, h.continuous_toFun⟩) ≫
      (TopCat.ofHom ⟨⇑h.symm, h.continuous_invFun⟩) = 𝟙 (TopCat.of X) := by
    ext p
    exact Homeomorph.symm_apply_apply h p
  rw [heq]
  exact singularCohomologyMap_id_apply j x

/-- Pullback along the inverse of a homeomorphism and then along the homeomorphism, in the
direction back to the target, is the identity. -/
@[blueprint "singular_cohomology_map_homeomorph_apply_symm"]
theorem singularCohomologyMap_homeomorph_apply_symm {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (j : ℕ)
    (y : ↥((TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j)) :
    (TopCat.singularCohomologyMap (TopCat.ofHom ⟨⇑h.symm, h.continuous_invFun⟩) j).hom
        ((TopCat.singularCohomologyMap (TopCat.ofHom ⟨⇑h, h.continuous_toFun⟩) j).hom y) =
      y := by
  rw [← TopCat.singularCohomologyMap_comp_apply]
  have heq : (TopCat.ofHom ⟨⇑h.symm, h.continuous_invFun⟩) ≫
      (TopCat.ofHom ⟨⇑h, h.continuous_toFun⟩) = 𝟙 (TopCat.of Y) := by
    ext p
    exact Homeomorph.apply_symm_apply h p
  rw [heq]
  exact singularCohomologyMap_id_apply j y

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The zero-chart projection is equivariant for evaluation at `true` into the
one-coordinate action. -/
@[blueprint "seidel_chart_proj_zero_map_equivariant_unit"]
theorem seidelChartProjZeroMap_equivariant_unit (t : Bool → ℂˣ) (e : ↥(seidelChartZero k Y)) :
    seidelChartProjZeroMap k Y (t • e) =
      letI := unitTorusAction Y
      ((MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true) t) •
        seidelChartProjZeroMap k Y e := by
  letI := unitTorusAction Y
  simp only [seidelChartProjZeroMap_apply, MulAction.compHom_smul_def, MonoidHom.pi_apply,
    Pi.evalMonoidHom_apply]
  rw [seidelChartProjZero_equivariant k Y t e]
  have hchar : seidelFibreCharacter 0 t = t true := by
    change t true * t false ^ (-(0 : ℤ)) = t true
    simp
  rw [hchar]

/-- The stage-`m` map from the zero-chart model to the one-coordinate model of `Y`, descending
the zero-chart projection along evaluation at `true`. -/
@[blueprint "seidel_stage_chart_zero_to_unit_map"]
def seidelStageChartZeroToUnitMap (m : ℕ) :
    torusBorelApproximation Bool ↥(seidelChartZero k Y) m ⟶
      @torusBorelApproximation Unit Y _ (unitTorusAction Y) m :=
  letI := unitTorusAction Y
  torusBorelDescend (MonoidHom.pi fun _ => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
    ⟨fun v _ => v true, continuous_pi fun _ => continuous_apply true⟩
    (fun t v => by
      funext i
      cases i
      exact (torusVectors_smul_apply m t v true).trans
        (torusVectors_smul_apply m
          ((MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true) t)
          (fun _ => v true) ()).symm)
    (seidelChartProjZeroMap k Y)
    (fun t e => seidelChartProjZeroMap_equivariant_unit k Y t e)

/-- The zero-chart stage map to the one-coordinate model at a represented point. -/
@[blueprint "seidel_stage_chart_zero_to_unit_map_mk"]
theorem seidelStageChartZeroToUnitMap_mk (m : ℕ) (v : TorusVectors Bool m)
    (e : ↥(seidelChartZero k Y)) :
    (seidelStageChartZeroToUnitMap k Y m).hom (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v e) =
      @TauCeti.BalancedProduct.mk (TorusVectors Unit m) Y (Unit → ℂˣ) _ _
        (unitTorusAction Y) (fun _ => v true) (seidelChartProjZeroMap k Y e) := by
  letI := unitTorusAction Y
  exact torusBorelDescend_mk (MonoidHom.pi fun _ => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
    ⟨fun v _ => v true, continuous_pi fun _ => continuous_apply true⟩
    (fun t v => by
      funext i
      cases i
      exact (torusVectors_smul_apply m t v true).trans
        (torusVectors_smul_apply m
          ((MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true) t)
          (fun _ => v true) ()).symm)
    (seidelChartProjZeroMap k Y) (fun t e => seidelChartProjZeroMap_equivariant_unit k Y t e)
    v e

/-- The composite of the overlap stage map to the zero chart with the map to the one-coordinate
model is the second projection after the overlap stage identification. -/
@[blueprint "seidel_stage_to_unit_comp_overlap"]
theorem seidelStageToUnit_comp_overlap (m : ℕ) :
    (seidelStageOverlapChartZeroMap k Y m) ≫ (seidelStageChartZeroToUnitMap k Y m) =
      TopCat.ofHom ⟨fun p => (seidelStageOverlapHomeomorph k Y m p).2,
        continuous_snd.comp (seidelStageOverlapHomeomorph k Y m).continuous_toFun⟩ := by
  ext p
  induction p using TauCeti.BalancedProduct.ind with
  | h v x =>
    change (seidelStageChartZeroToUnitMap k Y m).hom
        ((seidelStageOverlapChartZeroMap k Y m).hom
          (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v x)) =
      (seidelStageOverlapHomeomorph k Y m (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v x)).2
    rw [seidelStageOverlapChartZeroMap_mk, seidelStageChartZeroToUnitMap_mk,
      seidelStageOverlapHomeomorph_snd_mk, seidelChartProjZeroMap_apply,
      seidelOverlapProjZeroMap_apply]

/-- In degrees at most `2m`, every class on the stage-`m` overlap model restricts from a class
on the stage-`m` zero-chart model. -/
@[blueprint "seidel_stage_overlap_surjective"]
theorem seidelStageOverlap_surjective (m j : ℕ) (hj : j ≤ 2 * m) :
    ∀ w : ↥((torusBorelApproximation Bool (SeidelOverlap k Y) m).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j),
      ∃ u : ↥((torusBorelApproximation Bool ↥(seidelChartZero k Y) m).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j),
        (TopCat.singularCohomologyMap (seidelStageOverlapChartZeroMap k Y m) j).hom u = w := by
  intro w
  letI := unitTorusAction Y
  set Θ := seidelStageOverlapHomeomorph k Y m with hΘ
  set wΘ : ↥((TopCat.of (𝔼[m] × ↥(torusBorelApproximation Unit Y m))).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j) :=
    (TopCat.singularCohomologyMap (TopCat.ofHom ⟨⇑Θ.symm, Θ.continuous_invFun⟩) j).hom w with hwΘ
  obtain ⟨b, hb⟩ := (puncturedProj_cohomology_bijective m j hj).2 wΘ
  have hb' : (TopCat.singularCohomologyMap
      (TopCat.ofHom (ContinuousMap.snd : C(𝔼[m] × ↥(torusBorelApproximation Unit Y m),
        ↥(torusBorelApproximation Unit Y m)))) j).hom b = wΘ := hb
  refine ⟨(TopCat.singularCohomologyMap (seidelStageChartZeroToUnitMap k Y m) j).hom b, ?_⟩
  calc (TopCat.singularCohomologyMap (seidelStageOverlapChartZeroMap k Y m) j).hom
        ((TopCat.singularCohomologyMap (seidelStageChartZeroToUnitMap k Y m) j).hom b)
      = (TopCat.singularCohomologyMap
          ((seidelStageOverlapChartZeroMap k Y m) ≫ (seidelStageChartZeroToUnitMap k Y m)) j).hom b :=
        (TopCat.singularCohomologyMap_comp_apply _ _ _ _).symm
    _ = (TopCat.singularCohomologyMap
          (TopCat.ofHom ⟨fun p => (Θ p).2, continuous_snd.comp Θ.continuous_toFun⟩) j).hom b := by
        rw [seidelStageToUnit_comp_overlap]
    _ = (TopCat.singularCohomologyMap (TopCat.ofHom ⟨⇑Θ, Θ.continuous_toFun⟩) j).hom
          ((TopCat.singularCohomologyMap
            (TopCat.ofHom (ContinuousMap.snd : C(𝔼[m] ×
              ↥(torusBorelApproximation Unit Y m), ↥(torusBorelApproximation Unit Y m)))) j).hom b) := by
        rw [← TopCat.singularCohomologyMap_comp_apply]
        congr 1
    _ = (TopCat.singularCohomologyMap (TopCat.ofHom ⟨⇑Θ, Θ.continuous_toFun⟩) j).hom wΘ := by
        rw [hb']
    _ = w := singularCohomologyMap_homeomorph_symm_apply Θ j w

end

end HodgeAtoms
