module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
import all HodgeAtoms.Nodes.def.iritani.borel_stage_gysin

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Unfolding equation for `borelStageRes`. -/
theorem borelStageRes_apply (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s k : ℕ)
    (x : (borelApproximation Y s).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k) :
    borelStageRes Y s k x =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Y s) k).hom x := by
  rfl

/-- Unfolding equation for `borelStageCupWith`. -/
theorem borelStageCupWith_apply (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ)
    (e : (borelApproximation Y s).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (p : ℕ)
    (x : (borelApproximation Y s).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p) :
    borelStageCupWith Y s e p x =
      (((borelApproximation Y s).singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv
        (ρ_ (ModuleCat.of ℂ ℂ)).hom p 2 (p + 2) rfl) x) e := by
  rfl

/-- `borelStageCupWith` is linear in the cupped class. -/
theorem borelStageCupWith_neg (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ)
    (e : (borelApproximation Y s).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (p : ℕ)
    (x : (borelApproximation Y s).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) p) :
    borelStageCupWith Y s (-e) p x = -borelStageCupWith Y s e p x := by
  rw [borelStageCupWith_apply, borelStageCupWith_apply]
  exact map_neg _ _

end HodgeAtoms
