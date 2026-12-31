module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
public import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.def.iritani.borel_integral_lift_line
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.def.iritani.line_complex_lift

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- An algebraic line bundle's complex Chern class lifts to the second
finite model, the degree-two component of Borel cohomology. -/
theorem exists_borel_lift_line (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (haction : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) :
    ∃ a : borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) 2,
      borelStageRes (ComplexPoint Y.over) 2 2 a = algebraicLineBundleComplexFirstChern Y.over L := by
  obtain ⟨a, ha⟩ := algebraicLineBundleComplexFirstChern_lift Y.over L
    (borelFibreInclusion (ComplexPoint Y.over) 2)
    (exists_integral_borel_lift_line Y haction L 2)
  exact ⟨a, (borelStageRes_apply (ComplexPoint Y.over) 2 2 a).trans ha⟩

end HodgeAtoms
