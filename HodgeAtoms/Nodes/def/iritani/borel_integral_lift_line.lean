module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.def.topological_line_bundle_on_points
public import HodgeAtoms.Nodes.def.integral_line_first_chern_class
public import HodgeAtoms.Nodes.def.iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.def.iritani.ulift_torus_action
import HodgeAtoms.Nodes.def.iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.restrict_group
import HodgeAtoms.Nodes.def.analytic_line_linearization.lift_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.«kernel_torsion_evaluation_chern_comparison.borelAssociatedLineBundle_fibreInclusion_fiberwise»

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The integral topological Chern class of any algebraic line bundle lifts
to each finite Borel model of the specified analytic action. -/
theorem exists_integral_borel_lift_line (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [act : MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (haction : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (s : ℕ) :
    let core := topologicalLineBundleOnPoints Y.over L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
    ∃ c : (borelApproximation (ComplexPoint Y.over) s).singularCohomology
      (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2,
      TopCat.singularCohomologyMap (borelFibreInclusion (ComplexPoint Y.over) s) 2 c =
        integralLineFirstChernClass (ComplexPoint Y.over) ℂ core.Fiber (Module.finrank_self ℂ) := by
  intro core
  let f : (G).X ⟶ (T).X := uliftFinOneTorusIso.inv.hom.hom
  let : IsMonHom f := inferInstanceAs (IsMonHom uliftFinOneTorusIso.inv.hom.hom)
  let ag : ModObj (G).X Y.over := Mod.scalarRestriction f Y.over
  let : MulAction (𝟙_ (Over S) ⟶ (G).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let induced : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  have he : act = induced := by
    apply MulAction.ext
    funext t x
    let g := ClosedPointAction.pointsEquiv.symm t
    have h := haction (g ≫ f) x
    rw [show TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (sigma := ULift (Fin 1)) (ClosedPointAction.baseIso.hom ≫ (g ≫ f)) ⟨0⟩ = t from
        closedPointAction_ulift_coordinate t] at h
    refine h.trans ?_
    change lift (g ≫ f) x ≫ ModObj.smul (M := (T).X) (X := Y.over) =
      lift g x ≫ (f ▷ Y.over) ≫ ModObj.smul (M := (T).X) (X := Y.over)
    rw [← Category.assoc, lift_whiskerRight]
  subst act
  obtain ⟨lin⟩ := SeidelVarietyHelpers.exists_coherentLinearization Y L
  obtain ⟨lin', _⟩ := CoherentLinearizationGeneral.exists_restrictGroup f Y.structureMap lin
  obtain ⟨lifted⟩ := analyticLineLinearization_nonempty Y.structureMap ag L lin'
  exact ⟨_, borelAssociatedLineBundle_fibreInclusion_fiberwise (ComplexPoint Y.over)
    core.Fiber lifted.lift lifted.lift_one lifted.lift_mul lifted.lift_continuous s⟩

end HodgeAtoms
