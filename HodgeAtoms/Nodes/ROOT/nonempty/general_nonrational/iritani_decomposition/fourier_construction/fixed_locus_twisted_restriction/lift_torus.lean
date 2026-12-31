module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lifted_torus_action
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.lifted_torus_action
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option cleanup.letToHave false in
/-- A complex point fixed after the stabilizing isogeny is fixed by the
original complex torus, with the chosen coordinate identification. -/
theorem bigJFixed_lift_torus (Y : Over S) [a : ModObj (T).X Y]
    (b : T' ⟶ T') (hb : TauCeti.GroupScheme.IsIsogeny b) (x : ComplexPoint Y) :
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ModObj (T').X Y := liftedTorusModObj Y
    (∀ g : ComplexPoint (T').X, lift g x ≫ (Mod.scalarRestriction b.hom.hom Y).smul = x) →
    ∀ t : ℂˣ, t • x = x := by
  intro h t
  let act' : ModObj (T').X Y := liftedTorusModObj Y
  let := hb.isFinite
  let := hb.surjective
  let E := TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
  let p := E.symm (fun _ => t)
  let u := ClosedPointAction.baseIso.inv ≫ p
  have hu : E (ClosedPointAction.baseIso.hom ≫ u) ⟨0⟩ = t := by
    simp [u, p]
  obtain ⟨g, hg⟩ := exists_complexPoint_lift_of_surjective b.hom.hom u
  change g ≫ b.hom.hom = u at hg
  have hfix := h g
  change lift g x ≫ (b.hom.hom ▷ Y) ≫ act'.smul = x at hfix
  rw [lift_whiskerRight_assoc, hg] at hfix
  unfold act' at hfix
  rw [liftedTorusModObj_def] at hfix
  have hcoord := liftedTorusAction_coordinates a u x
  rw [← hu]
  exact hcoord.trans hfix

end HodgeAtoms
