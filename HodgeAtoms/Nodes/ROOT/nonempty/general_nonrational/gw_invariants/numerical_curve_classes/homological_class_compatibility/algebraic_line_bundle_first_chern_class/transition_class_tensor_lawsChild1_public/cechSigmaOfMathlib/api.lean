module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechSigmaOfMathlib
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechSigmaOfMathlib

public section

open CategoryTheory TopologicalSpace Opposite

namespace HodgeAtoms

/-- Pair projection of `cechSigmaOfMathlib`: projecting at `σ` restricts the
Oka component `u σ` from the intersection of the two opens to their categorical
product. -/
theorem cechSigmaOfMathlib_f_π {Y : Type} [TopologicalSpace Y]
    (F : Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0})
    {ι : Type} (W : ι → Opens Y)
    (u : TopCat.Presheaf.CechCochain (X := TopCat.of Y) W F.obj 1)
    (σ : Fin 2 → ι) :
    AddCommGrpCat.Hom.hom
        (Limits.Pi.π (fun τ : Fin 2 → ι => F.obj.obj (Opposite.op
          (∏ᶜ fun a => W (τ a)))) σ)
        (cechSigmaOfMathlib F W u) =
      F.obj.map (homOfLE (show (∏ᶜ fun a => W (σ a)) ≤
        TopCat.Presheaf.cechOpen (X := TopCat.of Y) W σ from
        le_iInf fun a => leOfHom (Limits.Pi.π _ a))).op
        (u σ) := by
  show AddCommGrpCat.Hom.hom
      (Limits.Pi.π (fun τ : Fin 2 → ι => F.obj.obj (Opposite.op
        (∏ᶜ fun a => W (τ a)))) σ)
      ((Limits.Pi.lift (fun τ : Fin 2 → ι => AddCommGrpCat.ofHom
        { toFun := fun n : ULift.{0} ℤ => n.down • F.obj.map
            (homOfLE (show (∏ᶜ fun a => W (τ a)) ≤
              TopCat.Presheaf.cechOpen (X := TopCat.of Y) W τ from
              le_iInf fun a => leOfHom (Limits.Pi.π _ a))).op (u τ)
          map_zero' := by simp
          map_add' := fun m n => by simp [add_smul] })) (ULift.up 1)) = _
  rw [← AddCommGrpCat.comp_apply, Limits.Pi.lift_comp_π]
  simp

end HodgeAtoms
