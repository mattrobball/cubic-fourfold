module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.curve_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system_modules
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system_modules
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.polarization_direct

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
namespace HodgeAtoms
variable {B : Scheme.{0}} {n : ℕ} {Y G : Over B} [GrpObj G] [ModObj G Y]
  {L K : MarkedLineSystem Y n}

/-- Evaluation of a linearized system of lines along any marking inherits a linearization compatible with base change. -/
theorem frameLiftEvaluationAux (V : FrameLineLift G L) (i : Fin n) :
    Nonempty (FrameModuleLift G (L.evaluation i)) := by
  refine ⟨{
    iso := fun {S C} g x y e =>
      (Scheme.Modules.pullback (C.marking i)).mapIso
        ((SheafOfModules.isInvertible C.total).ι.mapIso (V.iso g x y e))
    unit := by
      intro S C x e
      show (Scheme.Modules.pullback (C.marking i)).mapIso
          ((SheafOfModules.isInvertible C.total).ι.mapIso (V.iso 1 x x e)) = Iso.refl _
      rw [V.unit x e, Functor.mapIso_refl, Functor.mapIso_refl]
    mul := by
      intro S C g h x y z ex ey ez
      dsimp only []
      rw [V.mul g h x y z ex ey ez]
      simp only [Functor.mapIso_trans]
      rfl
    natural := fun {S T C D a g h} hg {x y u v} e e' k sq hm ex ey => by
      have hnat : (Scheme.Modules.pullback k).map (V.iso g x y e).hom.hom ≫
            L.moduleMap (⟨k, sq, hm, ex⟩ : MarkedCartesianMap a u.marked x.marked) =
          L.moduleMap (⟨k, sq, hm, ey⟩ : MarkedCartesianMap a v.marked y.marked) ≫
            (V.iso h u v e').hom.hom :=
        congrArg (fun j => j.hom.hom) (V.natural hg e e' k sq hm ex ey)
      have key := framePushforwardSquare (Scheme.Modules.pullback (D.marking i))
        (Scheme.Modules.pullback (C.marking i)) (Scheme.Modules.pullback k)
        (Scheme.Modules.pullback a.left)
        (Scheme.Modules.pullbackCompIsoOfCommSq
          (MarkedLineSystem.markingSquare
            (⟨k, sq, hm, ex⟩ : MarkedCartesianMap a u.marked x.marked) i)).hom
        (V.iso g x y e).hom.hom (V.iso h u v e').hom.hom
        (L.moduleMap (⟨k, sq, hm, ey⟩ : MarkedCartesianMap a v.marked y.marked))
        (L.moduleMap (⟨k, sq, hm, ex⟩ : MarkedCartesianMap a u.marked x.marked)) hnat
      exact key
  }⟩

end HodgeAtoms
