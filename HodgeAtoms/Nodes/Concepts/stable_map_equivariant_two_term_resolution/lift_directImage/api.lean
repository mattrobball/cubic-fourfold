module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.curve_lift
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system_modules
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system_modules
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.polarization_direct

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
variable {B : Scheme.{0}} {n : ℕ} {Y G : Over B} [GrpObj G] [ModObj G Y]
  {L K : MarkedLineSystem Y n}

/-- Direct images to the base of a linearized system of lines on marked curves inherit a linearization compatible with base change. -/
@[blueprint "HodgeAtoms.frameLiftDirectImage"]
theorem frameLiftDirectImage (V : FrameLineLift G L) :
    Nonempty (FrameModuleLift G L.directImage) := by
  refine ⟨{
    iso := fun {S C} g x y e =>
      (L.directImageIso S y.marked).symm ≪≫
        (Scheme.Modules.pushforward C.toBase).mapIso
          ((SheafOfModules.isInvertible C.total).ι.mapIso (V.iso g x y e)) ≪≫
        L.directImageIso S x.marked
    unit := ?_
    mul := ?_
    natural := ?_ }⟩
  · intro S C x e
    dsimp only
    rw [V.unit x e]
    simp
  · intro S C g h x y z ex ey ez
    dsimp only
    rw [V.mul g h x y z ex ey ez, Functor.mapIso_trans, Functor.mapIso_trans]
    simp [Iso.trans_assoc]
  · intro S T C D a g h hg x y u v e e' k sq hm ex ey c d
    have hcd : (Scheme.Modules.pullback a.left).map (L.directImageIso T x.marked).hom ≫
        L.directImage.map c =
        ((Scheme.Modules.pushforwardBaseChange sq.toCommSq).app _ ≫
          (Scheme.Modules.pushforward C.toBase).map (L.moduleMap c)) ≫
          (L.directImageIso S u.marked).hom :=
      L.directImageIso_hom_map c
    have hdd : (Scheme.Modules.pullback a.left).map (L.directImageIso T y.marked).hom ≫
        L.directImage.map d =
        ((Scheme.Modules.pushforwardBaseChange sq.toCommSq).app _ ≫
          (Scheme.Modules.pushforward C.toBase).map (L.moduleMap d)) ≫
          (L.directImageIso S v.marked).hom :=
      L.directImageIso_hom_map d
    have hassist : (Scheme.Modules.pullback k).map ((V.iso g x y e).hom.hom) ≫
        L.moduleMap c = L.moduleMap d ≫ (V.iso h u v e').hom.hom := by
      have hnat := congrArg (fun i => i.hom.hom) (V.natural hg e e' k sq hm ex ey)
      simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Functor.mapIso_hom,
        MarkedLineSystem.moduleMap] at hnat ⊢
      exact hnat
    have hcore : ((Scheme.Modules.pullback a.left).map
        ((Scheme.Modules.pushforward D.toBase).map ((V.iso g x y e).hom.hom)) ≫
        (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app _) ≫
        (Scheme.Modules.pushforward C.toBase).map (L.moduleMap c) =
        ((Scheme.Modules.pushforwardBaseChange sq.toCommSq).app _ ≫
        (Scheme.Modules.pushforward C.toBase).map (L.moduleMap d)) ≫
        (Scheme.Modules.pushforward C.toBase).map ((V.iso h u v e').hom.hom) := by
      have hsq := framePushforwardSquare (Scheme.Modules.pushforward D.toBase)
        (Scheme.Modules.pushforward C.toBase) (Scheme.Modules.pullback k)
        (Scheme.Modules.pullback a.left) (Scheme.Modules.pushforwardBaseChange sq.toCommSq)
        ((V.iso g x y e).hom.hom) ((V.iso h u v e').hom.hom) (L.moduleMap d) (L.moduleMap c)
        hassist
      simpa only [Category.assoc] using hsq
    have hdd' : L.directImage.map d =
        (Scheme.Modules.pullback a.left).map (L.directImageIso T y.marked).inv ≫
          (((Scheme.Modules.pushforwardBaseChange sq.toCommSq).app _ ≫
            (Scheme.Modules.pushforward C.toBase).map (L.moduleMap d)) ≫
            (L.directImageIso S v.marked).hom) := by
      rw [← hdd, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    calc (Scheme.Modules.pullback a.left).map
          (((L.directImageIso T y.marked).symm ≪≫
            (Scheme.Modules.pushforward D.toBase).mapIso
              ((SheafOfModules.isInvertible D.total).ι.mapIso (V.iso g x y e)) ≪≫
            L.directImageIso T x.marked).hom) ≫ L.directImage.map c
        = (Scheme.Modules.pullback a.left).map (L.directImageIso T y.marked).inv ≫
          (((Scheme.Modules.pullback a.left).map
            ((Scheme.Modules.pushforward D.toBase).map ((V.iso g x y e).hom.hom)) ≫
            (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app _) ≫
            (Scheme.Modules.pushforward C.toBase).map (L.moduleMap c)) ≫
          (L.directImageIso S u.marked).hom := by
          simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ObjectProperty.ι_map,
            Functor.map_comp, Category.assoc]
          rw [hcd]
          simp only [Category.assoc]
      _ = (Scheme.Modules.pullback a.left).map (L.directImageIso T y.marked).inv ≫
          (((Scheme.Modules.pushforwardBaseChange sq.toCommSq).app _ ≫
            (Scheme.Modules.pushforward C.toBase).map (L.moduleMap d)) ≫
            (Scheme.Modules.pushforward C.toBase).map ((V.iso h u v e').hom.hom)) ≫
          (L.directImageIso S u.marked).hom := by
          rw [hcore]
      _ = L.directImage.map d ≫
          (((L.directImageIso S v.marked).symm ≪≫
            (Scheme.Modules.pushforward C.toBase).mapIso
              ((SheafOfModules.isInvertible C.total).ι.mapIso (V.iso h u v e')) ≪≫
            L.directImageIso S u.marked).hom) := by
          rw [hdd']
          simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.trans_hom, Iso.symm_hom,
            Functor.mapIso_hom, ObjectProperty.ι_map]

end HodgeAtoms
