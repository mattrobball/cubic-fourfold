module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.inverse_faces

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
namespace HodgeAtoms
universe u

set_option backward.isDefEq.respectTransparency false

/-- The cocycle of an automorphism, checked on iterated pullbacks, gives
the inverse cocycle on the composite pullbacks. -/
theorem pullbackHom_inverse_cocycle {T D X : StackInGroupoids.{u}}
    (hT : IsDeligneMumford T) (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    (p : StackInGroupoids.Hom D X) (m b r : StackInGroupoids.Hom T D)
    (hm : m ≫ₛ p = b ≫ₛ p) (hb : b ≫ₛ p = r ≫ₛ p)
    {H : DifferentialStackModules X}
    (α : (dmModulePullback p hX hD).obj H ≅ (dmModulePullback p hX hD).obj H) :
    let M := dmModulePullback m hD hT
    let B := dmModulePullback b hD hT
    let R := dmModulePullback r hD hT
    let cm := dmModulePullbackComp m p hT hD hX
    let cb := dmModulePullbackComp b p hT hD hX
    let cr := dmModulePullbackComp r p hT hD hX
    let x := cr ≪≫ (dmModulePullbackCongr hX hT (hm.trans hb)).symm ≪≫ cm.symm
    let y := cr ≪≫ (dmModulePullbackCongr hX hT hb).symm ≪≫ cb.symm
    x.hom.app H ≫ M.map α.hom ≫ x.inv.app H =
      R.map α.hom ≫ y.hom.app H ≫ B.map α.hom ≫ y.inv.app H →
    HEq (dmModulePullbackHom m hT hD hX α.inv)
      (dmModulePullbackHom b hT hD hX α.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hT).obj H) hb) ≫
        dmModulePullbackHom r hT hD hX α.inv) := by
  intro M B R cm cb cr x y h
  have ht : (dmModulePullbackCongr hX hT (hm.trans hb)).hom.app H =
      (dmModulePullbackCongr hX hT hm).hom.app H ≫
        (dmModulePullbackCongr hX hT hb).hom.app H := by
    rw [dmModulePullbackCongr_hom_app, dmModulePullbackCongr_hom_app,
      dmModulePullbackCongr_hom_app, eqToHom_trans]
  have hh := inverse_face_cocycle (cm.app H) (cb.app H) (cr.app H)
    ((dmModulePullbackCongr hX hT hm).app H) ((dmModulePullbackCongr hX hT hb).app H)
    ((dmModulePullbackCongr hX hT (hm.trans hb)).app H) ht
    (M.mapIso α) (B.mapIso α) (R.mapIso α) h
  simp only [Iso.app_hom, Iso.app_inv, Functor.mapIso_inv, dmModulePullbackCongr_hom_app,
    Category.assoc] at hh
  rw [dmModulePullbackHom_def, dmModulePullbackHom_def, dmModulePullbackHom_def]
  refine (CategoryTheory.comp_eqToHom_heq _
    (congrArg (fun k => (dmModulePullback k hX hT).obj H) (hm.trans hb))).symm.trans ?_
  refine HEq.trans (heq_of_eq ?_) (CategoryTheory.eqToHom_comp_heq _
    (congrArg (fun k => (dmModulePullback k hX hT).obj H) hm))
  simp only [Category.assoc]
  exact hh

end HodgeAtoms
