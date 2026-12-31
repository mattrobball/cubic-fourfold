module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_restriction
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_aut
import HodgeAtoms.Nodes.def.stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_represented_test
public import HodgeAtoms.Nodes.def.stack_layer.discrete_pseudofunctor_hom
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.yoneda_restriction_cell

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

open scoped MonObj

variable {B : SchPseudofunctor.{u}} {U V : Scheme.{u}}
    (t : (schemeStack U).toSchPseudofunctor ⟶ B)
    (t' : (schemeStack V).toSchPseudofunctor ⟶ B)
    (k : U ⟶ V) (α : t ≅ ofPresheafHom (yoneda.map k) ≫ t')

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a comparison over a scheme map on a point of its source. -/
def frameTestCell
    {T : Scheme.{u}} (p : T ⟶ U) :
    (t.app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ≅
      (t'.app ⟨op T⟩).toFunctor.obj ⟨⟨p ≫ k⟩⟩ :=
  (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨op T⟩)).app ⟨⟨p⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a comparison over a scheme map commutes with restriction to any specified composite point. -/
theorem frameTestNaturality
    {T T' : Scheme.{u}} (g : T' ⟶ T) (p : T ⟶ U) (q : T' ⟶ U) (h : g ≫ p = q) :
    framePointRestriction t g p q h.symm ≪≫
      (B.map g.op.toLoc).toFunctor.mapIso (frameTestCell t t' k α p) =
    frameTestCell t t' k α q ≪≫ framePointRestriction t' g (p ≫ k) (q ≫ k)
      (by rw [← Category.assoc,h]) := by
  subst q
  let x : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨p⟩⟩
  let etaMap := ofPresheafHom (yoneda.map k)
  have H : (frameTestCell t t' k α (g ≫ p)).hom ≫
      ((Pseudofunctor.StrongTrans.vcomp etaMap t').naturality g.op.toLoc).hom.toNatTrans.app x =
      (t.naturality g.op.toLoc).hom.toNatTrans.app x ≫
        (B.map g.op.toLoc).toFunctor.map (frameTestCell t t' k α p).hom :=
    by
      simp only [frameTestCell,Iso.app_hom,Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom]
      exact congrArg (fun m => m.toNatTrans.app x) (α.hom.as.naturality g.op.toLoc)
  erw [vcomp_naturality_app_public.{u+1,u,u+1} etaMap t' g.op.toLoc x] at H
  let y := fun r : T' ⟶ V =>
    (show (schemeStack V).toSchPseudofunctor.obj ⟨op T'⟩ from ⟨⟨r⟩⟩)
  have he : (etaMap.naturality g.op.toLoc).hom.toNatTrans.app x =
      eqToHom (congrArg y (Category.assoc g p k)) := by
    have : CategoryTheory.IsDiscrete ((schemeStack V).toSchPseudofunctor.obj ⟨op T'⟩) :=
      Pseudofunctor.isDiscrete_ofPresheaf_obj.{u+1} (yoneda.obj V) ⟨op T'⟩
    exact Subsingleton.elim _ _
  rw [he,eqToHom_map] at H
  apply Iso.ext
  simp only [framePointRestriction,Iso.trans_hom,
    Functor.mapIso_hom,eqToIso.hom]
  rw [eqToHom_refl,Category.id_comp]
  exact H.symm

end HodgeAtoms
