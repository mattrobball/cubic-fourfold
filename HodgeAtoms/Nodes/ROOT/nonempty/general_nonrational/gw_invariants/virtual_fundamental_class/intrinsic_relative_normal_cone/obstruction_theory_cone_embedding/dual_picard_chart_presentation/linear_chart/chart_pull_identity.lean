module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Over
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.section_maps
import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
import TauCeti.CategoryTheory.Sites.Over.Basic

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

section
variable {D : Type 1} [Category.{1} D] {K : GrothendieckTopology D}
  {A B : Sheaf K AddCommGrpCat.{1}} {d : A ⟶ B}

/-- The underlying sheaf morphism of `(abelianQuotientStack.mapId).inv` at `P` is
`(K.overMapPullbackId (Type 1) U).inv.app P.torsor.sheaf`. -/
theorem chartAbelianQuotientStack_mapId_inv (U : D) (P : sliceQuotientObjects K A B d U) :
    (((abelianQuotientStack K A B d).mapId ⟨op U⟩).inv.toNatTrans.app P).toIso.hom.hom =
      (K.overMapPullbackId (Type 1) U).inv.app P.torsor.sheaf := by
  have hhom : (((abelianQuotientStack K A B d).mapId ⟨op U⟩).hom.toNatTrans.app P).toIso.hom.hom =
      (K.overMapPullbackId (Type 1) U).hom.app P.torsor.sheaf := rfl
  have hid : (((abelianQuotientStack K A B d).mapId ⟨op U⟩).inv.toNatTrans.app P).toIso.hom.hom ≫
      (((abelianQuotientStack K A B d).mapId ⟨op U⟩).hom.toNatTrans.app P).toIso.hom.hom =
      𝟙 P.torsor.sheaf :=
    congrArg (fun k : P ⟶ P => k.toIso.hom.hom)
      (Cat.Hom.inv_hom_id_toNatTrans_app ((abelianQuotientStack K A B d).mapId ⟨op U⟩) P)
  rw [hhom] at hid
  exact (cancel_mono ((K.overMapPullbackId (Type 1) U).hom.app P.torsor.sheaf)).mp
    (hid.trans ((K.overMapPullbackId (Type 1) U).inv_hom_id_app P.torsor.sheaf).symm)

/-- The pullback isomorphism of a trivial quotient object along an identity has the same
underlying morphism as the inverse of `mapId` at that object. -/
theorem chartTrivialPullbackIso_hom_eq_mapId_inv (U : D) (b : B.obj.obj (op U))
    (h : b = B.obj.map (𝟙 U).op b) :
    (trivialQuotientObjectPullbackIso K A B d (𝟙 U) b b h).hom =
      ((abelianQuotientStack K A B d).mapId ⟨op U⟩).inv.toNatTrans.app
        (trivialQuotientObject K A B d U b) := by
  apply quotientIso_ext_sections
  intro W p
  obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).surjective p
  have hL := trivialQuotientObjectPullbackIso_hom_app K A B d (𝟙 U) b b h W a.toAdd
  have hφ : ((Over.mapId U).hom.app W).left = 𝟙 W.left := Over.mapId_hom_app_left U W
  have hA : (A.over U).obj.map ((Over.mapId U).hom.app W).op a.toAdd = a.toAdd :=
    Sheaf.over_obj_map_apply_of_left_eq_id A _ hφ a.toAdd
  have hR : (((abelianQuotientStack K A B d).mapId ⟨op U⟩).inv.toNatTrans.app
        (trivialQuotientObject K A B d U b)).toIso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a.toAdd)) =
      abelianSheafToGrpSheafObjEquiv (A.over U) (op ((Over.map (𝟙 U)).obj W))
        (Multiplicative.ofAdd a.toAdd) := by
    rw [chartAbelianQuotientStack_mapId_inv]
    rw [K.overMapPullbackId_inv_app_hom_app]
    have hmap := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A.over U)
      ((Over.mapId U).hom.app W).op (Multiplicative.ofAdd a.toAdd)
    refine hmap.trans (congrArg (fun x => abelianSheafToGrpSheafObjEquiv (A.over U)
      (op ((Over.map (𝟙 U)).obj W)) (Multiplicative.ofAdd x)) hA)
  exact hL.trans hR.symm

/-- The canonical restriction isomorphism of a trivial quotient object along an identity induces
the identity of the total category. -/
theorem chartTrivialPullIdentity_total (U : D) (b : B.obj.obj (op U))
    (h : b = B.obj.map (𝟙 U).op b) :
    let u : ((abelianQuotientStack K A B d).CoGrothendieck) :=
      ⟨U, trivialQuotientObject K A B d U b⟩
    (⟨𝟙 U, (trivialQuotientObjectPullbackIso K A B d (𝟙 U) b b h).hom⟩ : u ⟶ u) = 𝟙 u :=
  congrArg (fun k => (⟨𝟙 U, k⟩ :
      (⟨U, trivialQuotientObject K A B d U b⟩ :
        (abelianQuotientStack K A B d).CoGrothendieck) ⟶
        ⟨U, trivialQuotientObject K A B d U b⟩))
    (chartTrivialPullbackIso_hom_eq_mapId_inv U b h)

end

end HodgeAtoms
