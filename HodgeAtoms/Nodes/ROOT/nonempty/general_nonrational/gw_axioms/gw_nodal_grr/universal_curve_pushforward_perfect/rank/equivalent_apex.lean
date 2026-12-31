module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import Mathlib.CategoryTheory.Adjunction.Unique

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

universe u

set_option backward.isDefEq.respectTransparency false in
/-- An equivalence over a common base identifies the ordinary direct images of
a module and its pullback. -/
theorem etaleDirectImageIso_of_equivalent_apex {P V T : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom P T)
    (e : Bicategory.Equivalence V.toSchPseudofunctor P.toSchPseudofunctor)
    (r : StackInGroupoids.Hom V T)
    (v : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := V.toSchPseudofunctor) (G := T.toSchPseudofunctor)) (e.hom.vcomp q) r)
    (hP : IsDeligneMumford P) (hV : IsDeligneMumford V) (hT : IsDeligneMumford T)
    (B : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))) :
    Nonempty ((moduleDirectImage (inducedEtaleRingedToposMorphism q hT hP)).obj B ≅
      (moduleDirectImage (inducedEtaleRingedToposMorphism r hT hV)).obj
        ((modulePullback _ _ (inducedEtaleRingedToposMorphism e.hom hP hV)).obj B)) := by
  let qE := inducedEtaleRingedToposMorphism q hT hP
  let rE := inducedEtaleRingedToposMorphism r hT hV
  let L := modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism e.hom hP hV)
  let R := modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism e.inv hV hP)
  let unitCmp : L ⋙ R ≅ 𝟭 _ :=
    (etaleModuleCompIso e.hom e.inv hP hV hP).symm ≪≫
      etaleModuleTwoIso e.counit hP hP ≪≫ etaleModuleIdIso P hP
  let counitCmp : R ⋙ L ≅ 𝟭 _ :=
    (etaleModuleCompIso e.inv e.hom hV hP hV).symm ≪≫
      etaleModuleTwoIso e.unit.symm hV hV ≪≫ etaleModuleIdIso V hV
  let eqv := CategoryTheory.Equivalence.mk L R unitCmp.symm counitCmp
  let a := modulePullbackDirectImageAdjunction _ _ qE
  let b := modulePullbackDirectImageAdjunction _ _ rE
  let qr : StackInGroupoids.Hom V T := e.hom.vcomp q
  let qrE := inducedEtaleRingedToposMorphism qr hT hV
  let changeMap : modulePullback.{u + 1} _ _ qrE ≅ modulePullback.{u + 1} _ _ rE :=
    etaleModuleTwoIso (f := qr) (g := r) v hT hV
  let comp : modulePullback.{u + 1} _ _ qrE ≅ modulePullback.{u + 1} _ _ qE ⋙ L :=
    etaleModuleCompIso q e.hom hT hP hV
  let triangle := comp.symm ≪≫ changeMap
  let cmp : R ⋙ moduleDirectImage qE ≅ moduleDirectImage rE :=
    ((a.comp eqv.toAdjunction).ofNatIsoLeft triangle).rightAdjointUniq b
  exact ⟨(moduleDirectImage qE).mapIso (unitCmp.symm.app B) ≪≫ cmp.app (L.obj B)⟩

end HodgeAtoms.Stack
