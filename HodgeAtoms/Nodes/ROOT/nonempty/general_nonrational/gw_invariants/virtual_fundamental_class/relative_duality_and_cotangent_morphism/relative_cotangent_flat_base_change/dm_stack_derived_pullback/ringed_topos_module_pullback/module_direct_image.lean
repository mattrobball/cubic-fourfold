module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.direct_image_map_laws

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Direct image for a general ringed-topos morphism. Its underlying map is
f_* on sheaves, and its R-action is restriction along R → f_*S. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image"]
noncomputable def moduleDirectImage
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) :
    SheafOfModules.{w} (ringCatSheaf S) ⥤ SheafOfModules.{w} (ringCatSheaf R) := by
  let a := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
    (((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
      φ.structureMap)
  let O := fun M => (SheafOfModules.restrictScalars a).obj
    (moduleDirectImageOverDirectImageRing φ M)
  let F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})) ⋙ φ.geometric.R
  let G := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  exact Functor.Faithful.div F G O (fun _ => rfl)
    (fun {M N} h =>
      { val :=
          { app V := ModuleCat.ofHom
              (X := (O M).val.obj V) (Y := (O N).val.obj V)
              { toFun := (F.map h).hom.app V
                map_add' := (moduleDirectImageMapLaws φ h V).1
                map_smul' := (moduleDirectImageMapLaws φ h V).2 }
            naturality := fun {V W} g => by
              apply ModuleCat.hom_ext
              apply LinearMap.ext
              intro x
              exact ConcreteCategory.congr_hom (CC := fun X => X)
                ((F.map h).hom.naturality g) x } })
    (fun {_ _} {_} => HEq.rfl)

end CategoryTheory.Sheaf
