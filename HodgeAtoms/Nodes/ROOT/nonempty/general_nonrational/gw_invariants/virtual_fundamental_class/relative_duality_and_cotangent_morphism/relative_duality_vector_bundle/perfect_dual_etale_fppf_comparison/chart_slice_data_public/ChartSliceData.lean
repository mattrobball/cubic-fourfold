module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback


public noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
open Sheaf.RingedToposMorphism (underlyingInverseImageIdentification)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- The chart-slice package: the slice ringed-topos morphisms, their inverse-image
identifications with restriction to the slice sites, the slice ringed-topos morphism between
the slices, the invertible ringed 2-morphism between the two composites, the tautological
sections, and the compatibility equations: the inverse-image identifications respect the
structure maps, the sections have the prescribed values on slice objects, the slice morphism
carries one section to the other through the chart map, and module pullback along each slice
projection is ordinary restriction to the slice site. -/
structure ChartSliceData
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T) (U : C) (V : D)
    (chartMap : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj V))
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}] : Type (w + 2) where
  rEt : Sheaf.RingedToposMorphism R (R.over U)
  rFl : Sheaf.RingedToposMorphism T (T.over V)
  eEt : rEt.geometric.L ≅ J.overPullback (Type w) U
  eFl : rFl.geometric.L ≅ K.overPullback (Type w) V
  vA : Sheaf.RingedToposMorphism (R.over U) (T.over V)
  square : Sheaf.RingedToposMorphism.Iso
    (Sheaf.RingedToposMorphism.comp rEt vA)
    (Sheaf.RingedToposMorphism.comp v rFl)
  tEt : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
    rEt.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
  tFl : ⊤_ (Sheaf (K.over V) (Type w)) ⟶
    rFl.geometric.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj V))
  hStructEt : (underlyingInverseImageIdentification rEt.geometric).hom.app R ≫
      (sheafCompose (J.over U) (forget CommRingCat.{w})).map rEt.structureMap =
    eEt.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)
  hStructFl : (underlyingInverseImageIdentification rFl.geometric).hom.app T ≫
      (sheafCompose (K.over V) (forget CommRingCat.{w})).map rFl.structureMap =
    eFl.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj T)
  hTautEt : ∀ (B : Over U) x,
      ((tEt ≫ eEt.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom
  hTautFl : ∀ (B : Over V) x,
      ((tFl ≫ eFl.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))).hom.app (op B)) x =
      ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj V)).app (op B.left) B.hom
  hSection : vA.geometric.L.map tEt ≫
      square.toGeometricIso.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ≫
      rFl.geometric.L.map chartMap = terminal.from _ ≫ tFl
  hModuleEt : Sheaf.modulePullback R (R.over U) rEt ≅
    SheafOfModules.overFunctor (ringCatSheaf R) U
  hModuleFl : Sheaf.modulePullback T (T.over V) rFl ≅
    SheafOfModules.overFunctor (ringCatSheaf T) V


end HodgeAtoms.Stack
