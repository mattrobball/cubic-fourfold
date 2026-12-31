module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothIdentitySquare
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.change_target
public section
namespace HodgeAtoms.Stack.CotangentLocal
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
set_option quotPrecheck false
local notation "EtR" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "EtD" X:arg => DerivedCategory (SheafOfModules.{1} (ringCatSheaf (EtR X)))
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The smooth projection equation for a change of presentation over stack identities. -/
theorem smoothProjection_identity {X U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtR X)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtR U)))]
    (i : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (L L' : EtD X)
    (G : (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).obj L ⟶ L')
    (M : SheafOfModules.{1} (ringCatSheaf (EtR U)))
    (sm : (dmStackDerivedPullback i hX hU).obj L ⟶ (DerivedCategory.singleFunctor _ 0).obj M)
    (sm' : (dmStackDerivedPullback i hX hU).obj L' ⟶ (DerivedCategory.singleFunctor _ 0).obj M)
    (hs : sm = (dmStackDerivedPullback i hX hU).map
      ((dmDerivedPullbackIdentityIso X hX).inv.app L ≫ G) ≫ sm') :
    let f := inducedEtaleRingedToposMorphism i hX hU
    let g := inducedEtaleRingedToposMorphism (𝟙 U.toSchPseudofunctor) hU hU
    let h := inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX
    let top : RingedToposMorphism.Iso (f.comp g) (h.comp f) := (ringedToposIsoSymm (etaleRingedToposCompositionIso i (𝟙 U.toSchPseudofunctor) hX hU hU)).trans
      ((etaleRingedToposTwoCellIso (f := 𝟙 U.toSchPseudofunctor ≫ i) (g := i ≫ 𝟙 X.toSchPseudofunctor) hX hU ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i).trans (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) i).symm)).trans
        (etaleRingedToposCompositionIso (𝟙 X.toSchPseudofunctor) i hX hX hU))
    let k := (modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso U hU) ≪≫
      modulePullbackIdIso (EtR U)).hom.app M
    (ringedToposTotalLeftPullback _ _ g).map sm ≫ ringedToposSinglePullbackComparison g 0 M ≫
      (DerivedCategory.singleFunctor _ 0).map k =
      (ringedToposDerivedPullbackSquareIso f f h g top).inv.app L ≫
        (dmStackDerivedPullback i hX hU).map G ≫ sm' := by
  intro f g h top k
  let θ := ringedToposDerivedPullbackSquareIso f f h g top
  have hη := dmDerivedPullbackIdentityIso_single hU 0 M
  have hnat := (dmDerivedPullbackIdentityIso U hU).hom.naturality sm
  rw [CategoryTheory.Functor.id_map] at hnat
  apply (cancel_epi (θ.hom.app L)).mp
  rw [Iso.hom_inv_id_app_assoc, ← hη]
  change θ.hom.app L ≫ (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id U.toSchPseudofunctor) hU hU).map sm ≫ _ = _
  have hθ : θ.hom.app L = _ := smoothIdentity_square hX hU i L
  rw [hnat, hθ, Category.assoc, Iso.inv_hom_id_app_assoc, hs,
    ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc]

end HodgeAtoms.Stack.CotangentLocal
