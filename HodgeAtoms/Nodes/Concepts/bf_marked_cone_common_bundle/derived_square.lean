module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.ringed_square
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {X : StackOver S} (hX : IsDeligneMumford X.X) (Z W : MarkedConeSlice X)

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "dm(" Z "," h ")" => dmStackDerivedPullback (MarkedConeSlice.e Z).hom h (MarkedConeSlice.hM Z).1
local notation "fl(" Z ")" => Sheaf.ringedToposTotalLeftPullback
  (structureSheafCommRing (sl(Z)).X.toSchPseudofunctor) ringF(Z) topos(Z)

set_option backward.isDefEq.respectTransparency false in
/-- Transport to the big flat site of the second slice by the given
ringed square and the comparison over the marked stack. -/
theorem markedDerivedSquare
    (r : StackInGroupoids.Hom (sl(W)).X (sl(Z)).X)
    (k : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (sl(W)).X.toSchPseudofunctor)
      (G := X.X.toSchPseudofunctor)) (r.vcomp Z.e.hom) W.e.hom)
    (φ : Sheaf.RingedToposMorphism ringF(Z) ringF(W))
    (sq : Sheaf.RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism r Z.hM.1 W.hM.1).comp topos(W))
      ((topos(Z)).comp φ)) :
    let P := dm(Z,hX)
    let Q := dm(W,hX)
    let G := Sheaf.ringedToposTotalLeftPullback ringF(Z) ringF(W) φ
    let θ := ringedToposDerivedPullbackSquareIso
      (inducedEtaleRingedToposMorphism r Z.hM.1 W.hM.1) φ topos(Z) topos(W) sq
    let t := (dmDerivedPullbackCompIso (X := X.X) (Y := (sl(Z)).X) (Z := (sl(W)).X) Z.e.hom r hX Z.hM.1 W.hM.1).symm ≪≫
      dmEtaleDerivedTwoMorphism (X := X.X) (Y := (sl(W)).X) (f := r.vcomp Z.e.hom)
        (g := W.e.hom) hX W.hM.1 k
    ∃ j : (P ⋙ fl(Z)) ⋙ G ≅ Q ⋙ fl(W), ∀ K,
      j.hom.app K = θ.hom.app (P.obj K) ≫
        (fl(W)).map ((eqToIso (dmStackDerivedPullback_eq (X := (sl(Z)).X) (X' := (sl(W)).X) r Z.hM.1 W.hM.1)).inv.app (P.obj K) ≫
          t.hom.app K) := by
  intro P Q G θ t
  let b := CategoryTheory.Functor.isoWhiskerLeft P
    (eqToIso (dmStackDerivedPullback_eq (X := (sl(Z)).X) (X' := (sl(W)).X) r Z.hM.1 W.hM.1)).symm ≪≫ t
  exact ⟨CategoryTheory.Functor.isoWhiskerLeft P θ ≪≫
    CategoryTheory.Functor.isoWhiskerRight b fl(W), fun _ => rfl⟩

end HodgeAtoms.Stack
