module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_ring_bridge_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_ring_bridge_right
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.direct_image_ring_sheaves
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Explicit ring-valued chart comparison for a geometric morphism whose set-level
direct image restricts along scheme charts. -/
@[no_expose]
noncomputable def bigFlatRingDirectImageIso
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    ∀ (g : GeometricMorphism J K)
      (_d : g.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op),
      Sheaf.ringedDirectImage g ⋙ sheafToPresheaf J CommRingCat.{1} ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op ≅
          sheafToPresheaf K CommRingCat.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj q.op := by
  intro X J R Rfl K p q g d
  open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory in
  let H1 := g.R ⋙ sheafToPresheaf J (Type 1) ⋙
    (Functor.whiskeringLeft _ _ (Type 1)).obj p.op
  let H2 := sheafToPresheaf K (Type 1) ⋙
    (Functor.whiskeringLeft _ _ (Type 1)).obj q.op
  have hd : H1 ≅ H2 := d
  have hH1 : Limits.PreservesFiniteProducts H1 := by
    letI : Limits.PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
    letI : Limits.PreservesFiniteProducts g.R := inferInstance
    letI : Limits.PreservesFiniteProducts (sheafToPresheaf J (Type 1)) := inferInstance
    letI : Limits.PreservesFiniteProducts ((Functor.whiskeringLeft _ _ (Type 1)).obj p.op) :=
      inferInstance
    infer_instance
  have hH2 : Limits.PreservesFiniteProducts H2 := by
    letI : Limits.PreservesFiniteProducts (sheafToPresheaf K (Type 1)) := inferInstance
    letI : Limits.PreservesFiniteProducts ((Functor.whiskeringLeft _ _ (Type 1)).obj q.op) :=
      inferInstance
    infer_instance
  letI : @BraidedCategory (Sheaf J (Type 1)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type 1)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI := hH1
  letI := hH2
  letI : H1.Braided := Functor.Braided.ofChosenFiniteProducts _
  letI : H2.Braided := Functor.Braided.ofChosenFiniteProducts _
  have hE := (finiteProductCommRingObjectTransport.2.2.2.1 _ _ _ _ hd).1
  let D := InducedCategory (AlgebraicSpaceEtaleObject X)
    (fun A : SchemeChartEtaleObjectData X => A.object)
  let EK := (Sheaf.sheafCommRingEquivCommRingObj.{1, 1} K).functor
  let WX := @presheafCommRingEquiv.{_, _, 1} D _
  let b1 := bigFlatRingBridgeLeftIso g p
  let b2 := bigFlatRingBridgeRightIso F hF hStk site _hDM
  exact b1 ≪≫ (Functor.isoWhiskerRight (Functor.isoWhiskerLeft EK hE) WX.inverse) ≪≫ b2.symm

set_option backward.isDefEq.respectTransparency false in
/-- The direct image of a geometric morphism from the big fppf topos to the small etale topos,
read on scheme charts as restriction on sheaves of sets, is restriction on sheaves of
commutative rings. -/
@[blueprint "big_flat_ring_direct_image_iso"]
theorem bigFlatRingDirectImageIso_exists
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    ∀ (g : GeometricMorphism J K)
      (_d : g.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op),
      Nonempty (Sheaf.ringedDirectImage g ⋙ sheafToPresheaf J CommRingCat.{1} ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op ≅
          sheafToPresheaf K CommRingCat.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj q.op) := by
  intro X J R Rfl K p q g d
  exact ⟨bigFlatRingDirectImageIso F hF hStk site _hDM g d⟩

end HodgeAtoms.Stack
