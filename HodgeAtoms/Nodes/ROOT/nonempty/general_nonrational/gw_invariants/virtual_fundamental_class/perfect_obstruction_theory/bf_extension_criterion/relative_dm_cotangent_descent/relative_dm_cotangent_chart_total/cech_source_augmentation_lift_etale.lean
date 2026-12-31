module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_source_map_repr_etale_canonical

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise source Čech chart realizes the canonical augmentation square
by a representable étale morphism into the 2-fibre product. -/
@[blueprint "cech_source_augmentation_lift_etale"]
theorem cechSourceAugmentation_lift_etale
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdS := stackIdentity_isRepresentable S
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let π := relativeCechSourceAugmentation hS idS hIdS A.base n
    let α := relativeCechSourceAugmentation hX idX hIdX A.source n
    let dₙ := HodgeAtoms.Stack.ofPresheafHom (d.app n).hom
    let cellA := relativeCechSquareSourceAugmentationCell hS hX
      idS idX hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm n
    ∃ (r : _ ⟶ (twoFibreProductStack f π).toSchPseudofunctor)
      (ex : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π ≅ α)
      (es : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π ≅ dₙ),
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      ex.hom ▷ f ≫ cellA.inv =
        (Bicategory.associator (B := SchPseudofunctor.{u}) r
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π) f).hom ≫
        r ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f π).hom ≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) r
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π) π).inv ≫ es.hom ▷ π := by
  intro idX idS hIdX hIdS cellF d π α dₙ cellA
  let r := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f π α dₙ cellA.symm
  have hcompat : (TauCeti.Stack.twoFiberProduct.liftCompFst f π α dₙ cellA.symm).hom ▷ f ≫
        cellA.inv =
      (Bicategory.associator (B := SchPseudofunctor.{u}) r
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π) f).hom ≫
      r ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f π).hom ≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) r
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π) π).inv ≫
      (TauCeti.Stack.twoFiberProduct.liftCompSnd f π α dₙ cellA.symm).hom ▷ π := by
    dsimp only [r]
    rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom]
    simp
  have hr : IsRepresentableWith (HoldsViaSome @Etale) r :=
    relativeDmCotangentPresentation_cechSourceMap_reprEtale hX hS A n r
      (TauCeti.Stack.twoFiberProduct.liftCompFst f π α dₙ cellA.symm)
      (TauCeti.Stack.twoFiberProduct.liftCompSnd f π α dₙ cellA.symm) hcompat
  refine ⟨r, TauCeti.Stack.twoFiberProduct.liftCompFst f π α dₙ cellA.symm,
    TauCeti.Stack.twoFiberProduct.liftCompSnd f π α dₙ cellA.symm, hr, hcompat⟩

end HodgeAtoms.Stack
