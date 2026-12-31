module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fin_indexed_product_step
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_level_chart_map_eq_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.equivalence_hom_repr_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_level_power_comparison_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_level_powered_chart_lift_rep_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_level_flatten_nested_lift_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_level_base_change_lift_rep_etale

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The map `r` from a source Cech level to the 2-fibre product, whose
projection isomorphisms (`hr1`, `hr2`) carry its comparison 2-cell to the
inverse canonical augmentation cell (`hcell`), is isomorphic to the canonical
named lift `twoFibreProductLift f pi eps d theta` of the same cone:
`eps` is the source Cech augmentation, `pi` the target Cech augmentation,
`d` the Cech square source map at level `n`, and `theta` the inverse of the
canonical augmentation cell. -/
private theorem cechSourceMap_reprIso_twoFibreProductLift
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ)
    (r : (ofAlgSpace ((strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun m => (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source m).1.1)
        (fun m => (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source m).1.2)).obj n)).toSchPseudofunctor ⟶
      (twoFibreProductStack f
        (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n)).toSchPseudofunctor)
    (hr1 : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
        (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n) ≅
      relativeCechSourceAugmentation hX (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source n)
    (hr2 : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
        (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n) ≅
      HodgeAtoms.Stack.ofPresheafHom
        ((relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm).app n).hom)
    (hcell : hr1.hom ▷ f ≫
        (relativeCechSquareSourceAugmentationCell hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm n).symm.hom =
      (α_ r (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
          (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
            (stackIdentity_isRepresentable S) A.base n)) f).hom ≫
        r ◁ (twoFibreProductComm f
          (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
            (stackIdentity_isRepresentable S) A.base n)).hom ≫
        (α_ r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
            (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
              (stackIdentity_isRepresentable S) A.base n))
          (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
            (stackIdentity_isRepresentable S) A.base n)).inv ≫
        hr2.hom ▷ (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n)) :
    Nonempty (r ≅ twoFibreProductLift.{u, u + 1} f
      (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n)
      (relativeCechSourceAugmentation hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source n)
      (HodgeAtoms.Stack.ofPresheafHom
          ((relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
            (stackIdentity_isRepresentable X) f f
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
            A.base A.source A.chartMap A.chartComm).app n).hom)
      (relativeCechSquareSourceAugmentationCell hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm n).symm) := by
  let U := (ofAlgSpace ((strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 X.toSchPseudofunctor) A.source.map)
      (fun m => (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source m).1.1)
      (fun m => (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source m).1.2)).obj n)).toSchPseudofunctor
  let π := relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) A.base n
  let ε := relativeCechSourceAugmentation hX (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) A.source n
  let dhom : U ⟶ (ofAlgSpace ((strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
        (𝟙 S.toSchPseudofunctor) A.base.map)
      (fun m => (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
        (stackIdentity_isRepresentable S) A.base m).1.1)
      (fun m => (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
        (stackIdentity_isRepresentable S) A.base m).1.2)).obj n)).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom
      ((relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
        (stackIdentity_isRepresentable X) f f
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
        A.base A.source A.chartMap A.chartComm).app n).hom
  let θ : ε ≫ f ≅ dhom ≫ π :=
    (relativeCechSquareSourceAugmentationCell hS hX (𝟙 S.toSchPseudofunctor)
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
      (stackIdentity_isRepresentable X) f f
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
      A.base A.source A.chartMap A.chartComm n).symm
  let L := twoFibreProductLift.{u, u + 1} f π ε dhom θ
  let eL1 := twoFibreProductLift_fstIso.{u, u + 1} f π ε dhom θ
  let eL2 := twoFibreProductLift_sndIso.{u, u + 1} f π ε dhom θ
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π
  let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π
  let comm := twoFibreProductComm.{u, u + 1} f π
  let r' : U ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f π := r
  let hr1' : r' ≫ fst ≅ ε := hr1
  let hr2' : r' ≫ snd ≅ dhom := hr2
  have hcell' : hr1'.hom ▷ f ≫ θ.hom =
      (α_ r' fst f).hom ≫ r' ◁ comm.hom ≫ (α_ r' snd π).inv ≫ hr2'.hom ▷ π := hcell
  let μA : r' ≫ fst ≅ L ≫ fst := hr1' ≪≫ eL1.symm
  let μB : r' ≫ snd ≅ L ≫ snd := hr2' ≪≫ eL2.symm
  have hμA : μA.hom = hr1'.hom ≫ eL1.inv := by
    dsimp only [μA]
    rfl
  have hμB : μB.hom = hr2'.hom ≫ eL2.inv := by
    dsimp only [μB]
    rfl
  have hcomm : eL1.hom ▷ f ≫ θ.hom =
      (α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv ≫ eL2.hom ▷ π :=
    twoFibreProductLift_comm.{u, u + 1} f π ε dhom θ
  have hCellL :
      (α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv =
        eL1.hom ▷ f ≫ θ.hom ≫ eL2.inv ▷ π := by
    have h1 := congrArg (fun η => η ≫ eL2.inv ▷ π) hcomm
    simp only [Category.assoc] at h1
    rw [← comp_whiskerRight, eL2.hom_inv_id, id_whiskerRight, Category.comp_id] at h1
    exact h1.symm
  have hμ :
      μA.hom ▷ f ≫ (α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv =
        (α_ r' fst f).hom ≫ r' ◁ comm.hom ≫ (α_ r' snd π).inv ≫ μB.hom ▷ π := by
    rw [hμA, hμB]
    calc (hr1'.hom ≫ eL1.inv) ▷ f ≫ (α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv
        = hr1'.hom ▷ f ≫ eL1.inv ▷ f ≫
            ((α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv) := by
          simp only [comp_whiskerRight, Category.assoc]
      _ = hr1'.hom ▷ f ≫ eL1.inv ▷ f ≫ (eL1.hom ▷ f ≫ θ.hom ≫ eL2.inv ▷ π) := by
          rw [hCellL]
      _ = hr1'.hom ▷ f ≫ (eL1.inv ≫ eL1.hom) ▷ f ≫ θ.hom ≫ eL2.inv ▷ π := by
          simp only [comp_whiskerRight, Category.assoc]
      _ = hr1'.hom ▷ f ≫ θ.hom ≫ eL2.inv ▷ π := by
          rw [eL1.inv_hom_id, id_whiskerRight, Category.id_comp]
      _ = (hr1'.hom ▷ f ≫ θ.hom) ≫ eL2.inv ▷ π := by
          simp only [Category.assoc]
      _ = ((α_ r' fst f).hom ≫ r' ◁ comm.hom ≫ (α_ r' snd π).inv ≫ hr2'.hom ▷ π) ≫
            eL2.inv ▷ π := by
          rw [hcell']
      _ = (α_ r' fst f).hom ≫ r' ◁ comm.hom ≫ (α_ r' snd π).inv ≫
            (hr2'.hom ≫ eL2.inv) ▷ π := by
          simp only [Category.assoc, ← comp_whiskerRight]
  obtain ⟨ν_hom, ⟨hνA, hνB⟩, _⟩ :=
    (twoFibreProduct_universal.{u, u + 1} f π U).2 r' L μA.hom μB.hom hμ
  have hμ_inv :
      μA.inv ▷ f ≫ (α_ r' fst f).hom ≫ r' ◁ comm.hom ≫ (α_ r' snd π).inv =
        (α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv ≫ μB.inv ▷ π := by
    have h1 :
        (μA.hom ▷ f) ≫ ((α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv) ≫
            (μB.inv ▷ π) =
          (α_ r' fst f).hom ≫ r' ◁ comm.hom ≫ (α_ r' snd π).inv := by
      calc (μA.hom ▷ f) ≫ ((α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv) ≫
              (μB.inv ▷ π)
          = ((μA.hom ▷ f) ≫ (α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv) ≫
              (μB.inv ▷ π) := by simp only [Category.assoc]
        _ = ((α_ r' fst f).hom ≫ r' ◁ comm.hom ≫ (α_ r' snd π).inv ≫ μB.hom ▷ π) ≫
              (μB.inv ▷ π) := by rw [hμ]
        _ = (α_ r' fst f).hom ≫ r' ◁ comm.hom ≫ (α_ r' snd π).inv ≫
              (μB.hom ≫ μB.inv) ▷ π := by
            simp only [Category.assoc, ← comp_whiskerRight]
        _ = (α_ r' fst f).hom ≫ r' ◁ comm.hom ≫ (α_ r' snd π).inv := by
            rw [μB.hom_inv_id, id_whiskerRight, Category.comp_id]
    calc μA.inv ▷ f ≫ (α_ r' fst f).hom ≫ r' ◁ comm.hom ≫ (α_ r' snd π).inv
        = μA.inv ▷ f ≫ (μA.hom ▷ f) ≫
            ((α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv) ≫ (μB.inv ▷ π) := by
          rw [h1]
      _ = (μA.inv ≫ μA.hom) ▷ f ≫
            ((α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv) ≫ μB.inv ▷ π := by
          simp only [comp_whiskerRight, Category.assoc]
      _ = (α_ L fst f).hom ≫ L ◁ comm.hom ≫ (α_ L snd π).inv ≫ μB.inv ▷ π := by
          rw [μA.inv_hom_id, id_whiskerRight, Category.id_comp]
          simp only [Category.assoc]
  obtain ⟨ν_inv, ⟨hνiA, hνiB⟩, _⟩ :=
    (twoFibreProduct_universal.{u, u + 1} f π U).2 L r' μA.inv μB.inv hμ_inv
  have h_hom_inv : ν_hom ≫ ν_inv = 𝟙 r' := by
    have hid : ∃! τ : r' ⟶ r',
        τ ▷ fst = 𝟙 (r' ≫ fst) ∧ τ ▷ snd = 𝟙 (r' ≫ snd) :=
      (twoFibreProduct_universal.{u, u + 1} f π U).2 r' r'
        (𝟙 (r' ≫ fst)) (𝟙 (r' ≫ snd)) (by
          rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id])
    exact hid.unique
      ⟨by rw [comp_whiskerRight, hνA, hνiA, Iso.hom_inv_id],
       by rw [comp_whiskerRight, hνB, hνiB, Iso.hom_inv_id]⟩
      ⟨id_whiskerRight _ _, id_whiskerRight _ _⟩
  have h_inv_hom : ν_inv ≫ ν_hom = 𝟙 L := by
    have hid : ∃! τ : L ⟶ L,
        τ ▷ fst = 𝟙 (L ≫ fst) ∧ τ ▷ snd = 𝟙 (L ≫ snd) :=
      (twoFibreProduct_universal.{u, u + 1} f π U).2 L L
        (𝟙 (L ≫ fst)) (𝟙 (L ≫ snd)) (by
          rw [id_whiskerRight, id_whiskerRight, Category.id_comp, Category.comp_id])
    exact hid.unique
      ⟨by rw [comp_whiskerRight, hνiA, hνA, Iso.inv_hom_id],
       by rw [comp_whiskerRight, hνiB, hνB, Iso.inv_hom_id]⟩
      ⟨id_whiskerRight _ _, id_whiskerRight _ _⟩
  exact ⟨⟨ν_hom, ν_inv, h_hom_inv, h_inv_hom⟩⟩

/-- Transport of a representable étale lift along algebraic-space model
equivalences of its source and of the right factor. Let `r0` be the lift of
`a` and `c` over `eR` into `X ×_S V0`, and let `θ` be a cell over the
transported maps whose components are those of `eR`, the unit of `E` and `hd`.
Then some representable étale map into `X ×_S Vm` has projection
isomorphisms whose comparison cell is `θ`. -/
private theorem twoFibreProduct_modelTransport_reprEtale
    {X S V0 Vm U0 Um : SchPseudofunctor.{u}} (f : X ⟶ S) (p : V0 ⟶ S)
    (E : Bicategory.Equivalence V0 Vm) (Es : Bicategory.Equivalence U0 Um)
    (a : U0 ⟶ X) (c : U0 ⟶ V0) (eR : a ≫ f ≅ c ≫ p) (d : Um ⟶ Vm)
    (hd : (Es.inv ≫ c) ≫ E.hom ≅ d) (θ : (Es.inv ≫ a) ≫ f ≅ d ≫ (E.inv ≫ p))
    (H : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (k : Um.obj W),
      (θ.hom.as.app W).toNatTrans.app k =
        (eR.hom.as.app W).toNatTrans.app ((Es.inv.app W).toFunctor.obj k) ≫
          (p.app W).toFunctor.map ((E.unit.hom.as.app W).toNatTrans.app
            ((c.app W).toFunctor.obj ((Es.inv.app W).toFunctor.obj k))) ≫
          (p.app W).toFunctor.map ((E.inv.app W).toFunctor.map
            ((hd.hom.as.app W).toNatTrans.app k)))
    (hr0 : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f p a c eR))
    (hDom : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f p))
    (hCod : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (E.inv ≫ p))) :
    ∃ (T : Um ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f (E.inv ≫ p))
      (μA : T ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (E.inv ≫ p) ≅ Es.inv ≫ a)
      (μB : T ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (E.inv ≫ p) ≅ d),
      IsRepresentableWith (HoldsViaSome @Etale) T ∧
      μA.hom ▷ f ≫ θ.hom =
        (α_ T (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (E.inv ≫ p)) f).hom ≫
          T ◁ (twoFibreProductComm.{u, u + 1} f (E.inv ≫ p)).hom ≫
          (α_ T (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (E.inv ≫ p))
            (E.inv ≫ p)).inv ≫
          μB.hom ▷ (E.inv ≫ p) := by
  let π := E.inv ≫ p
  let r0 := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f p a c eR
  let eEt : p ≅ E.hom ≫ π :=
    ((Bicategory.associator E.hom E.inv p).symm ≪≫
      Bicategory.whiskerRightIso E.unit.symm p ≪≫ Bicategory.leftUnitor p).symm
  let sqΦ := TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u + 1, u, u, u + 1} (β := π)
    (β' := p) f E.hom eEt
  let Φ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f π
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f p)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f p ≫ E.hom) sqΦ
  let T := (Es.inv ≫ r0) ≫ Φ
  have hΦ : IsRepresentableWith (HoldsViaSome @Etale) Φ := by
    haveI hΦapp : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ, ((Φ.app W).toFunctor).IsEquivalence := by
      intro W
      haveI := E.isEquivalence_hom_app W
      let Ecat : (p.app W).toFunctor ≅ (E.hom.app W).toFunctor ⋙ (π.app W).toFunctor :=
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eEt W)
      let J := CategoryTheory.Limits.CategoricalPullback.mapRight (f.app W).toFunctor
        (E.hom.app W).toFunctor Ecat
      let T : CategoryTheory.Limits.CategoricalPullback (f.app W).toFunctor (p.app W).toFunctor ⥤
          CategoryTheory.Limits.CategoricalPullback (f.app W).toFunctor (π.app W).toFunctor :=
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f π
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f p)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f p ≫ E.hom)
          (TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u + 1, u, u, u + 1} (β := π) (β' := p) f E.hom eEt)).app
            W).toFunctor
      let rightObj (x : CategoryTheory.Limits.CategoricalPullback (f.app W).toFunctor
          (p.app W).toFunctor) :
          CategoryTheory.Limits.CategoricalPullback (f.app W).toFunctor (π.app W).toFunctor :=
        ⟨x.fst, (E.hom.app W).toFunctor.obj x.snd, x.iso ≪≫ Ecat.app x.snd⟩
      have hObj (x : CategoryTheory.Limits.CategoricalPullback (f.app W).toFunctor
          (p.app W).toFunctor) : J.obj x = rightObj x :=
        CategoryTheory.Limits.CategoricalPullback.mapRight_obj _ _ _ x
      let objIso (x : CategoryTheory.Limits.CategoricalPullback (f.app W).toFunctor
          (p.app W).toFunctor) : rightObj x ≅ T.obj x :=
        CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          change (f.app W).toFunctor.map (𝟙 x.fst) ≫
              ((TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u + 1, u, u, u + 1} (β := π) (β' := p) f E.hom
                eEt).hom.as.app W).toNatTrans.app x =
            (x.iso.hom ≫ (Ecat.app x.snd).hom) ≫
              (π.app W).toFunctor.map (𝟙 ((E.hom.app W).toFunctor.obj x.snd))
          have he : (Ecat.app x.snd).hom = (eEt.hom.as.app W).toNatTrans.app x.snd :=
            congrArg (fun m ↦ m.toNatTrans.app x.snd) (Pseudofunctor.StrongTrans.isoApp_hom eEt W)
          erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id,
            TauCeti.Stack.twoFiberProduct.mapRightSquareIso_hom_app, he]
          rfl)
      have hJT : J ≅ T := by
        refine NatIso.ofComponents (fun x ↦ eqToIso (hObj x) ≪≫ objIso x) ?_
        intro x y g
        apply (Iso.cancel_iso_hom_left (eqToIso (hObj x).symm) _ _).mp
        simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
        rw [← Category.assoc (eqToHom (hObj x).symm) (eqToHom (hObj x)),
          eqToHom_trans, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (J.map g) (eqToHom (hObj y)), ← Category.assoc]
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · rw [CategoryTheory.Limits.CategoricalPullback.comp_fst,
            CategoryTheory.Limits.CategoricalPullback.mapRight_map_fst,
            CategoryTheory.Limits.CategoricalPullback.comp_fst]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        · rw [CategoryTheory.Limits.CategoricalPullback.comp_snd,
            CategoryTheory.Limits.CategoricalPullback.mapRight_map_snd,
            CategoryTheory.Limits.CategoricalPullback.comp_snd]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
      exact (Functor.isEquivalence_iff_of_iso hJT).1
        (CategoryTheory.Limits.CategoricalPullback.isEquivalence_mapRight (f.app W).toFunctor
          (E.hom.app W).toFunctor Ecat)
    have h := equivalenceHom_reprEtale Φ.equivalenceOfIsEquivalence hDom hCod
    rwa [CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
  have hT : IsRepresentableWith (HoldsViaSome @Etale) T :=
    compositionRepresentableEtale _ _ (IsRepresentableWith.comp_equivalence Es.symm hr0) hΦ
  let μA : T ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π ≅ Es.inv ≫ a :=
    α_ (Es.inv ≫ r0) Φ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π) ≪≫
      Bicategory.whiskerLeftIso (Es.inv ≫ r0)
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f π
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f p)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f p ≫ E.hom) sqΦ) ≪≫
      (α_ Es.inv r0 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f p)) ≪≫
      Bicategory.whiskerLeftIso Es.inv
        (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f p a c eR)
  let μB : T ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π ≅ d :=
    α_ (Es.inv ≫ r0) Φ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π) ≪≫
      Bicategory.whiskerLeftIso (Es.inv ≫ r0)
        (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f π
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f p)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f p ≫ E.hom) sqΦ) ≪≫
      (α_ (Es.inv ≫ r0) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f p) E.hom).symm ≪≫
      Bicategory.whiskerRightIso
        ((α_ Es.inv r0 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f p)) ≪≫
          Bicategory.whiskerLeftIso Es.inv
            (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f p a c eR)) E.hom ≪≫
      hd
  refine ⟨T, μA, μB, hT, ?_⟩
  have hcompapp : ∀ {F G : SchPseudofunctor.{u}} {f g h : F ⟶ G} (η : f ⟶ g) (μ : g ⟶ h)
      (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : F.obj W),
      ((η ≫ μ).as.app W).toNatTrans.app y =
        ((η.as.app W).toNatTrans.app y) ≫ ((μ.as.app W).toNatTrans.app y) := by
    intro F G f g h η μ W y
    rfl
  have hWRm : ∀ {F G Y : SchPseudofunctor.{u}} {f g : F ⟶ G} (η : f ⟶ g) (φ : G ⟶ Y)
      (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : F.obj W),
      (((η ▷ φ).as.app W).toNatTrans.app y) =
        ((φ.app W).toFunctor.map ((η.as.app W).toNatTrans.app y)) := by
    intro F G Y f g η φ W y
    rfl
  have hWLm : ∀ {F G Y : SchPseudofunctor.{u}} {f g : G ⟶ Y} (φ : F ⟶ G) (η : f ⟶ g)
      (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : F.obj W),
      (((φ ◁ η).as.app W).toNatTrans.app y) =
        ((η.as.app W).toNatTrans.app ((φ.app W).toFunctor.obj y)) := by
    intro F G Y f g φ η W y
    rfl
  have hAssocComp : ∀ {F G H I : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ I)
      (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : F.obj W),
      ((((Bicategory.associator f g h).hom).as.app W).toNatTrans.app y) = 𝟙 _ := by
    intro F G H I f g h W y
    rfl
  have hAssocInvComp : ∀ {F G H I : SchPseudofunctor.{u}} (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ I)
      (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : F.obj W),
      ((((Bicategory.associator f g h).inv).as.app W).toNatTrans.app y) = 𝟙 _ := by
    intro F G H I f g h W y
    rfl
  have hLeftUnitorInvComp : ∀ {F G : SchPseudofunctor.{u}} (f : F ⟶ G)
      (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : F.obj W),
      ((((Bicategory.leftUnitor f).inv).as.app W).toNatTrans.app y) = 𝟙 _ := by
    intro F G f W y
    rfl
  have hliftCompFst_app : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (c₁ : K ⟶ F) (d : K ⟶ G) (e : c₁ ≫ α ≅ d ≫ β) (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (k : K.obj W),
      ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} α β c₁ d e).hom.as.app
        W).toNatTrans.app k = 𝟙 _ := by
    intro F G H K α β c₁ d e W k
    rfl
  have hliftCompSnd_app : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (c₁ : K ⟶ F) (d : K ⟶ G) (e : c₁ ≫ α ≅ d ≫ β) (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (k : K.obj W),
      ((TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} α β c₁ d e).hom.as.app
        W).toNatTrans.app k = 𝟙 _ := by
    intro F G H K α β c₁ d e W k
    rfl
  have hliftCompFst_inv_app : ∀ {F G H K : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H)
      (c₁ : K ⟶ F) (d : K ⟶ G) (e : c₁ ≫ α ≅ d ≫ β) (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (k : K.obj W),
      ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} α β c₁ d e).inv.as.app
        W).toNatTrans.app k = 𝟙 _ := by
    intro F G H K α β c₁ d e W k
    rfl
  ext W k
  have hμA : (μA.hom.as.app W).toNatTrans.app k = 𝟙 _ := by
    set_option backward.isDefEq.respectTransparency false in
    simp only [μA, Iso.trans_hom, hcompapp, Bicategory.whiskerLeftIso_hom, hWLm, hAssocComp,
      hliftCompFst_app, Category.id_comp]
    repeat (first | erw [CategoryTheory.Functor.map_id] | erw [Category.id_comp])
    rfl
  have hμB : (μB.hom.as.app W).toNatTrans.app k = (hd.hom.as.app W).toNatTrans.app k := by
    set_option backward.isDefEq.respectTransparency false in
    simp only [μB, Iso.trans_hom, Iso.symm_hom, hcompapp, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, hWLm, hWRm, hAssocComp, hAssocInvComp,
      hliftCompSnd_app, Category.id_comp]
    repeat (first | erw [CategoryTheory.Functor.map_id] | erw [Category.id_comp])
  have hTiso : ((twoFibreProductComm.{u, u + 1} f (E.inv ≫ p)).hom.as.app W).toNatTrans.app
        ((T.app W).toFunctor.obj k) =
      (eR.hom.as.app W).toNatTrans.app ((Es.inv.app W).toFunctor.obj k) ≫
        (p.app W).toFunctor.map ((E.unit.hom.as.app W).toNatTrans.app
          ((c.app W).toFunctor.obj ((Es.inv.app W).toFunctor.obj k))) := by
    set_option backward.isDefEq.respectTransparency false in
    simp only [twoFibreProductComm, TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    change (sqΦ.hom.as.app W).toNatTrans.app
          ((r0.app W).toFunctor.obj ((Es.inv.app W).toFunctor.obj k)) = _
    set_option backward.isDefEq.respectTransparency false in
    simp only [sqΦ, TauCeti.Stack.twoFiberProduct.mapRightSquareIso_hom_app]
    set_option backward.isDefEq.respectTransparency false in
    simp only [eEt, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerRightIso_inv,
      hcompapp, hLeftUnitorInvComp, hWRm, hAssocComp, Category.id_comp, Category.comp_id]
    rfl
  set_option backward.isDefEq.respectTransparency false in
  simp only [hcompapp, hWRm, hWLm, hAssocComp, hAssocInvComp, hμA, hμB, hTiso, H]
  repeat (first | erw [CategoryTheory.Functor.map_id] | erw [Category.id_comp])
  simp only [Category.assoc]
  rfl

/-- Components of the inverse canonical augmentation cell. Let `c` be a map
of Čech levels with a cell `eR` from the source augmentation followed by `f` to
`c` followed by the target augmentation, such that each point of `c` is
isomorphic to the explicit square point through an isomorphism whose first
projection is the inverse component of `eR`. Let `hd` identify the transport of
`c` along the model equivalences with the presentation map. Then the component of
the inverse canonical augmentation cell at a model point is the component of `eR`,
followed by the unit of the target model equivalence and the image of `hd`. -/
private theorem relativeCechSquareSourceAugmentationCell_inv_app
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ)
    (c : (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map).obj ⟨n⟩ ⟶
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S.toSchPseudofunctor) A.base.map).obj ⟨n⟩)
    (eR : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 X.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) X.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.source.map) ≫ f ≅
        c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map))
    (hd : ((relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source n).1.2.inv ≫ c) ≫
        (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n).1.2.hom ≅
      HodgeAtoms.Stack.ofPresheafHom
        ((relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm).app n).hom)
    (hδ : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1))
        (𝟙 X.toSchPseudofunctor) A.source.map).obj W),
      ∃ δ : (c.app W).toFunctor.obj x ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1}
          (f := 𝟙 S.toSchPseudofunctor) (f' := 𝟙 X.toSchPseudofunctor)
          (h := f) (h' := f) (t := A.base.map) (t' := A.source.map)
          (b := HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap))
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.chartComm (Fin (n.unop.len + 1)) W x,
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)).app W).toFunctor.map δ.hom ≫
            eqToHom (congrArg ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)).app W).toFunctor.obj
              (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1}
                ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
                A.chartComm (Fin (n.unop.len + 1)) W x)) =
          (eR.inv.as.app W).toNatTrans.app x)
    (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (k : (Pseudofunctor.ofPresheaf.{u + 1}
      (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source n).1.1.obj).obj W) :
    ((relativeCechSquareSourceAugmentationCell hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm n).inv.as.app W).toNatTrans.app k =
      (eR.hom.as.app W).toNatTrans.app (((relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source n).1.2.inv.app W).toFunctor.obj k) ≫
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)).app W).toFunctor.map
          (((relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n).1.2.unit.hom.as.app W).toNatTrans.app
            ((c.app W).toFunctor.obj (((relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source n).1.2.inv.app W).toFunctor.obj k))) ≫
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)).app W).toFunctor.map
          (((relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n).1.2.inv.app W).toFunctor.map ((hd.hom.as.app W).toNatTrans.app k)) := by
  let Es := (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source n).1.2
  let Et := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n).1.2
  let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)
  let cell := relativeCechSquareSourceAugmentationCell hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm n
  let z := (Es.inv.app W).toFunctor.obj k
  obtain ⟨δ, hδz⟩ := hδ W z
  let hdk := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hd W)).app k
  let uk := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp Et.unit W)).app
    ((c.app W).toFunctor.obj z)
  let κ := ((Et.inv.app W).toFunctor.mapIso hdk).symm ≪≫ uk.symm ≪≫ δ ≪≫
    eqToIso (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1}
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
      A.chartComm (Fin (n.unop.len + 1)) W z)
  have hcell := relativeCechSquareSourceAugmentationCell_app (hS := hS) (hS' := hX)
    (f := 𝟙 S.toSchPseudofunctor) (f' := 𝟙 X.toSchPseudofunctor)
    (hf := stackIdentity_isRepresentable S) (hf' := stackIdentity_isRepresentable X)
    (h := f) (h' := f) (comm := ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm))
    (a := A.base) (a' := A.source) (b := A.chartMap) (e := A.chartComm) (n := n) (W := W.as)
    k.down.as κ
  have hinv : (cell.hom.as.app W).toNatTrans.app k ≫ (cell.inv.as.app W).toNatTrans.app k =
      𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app k) cell.hom_inv_id
  have heR : (eR.inv.as.app W).toNatTrans.app z ≫ (eR.hom.as.app W).toNatTrans.app z = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app z) eR.inv_hom_id
  have hu : (Et.unit.inv.as.app W).toNatTrans.app ((c.app W).toFunctor.obj z) ≫
      (Et.unit.hom.as.app W).toNatTrans.app ((c.app W).toFunctor.obj z) = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app ((c.app W).toFunctor.obj z))
      Et.unit.inv_hom_id
  have hh : (hd.inv.as.app W).toNatTrans.app k ≫ (hd.hom.as.app W).toNatTrans.app k = 𝟙 _ :=
    congrArg (fun m => (m.as.app W).toNatTrans.app k) hd.inv_hom_id
  let ci := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell W)).app k
  have hci : (cell.inv.as.app W).toNatTrans.app k = ci.inv :=
    (congrArg (fun m => m.toNatTrans.app k) (Pseudofunctor.StrongTrans.isoApp_inv cell W)).symm
  have hcih : ci.hom = (cell.hom.as.app W).toNatTrans.app k :=
    congrArg (fun m => m.toNatTrans.app k) (Pseudofunctor.StrongTrans.isoApp_hom cell W)
  change (cell.inv.as.app W).toNatTrans.app k = _
  rw [hci]
  apply Iso.inv_ext
  rw [hcih]
  erw [hcell]
  set_option backward.isDefEq.respectTransparency false in
  simp only [κ, hdk, uk, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_inv,
    eqToIso.hom, Iso.app_inv, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv,
    CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc]
  erw [reassoc_of% hδz, reassoc_of% heR]
  set_option backward.isDefEq.respectTransparency false in
  simp only [← CategoryTheory.Functor.map_comp]
  erw [reassoc_of% hu, ← CategoryTheory.Functor.map_comp, hh, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- A map from a source Čech level to the 2-fibre product of the stack map
with the target Čech level whose projection isomorphisms carry its
comparison 2-cell to the inverse canonical augmentation cell is representable
étale. The comparison-cell agreement (`hcell`) is essential: compatibility
with the two projections separately does not imply étaleness. -/
@[blueprint "cech_source_map_repr_etale_canonical"]
theorem relativeDmCotangentPresentation_cechSourceMap_reprEtale
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ)
    (r : (ofAlgSpace ((strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun m => (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source m).1.1)
        (fun m => (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source m).1.2)).obj n)).toSchPseudofunctor ⟶
      (twoFibreProductStack f
        (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n)).toSchPseudofunctor)
    (hr1 : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
        (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n) ≅
      relativeCechSourceAugmentation hX (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) A.source n)
    (hr2 : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
        (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n) ≅
      HodgeAtoms.Stack.ofPresheafHom
        ((relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm).app n).hom)
    (hcell : hr1.hom ▷ f ≫
        (relativeCechSquareSourceAugmentationCell hS hX (𝟙 S.toSchPseudofunctor)
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
          (stackIdentity_isRepresentable X) f f
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.base A.source A.chartMap A.chartComm n).symm.hom =
      (α_ r (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
          (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
            (stackIdentity_isRepresentable S) A.base n)) f).hom ≫
        r ◁ (twoFibreProductComm f
          (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
            (stackIdentity_isRepresentable S) A.base n)).hom ≫
        (α_ r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
            (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
              (stackIdentity_isRepresentable S) A.base n))
          (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
            (stackIdentity_isRepresentable S) A.base n)).inv ≫
        hr2.hom ▷ (relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n)) :
    IsRepresentableWith (HoldsViaSome @Etale) r := by
  obtain ⟨ν⟩ := cechSourceMap_reprIso_twoFibreProductLift hX hS A n r hr1 hr2 hcell
  apply isRepresentableWith_of_iso ν.symm
  let π := relativeCechSourceAugmentation hS (𝟙 S.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) A.base n
  let ε := relativeCechSourceAugmentation hX (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) A.source n
  let dhom : (ofAlgSpace ((strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun m => (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source m).1.1)
        (fun m => (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source m).1.2)).obj n)).toSchPseudofunctor ⟶
      (ofAlgSpace ((strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S.toSchPseudofunctor) A.base.map)
        (fun m => (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base m).1.1)
        (fun m => (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base m).1.2)).obj n)).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom
      ((relativeCechSquareSourceMap hS hX (𝟙 S.toSchPseudofunctor)
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
        (stackIdentity_isRepresentable X) f f
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
        A.base A.source A.chartMap A.chartComm).app n).hom
  let θ : ε ≫ f ≅ dhom ≫ π :=
    (relativeCechSquareSourceAugmentationCell hS hX (𝟙 S.toSchPseudofunctor)
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
      (stackIdentity_isRepresentable X) f f
      ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
      A.base A.source A.chartMap A.chartComm n).symm
  -- Explicit diagram-level cone and lift, as in `cechLevel_sourceMap_repEtale`.
  let I : Type := Fin (n.unop.len + 1)
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let δX := relativeCechPowerDiagonal I X.toSchPseudofunctor
  let δS := relativeCechPowerDiagonal I S.toSchPseudofunctor
  let tX := relativeCechPowerHom I A.source.map
  let tS := relativeCechPowerHom I A.base.map
  let chart := HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)
  let tChart := relativeCechPowerHom I chart
  let fstU := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (idX ≫ δX) tX
  let sndU := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (idX ≫ δX) tX
  let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (idS ≫ δS) tS
  let sndV := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (idS ≫ δS) tS
  let legF := fstU ≫ f
  let legC := sndU ≫ tChart
  let powF := relativeCechPowerHom I f
  let diagF : f ≫ δS ≅ δX ≫ powF := by
    set_option backward.isDefEq.respectTransparency false in
    exact Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
      intro W V r
      ext x
      funext i
      dsimp [δX, δS, powF, relativeCechPowerDiagonal, relativeCechPowerHom, catPower]
      simp)
  let cellPow : tX ≫ powF ≅ tChart ≫ tS :=
    relativeCechPowerMapIso I A.chartComm.symm
  let Φ4 : f ≫ (idS ≫ δS) ≅ (idX ≫ δX) ≫ powF :=
    (Bicategory.associator (B := SchPseudofunctor.{u}) f idS δS).symm ≪≫
      Bicategory.whiskerRightIso
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f) δS ≪≫
      diagF ≪≫
      Bicategory.whiskerRightIso
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) δX).symm powF
  let eCone4 : legF ≫ (idS ≫ δS) ≅ legC ≫ tS :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso fstU Φ4 ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} (idX ≫ δX) tX) powF ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso sndU cellPow ≪≫
      (Bicategory.associator _ _ _).symm
  let c0 := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (idS ≫ δS) tS legF legC eCone4
  let eR : fstU ≫ f ≅ c0 ≫ fstV :=
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (idS ≫ δS) tS legF legC eCone4).symm
  let r0 := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f fstV fstU c0 eR
  let Es := (relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) A.source n).1.2
  let Et := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) A.base n).1.2
  have hc1 : c0 ≫ fstV ≅ fstU ≫ f :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (idS ≫ δS) tS legF legC eCone4
  have hc2 : c0 ≫ sndV ≅ sndU ≫ tChart :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (idS ≫ δS) tS legF legC eCone4
  have hδ : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1))
        (𝟙 X.toSchPseudofunctor) A.source.map).obj W),
      ∃ δ : (c0.app W).toFunctor.obj x ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1}
          (f := 𝟙 S.toSchPseudofunctor) (f' := 𝟙 X.toSchPseudofunctor)
          (h := f) (h' := f) (t := A.base.map) (t' := A.source.map)
          (b := HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap))
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.chartComm (Fin (n.unop.len + 1)) W x,
        (fstV.app W).toFunctor.map δ.hom ≫
            eqToHom (congrArg (fstV.app W).toFunctor.obj
              (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1}
                ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
                  (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
                A.chartComm (Fin (n.unop.len + 1)) W x)) =
          (eR.inv.as.app W).toNatTrans.app x := by
    intro W x
    refine ⟨?δ0 ≪≫
      eqToIso (relativeCechSquarePoint_eq.{u + 1, u, u, u + 1}
        ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
        A.chartComm (Fin (n.unop.len + 1)) W x).symm, ?_⟩
    case δ0 =>
      refine CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
      set_option backward.isDefEq.respectTransparency false in
      funext i <;>
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] <;>
      dsimp [c0, TauCeti.Stack.twoFiberProduct.lift, TauCeti.Stack.twoFiberProduct.liftApp,
        TauCeti.Stack.twoFiberProduct.liftIso] <;>
      simp [eCone4, legF, legC, Φ4, diagF, cellPow,
        twoFibreProductComm, whiskerLeftIso, whiskerRightIso]
      set_option backward.isDefEq.respectTransparency false in
      change 𝟙 ((f.app W).toFunctor.obj x.fst) ≫
          (f.app W).toFunctor.map (x.iso.hom i) ≫
            (A.chartComm.inv.as.app W).toNatTrans.app (x.snd i) =
        (((δS.app W).toFunctor.map (𝟙 ((f.app W).toFunctor.obj x.fst)) ≫
            (powF.app W).toFunctor.map x.iso.hom ≫
              ((relativeCechPowerMapIso I A.chartComm.symm).hom.as.app W).toNatTrans.app x.snd) i)
      set_option backward.isDefEq.respectTransparency false in
      change 𝟙 ((f.app W).toFunctor.obj x.fst) ≫
          (f.app W).toFunctor.map (x.iso.hom i) ≫
            (A.chartComm.inv.as.app W).toNatTrans.app (x.snd i) =
        (((δS.app W).toFunctor.map (𝟙 ((f.app W).toFunctor.obj x.fst))) i) ≫
          (((powF.app W).toFunctor.map x.iso.hom) i) ≫
            ((((relativeCechPowerMapIso I A.chartComm.symm).hom.as.app W).toNatTrans.app x.snd) i)
      set_option backward.isDefEq.respectTransparency false in
      rw [relativeCechPowerMapIso_hom_app I A.chartComm.symm W x.snd i]
      set_option backward.isDefEq.respectTransparency false in
      simp only [Iso.symm_hom, CategoryTheory.Functor.map_id, Category.id_comp]
      set_option backward.isDefEq.respectTransparency false in
      change (f.app W).toFunctor.map (x.iso.hom i) ≫
          (A.chartComm.inv.as.app W).toNatTrans.app (x.snd i) =
        𝟙 ((f.app W).toFunctor.obj x.fst) ≫
          (f.app W).toFunctor.map (x.iso.hom i) ≫
            (A.chartComm.inv.as.app W).toNatTrans.app (x.snd i)
      set_option backward.isDefEq.respectTransparency false in
      simp only [Category.id_comp]
    · set_option backward.isDefEq.respectTransparency false in
      simp only [Iso.trans_hom, eqToIso.hom, CategoryTheory.Functor.map_comp, eqToHom_map,
        Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, eR, Iso.symm_inv]
      rfl
  have hpoints : ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1))
        (𝟙 X.toSchPseudofunctor) A.source.map).obj W),
      Nonempty ((c0.app W).toFunctor.obj x ≅
        relativeCechSquarePoint.{u + 1, u, u, u + 1}
          (f := 𝟙 S.toSchPseudofunctor) (f' := 𝟙 X.toSchPseudofunctor)
          (h := f) (h' := f) (t := A.base.map) (t' := A.source.map)
          (b := HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap))
          ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
            (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
          A.chartComm (Fin (n.unop.len + 1)) W x) :=
    fun W x => ⟨(hδ W x).choose⟩
  obtain ⟨hd⟩ := cechLevel_chartMap_eq_model hX hS A n c0 hc1 hc2 hpoints
  have hr0et : IsRepresentableWith (HoldsViaSome @Etale) r0 := by
    obtain ⟨_rChart, _exChart, _esChart, _hCell, _hEtChart, _hSurj⟩ := A.etaleCover
    have hXg : IsGroupoidValued X.toSchPseudofunctor := by
      intro T
      infer_instance
    have hSg : IsGroupoidValued S.toSchPseudofunctor := by
      intro T
      infer_instance
    have hVg : IsGroupoidValued (schemeStack A.base.U).toSchPseudofunctor := by
      intro T
      infer_instance
    have hPowG : ∀ {F : SchPseudofunctor.{u}}, IsGroupoidValued F →
        IsGroupoidValued (F.comp (catPower I)) := by
      intro F hF T
      haveI := hF T
      refine ⟨fun {x y} f => ⟨fun i => inv (f i), ?_, ?_⟩⟩
      · funext i
        set_option backward.isDefEq.respectTransparency false in
        change f i ≫ inv (f i) = 𝟙 (x i)
        simp only [CategoryTheory.IsIso.hom_inv_id]
      · funext i
        set_option backward.isDefEq.respectTransparency false in
        change inv (f i) ≫ f i = 𝟙 (y i)
        simp only [CategoryTheory.IsIso.inv_hom_id]
    have hPg : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f A.base.map) := by
      intro T
      haveI := hXg T
      haveI := hVg T
      infer_instance
    have hDom : IsGroupoidValued
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f A.base.map).comp (catPower I)) :=
      hPowG hPg
    have hPowX : IsGroupoidValued (X.toSchPseudofunctor.comp (catPower I)) := hPowG hXg
    have hPowV : IsGroupoidValued
        ((schemeStack A.base.U).toSchPseudofunctor.comp (catPower I)) := hPowG hVg
    have hCod : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} powF tS) := by
      intro T
      haveI := hPowX T
      haveI := hPowV T
      infer_instance
    haveI hψapp : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ,
        (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} powF tS
            (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map))
            (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map))
            (relativeCechPowerMapIso I
              (twoFibreProductComm.{u, u + 1} f A.base.map))).app W).toFunctor).IsEquivalence :=
      cechLevel_powerComparison_isEquivalence f A.base.map I
    have hψrep : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} powF tS
          (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map))
          (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map))
          (relativeCechPowerMapIso I
            (twoFibreProductComm.{u, u + 1} f A.base.map))) := by
      have h := equivalenceHom_reprEtale
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} powF tS
          (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map))
          (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map))
          (relativeCechPowerMapIso I
            (twoFibreProductComm.{u, u + 1} f A.base.map))).equivalenceOfIsEquivalence
        hDom hCod
      rwa [CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
    haveI : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ,
        (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} powF tS).app W).toFunctor).IsEquivalence := by
      intro W
      rw [TauCeti.Stack.twoFiberProduct.swap_app_toFunctor]
      exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_swap _ _
    have hswaprep : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} powF tS) := by
      have hCod2 : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} tS powF) := by
        intro T
        haveI := hPowV T
        haveI := hPowX T
        infer_instance
      have h := equivalenceHom_reprEtale
        (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} powF tS).equivalenceOfIsEquivalence
        hCod hCod2
      rwa [CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
    have hpowchart : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} tS powF tChart tX
          (relativeCechPowerMapIso I A.chartComm.symm).symm) :=
      cechLevel_poweredChartLift_repEtale A.chartComm.symm _rChart _exChart _esChart _hCell _hEtChart I
        hψrep hswaprep
    have hbc : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ((idX ≫ δX) ≫ powF) tS fstU (sndU ≫ tChart)
          ((Bicategory.associator _ _ _).symm ≪≫
            Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} (idX ≫ δX) tX) powF ≪≫
            Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso sndU cellPow ≪≫
            (Bicategory.associator _ _ _).symm)) := by
      exact cechLevel_baseChangeLift_repEtale cellPow (idX ≫ δX) hpowchart hPowX hXg hPowV
    exact cechLevel_flattenNestedLift_repEtale Φ4 cellPow hbc hXg hSg hPowV
  have hSg' : IsGroupoidValued S.toSchPseudofunctor := fun T => by infer_instance
  have hPowS : IsGroupoidValued (S.toSchPseudofunctor.comp (catPower I)) := by
    intro T
    haveI := hSg' T
    refine ⟨fun {x y} φ => ⟨fun i => inv (φ i), ?_, ?_⟩⟩
    · funext i
      set_option backward.isDefEq.respectTransparency false in
      change φ i ≫ inv (φ i) = 𝟙 (x i)
      simp only [CategoryTheory.IsIso.hom_inv_id]
    · funext i
      set_option backward.isDefEq.respectTransparency false in
      change inv (φ i) ≫ φ i = 𝟙 (y i)
      simp only [CategoryTheory.IsIso.inv_hom_id]
  have hPowV' : IsGroupoidValued
      ((schemeStack A.base.U).toSchPseudofunctor.comp (catPower I)) := by
    intro T
    haveI hb : IsGroupoidValued (schemeStack A.base.U).toSchPseudofunctor :=
      fun T => by infer_instance
    haveI := hb T
    refine ⟨fun {x y} φ => ⟨fun i => inv (φ i), ?_, ?_⟩⟩
    · funext i
      set_option backward.isDefEq.respectTransparency false in
      change φ i ≫ inv (φ i) = 𝟙 (x i)
      simp only [CategoryTheory.IsIso.hom_inv_id]
    · funext i
      set_option backward.isDefEq.respectTransparency false in
      change inv (φ i) ≫ φ i = 𝟙 (y i)
      simp only [CategoryTheory.IsIso.inv_hom_id]
  have hDiagV : IsGroupoidValued
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (idS ≫ δS) tS) := by
    intro T
    haveI := hPowS T
    haveI := hPowV' T
    infer_instance
  have hDomΦ : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f fstV) := by
    intro T
    haveI hXg' : IsGroupoidValued X.toSchPseudofunctor := fun T => by infer_instance
    haveI := hXg' T
    haveI := hDiagV T
    infer_instance
  have hCodΦ : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f π) := by
    intro T
    haveI hXg' : IsGroupoidValued X.toSchPseudofunctor := fun T => by infer_instance
    haveI := hXg' T
    infer_instance
  have H := relativeCechSquareSourceAugmentationCell_inv_app hX hS A n c0 eR hd hδ
  obtain ⟨T, μA, μB, hT, hcellT⟩ := twoFibreProduct_modelTransport_reprEtale f fstV Et Es fstU c0
    eR dhom hd θ H hr0et hDomΦ hCodΦ
  obtain ⟨νTL⟩ := cechSourceMap_reprIso_twoFibreProductLift hX hS A n T μA μB hcellT
  exact isRepresentableWith_of_iso νTL hT

end HodgeAtoms.Stack
