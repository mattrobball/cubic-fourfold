module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.iso.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.is_closed
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.precomp_lift
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_pair
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.api
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.homCategory
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] stableMapObjectProperty_isClosed

/-- Precomposition by a fibrewise equivalence identifies the universal squares over
the base scheme, compatibly with evaluation. -/
theorem exists_universalSquare_precomp {B : Scheme.{0}} (Y : Over B) (n : ℕ)
    {M₁ M₂ : StackInGroupoids.{0}}
    (Φ₁ : M₁.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (Φ₂ : M₂.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (τ : StackInGroupoids.Hom M₂ M₁) (hτ : τ.IsFiberwiseEquiv)
    (eΦ : τ ≫ Φ₁ ≅ Φ₂)
    {p₀₁ p₀₂ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B}
    {mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n}
    {mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n}
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    {F₁ : (TauCeti.Stack.twoFiberProduct (Φ₁ ≫ sliceExtensionMap p₀₁)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))) ⟶
      (schemeStack Y.left).toSchPseudofunctor}
    {F₂ : (TauCeti.Stack.twoFiberProduct (Φ₂ ≫ sliceExtensionMap p₀₂)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))) ⟶
      (schemeStack Y.left).toSchPseudofunctor}
    (hF₁ : IsMixedStableMapTargetMap Y n Φ₁ p₀₁ mp₁ F₁)
    (hF₂ : IsMixedStableMapTargetMap Y n Φ₂ p₀₂ mp₂ F₂) :
    let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
    let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
    let pp₁ : StackInGroupoids.Hom M₁ BB.X := Φ₁ ≫ sliceExtensionMap p₀₁
    let pp₂ : StackInGroupoids.Hom M₂ BB.X := Φ₂ ≫ sliceExtensionMap p₀₂
    let qq : StackInGroupoids.Hom CC.X BB.X :=
      sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
    ∃ (θ : StackInGroupoids.Hom (twoFibreProductStack pp₂ qq) (twoFibreProductStack pp₁ qq))
      (i : StackInGroupoids.Hom BB.X BB.X) (iC : StackInGroupoids.Hom CC.X CC.X)
      (sq : TwoCartesianSquareAt (Y := (twoFibreProductStack pp₂ qq).toSchPseudofunctor)
          (TauCeti.Stack.twoFiberProduct.fst pp₁ qq) τ θ (TauCeti.Stack.twoFiberProduct.fst pp₂ qq))
      (c : Cell(M₂, BB.X; τ ≫ pp₁, pp₂ ≫ i)) (eC : Cell(CC.X, BB.X; iC ≫ qq, qq ≫ i))
      (eρ : Cell(twoFibreProductStack pp₂ qq, CC.X;
        θ ≫ TauCeti.Stack.twoFiberProduct.snd pp₁ qq,
        TauCeti.Stack.twoFiberProduct.snd pp₂ qq ≫ iC)),
      θ.IsFiberwiseEquiv ∧ i.IsFiberwiseEquiv ∧ iC.IsFiberwiseEquiv ∧
      (∀ T x,
        (pp₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
            (c.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.fst pp₂ qq).app T).toFunctor.obj x) ≫
            (i.app T).toFunctor.map (((twoFibreProductComm pp₂ qq).hom.as.app T).toNatTrans.app x) =
          ((twoFibreProductComm pp₁ qq).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
            (qq.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
            (eC.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.snd pp₂ qq).app T).toFunctor.obj x)) ∧
      Nonempty (Cell(BB.X, schemeStack B; i ≫ BB.toBase, BB.toBase)) ∧
      Nonempty (Cell(twoFibreProductStack pp₂ qq, schemeStack Y.left; θ ≫ F₁, F₂)) := by
  intro BB CC pp₁ pp₂ qq
  obtain ⟨ep, ⟨h₀⟩⟩ :=
    exists_cubeMap_precomp_lift Y n Φ₁ Φ₂ τ eΦ hBG hBS hCG hCS hF₁ hF₂
  obtain ⟨iC, i, E, D, ⟨ec⟩, ⟨ei⟩, ⟨eF⟩⟩ :=
    exists_cubeMap_of_pair pp₁ (Φ₂ ≫ sliceExtensionMap p₀₁) pp₂ qq τ _ _ ep F₁ F₂ h₀
  have hi : StackInGroupoids.Hom.IsFiberwiseEquiv (X := BB.X) (Y := BB.X) i :=
    isFiberwiseEquiv_of_iso (X := BB.X) (Y := BB.X) (g := 𝟙 BB.X.toSchPseudofunctor)
      ei (by
        rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
        intro T
        change (𝟭 (BB.X.toSchPseudofunctor.obj ⟨op T⟩)).IsEquivalence
        infer_instance)
  have hiC : StackInGroupoids.Hom.IsFiberwiseEquiv (X := CC.X) (Y := CC.X) iC :=
    isFiberwiseEquiv_of_iso (X := CC.X) (Y := CC.X) (g := 𝟙 CC.X.toSchPseudofunctor)
      ec (by
        rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
        intro T
        change (𝟭 (CC.X.toSchPseudofunctor.obj ⟨op T⟩)).IsEquivalence
        infer_instance)
  obtain ⟨hθ, sq, eρ, hpt⟩ :=
    exists_twoCartesianSquareAt_cubeMap pp₁ qq pp₂ qq τ hτ iC hiC i hi E D
  exact ⟨_, i, iC, sq, E, D, eρ, hθ, hi, hiC, hpt,
    ⟨whiskerRightIso ei BB.toBase ≪≫ (λ_ (show BB.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor from BB.toBase))⟩, ⟨eF⟩⟩

end HodgeAtoms.Stack
