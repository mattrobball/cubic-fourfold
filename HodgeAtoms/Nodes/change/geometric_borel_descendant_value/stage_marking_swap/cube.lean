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
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso.lift.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.target_map_precomp
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_comp
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_congr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.prestable_curve_relabel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.universal_curve_relabel

public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.target_map_relabel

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

/-- The universal curve square for a family equivariant under a permutation of labels. -/
theorem mixedSwap_cube {B : Scheme.{0}} (Y : Over B) (n : ℕ)
    {M₁ : StackInGroupoids.{0}}
    (Φ₁ : M₁.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (τ : StackInGroupoids.Hom M₁ M₁) (hτ : τ.IsFiberwiseEquiv)
    (σ : Equiv.Perm (Fin n))
    (hP : ∀ (U : LocallyDiscrete (Over B)ᵒᵖ) (η : (markedMapSlicePseudofunctor Y.hom n).obj U),
      (stableMapObjectProperty Y.hom n).prop U η →
        (stableMapObjectProperty Y.hom n).prop U
          ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (eΦ : τ ≫ Φ₁ ≅ Φ₁ ≫ sliceExtensionMap
      (markedMapReindexSlice Y.hom n (stableMapObjectProperty Y.hom n) σ hP))
    {p₀₁ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B}
    {mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n}
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    {F₁ : (TauCeti.Stack.twoFiberProduct (Φ₁ ≫ sliceExtensionMap p₀₁)
        (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))) ⟶
      (schemeStack Y.left).toSchPseudofunctor}
    (hF₁ : IsMixedStableMapTargetMap Y n Φ₁ p₀₁ mp₁ F₁)
    :
    let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
    let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
    let pp₁ : StackInGroupoids.Hom M₁ BB.X := Φ₁ ≫ sliceExtensionMap p₀₁
    let qq : StackInGroupoids.Hom CC.X BB.X :=
      sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
    ∃ (θ : StackInGroupoids.Hom (twoFibreProductStack pp₁ qq) (twoFibreProductStack pp₁ qq))
      (i : StackInGroupoids.Hom BB.X BB.X) (iC : StackInGroupoids.Hom CC.X CC.X)
      (sq : TwoCartesianSquareAt (Y := (twoFibreProductStack pp₁ qq).toSchPseudofunctor)
          (TauCeti.Stack.twoFiberProduct.fst pp₁ qq) τ θ (TauCeti.Stack.twoFiberProduct.fst pp₁ qq))
      (c : Cell(M₁, BB.X; τ ≫ pp₁, pp₁ ≫ i)) (eC : Cell(CC.X, BB.X; iC ≫ qq, qq ≫ i))
      (eρ : Cell(twoFibreProductStack pp₁ qq, CC.X;
        θ ≫ TauCeti.Stack.twoFiberProduct.snd pp₁ qq,
        TauCeti.Stack.twoFiberProduct.snd pp₁ qq ≫ iC)),
      θ.IsFiberwiseEquiv ∧ i.IsFiberwiseEquiv ∧ iC.IsFiberwiseEquiv ∧
      (∀ T x,
        (pp₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
            (c.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.fst pp₁ qq).app T).toFunctor.obj x) ≫
            (i.app T).toFunctor.map (((twoFibreProductComm pp₁ qq).hom.as.app T).toNatTrans.app x) =
          ((twoFibreProductComm pp₁ qq).hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
            (qq.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
            (eC.hom.as.app T).toNatTrans.app
              (((TauCeti.Stack.twoFiberProduct.snd pp₁ qq).app T).toFunctor.obj x)) ∧
      Nonempty (Cell(BB.X, schemeStack B; i ≫ BB.toBase, BB.toBase)) ∧
      Nonempty (Cell(twoFibreProductStack pp₁ qq, schemeStack Y.left; θ ≫ F₁, F₁)) := by
  intro BB CC pp₁ qq
  have exists_precomp :
      ∀ {M M' : SchPseudofunctor.{0}}
        {Φ : M ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)}
        {Φ' : M' ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n)}
        (τ₀ : M' ⟶ M) (_ : τ₀ ≫ Φ ≅ Φ')
        {p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B}
        {mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
          forgetfulMorphism Y.hom n}
        {F : (TauCeti.Stack.twoFiberProduct (Φ ≫ sliceExtensionMap p₀)
            (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))) ⟶
          (schemeStack Y.left).toSchPseudofunctor}
        (_ : IsMixedStableMapTargetMap Y n Φ p₀ mp F),
        let q := sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
        ∃ (e : τ₀ ≫ (Φ ≫ sliceExtensionMap p₀) ≅ (Φ' ≫ sliceExtensionMap p₀) ≫ 𝟙 _)
          (d : 𝟙 _ ≫ q ≅ q ≫ 𝟙 _),
          IsMixedStableMapTargetMap Y n Φ' p₀ mp
            (twoFiberProductCubeMap (Φ ≫ sliceExtensionMap p₀) q
              (Φ' ≫ sliceExtensionMap p₀) q τ₀ (𝟙 _) (𝟙 _) e d ≫ F) := by
    intro M M' Φ Φ' τ₀ e p₀ mp F hF
    exact ⟨_, _, isMixedStableMapTargetMap_precomp Y n τ₀ e hF⟩
  have paste :
      ∀ {M C B' Z : SchPseudofunctor.{0}}
        (p₁ pR : M ⟶ B') (q : C ⟶ B') (τ₀ : M ⟶ M) (c₁ : C ⟶ C) (i₁ : B' ⟶ B')
        (e_pre : τ₀ ≫ p₁ ≅ pR ≫ 𝟙 B') (d_pre : 𝟙 C ≫ q ≅ q ≫ 𝟙 B')
        (e_rel : 𝟙 M ≫ pR ≅ p₁ ≫ i₁) (d_rel : c₁ ≫ q ≅ q ≫ i₁)
        (epp : p₁ ≅ p₁) (F : TauCeti.Stack.twoFiberProduct p₁ q ⟶ Z),
        (TauCeti.Stack.twoFiberProduct.lift p₁ q
            (TauCeti.Stack.twoFiberProduct.fst p₁ q)
            (TauCeti.Stack.twoFiberProduct.snd p₁ q)
            (whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst p₁ q) epp.symm ≪≫
              TauCeti.Stack.twoFiberProduct.iso p₁ q) ≫
          (twoFiberProductCubeMap pR q p₁ q (𝟙 M) c₁ i₁ e_rel d_rel ≫
            (twoFiberProductCubeMap p₁ q pR q τ₀ (𝟙 C) (𝟙 B') e_pre d_pre ≫ F)) ≅ F) →
        ∃ (c : C ⟶ C) (i : B' ⟶ B') (E : τ₀ ≫ p₁ ≅ p₁ ≫ i) (D' : c ≫ q ≅ q ≫ i),
          Nonempty (c ≅ c₁) ∧ Nonempty (i ≅ i₁) ∧
          Nonempty (twoFiberProductCubeMap p₁ q p₁ q τ₀ c i E D' ≫ F ≅ F) := by
    intro M C B' Z p₁ pR q τ₀ c₁ i₁ e_pre d_pre e_rel d_rel epp F h₀
    let C_pre := twoFiberProductCubeMap p₁ q pR q τ₀ (𝟙 C) (𝟙 B') e_pre d_pre
    let C_rel := twoFiberProductCubeMap pR q p₁ q (𝟙 M) c₁ i₁ e_rel d_rel
    let L_ep := TauCeti.Stack.twoFiberProduct.lift p₁ q
      (TauCeti.Stack.twoFiberProduct.fst p₁ q) (TauCeti.Stack.twoFiberProduct.snd p₁ q)
      (whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst p₁ q) epp.symm ≪≫
        TauCeti.Stack.twoFiberProduct.iso p₁ q)
    let e_ep : 𝟙 M ≫ p₁ ≅ p₁ ≫ 𝟙 B' := (λ_ p₁) ≪≫ epp.symm ≪≫ (ρ_ p₁).symm
    let d_ep : 𝟙 C ≫ q ≅ q ≫ 𝟙 B' := (λ_ q) ≪≫ (ρ_ q).symm
    let C_ep := twoFiberProductCubeMap p₁ q p₁ q (𝟙 M) (𝟙 C) (𝟙 B') e_ep d_ep
    obtain ⟨a₀⟩ := twoFiberProduct_lift_iso_cubeMap p₁ p₁ q epp
    let E₁ : (𝟙 M ≫ τ₀) ≫ p₁ ≅ p₁ ≫ (i₁ ≫ 𝟙 B') :=
      (α_ (𝟙 M) τ₀ p₁) ≪≫ whiskerLeftIso (𝟙 M) e_pre ≪≫
        (α_ (𝟙 M) pR (𝟙 B')).symm ≪≫ whiskerRightIso e_rel (𝟙 B') ≪≫ (α_ p₁ i₁ (𝟙 B'))
    let D₁ : (c₁ ≫ 𝟙 C) ≫ q ≅ q ≫ (i₁ ≫ 𝟙 B') :=
      (α_ c₁ (𝟙 C) q) ≪≫ whiskerLeftIso c₁ d_pre ≪≫
        (α_ c₁ q (𝟙 B')).symm ≪≫ whiskerRightIso d_rel (𝟙 B') ≪≫ (α_ q i₁ (𝟙 B'))
    obtain ⟨a₁⟩ := twoFiberProductCubeMap_comp_iso p₁ q pR q p₁ q
      τ₀ (𝟙 C) (𝟙 B') e_pre d_pre (𝟙 M) c₁ i₁ e_rel d_rel
    let i : B' ⟶ B' := 𝟙 B' ≫ (i₁ ≫ 𝟙 B')
    let c : C ⟶ C := 𝟙 C ≫ (c₁ ≫ 𝟙 C)
    let E₂ : (𝟙 M ≫ (𝟙 M ≫ τ₀)) ≫ p₁ ≅ p₁ ≫ i :=
      (α_ (𝟙 M) (𝟙 M ≫ τ₀) p₁) ≪≫ whiskerLeftIso (𝟙 M) E₁ ≪≫
        (α_ (𝟙 M) p₁ (i₁ ≫ 𝟙 B')).symm ≪≫ whiskerRightIso e_ep (i₁ ≫ 𝟙 B') ≪≫
        (α_ p₁ (𝟙 B') (i₁ ≫ 𝟙 B'))
    let D₂ : c ≫ q ≅ q ≫ i :=
      (α_ (𝟙 C) (c₁ ≫ 𝟙 C) q) ≪≫ whiskerLeftIso (𝟙 C) D₁ ≪≫
        (α_ (𝟙 C) q (i₁ ≫ 𝟙 B')).symm ≪≫ whiskerRightIso d_ep (i₁ ≫ 𝟙 B') ≪≫
        (α_ q (𝟙 B') (i₁ ≫ 𝟙 B'))
    obtain ⟨a₂⟩ := twoFiberProductCubeMap_comp_iso p₁ q p₁ q p₁ q
      (𝟙 M ≫ τ₀) (c₁ ≫ 𝟙 C) (i₁ ≫ 𝟙 B') E₁ D₁ (𝟙 M) (𝟙 C) (𝟙 B') e_ep d_ep
    let μ : 𝟙 M ≫ (𝟙 M ≫ τ₀) ≅ τ₀ := (λ_ (𝟙 M ≫ τ₀)) ≪≫ (λ_ τ₀)
    let E_final : τ₀ ≫ p₁ ≅ p₁ ≫ i := whiskerRightIso μ.symm p₁ ≪≫ E₂
    obtain ⟨a₃⟩ := twoFiberProductCubeMap_congr_left p₁ q p₁ q μ c i E₂ D₂
    refine ⟨c, i, E_final, D₂, ⟨(λ_ (c₁ ≫ 𝟙 C)) ≪≫ (ρ_ c₁)⟩, ⟨(λ_ (i₁ ≫ 𝟙 B')) ≪≫ (ρ_ i₁)⟩, ?_⟩
    exact ⟨whiskerRightIso a₃.symm F ≪≫
      whiskerRightIso a₂.symm F ≪≫
      whiskerRightIso (whiskerLeftIso C_ep a₁.symm) F ≪≫
      whiskerRightIso (whiskerRightIso a₀.symm (C_rel ≫ C_pre)) F ≪≫
      (α_ L_ep (C_rel ≫ C_pre) F) ≪≫
      whiskerLeftIso L_ep (α_ C_rel C_pre F) ≪≫
      h₀⟩
  let i₀ : prestableCurveStack n B ⟶ prestableCurveStack n B :=
    (Over.forget B).op.toPseudofunctor.whiskerLeft (markedCurveStackReindex.{0} n σ)
  let c₀ : (universalPrestableCurve.{0} n).over B ⟶ (universalPrestableCurve.{0} n).over B :=
    (Over.forget B).op.toPseudofunctor.whiskerLeft (curvePseudofunctorReindex.{0} n σ)
  let i₁ := sliceExtensionMap i₀
  let c₁ := sliceExtensionMap c₀
  obtain ⟨e_pre, d_pre, hF_pre⟩ := exists_precomp τ eΦ hF₁
  obtain ⟨e_rel, d_rel, hF_rel⟩ :=
    exists_isMixedStableMapTargetMap_relabel Y n σ hP Φ₁ p₀₁ mp₁ _ hF_pre
  obtain ⟨epp, ⟨h₀⟩⟩ := isMixedStableMapTargetMap_comp_iso (M := M₁) (hBG := hBG) (hBS := hBS)
    (hCG := hCG) (hCS := hCS) Y n (Iso.refl Φ₁) hF₁ hF_rel
  rw [twoFibreProductStackEquivOfIsoLeft_def] at h₀
  obtain ⟨iC, i, E, D, ⟨ec⟩, ⟨ei⟩, ⟨eF⟩⟩ :=
    paste (Φ₁ ≫ sliceExtensionMap p₀₁)
      ((Φ₁ ≫ sliceExtensionMap
        (markedMapReindexSlice Y.hom n (stableMapObjectProperty Y.hom n) σ hP)) ≫
        sliceExtensionMap p₀₁)
      (sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B))
      τ c₁ i₁ e_pre d_pre e_rel d_rel epp F₁ h₀
  have hi₁_eq : (StackOver.ofSliceMap hBG hBG hBS hBS i₀).left = i₁ :=
    StackOver.ofSliceMap_left hBG hBG hBS hBS i₀
  have hc₁_eq : (StackOver.ofSliceMap hCG hCG hCS hCS c₀).left = c₁ :=
    StackOver.ofSliceMap_left hCG hCG hCS hCS c₀
  have hi₁ : StackInGroupoids.Hom.IsFiberwiseEquiv (X := BB.X) (Y := BB.X) i₁ := by
    rw [← hi₁_eq]
    exact prestableCurveRelabel_isFiberwiseEquiv n σ B hBG hBS
  have hc₁ : StackInGroupoids.Hom.IsFiberwiseEquiv (X := CC.X) (Y := CC.X) c₁ := by
    rw [← hc₁_eq]
    exact universalPrestableCurveRelabel_isFiberwiseEquiv n σ B hCG hCS
  have hi : StackInGroupoids.Hom.IsFiberwiseEquiv (X := BB.X) (Y := BB.X) i :=
    isFiberwiseEquiv_of_iso (X := BB.X) (Y := BB.X) ei hi₁
  have hiC : StackInGroupoids.Hom.IsFiberwiseEquiv (X := CC.X) (Y := CC.X) iC :=
    isFiberwiseEquiv_of_iso (X := CC.X) (Y := CC.X) ec hc₁
  let toB : BB.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := BB.toBase
  have hi₁_base : i₁ ≫ toB = toB := by
    change (i₁ : StackInGroupoids.Hom BB.X BB.X).vcomp BB.toBase = BB.toBase
    rw [← hi₁_eq]
    exact CategoryTheory.Over.w (StackOver.ofSliceMap hBG hBG hBS hBS i₀)
  obtain ⟨hθ, sq, eρ, hpt⟩ :=
    exists_twoCartesianSquareAt_cubeMap pp₁ qq pp₁ qq τ hτ iC hiC i hi E D
  exact ⟨_, i, iC, sq, E, D, eρ, hθ, hi, hiC, hpt,
    ⟨whiskerRightIso ei toB ≪≫ eqToIso hi₁_base⟩, ⟨eF⟩⟩

end HodgeAtoms.Stack
