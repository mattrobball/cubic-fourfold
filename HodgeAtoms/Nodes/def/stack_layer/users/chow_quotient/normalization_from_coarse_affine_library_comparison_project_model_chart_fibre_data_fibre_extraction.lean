module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import StacksFrontier.CategoryTheory.TwoFibreProduct.Fibres
import StacksFrontier.Deformation.ArtinCriteria.RimSchlessingerEquivalenceOver
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_fibre_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_es_twist
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_snd_sigma
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_norm_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_perm

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Fibre extraction from the total equivalence over `B`: given an equivalence over the big
site `B` between the restriction of the project 2-fibre product `S ×_W h_U` and the apex of a
2-fibre product square of the canonical chart `fB` with `ν`, compatible with the second
projections, and the chart equivalence identifying that apex over `B` with the presheaf `V`
together with its identification of `V` with the normalization of `U` and the equality of
projections from the chart hypothesis, there is for every test object `T` of the restricted
site `B` over `Spec K` a functor from the discrete category on `V(T)` to the fibre over `T`
of the restriction to `B` of `S ×_W h_U`, which is an equivalence of categories, natural in
`T`, and whose second component is the normalization projection to `U`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.fibre_data_fibre_extraction"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (𝒳ν : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (Spec (CommRingCat.of K)) hS)
    (𝒳W : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (Spec (CommRingCat.of K)) hS)
    (ν : 𝒳ν ⟶ 𝒳W)
    (fB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) ⟶ 𝒳W)
    (P : Stacks.CategoryTheory.Bicategory.TwoCommSq fB ν)
    (S : StackOver (Spec (CommRingCat.of K)))
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (hpleft : pHom.left = p)
    (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
    (hV : Stacks.AlgebraicGeometry.IsAlgebraicSpace B _ hS V)
    (eV : Stacks.StacksRepresentableCFG.EquivalenceOver P.pt.val.val.p
      (Stacks.CategoryTheory.presheafOfCategories (V ⋙ typeToCat)).p)
    (eIso : V ≅ yoneda.obj (Stacks.AlgebraicGeometry.Space.normSpace B _ hS
      (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))
    (heq : eIso.hom ≫ yoneda.map (Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin) =
      Stacks.AlgebraicGeometry.Stack.representingMap B _ hS P.pt.val
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val V
        (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)) eV
        (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)) P.fst.hom)
    (E : Stacks.StacksRepresentableCFG.EquivalenceOver
      ((StacksBridge.toCatFiberedInGroupoids B _ hS
        (StackOver.twoFibreProduct νproj pHom)).val.p) P.pt.val.val.p)
    (eS : Stacks.StacksRepresentableCFG.EquivalenceOver
      ((StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)
      ((Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p))
    (hcompat : Nonempty (E.hom.functor ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor P.fst.hom ≅
      Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
            (StackOver.twoFibreProductSnd νproj pHom)) ⋙ eS.hom.functor)) :
    ∃ F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T,
      (∀ T, (F T).IsEquivalence) ∧
      (∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) (v : V.obj (op T)),
        (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
            (StackOver.twoFibreProduct νproj pHom)).obj
            ((F T).obj (Discrete.mk v)).val).fiber :
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj
            ⟨op (((StacksBridge.toCatFiberedInGroupoidsToObj B _ hS
              (StackOver.twoFibreProduct νproj pHom)).obj
              ((F T).obj (Discrete.mk v)).val).base).left.obj⟩).snd.down.as =
          cast (congrArg (fun S : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS =>
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj S ⟶ U))
            ((StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B _ hS _).symm.trans
              ((F T).obj (Discrete.mk v)).property).symm)
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map
              ((eIso.hom.app (op T) v) ≫
                Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS
                  (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin))) ∧
      (∀ {T T' : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (k : T ⟶ T'),
        Nonempty ((Discrete.functor (fun v => Discrete.mk (V.map k.op v)) ⋙ F T) ≅
          (F T' ⋙ @Stacks.CategoryTheory.Functor.IsFibered.fiberPullback _ _ _ _ _
            ((StacksBridge.toCatFiberedInGroupoids B _ hS
              (StackOver.twoFibreProduct νproj pHom)).property.isFibered) T' T k))) := by
  obtain ⟨F1, hF1equiv, hF1pin, hF1nat⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_fibre_equiv
      K X W U p bU B hS hBU hUfin 𝒳ν 𝒳W ν fB P S νproj pHom hpleft V hV eV eIso heq E eS
      hcompat
  obtain ⟨σ, hσiso, hσ⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_es_twist
      K U bU B hS hBU eS
  have hF1sndσ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_snd_sigma
      K X W U p bU B hS hBU hUfin 𝒳ν 𝒳W ν fB P S νproj pHom hpleft V hV eV eIso heq E eS
      hcompat F1 hF1pin σ hσ
  obtain ⟨τ, hτiso, hτnorm⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_norm_lift
      K U bU B hS hBU hUfin σ hσiso
  obtain ⟨F, hFequiv, hFsnd, hFnat⟩ :=
    normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_perm
      K X W U bU B hS hBU hUfin S νproj pHom V eIso σ hσiso τ hτiso hτnorm F1 hF1equiv hF1nat
      hF1sndσ
  refine ⟨F, hFequiv, ?_, hFnat⟩
  intro T v
  exact hFsnd T v

end HodgeAtoms.Stack.IntegralSubstack
