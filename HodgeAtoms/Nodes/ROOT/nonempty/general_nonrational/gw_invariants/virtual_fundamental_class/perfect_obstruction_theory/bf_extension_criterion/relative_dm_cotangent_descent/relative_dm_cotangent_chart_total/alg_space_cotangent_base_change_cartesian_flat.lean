module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_identity_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_cartesian_flat_charts

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Tor-independent cotangent base change for a Cartesian square of algebraic
spaces whose base-change morphism `q` is representable flat: flatness makes
the square Tor-independent (Stacks Tags 08QQ, 08UR), so the small-étale
ringed-topos cotangent base-change map of the square is invertible. -/
@[blueprint "alg_space_cotangent_base_change_cartesian_flat"]
theorem algSpaceCotangentBaseChange_isIso_of_cartesian_flat
    {U₀ V₀ Z₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (gZ : Z₀ ⟶ V'₀) (pr1 : Z₀ ⟶ U₀) (q : V'₀ ⟶ V₀)
    (hw : pr1 ≫ d = gZ ≫ q)
    (hcart : IsPullback pr1.hom gZ.hom d.hom q.hom)
    (hqflat : IsRepresentableWith (HoldsViaSome @Flat) (SpaceMap q))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U₀).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)))] :
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hZ₀ := algebraicSpace_isDeligneMumford Z₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap d
    let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap gZ
    let pr1m : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor := SpaceMap pr1
    let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap q
    let f₁ : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := pr1m.vcomp dm
    let f₂ : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := gZm.vcomp qm
    let e₀ : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw)
    let rd := inducedEtaleRingedToposMorphism dm hV₀ hU₀
    let rgZ := inducedEtaleRingedToposMorphism gZm hV'₀ hZ₀
    let rpr1 := inducedEtaleRingedToposMorphism pr1m hU₀ hZ₀
    let rq := inducedEtaleRingedToposMorphism qm hV₀ hV'₀
    let s₁ := etaleRingedToposCompositionIso dm pr1m hV₀ hU₀ hZ₀
    let s₂ := etaleRingedToposCompositionIso qm gZm hV₀ hV'₀ hZ₀
    let θ := etaleRingedToposTwoCellIso hV₀ hZ₀ e₀
    ∀ (δ₁ : Sheaf.RingedToposMorphism.Iso (rd.comp rpr1) (rq.comp rgZ)),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₁.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      IsIso (ringedToposCotangentBaseChange.{u + 1} rd rgZ rq rpr1 δ₁) := by
  -- Apply the flat-charts theorem with `S` the stack of `V₀`, `π` the identity
  -- of `V₀`, `π'` the map of `q`, and `r` the canonical lift of
  -- `(𝟙 U₀, d)` into the 2-fibre product `U₀ ×_{V₀} V₀`.
  let dm' : (ofAlgSpace U₀).toSchPseudofunctor ⟶
      (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap d
  let ecell : (𝟙 (ofAlgSpace U₀).toSchPseudofunctor) ≫ dm' ≅
      dm' ≫ (𝟙 (ofAlgSpace V₀).toSchPseudofunctor) :=
    (Bicategory.leftUnitor (a := (ofAlgSpace U₀).toSchPseudofunctor)
      (b := (ofAlgSpace V₀).toSchPseudofunctor) dm').trans
      (Bicategory.rightUnitor (a := (ofAlgSpace U₀).toSchPseudofunctor)
        (b := (ofAlgSpace V₀).toSchPseudofunctor) dm').symm
  let r : (ofAlgSpace U₀).toSchPseudofunctor ⟶
      (twoFibreProductStack dm'
        (𝟙 (ofAlgSpace V₀).toSchPseudofunctor)).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} dm'
      (𝟙 (ofAlgSpace V₀).toSchPseudofunctor)
      (𝟙 (ofAlgSpace U₀).toSchPseudofunctor) dm' ecell
  have hrSnd : Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      dm' (𝟙 (ofAlgSpace V₀).toSchPseudofunctor) ≅ SpaceMap d) :=
    ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} dm'
      (𝟙 (ofAlgSpace V₀).toSchPseudofunctor)
      (𝟙 (ofAlgSpace U₀).toSchPseudofunctor) dm' ecell⟩
  have hπ : IsRepresentableWith (HoldsViaSome @Flat)
      (𝟙 (ofAlgSpace V₀).toSchPseudofunctor) := by
    obtain ⟨hF, hG, hrep⟩ := stackIdentity_isRepresentableWithSmooth (ofAlgSpace V₀)
    refine ⟨hF, hG, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hrep T t
    obtain ⟨e, he⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
    refine ⟨R, (holdsViaSome_iff_exists R.toBase).mpr ⟨e, ?_⟩⟩
    haveI : Smooth (yoneda.preimage (e.a ≫ R.toBase)) := he
    exact AlgebraicGeometry.instFlatOfSmooth _
  have hq : Nonempty (SpaceMap q ≫
      (𝟙 (ofAlgSpace V₀).toSchPseudofunctor) ≅ SpaceMap q) :=
    ⟨Bicategory.rightUnitor (a := (ofAlgSpace V'₀).toSchPseudofunctor)
      (b := (ofAlgSpace V₀).toSchPseudofunctor) (SpaceMap q)⟩
  have hr : IsRepresentableWith (HoldsViaSome @Etale) r := by
    refine IsRepresentableWith.of_fiberwiseEquiv r ?_ (HoldsViaSome @Etale) ?_
    · rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro T
      have hfst : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} dm'
          (𝟙 (ofAlgSpace V₀).toSchPseudofunctor)).app
            (.mk (op T))).toFunctor.IsEquivalence :=
        (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
          (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.isFiberwiseEquiv_fst
            dm' (𝟙 (ofAlgSpace V₀).toSchPseudofunctor)
            (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id _)) T
      have hiso : ((r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} dm'
            (𝟙 (ofAlgSpace V₀).toSchPseudofunctor)).app
              (.mk (op T))).toFunctor ≅ 𝟭 _ := by
        have h := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} dm'
            (𝟙 (ofAlgSpace V₀).toSchPseudofunctor)
            (𝟙 (ofAlgSpace U₀).toSchPseudofunctor) dm' ecell)
          (.mk (op T)))
        exact h
      have hcomp : ((r.app (.mk (op T))).toFunctor ⋙
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} dm'
            (𝟙 (ofAlgSpace V₀).toSchPseudofunctor)).app
              (.mk (op T))).toFunctor).IsEquivalence :=
        Functor.isEquivalence_of_iso hiso.symm
      exact @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ _ _ hfst hcomp
    · intro S
      refine (holdsViaSome_iff_exists _).mpr
        ⟨⟨S, 𝟙 (yoneda.obj S),
          TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩
      have hid : yoneda.preimage (𝟙 (yoneda.obj S) ≫
          𝟙 (yoneda.obj S)) = 𝟙 S := by simp
      rw [hid]
      exact inferInstanceAs (Etale (𝟙 S))
  exact algSpaceCotangentBaseChange_isIso_of_cartesian_flatCharts
    (algebraicSpace_isDeligneMumford U₀)
    (algebraicSpace_isDeligneMumford V₀).isAlgebraicStack
    d gZ pr1 q hw hcart
    (𝟙 (ofAlgSpace V₀).toSchPseudofunctor) (SpaceMap q) hπ hqflat hq
    r hr hrSnd

end HodgeAtoms.Stack
