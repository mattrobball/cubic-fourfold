module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_properties
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_vector_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_lift_equiv
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_cell
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_lift_equiv
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_effectivity_saturated_image_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_pac
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_pullback
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_assembly
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_fields
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_model
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section EdidinGrahamBundleAssembly

/-- Base change of total-space presentations, transported along `fields.total = V` and
`fields.proj ≍ p`: the total stack over `Y` maps to `V` in a 2-cartesian square over `ψ`. -/
private lemma egSetup_fieldsCart {Y M V : StackInGroupoids.{u}}
    {E : StackFiniteLocallyFreeModule M}
    (fields : BundleTotalGeographyFields M E) (htot : fields.total = V)
    (p : StackInGroupoids.Hom V M) (hproj : fields.proj ≍ p)
    (ψ : StackInGroupoids.Hom Y M)
    (fieldsY : BundleTotalGeographyFields Y (stackFiniteLocallyFree_pullback ψ E)) :
    ∃ (φ : StackInGroupoids.Hom fieldsY.total V)
      (θ : @Iso (fieldsY.total.toSchPseudofunctor ⟶ M.toSchPseudofunctor) _
        (φ.vcomp p) (fieldsY.proj.vcomp ψ)),
      ∀ U : Scheme.{u},
        ((twoFibreProductLift.{u, u + 1} p ψ φ fieldsY.proj θ).app ⟨op U⟩).toFunctor.IsEquivalence := by
  obtain ⟨tot, proj, univ, hrepr⟩ := fields
  dsimp only at htot hproj
  subst htot
  obtain rfl := eq_of_heq hproj
  exact fields_baseChange_twoCartesian ψ ⟨tot, proj, univ, hrepr⟩ fieldsY

/-- The total space of the pullback of `E` along `ψ : Y → M` exists (for `Y` Deligne-Mumford and
`E` of constant rank `r`) and sits in a 2-cartesian square over the total stack `V` of `E`. -/
private lemma egSetup_bundleCart {Y M V : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (r : ℕ) {E : StackFiniteLocallyFreeModule M}
    (hr : ∀ (x : Pseudofunctor.CoGrothendieck M.toSchPseudofunctor) (pt : x.base),
      (E.pullback x).rank pt = r)
    (fields : BundleTotalGeographyFields M E) (htot : fields.total = V)
    (p : StackInGroupoids.Hom V M) (hproj : fields.proj ≍ p)
    (ψ : StackInGroupoids.Hom Y M) :
    ∃ (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y hY r
        (stackFiniteLocallyFree_pullback ψ E))
      (φ : StackInGroupoids.Hom bundle.total V)
      (θ : @Iso (bundle.total.toSchPseudofunctor ⟶ M.toSchPseudofunctor) _
        (φ.vcomp p) (bundle.proj.vcomp ψ)),
      ∀ U : Scheme.{u},
        ((twoFibreProductLift.{u, u + 1} p ψ φ bundle.proj θ).app ⟨op U⟩).toFunctor.IsEquivalence := by
  have hrY : ∀ (x : Pseudofunctor.CoGrothendieck Y.toSchPseudofunctor) (pt : x.base),
      ((stackFiniteLocallyFree_pullback ψ E).pullback x).rank pt = r := by
    intro x pt
    rw [stackFiniteLocallyFree_pullback_pullback]
    exact hr ((Pseudofunctor.CoGrothendieck.map ψ).obj x) pt
  obtain ⟨bundle⟩ := bundleGeometry_totalSpaceExists Y hY r _ hrY
  exact ⟨bundle, egSetup_fieldsCart fields htot p hproj ψ
    (BundleTotalGeographyFields.mk bundle.total bundle.proj bundle.universal
      (Eq.mp (congrArg CategoryTheory.Functor.IsEquivalence
        (sectionElementsPrecomp_def _ _ bundle.universal)) bundle.represents))⟩

/-- Transfer of the 2-cartesian square `V_E ≃ Y ×_{M_0} V_0` across the fibrewise equivalences
`t_V0 : E_ab ≃ V_0` and `M_0 ≃ B_a`, giving `V_E ≃ Y ×_{B_a} E_ab`. -/
private lemma egSetup_cartEab {Y V_E V_0 M_0 : SchPseudofunctor.{u}} {B_a E_ab : Scheme.{u}}
    (π_E : V_E ⟶ Y) (ψ_Ba : Y ⟶ (schemeStack B_a).toSchPseudofunctor)
    (p_0 : V_0 ⟶ M_0)
    (E_snd0 : Bicategory.Equivalence M_0 (schemeStack B_a).toSchPseudofunctor)
    (snd_0 : M_0 ⟶ (schemeStack B_a).toSchPseudofunctor) (hE : E_snd0.hom = snd_0)
    (snd_V0 : V_0 ⟶ (schemeStack B_a).toSchPseudofunctor) (hp0_snd : snd_V0 ≅ p_0 ≫ snd_0)
    (π_Eab : E_ab ⟶ B_a)
    (t_V0 : (schemeStack E_ab).toSchPseudofunctor ⟶ V_0)
    (ht : ∀ T : Scheme.{u}, (t_V0.app ⟨op T⟩).toFunctor.IsEquivalence)
    (ht_V0_p0 : t_V0 ≫ p_0 ≅ schemeStackMap π_Eab ≫ E_snd0.inv)
    (ht_V0_Ba : t_V0 ≫ snd_V0 ≅ schemeStackMap π_Eab)
    (φ_V0 : V_E ⟶ V_0)
    (θ_V0 : φ_V0 ≫ p_0 ≅ π_E ≫ (ψ_Ba ≫ E_snd0.inv))
    (hCart_V0 : ∀ T : Scheme.{u},
      ((twoFibreProductLift.{u, u + 1} p_0 (ψ_Ba ≫ E_snd0.inv) φ_V0 π_E θ_V0).app
        ⟨op T⟩).toFunctor.IsEquivalence) :
    ∃ (φ : V_E ⟶ (schemeStack E_ab).toSchPseudofunctor)
      (θ : π_E ≫ ψ_Ba ≅ φ ≫ schemeStackMap π_Eab),
      ∀ T : Scheme.{u},
        ((twoFibreProductLift.{u, u + 1} ψ_Ba (schemeStackMap π_Eab) π_E φ θ).app
          ⟨op T⟩).toFunctor.IsEquivalence := by
  have hinst : ∀ bb : LocallyDiscrete Scheme.{u}ᵒᵖ, (t_V0.app bb).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => ht T
  let E_tV0 := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ t_V0 hinst
  have hE_tV0 : E_tV0.hom = t_V0 :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom t_V0
  let hcounit : E_snd0.inv ≫ snd_0 ≅ 𝟙 _ :=
    eqToIso (congrArg (fun g => E_snd0.inv ≫ g) hE.symm) ≪≫ E_snd0.counit
  let θ : π_E ≫ ψ_Ba ≅ (φ_V0 ≫ E_tV0.inv) ≫ schemeStackMap π_Eab :=
    (Bicategory.rightUnitor (π_E ≫ ψ_Ba)).symm ≪≫
      Bicategory.whiskerLeftIso (π_E ≫ ψ_Ba) hcounit.symm ≪≫
      (Bicategory.associator (π_E ≫ ψ_Ba) E_snd0.inv snd_0).symm ≪≫
      Bicategory.whiskerRightIso (Bicategory.associator π_E ψ_Ba E_snd0.inv ≪≫ θ_V0.symm) snd_0 ≪≫
      Bicategory.associator φ_V0 p_0 snd_0 ≪≫
      Bicategory.whiskerLeftIso φ_V0
        (hp0_snd.symm ≪≫ (Bicategory.leftUnitor snd_V0).symm ≪≫
          Bicategory.whiskerRightIso E_tV0.counit.symm snd_V0 ≪≫
          Bicategory.associator E_tV0.inv E_tV0.hom snd_V0 ≪≫
          Bicategory.whiskerLeftIso E_tV0.inv
            (eqToIso (congrArg (fun g => g ≫ snd_V0) hE_tV0) ≪≫ ht_V0_Ba)) ≪≫
      (Bicategory.associator φ_V0 E_tV0.inv (schemeStackMap π_Eab)).symm
  exact ⟨_, θ, eg_bundle_cartesian_Eab π_E ψ_Ba p_0 E_snd0 π_Eab t_V0 E_tV0 hE_tV0
    (eqToIso (congrArg (fun g => g ≫ p_0) hE_tV0) ≪≫ ht_V0_p0) φ_V0 θ_V0 hCart_V0 θ⟩

/-- Transport of a fibrewise equivalence with a 2-cell along an equality of stacks over `S`
and a heterogeneous equality of maps to a base. -/
private lemma egSetup_transport {S : Scheme.{u}} {U U' Bs : StackOver S} (h : U = U')
    (f : StackOver.Hom U Bs) (f' : StackOver.Hom U' Bs) (hf : f ≍ f')
    {Z : SchPseudofunctor.{u}} (t : Z ⟶ U.X.toSchPseudofunctor)
    (ht : ∀ T : Scheme.{u}, (t.app ⟨op T⟩).toFunctor.IsEquivalence)
    {m : Z ⟶ Bs.X.toSchPseudofunctor} (hm : t ≫ f.left ≅ m) :
    ∃ t' : Z ⟶ U'.X.toSchPseudofunctor,
      (∀ T : Scheme.{u}, (t'.app ⟨op T⟩).toFunctor.IsEquivalence) ∧ Nonempty (t' ≫ f'.left ≅ m) := by
  subst h
  obtain rfl := eq_of_heq hf
  exact ⟨t, ht, ⟨hm⟩⟩

/-- Pasting the three 2-cells of the setup: `g ≫ j ≅ fst`, `f ≫ fst ≅ fst'` and
`e ≫ fst' ≅ π` give `(e ≫ (f ≫ g)) ≫ j ≅ π`. -/
private lemma egCell_total {B : Type*} [Bicategory B] {w p y o v : B}
    (e : w ⟶ p) (f : p ⟶ y) (g : y ⟶ o) (j : o ⟶ v) {fst : y ⟶ v} {fst' : p ⟶ v} {π : w ⟶ v}
    (h1 : g ≫ j ≅ fst) (h2 : f ≫ fst ≅ fst') (h3 : e ≫ fst' ≅ π) :
    Nonempty ((e ≫ (f ≫ g)) ≫ j ≅ π) :=
  ⟨Bicategory.associator e (f ≫ g) j ≪≫ Bicategory.whiskerLeftIso e (Bicategory.associator f g j ≪≫
      Bicategory.whiskerLeftIso f h1 ≪≫ h2) ≪≫ h3⟩

/-- Full geometric setup for `eg_triple_chow_pullbacks`, given a scheme-level
mixed-quotient model `M_ab` for `(a, b)` (obtained in the parent proof from
`eg_mixed_quotient_scheme_model`): constructs the rank-`b.pair.dimension`
vector bundle `V_E → Y = a.common c q`, the closed substack `Z_E ⊂ V_E`, the fibrewise equivalence
`W ≃ (Z_E.openComplement V_E).1` compatibly with `π_ac`, and the scheme-level model
`E_ab → B_a`, `Ω_ab ↪ E_ab`, `Z_ab ↪ E_ab` with `Z_E ≃ Y ×_{B_a} Z_ab` and scheme-quotient
identifications `E_ab ≃ V_0`, `Ω_ab ≃ U_0`. -/
theorem eg_bundle_open_complement_setup
    {K : Type u} [Field K] (t : ℕ)
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X.val)
    (v d : ℤ)
    (a b c : EdidinGrahamStablePair (K := K) t v d)
    (M_ab : EGMixedQuotientModel t v d a b)
    (hY : IsSeparatedDMFiniteType (a.common c (stackActionQuotientForget
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A)))
    (W : StackOver (Spec (CommRingCat.of K)))
    (π_ac : StackOver.Hom W (a.common c (stackActionQuotientForget
      (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A)))
    (e_ac : StackOver.Hom W (StackOver.twoFibreProduct
      (a.commonFst c (stackActionQuotientForget
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A))
      (a.commonFst b (stackActionQuotientForget
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A))))
    (he_ac : e_ac.left.IsFiberwiseEquiv)
    (hcell_ac : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := W.X.toSchPseudofunctor)
      (G := (a.common c (stackActionQuotientForget
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A)).X.toSchPseudofunctor))
      (e_ac.left.vcomp (StackOver.twoFibreProductFst
        (a.commonFst c (stackActionQuotientForget
          (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A))
        (a.commonFst b (stackActionQuotientForget
          (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A))).left)
      π_ac.left) :
    let S := Spec (CommRingCat.of K)
    let Tgrp := TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
    let q := stackActionQuotientForget Tgrp X A
    let Y := a.common c q
    let B_a := a.pair.quotient
    let ψ_Ba : StackOver.Hom Y (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))) :=
      Over.homMk ((a.commonFst c q).left ≫ (StackOver.twoFibreProductSnd q a.classifying).left)
        ((Category.assoc _ _ _).trans
          ((congrArg ((a.commonFst c q).left ≫ ·)
            (Over.w (StackOver.twoFibreProductSnd q a.classifying))).trans
            (Over.w (a.commonFst c q))))
    ∃ (M_Y : StackFiniteLocallyFreeModule Y.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection Y.X hY.1 b.pair.dimension M_Y)
      (Z_E : ClosedSubstack bundle.total)
      (e : StackOver.Hom W (Z_E.openComplement ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩).1),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
        (e.left.vcomp ((Z_E.openComplement ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩).2.left.vcomp
          (Over.homMk bundle.proj rfl : StackOver.Hom
            ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩ Y).left))
        π_ac.left) ∧
      ∃ (E_ab Ω_ab Z_ab : Scheme.{u})
        (π_Eab : E_ab ⟶ B_a.left)
        (ι_Ω : Ω_ab ⟶ E_ab) (_ : IsOpenImmersion ι_Ω)
        (ι_Z : Z_ab ⟶ E_ab) (_ : AlgebraicGeometry.IsClosedImmersion ι_Z),
        LocallyOfFiniteType π_Eab ∧
        Set.range ι_Z = (Set.range ι_Ω)ᶜ ∧
        (∃ e_closed : StackOver.Hom
            (StackOver.twoFibreProduct ψ_Ba
              (StackOver.Hom.mk' (schemeStackMap (ι_Z ≫ π_Eab)) (fun T x => by
                change (pt (yoneda.obj Z_ab) x ≫ (ι_Z ≫ π_Eab)) ≫ B_a.hom =
                  pt (yoneda.obj Z_ab) x ≫ ((ι_Z ≫ π_Eab) ≫ B_a.hom)
                rw [Category.assoc]) :
                StackOver.Hom
                  (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map ((ι_Z ≫ π_Eab) ≫ B_a.hom))))
                  (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom)))))
            (Z_E.toStackOver ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩),
          e_closed.left.IsFiberwiseEquiv) ∧
        (let _ : ModObj Tgrp.X (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) S) ↘ S)) :=
            b.pair.action
          ∃ (X_Vb X_Ub : FppfSliceStack S)
            (A_Vb : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) X_Vb.val)
            (A_Ub : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) X_Ub.val)
            (hAVb : A_Vb.action =
              (@schemeActionPoints S Tgrp
                (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) S) ↘ S))
                b.pair.action ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
            (hAUb : A_Ub.action =
              (@schemeActionPoints S Tgrp b.pair.openTorsor.E
                b.pair.openTorsor.act ⋙ discreteCat.{u, u + 1}).toPseudofunctor'),
            let V_0 := @stackActionMixedQuotient S Tgrp
              (splitTorus_isAffineHom t) (splitTorus_flat t)
              (splitTorus_locallyOfFinitePresentation t) X_Vb A_Vb B_a a.pair.torsorObject
            let U_0 := @stackActionMixedQuotient S Tgrp
              (splitTorus_isAffineHom t) (splitTorus_flat t)
              (splitTorus_locallyOfFinitePresentation t) X_Ub A_Ub B_a a.pair.torsorObject
            let f_j : A_Ub.action ⟶ A_Vb.action :=
              eqToHom hAUb ≫
                @schemeActionMapStrongTrans S Tgrp b.pair.openTorsor.E
                  (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) S) ↘ S))
                  b.pair.openTorsor.act b.pair.action b.pair.openTorsor.eps
                  b.pair.openTorsor.isEquivariant ≫
                eqToHom hAVb.symm
            let j_0 := @stackActionMixedQuotientMap S Tgrp
              (splitTorus_isAffineHom t) (splitTorus_flat t)
              (splitTorus_locallyOfFinitePresentation t) X_Ub A_Ub B_a a.pair.torsorObject X_Vb A_Vb f_j
            ∃ (t_V0 : StackInGroupoids.Hom (schemeStack E_ab) V_0.X)
              (t_U0 : StackInGroupoids.Hom (schemeStack Ω_ab) U_0.X),
              t_V0.IsFiberwiseEquiv ∧ t_U0.IsFiberwiseEquiv ∧
              Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
                (F := (schemeStack Ω_ab).toSchPseudofunctor) (G := V_0.X.toSchPseudofunctor))
                (t_U0.vcomp j_0.left) ((schemeStackMap ι_Ω).vcomp t_V0)) ∧
              Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
                (F := (schemeStack E_ab).toSchPseudofunctor)
                (G := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))).X.toSchPseudofunctor))
                (t_V0.vcomp (@stackActionMixedQuotientToBase S Tgrp
                  (splitTorus_isAffineHom t) (splitTorus_flat t)
                  (splitTorus_locallyOfFinitePresentation t) X_Vb A_Vb B_a a.pair.torsorObject).left)
                (schemeStackMap π_Eab))) := by
  intro S Tgrp q Y B_a ψ_Ba
  have : IsAffineHom (Grp.X Tgrp).hom := splitTorus_isAffineHom t
  have : Flat (Grp.X Tgrp).hom := splitTorus_flat t
  have : LocallyOfFinitePresentation (Grp.X Tgrp).hom := splitTorus_locallyOfFinitePresentation t
  rcases M_ab with ⟨X_Vb, X_Ub, X_Pt, A_Vb, A_Ub, A_Pt, hAVb, hAUb, hAPt, E_snd0, hE_snd0_hom,
    E_0, hE0_rank, fields_0, htot0, hproj0,
    E_ab, Ω_ab, Z_ab, π_Eab, ι_Ω, hΩ_open, ι_Z, hZ_cl, hπ_Eab_lft, Z_sch, hZ_range, hZ_iff, hΩ_iff,
    t_V0, t_U0, ht_V0_equiv, ht_U0_equiv, hp0_snd, ht_V0_p0, ht_V0_Ba, ht_U0_j0, ht_U0_Ba⟩
  have : IsOpenImmersion ι_Ω := hΩ_open
  have : AlgebraicGeometry.IsClosedImmersion ι_Z := hZ_cl
  -- 1. The bundle `V_E → Y` pulled back from `E_0`, and `V_E ≃ Y ×_{M_0} V_0`.
  let ψ_M0 : StackInGroupoids.Hom Y.X _ := ψ_Ba.left ≫ E_snd0.inv
  obtain ⟨bundle, φ_V0, θ_V0, hCart_V0⟩ :=
    egSetup_bundleCart hY.1 b.pair.dimension hE0_rank fields_0 htot0 _ hproj0 ψ_M0
  let V_E : StackOver S := ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩
  let π_E : StackOver.Hom V_E Y := Over.homMk bundle.proj rfl
  -- 2. `V_E ≃ Y ×_{B_a} E_ab`.
  obtain ⟨φ_Eab, θ_Eab, hCart_Eab⟩ := egSetup_cartEab π_E.left ψ_Ba.left _ E_snd0 _
    hE_snd0_hom _ hp0_snd π_Eab t_V0
    (fun T => (StackInGroupoids.Hom.isFiberwiseEquiv_iff t_V0).mp ht_V0_equiv T)
    ht_V0_p0 ht_V0_Ba φ_V0 θ_V0 hCart_V0
  -- 3. Open and closed parts.
  let Z_E := Z_sch.inverseImage φ_Eab
  obtain ⟨⟨e_open, he_open_equiv, ⟨hcell_open⟩⟩, ⟨e_closed, he_closed_equiv⟩⟩ :=
    openAndClosed_equiv_twoFibreProduct π_E ψ_Ba π_Eab ι_Ω ι_Z Z_sch hZ_iff hΩ_iff φ_Eab θ_Eab
      hCart_Eab
  -- 4. `P_ac ≃ Y ×_{B_a} Ω_ab` over `Y`.
  obtain ⟨e_Ub, he_Ub_equiv, ⟨he_Ub_cell⟩⟩ :=
    quotientStack_openTorsor_equiv Tgrp b.pair.quotient b.pair.torsorObject X_Ub A_Ub hAUb
      b.classifying b.classifies
  obtain ⟨c_Ba, ⟨hc_Ba⟩, hc_eq⟩ :=
    stackActionMixedQuotientToBase_classifies Tgrp B_a a.pair.torsorObject
  obtain ⟨hU_eq, hU_base⟩ := hc_eq X_Ub A_Ub
  have hBa_cls : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))).X.toSchPseudofunctor)
      (G := (quotientStackOver Tgrp.X (Over.mk (𝟙 S))).X.toSchPseudofunctor))
      a.classifying.left c_Ba.left :=
    strongTrans_iso_of_schemeStack B_a a.classifying.left c_Ba.left
      (a.classifies.some ≪≫ hc_Ba.symm)
  obtain ⟨t_U0', ht_U0'_equiv, ⟨ht_U0'_Ba⟩⟩ := egSetup_transport hU_eq _ _ hU_base t_U0
    (fun T => (StackInGroupoids.Hom.isFiberwiseEquiv_iff t_U0).mp ht_U0_equiv T) ht_U0_Ba
  obtain ⟨Pac_to_YΩ, hPac_to_YΩ_equiv, ⟨hcell_Pac⟩⟩ :=
    eg_triple_Pac_equiv_YΩ t X A v d a b c (ι_Ω ≫ π_Eab) X_Ub A_Ub c_Ba
      e_Ub he_Ub_equiv he_Ub_cell hBa_cls t_U0'
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff t_U0').mpr ht_U0'_equiv) ht_U0'_Ba
  -- 5. Assemble `W ≃ Y ×_{M_a} (a.common b q) ≃ Y ×_{B_a} Ω_ab ≃ (Z_E.openComplement V_E)`.
  let e_total : StackOver.Hom W (Z_E.openComplement V_E).1 :=
    Over.homMk (e_ac.left ≫ Pac_to_YΩ.left ≫ e_open.left)
      ((Category.assoc _ _ _).trans ((congrArg (e_ac.left ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (Pac_to_YΩ.left ≫ ·) (Over.w e_open)).trans (Over.w Pac_to_YΩ)))).trans
          (Over.w e_ac)))
  have he_total_equiv : e_total.left.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro T
    have h1 := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he_ac T
    have h2 := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hPac_to_YΩ_equiv T
    have h3 := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he_open_equiv T
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h2 h3)
  obtain ⟨hcell_total⟩ := egCell_total (B := SchPseudofunctor.{u}) e_ac.left Pac_to_YΩ.left e_open.left
    ((Z_E.openComplement V_E).2.left ≫ π_E.left) hcell_open hcell_Pac hcell_ac
  have hcell_total' : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := W.X.toSchPseudofunctor) (G := Y.X.toSchPseudofunctor))
      (e_total.left.vcomp ((Z_E.openComplement V_E).2.left.vcomp π_E.left)) π_ac.left :=
    hcell_total
  refine ⟨_, bundle, Z_E, e_total, he_total_equiv, ⟨hcell_total'⟩,
    E_ab, Ω_ab, Z_ab, π_Eab, ι_Ω, hΩ_open, ι_Z, hZ_cl, hπ_Eab_lft, hZ_range, ?_, ?_⟩
  · exact ⟨e_closed, he_closed_equiv⟩
  refine ⟨X_Vb, X_Ub, A_Vb, A_Ub, hAVb, hAUb, t_V0, t_U0, ht_V0_equiv, ht_U0_equiv, ⟨?_⟩, ⟨?_⟩⟩
  · exact ht_U0_j0
  · exact ht_V0_Ba

end EdidinGrahamBundleAssembly

end HodgeAtoms.Stack
