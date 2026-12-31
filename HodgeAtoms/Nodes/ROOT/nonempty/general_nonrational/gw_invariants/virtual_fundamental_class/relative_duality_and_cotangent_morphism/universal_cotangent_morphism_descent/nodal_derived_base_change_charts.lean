module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.def.stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.def.stack_layer.separated_space_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_direct_image_preserves_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_mate_equiv_app_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_two_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_smooth_atlas_derived_pullback_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.dm_etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.mono_comp_separated
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_charts_cover
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_chart_pair
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.derived_chart_homology
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.etale_restrictions
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_universe_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

/-- Étale-atlas base case for the DM derived base-change comparison: on a complex
with quasi-coherent cohomology, the comparison for a scheme target `k : schemeStack W → S`
is an isomorphism, assuming the scheme case `hsch` for every étale atlas `s` of `S` and
every map `z : schemeStack Z → schemeStack S0`.

This is the gluing step of the flat scheme-target case with the flatness hypothesis on the
target dropped and the scheme case assumed. -/
theorem dmDerivedBaseChange_isIso_of_schemeTarget
    {X S : StackInGroupoids.{u}} {W : Scheme.{u}}
    (f : StackInGroupoids.Hom X S) (k : StackInGroupoids.Hom (schemeStack W) S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hW : IsDeligneMumford (schemeStack W))
    (hV : IsDeligneMumford (twoFibreProductStack f k))
    (hfQCSeparated : IsRepresentableWith
      (fun _ _ q => IsQuasiCompactHom q ∧ IsSeparatedHom q) f)
    (hfScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) f)
    (E : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))))
    (hsch : ∀ (S0 Z : Scheme.{u})
      (s : StackInGroupoids.Hom (schemeStack S0) S)
      (z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S0))
      (hS0 : IsDeligneMumford (schemeStack S0))
      (hZ : IsDeligneMumford (schemeStack Z))
      (hX0 : IsDeligneMumford (twoFibreProductStack f s))
      (_hsEt : IsRepresentableWith (HoldsViaSome @Etale) s),
      IsIso ((dmDerivedBaseChangeComparison
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s :
            StackInGroupoids.Hom (twoFibreProductStack f s) (schemeStack S0)) z
          hX0 hS0 hZ (dmStackFibreProduct_isDeligneMumford _ z hX0 hS0 hZ)).app
          ((Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f s) hX hX0)).obj E)))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(X))) i).obj E).IsQuasicoherent) :
    IsIso ((dmDerivedBaseChangeComparison f k hX hS hW hV).app E) := by
  -- A local helper for the pasting step: the middle map of a pasted square is invertible
  -- when all the other maps are.
  have isIso_of_pasting : ∀ {C : Type (u + 2)} [Category.{u + 1, u + 2} C] {a b c d e z : C}
      {e1 : a ⟶ b} {o : b ⟶ c} {m : c ⟶ d} {e2 : d ⟶ e} {x : a ⟶ z} {y : z ⟶ e},
      e1 ≫ o ≫ m ≫ e2 = x ≫ y → IsIso e1 → IsIso m → IsIso e2 →
        IsIso x → IsIso y → IsIso o := by
    intro C _ a b c d e z e1 o m e2 x y h h1 hm h2 hx hy
    have hl : IsIso (e1 ≫ o ≫ m ≫ e2) := h ▸ inferInstance
    have h3 : IsIso (o ≫ m ≫ e2) := IsIso.of_isIso_comp_left e1 _
    have h4 : IsIso (m ≫ e2) := inferInstance
    exact IsIso.of_isIso_comp_right o (m ≫ e2)
  -- Étale atlas of the base `S`.
  obtain ⟨S0, s, hsEt, hsSurj⟩ := hS.exists_etale_atlas
  have hS0 : IsDeligneMumford (schemeStack S0) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S0)
  have hfTrue : IsRepresentableWith (fun _ _ _ => True) f := by
    refine ⟨hfScheme.1, hfScheme.2.1, fun V v => ?_⟩
    obtain ⟨R, _⟩ := hfScheme.2.2 V v
    exact ⟨R, trivial⟩
  have hX0 : IsDeligneMumford (twoFibreProductStack f s) :=
    dmStackFibreProduct_isDeligneMumford f s hX hS hS0
  have hsBC : IsIso ((dmDerivedBaseChangeComparison f s hX hS hS0 hX0).app E) :=
    dmEtaleBaseChange f s hX hS hS0 hX0 hfTrue hsEt E
  -- An étale atlas of `k ×_S S0`.
  have hT0 : IsDeligneMumford (twoFibreProductStack k s) :=
    dmStackFibreProduct_isDeligneMumford k s hW hS hS0
  obtain ⟨Z, p, hpEt, hpSurj⟩ := hT0.exists_etale_atlas
  have hZ : IsDeligneMumford (schemeStack Z) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z)
  let aZ : StackInGroupoids.Hom (schemeStack Z) (schemeStack W) :=
    p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} k s)
  let z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S0) :=
    p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} k s)
  have haEt : IsRepresentableWith (HoldsViaSome @Etale) aZ :=
    compositionRepresentableEtale _ _ hpEt
      (twoFiberProductFst_isRepresentableWith_gen k s (schemeStack W).isGroupoid
        (schemeStack S0).isGroupoid hsEt)
  have haSurj : IsRepresentableWith (HoldsViaSome @Surjective) aZ :=
    compositionRepresentableSurjective _ _ hpEt hpSurj
      (twoFiberProductFst_isRepresentableWith_gen k s (schemeStack W).isGroupoid
        (schemeStack S0).isGroupoid hsSurj)
  -- The scheme-base case along `z`.
  have hQ1 : IsDeligneMumford (twoFibreProductStack
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s :
        StackInGroupoids.Hom (twoFibreProductStack f s) (schemeStack S0)) z) :=
    dmStackFibreProduct_isDeligneMumford _ z hX0 hS0 hZ
  let Es : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(twoFibreProductStack f s))) :=
    (Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f s) hX hX0)).obj E
  have hzBC : IsIso ((dmDerivedBaseChangeComparison
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s :
        StackInGroupoids.Hom (twoFibreProductStack f s) (schemeStack S0)) z
      hX0 hS0 hZ hQ1).app Es) :=
    hsch S0 Z s z hS0 hZ hX0 hsEt
  -- Pasting over the atlas `s` of `S`: comparison for `f` and `z ∘ s`.
  have hV1 : IsDeligneMumford (twoFibreProductStack f (z.vcomp s)) :=
    dmStackFibreProduct_isDeligneMumford f _ hX hS hZ
  have hzs : IsIso ((dmDerivedBaseChangeComparison f (z.vcomp s) hX hS hZ hV1).app E) := by
    obtain ⟨c, hc⟩ := dmDerivedBaseChange_pasting f s z hX hS hS0 hZ hX0 hQ1 hV1
    have := dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence c.equivalence hV1 hQ1
    refine isIso_of_pasting (hc E) inferInstance
      (mateEquivAppIsIsoOfIsEquivalence _ _ _ _) inferInstance ?_ hzBC
    have := hsBC
    infer_instance
  -- Transport along the 2-isomorphism between `aZ ∘ k` and `z ∘ s`.
  have hV2 : IsDeligneMumford (twoFibreProductStack f (aZ.vcomp k)) :=
    dmStackFibreProduct_isDeligneMumford f _ hX hS hZ
  have hag : IsIso ((dmDerivedBaseChangeComparison f (aZ.vcomp k) hX hS hZ hV2).app E) := by
    let cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Z).toSchPseudofunctor) (G := S.toSchPseudofunctor))
        (aZ.vcomp k) (z.vcomp s) :=
      Pseudofunctor.StrongTrans.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) p
          (twoFibreProductComm.{u, u + 1} k s) ≪≫
        (Pseudofunctor.StrongTrans.associator _ _ _).symm
    obtain ⟨e, v, w, he⟩ := dmDerivedBaseChange_twoMorphism f
      (aZ.vcomp k) (z.vcomp s) cell hX hS hZ hV2 hV1
    have := dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence e hV1 hV2
    rw [← he E]
    have := hzs
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
    · infer_instance
    · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
      · exact hzs
      · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
        · exact mateEquivAppIsIsoOfIsEquivalence _ _ _ _
        · infer_instance
  -- Étale base change along `aZ` for the base change of `f` by `k`.
  let P := twoFibreProductStack f k
  let q : StackInGroupoids.Hom P (schemeStack W) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f k
  have hqQCSeparated : IsRepresentableWith
      (fun _ _ q' => IsQuasiCompactHom q' ∧ IsSeparatedHom q') q := by
    refine ⟨P.isGroupoid, (schemeStack W).isGroupoid, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := hfQCSeparated.2.2 V (v.vcomp k)
    obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep f k v R
    have hProperty := congrArg
      (fun a : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V =>
        IsQuasiCompactHom a.2 ∧ IsSeparatedHom a.2) hR'
    exact ⟨R', hProperty.mpr hR⟩
  have hqScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) q := by
    refine ⟨P.isGroupoid, (schemeStack W).isGroupoid, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := hfScheme.2.2 V (v.vcomp k)
    obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep f k v R
    have hProperty := congrArg
      (fun a : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V =>
        Functor.IsRepresentable a.1) hR'
    exact ⟨R', hProperty.mpr hR⟩
  have hqTrue : IsRepresentableWith (fun _ _ _ => True) q := by
    refine ⟨hqScheme.1, hqScheme.2.1, fun V v => ?_⟩
    obtain ⟨R, _⟩ := hqScheme.2.2 V v
    exact ⟨R, trivial⟩
  have hQ2 : IsDeligneMumford (twoFibreProductStack q aZ) :=
    dmStackFibreProduct_isDeligneMumford q aZ hV hW hZ
  let Ep : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(P))) :=
    (Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k) hX hV)).obj E
  have haBC : IsIso ((dmDerivedBaseChangeComparison q aZ hV hW hZ hQ2).app Ep) :=
    @dmEtaleBaseChange P (schemeStack W) Z q aZ hV hW hZ hQ2 hqTrue haEt Ep
  -- Pasting over `aZ` gives invertibility after pullback along the atlas of `W`.
  have key : IsIso ((Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism aZ hW hZ)).map
      ((dmDerivedBaseChangeComparison f k hX hS hW hV).app E)) := by
    obtain ⟨c, hc⟩ := dmDerivedBaseChange_pasting f k aZ hX hS hW hZ hV hQ2 hV2
    have := dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence c.equivalence hV2 hQ2
    have hcE := hc E
    have := hag
    have := haBC
    refine @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ?_ ?_ hcE.symm
    · exact haBC
    · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
      · infer_instance
      · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
        · exact hag
        · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
          · exact mateEquivAppIsIsoOfIsEquivalence _ _ _ _
          · infer_instance
  -- Conservativity of derived pullback along the smooth atlas `aZ` of `W`.
  have haSmooth : IsRepresentableWith (HoldsViaSome @Smooth) aZ := by
    refine ⟨haEt.1, haEt.2.1, fun V v => ?_⟩
    obtain ⟨R, hR⟩ := haEt.2.2 V v
    refine ⟨R, ?_⟩
    rw [holdsViaSome_iff_exists] at hR ⊢
    obtain ⟨π, hπ⟩ := hR
    refine ⟨π, ?_⟩
    have := hπ
    infer_instance
  let atlasW : SmoothAtlas (schemeStack W).toSchPseudofunctor :=
    { U := Z, map := aZ, isSmooth := haSmooth, isSurjective := haSurj }
  have hAdditive : ∀ {Y Y' : StackInGroupoids.{u}} (h : StackInGroupoids.Hom Y' Y)
      (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y'),
      (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism h hY hY')).Additive := by
    intro Y Y' h hY hY'
    letI : (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism h hY hY')).Additive :=
      (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
        (inducedEtaleRingedToposMorphism h hY hY')).choose
    exact (Sheaf.modulePullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism h hY hY')).right_adjoint_additive
  haveI := hAdditive f hS hX
  haveI := hAdditive q hW hV
  have hSrc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(schemeStack W))) i).obj
      ((Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism k hS hW)).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj E))).IsQuasicoherent := by
    intro i
    have hR := dmDirectImage_homology_isQuasicoherent f hX hS hfQCSeparated hfScheme E hE
    exact stacksTag08F4DerivedPullbackQcoh k hS hW _ hR i
  have hTgt : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(schemeStack W))) i).obj
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hW hV)).obj
        ((Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k) hX hV)).obj E))).IsQuasicoherent := by
    have hLa : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (O(P))) i).obj
        ((Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k) hX hV)).obj E)).IsQuasicoherent := by
      intro i
      have h := stacksTag08F4DerivedPullbackQcoh
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f k) hX hV E hE i
      exact h
    exact dmDirectImage_homology_isQuasicoherent q hV hW hqQCSeparated hqScheme _ hLa
  exact dmSmoothAtlasDerivedPullbackConservative hW atlasW hSrc hTgt _
    (by rw [dmStackDerivedPullback_eq]; exact key)

/-- Derived base change for the DM derived base-change comparison on any complex
with quasi-coherent cohomology, with no compactness hypothesis on the base-change
target and no flatness hypothesis. The scheme case `hsch` over every étale atlas of the
base supplies the scheme-base input. -/
theorem dmDerivedBaseChange_isIso_of_schemeBase
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (hfQCSeparated : IsRepresentableWith
      (fun _ _ q => IsQuasiCompactHom q ∧ IsSeparatedHom q) f)
    (hfScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) f)
    (E : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))))
    (hsch : ∀ (S0 Z : Scheme.{u})
      (s : StackInGroupoids.Hom (schemeStack S0) S)
      (z : StackInGroupoids.Hom (schemeStack Z) (schemeStack S0))
      (hS0 : IsDeligneMumford (schemeStack S0))
      (hZ : IsDeligneMumford (schemeStack Z))
      (hX0 : IsDeligneMumford (twoFibreProductStack f s))
      (_hsEt : IsRepresentableWith (HoldsViaSome @Etale) s),
      IsIso ((dmDerivedBaseChangeComparison
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f s :
            StackInGroupoids.Hom (twoFibreProductStack f s) (schemeStack S0)) z
          hX0 hS0 hZ (dmStackFibreProduct_isDeligneMumford _ z hX0 hS0 hZ)).app
          ((Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _
            (inducedEtaleRingedToposMorphism
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f s) hX hX0)).obj E)))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(X))) i).obj E).IsQuasicoherent) :
    IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app E) := by
  let P := twoFibreProductStack f g
  let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  have hqQCSeparated : IsRepresentableWith
      (fun _ _ r => IsQuasiCompactHom r ∧ IsSeparatedHom r) q := by
    refine ⟨P.isGroupoid, T.isGroupoid, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := hfQCSeparated.2.2 V (v.vcomp g)
    obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep f g v R
    have hProperty := congrArg
      (fun a : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V =>
        IsQuasiCompactHom a.2 ∧ IsSeparatedHom a.2) hR'
    exact ⟨R', hProperty.mpr hR⟩
  have hqScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) q := by
    refine ⟨P.isGroupoid, T.isGroupoid, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := hfScheme.2.2 V (v.vcomp g)
    obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep f g v R
    have hProperty := congrArg
      (fun a : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V =>
        Functor.IsRepresentable a.1) hR'
    exact ⟨R', hProperty.mpr hR⟩
  have hqcF := dmDirectImage_homology_isQuasicoherent f hX hS hfQCSeparated hfScheme _ hE
  have hqcLp : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(P))) i).obj
      ((dmStackDerivedPullback p hX hP).obj E)).IsQuasicoherent := by
    intro i
    rw [dmStackDerivedPullback_eq]
    exact stacksTag08F4DerivedPullbackQcoh p hX hP E hE i
  have hqcQ : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(T))) i).obj
      ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism q hT hP)).obj
        ((dmStackDerivedPullback p hX hP).obj E))).IsQuasicoherent :=
    dmDirectImage_homology_isQuasicoherent q hP hT hqQCSeparated hqScheme _ hqcLp
  have hqcSrc : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(T))) i).obj
      ((Sheaf.ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism g hS hT)).obj
        ((unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj E))).IsQuasicoherent := by
    intro i
    unfold DerivedCategory.homologyFunctor at hqcF ⊢
    rw [← dmStackDerivedPullback_eq]
    exact stacksTag08F4DerivedPullbackQcoh g hS hT _ hqcF i
  -- Étale atlas of `T`: the target is a scheme.
  obtain ⟨W, aW, haEt, haSurj⟩ := hT.exists_etale_atlas
  have haSmooth : IsRepresentableWith (HoldsViaSome @Smooth) aW := by
    refine ⟨haEt.1, haEt.2.1, ?_⟩
    intro V v
    obtain ⟨R, hR⟩ := haEt.2.2 V v
    refine ⟨R, ?_⟩
    rw [holdsViaSome_iff_exists] at hR ⊢
    obtain ⟨π, hπ⟩ := hR
    refine ⟨π, ?_⟩
    haveI := hπ
    infer_instance
  let atlasT : SmoothAtlas T.toSchPseudofunctor :=
    { U := W, map := aW, isSmooth := haSmooth, isSurjective := haSurj }
  have hW : IsDeligneMumford (schemeStack W) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W)
  let k : StackInGroupoids.Hom (schemeStack W) S := aW.vcomp g
  have hV : IsDeligneMumford (twoFibreProductStack f k) :=
    dmStackFibreProduct_isDeligneMumford f k hX hS hW
  have hQ : IsDeligneMumford (twoFibreProductStack q aW) :=
    dmStackFibreProduct_isDeligneMumford q aW hP hT hW
  have hcompFk : IsIso ((dmDerivedBaseChangeComparison f k hX hS hW hV).app E) :=
    dmDerivedBaseChange_isIso_of_schemeTarget f k hX hS hW hV hfQCSeparated hfScheme E hsch hE
  have hqcLp' : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(P))) i).obj
      ((Sheaf.ringedToposTotalLeftPullback _ _
        (inducedEtaleRingedToposMorphism p hX hP)).obj E)).IsQuasicoherent := by
    intro i
    rw [← dmStackDerivedPullback_eq]
    exact hqcLp i
  have hqTrue : IsRepresentableWith (fun _ _ _ => True) q := by
    refine ⟨hqScheme.1, hqScheme.2.1, fun V v => ?_⟩
    obtain ⟨R, _⟩ := hqScheme.2.2 V v
    exact ⟨R, trivial⟩
  have hcompQa : IsIso ((dmDerivedBaseChangeComparison
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) aW hP hT hW hQ).app
      ((Sheaf.ringedToposTotalLeftPullback _ _
        (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) hX hP)).obj E)) :=
    dmEtaleBaseChange q aW hP hT hW hQ hqTrue haEt _
  obtain ⟨c, hc⟩ := dmDerivedBaseChange_pasting f g aW hX hS hT hW hP hQ hV
  haveI := dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence c.equivalence hV hQ
  have hcA := hc E
  haveI := hcompQa
  haveI := hcompFk
  have key : IsIso ((Sheaf.ringedToposTotalLeftPullback _ _
      (inducedEtaleRingedToposMorphism aW hT hW)).map
      ((dmDerivedBaseChangeComparison f g hX hS hT hP).app E)) := by
    refine @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ?_ ?_ hcA.symm
    · exact hcompQa
    · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
      · infer_instance
      · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
        · exact hcompFk
        · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ ?_
          · exact mateEquivAppIsIsoOfIsEquivalence _ _ _ _
          · infer_instance
  exact dmSmoothAtlasDerivedPullbackConservative hT atlasT hqcSrc hqcQ _
    (by rw [dmStackDerivedPullback_eq]; exact key)

end HodgeAtoms.Stack
