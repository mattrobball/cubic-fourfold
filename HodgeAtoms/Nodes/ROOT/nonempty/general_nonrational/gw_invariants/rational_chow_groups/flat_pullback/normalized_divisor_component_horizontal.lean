module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component_contained
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Identification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.divisor_chart_generic_point_support
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_map_injective_open_immersion_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import StacksFrontier.AlgebraicGeometry.PullbackSections.Stalk
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Chart computation for the horizontal divisor case: given the common chart data for the
pullback `ψv` of rational functions, a chart generic map `eN` and its lift `ē`, a local chart
`U'` of the divisor with a map `t` to the dense affine open of the target normalization sending
the divisor point to the generic point, and compatibility of the two composite morphisms to
that dense open, the chart pullback of every nonzero rational function has order zero. -/
private theorem flat_pullback_normalized_divisor_component_horizontal_aux
    {U : Scheme.{u}} (s : U) [IsDomain (U.presheaf.stalk s)]
    [IsDiscreteValuationRing (U.presheaf.stalk s)]
    {VN Vν Uψ U' : Scheme.{u}} [AlgebraicGeometry.IsIntegral VN] [AlgebraicGeometry.IsIntegral Vν] [AlgebraicGeometry.IsIntegral Uψ] [AlgebraicGeometry.IsIntegral U']
    [IsAffine VN] [IsAffine Vν] [Nonempty VN] [Nonempty Vν]
    (iψ : Uψ ⟶ VN) (jψ : Uψ ⟶ Vν) [IsOpenImmersion iψ] [IsDominant iψ] [IsDominant jψ]
    (eN : Spec (.of (FractionRing (U.presheaf.stalk s))) ⟶ VN) [IsDominant eN]
    (ē : Spec (.of (FractionRing (U.presheaf.stalk s))) ⟶ Uψ) [IsDominant ē] (hē : ē ≫ iψ = eN)
    (ι' : U' ⟶ U) [IsOpenImmersion ι'] (s' : U') (hι's' : ι' s' = s)
    (ηst' η' : Spec (.of (FractionRing (U.presheaf.stalk s))) ⟶ U')
    (hηst'ι : ηst' ≫ ι' = Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
      (FractionRing (U.presheaf.stalk s)))) ≫ U.fromSpecStalk s)
    (hη'ι' : η' ≫ ι' = Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
      (FractionRing (U.presheaf.stalk s)))) ≫ U.fromSpecStalk s)
    (t : U' ⟶ Vν) (hts' : t s' = genericPoint Vν)
    (hfspec : ē ≫ jψ = ηst' ≫ t)
    (ψv : Vν.functionField →+* VN.functionField)
    (hψeq : ∀ x : Vν.functionField,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap iψ) (ψv x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap jψ) x)
    (ρ : VN.functionField →+* FractionRing (U.presheaf.stalk s))
    (hρ : ∀ σ : Γ(VN, ⊤), ρ (VN.germToFunctionField ⊤ σ) =
      (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom (eN.appTop σ))
    (a : Vν.functionField) (ha0 : a ≠ 0) :
    Ring.ordFrac (U.presheaf.stalk s) (ρ (ψv a)) = 1 := by
    set ηU : Spec (.of (FractionRing (U.presheaf.stalk s))) ⟶ U :=
      Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
        (FractionRing (U.presheaf.stalk s)))) ≫ U.fromSpecStalk s with hηUdef
    have hηst'ιU : ηst' ≫ ι' = ηU := hηst'ι
    have hη'ιU : η' ≫ ι' = ηU := hη'ι'
    -- The generic-point computation for `ηU` as an `appLE` formula.
    have hSpec_appTop : ∀ {R S : CommRingCat.{u}} (φ : R ⟶ S),
        (Scheme.ΓSpecIso R).inv ≫ (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso S).hom = φ := by
      intro R S φ
      have hnat := Scheme.ΓSpecIso_inv_naturality φ
      rw [← Category.assoc, ← hnat, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hηappLE : ∀ (W : U.Opens) (huW : s ∈ W) (hle : ⊤ ≤ ηU ⁻¹ᵁ W) (σ : Γ(U, W)),
        (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom
            (ηU.appLE W ⊤ hle σ) =
          algebraMap (U.presheaf.stalk s) (FractionRing (U.presheaf.stalk s))
            (U.presheaf.germ W s huW σ) := by
      intro W huW hle σ
      have hleA : ⊤ ≤ (U.fromSpecStalk s) ⁻¹ᵁ W := by
        intro x _
        have hmem : (U.fromSpecStalk s).base x ∈ Set.range (U.fromSpecStalk s) := ⟨x, rfl⟩
        rw [Scheme.range_fromSpecStalk] at hmem
        exact hmem.mem_open W.isOpen huW
      have hcomp : ηU.appLE W ⊤ hle =
          (U.fromSpecStalk s).appLE W ⊤ hleA ≫
            (Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
              (FractionRing (U.presheaf.stalk s))))).appTop := by
        change (Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
            (FractionRing (U.presheaf.stalk s)))) ≫ U.fromSpecStalk s).appLE W ⊤ hle = _
        exact (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom (algebraMap
          (U.presheaf.stalk s) (FractionRing (U.presheaf.stalk s))))) (U.fromSpecStalk s)
          W ⊤ ⊤ hleA le_top).symm
      have hstalk : (U.fromSpecStalk s).appLE W ⊤ hleA =
          U.presheaf.germ W s huW ≫ (Scheme.ΓSpecIso (U.presheaf.stalk s)).inv := by
        rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app huW, Category.assoc, Category.assoc,
          ← CategoryTheory.Functor.map_comp]
        have hid : (homOfLE le_top : (U.fromSpecStalk s) ⁻¹ᵁ W ⟶ ⊤).op ≫
            (homOfLE hleA : ⊤ ⟶ (U.fromSpecStalk s) ⁻¹ᵁ W).op = 𝟙 (op ⊤) := rfl
        rw [hid, CategoryTheory.Functor.map_id, Category.comp_id]
      have hmap : ηU.appLE W ⊤ hle ≫
            (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom =
          U.presheaf.germ W s huW ≫
            CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
              (FractionRing (U.presheaf.stalk s))) := by
        rw [hcomp, hstalk, Category.assoc, Category.assoc]
        exact congrArg (U.presheaf.germ W s huW ≫ ·)
          (hSpec_appTop (R := U.presheaf.stalk s)
            (S := .of (FractionRing (U.presheaf.stalk s)))
            (CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
              (FractionRing (U.presheaf.stalk s)))))
      exact ConcreteCategory.congr_hom hmap σ
    -- The comparison ring hom out of the function field of `Spec (Frac stalk)`.
    haveI : IsFractionRing Γ(Spec (.of (FractionRing (U.presheaf.stalk s))), ⊤)
        (Spec (.of (FractionRing (U.presheaf.stalk s)))).functionField :=
      AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen _ ⊤
        (AlgebraicGeometry.isAffineOpen_top _)
    have hΓinj : Function.Injective
        (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom.hom := by
      intro x y hxy
      have h1 : (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).inv.hom
          ((Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom.hom x) = x := by
        simpa using ConcreteCategory.congr_hom
          (CategoryTheory.Iso.hom_inv_id
            (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s))))) x
      have h2 : (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).inv.hom
          ((Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom.hom y) = y := by
        simpa using ConcreteCategory.congr_hom
          (CategoryTheory.Iso.hom_inv_id
            (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s))))) y
      rw [← h1, ← h2, hxy]
    let θ : (Spec (.of (FractionRing (U.presheaf.stalk s)))).functionField →+*
        FractionRing (U.presheaf.stalk s) :=
      IsFractionRing.lift hΓinj
    have hθ : ∀ σ : Γ(Spec (.of (FractionRing (U.presheaf.stalk s))), ⊤),
        θ ((Spec (.of (FractionRing (U.presheaf.stalk s)))).germToFunctionField ⊤ σ) =
          (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom σ := by
      intro σ
      show θ (algebraMap _ _ σ) = _
      exact IsFractionRing.lift_algebraMap hΓinj σ
    haveI : IsDominant (ē ≫ jψ) := inferInstance
    haveI : IsDominant (ηst' ≫ t) := hfspec ▸ inferInstance
    let Θ : Vν.functionField →+* FractionRing (U.presheaf.stalk s) :=
      θ.comp (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ηst' ≫ t)).hom
    -- `Θ` is the chart pullback composed with `ψ`.
    haveI : IsFractionRing Γ(Vν, ⊤) Vν.functionField :=
      AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen
        Vν ⊤
        (AlgebraicGeometry.isAffineOpen_top _)
    haveI : IsFractionRing Γ(VN, ⊤) VN.functionField :=
      AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen
        VN ⊤
        (AlgebraicGeometry.isAffineOpen_top _)
    have hΘeq : Θ = (ρ).comp ψv := by
      apply IsFractionRing.ringHom_ext
        (A := Γ(Vν, ⊤))
      intro r
      rw [RingHom.comp_apply]
      show Θ (Vν.germToFunctionField ⊤ r) =
        ρ (ψv (Vν.germToFunctionField ⊤ r))
      obtain ⟨⟨P, Q⟩, hPQ⟩ := IsLocalization.surj (nonZeroDivisors Γ(VN, ⊤))
        (ψv (Vν.germToFunctionField ⊤ r))
      have hPQ' : ψv (Vν.germToFunctionField ⊤ r) *
            (VN.germToFunctionField ⊤ Q) =
          VN.germToFunctionField ⊤ P := hPQ
      have hQ0 : (Q : Γ(VN, ⊤)) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp Q.property
      have hρg : ∀ σ : Γ(VN, ⊤), ρ
            (VN.germToFunctionField ⊤ σ) =
          (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom (eN.appTop σ) := by
        intro σ
        exact hρ σ
      have hρPQ : ρ
              (ψv (Vν.germToFunctionField ⊤ r)) *
            (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom (eN.appTop Q) =
          (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom (eN.appTop P) := by
        have h1 := congrArg (ρ) hPQ'
        simp only [map_mul] at h1
        rwa [hρg P, hρg Q] at h1
      have hΘg : Θ (Vν.germToFunctionField ⊤ r) =
          (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom
            ((ē ≫ jψ).appTop r) := by
        have happ := ConcreteCategory.congr_hom
          (AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap
            (ηst' ≫ t) ⊤) r
        have happ2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ηst' ≫ t)).hom
              (Vν.germToFunctionField ⊤ r) =
            (Spec (.of (FractionRing (U.presheaf.stalk s)))).germToFunctionField ⊤
              ((ηst' ≫ t).appTop r) := happ
        have htop : (ηst' ≫ t).appTop r = (ē ≫ jψ).appTop r :=
          ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hfspec.symm) r
        show θ ((AlgebraicGeometry.Scheme.Hom.functionFieldMap (ηst' ≫ t)).hom
          (Vν.germToFunctionField ⊤ r)) = _
        rw [happ2, htop]
        exact hθ _
      have hcomp2 : ∀ σ : Γ(VN, ⊤), eN.appTop σ = ē.appTop (iψ.appTop σ) := by
        intro σ
        rw [← hē]
        exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop ē iψ) σ
      have hprod : (ē ≫ jψ).appTop r * eN.appTop Q = eN.appTop P := by
        have hcomp1 : (ē ≫ jψ).appTop r = ē.appTop (jψ.appTop r) :=
          ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop ē jψ) r
        have hmul : jψ.appTop r * iψ.appTop Q = iψ.appTop P := by
          have hj : Uψ.germToFunctionField ⊤ (jψ.appTop r) =
              (AlgebraicGeometry.Scheme.Hom.functionFieldMap jψ)
                (Vν.germToFunctionField ⊤ r) :=
            (ConcreteCategory.congr_hom
              (AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap jψ ⊤) r).symm
          have hiQ : Uψ.germToFunctionField ⊤ (iψ.appTop Q) =
              (AlgebraicGeometry.Scheme.Hom.functionFieldMap iψ)
                (VN.germToFunctionField ⊤ Q) :=
            (ConcreteCategory.congr_hom
              (AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap iψ ⊤) Q).symm
          have hiP : Uψ.germToFunctionField ⊤ (iψ.appTop P) =
              (AlgebraicGeometry.Scheme.Hom.functionFieldMap iψ)
                (VN.germToFunctionField ⊤ P) :=
            (ConcreteCategory.congr_hom
              (AlgebraicGeometry.Scheme.Hom.germToFunctionField_functionFieldMap iψ ⊤) P).symm
          apply Scheme.germToFunctionField_injective Uψ ⊤
          simp only [map_mul]
          rw [hj, hiQ, hiP,
            ← hψeq (Vν.germToFunctionField ⊤ r)]
          simp only [← map_mul]
          rw [hPQ']
        rw [hcomp1, hcomp2 Q]
        simp only [← map_mul]
        rw [hmul, hcomp2 P]
      have hΘPQ : Θ (Vν.germToFunctionField ⊤ r) *
            (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom (eN.appTop Q) =
          (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom (eN.appTop P) := by
        rw [hΘg]
        simp only [← map_mul]
        rw [hprod]
      have hQne : (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom
          (eN.appTop Q) ≠ 0 := by
        have hinj := AlgebraicGeometry.Scheme.Hom.appLE_injective_of_isDominant eN ⊤ ⊤ le_top
        have hne : eN.appTop Q ≠ 0 := by
          intro h0
          have hQQ : (Q : Γ(VN, ⊤)) = 0 :=
            hinj (by rw [map_zero]; exact h0)
          exact hQ0 hQQ
        intro h0
        apply hne
        have h := congrArg
          (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).inv.hom h0
        simpa using h
      exact mul_right_cancel₀ hQne (hΘPQ.trans hρPQ.symm)
    -- Represent `a` by a unit section on an affine open of `Vν`.
    obtain ⟨Wν, hWνaff, ιa, hWνne, hιa, hιaunit⟩ :=
      AlgebraicGeometry.exists_isUnit_germ_eq Vν a ha0
    haveI : Nonempty Wν := hWνne
    have hgenWν : genericPoint Vν ∈ Wν :=
      ((genericPoint_spec Vν).mem_open_set_iff Wν.isOpen).mpr (by simpa using hWνne)
    have hgenη : t (ηst' (genericPoint (Spec (.of (FractionRing (U.presheaf.stalk s)))))) =
        genericPoint Vν := by
      have h2 := (ē ≫ jψ).genericPoint_eq_of_isDominant
      rw [hfspec] at h2
      exact h2
    have hle : ⊤ ≤ (ηst' ≫ t) ⁻¹ᵁ Wν := by
      intro y _
      have hy : y = genericPoint (Spec (.of (FractionRing (U.presheaf.stalk s)))) :=
        Subsingleton.elim _ _
      rw [hy]
      show t (ηst' (genericPoint _)) ∈ Wν
      rw [hgenη]
      exact hgenWν
    have hΘa : Θ a = (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom
        ((ηst' ≫ t).appLE Wν ⊤ hle ιa) := by
      have happ := ConcreteCategory.congr_hom
        (AlgebraicGeometry.Scheme.Hom.appLE_germToFunctionField (ηst' ≫ t) Wν ⊤ hle) ιa
      have happ2 : (Spec (.of (FractionRing (U.presheaf.stalk s)))).germToFunctionField ⊤
            ((ηst' ≫ t).appLE Wν ⊤ hle ιa) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ηst' ≫ t)).hom a := by
        rw [← hιa]
        simp only [ConcreteCategory.comp_apply] at happ ⊢
        exact happ
      show θ ((AlgebraicGeometry.Scheme.Hom.functionFieldMap (ηst' ≫ t)).hom a) = _
      rw [← happ2]
      exact hθ _
    have hle2 : (⊤ : (Spec (.of (FractionRing (U.presheaf.stalk s)))).Opens) ≤
        ηst' ⁻¹ᵁ (t ⁻¹ᵁ Wν) := by
      intro y _
      show t (ηst' y) ∈ Wν
      have hy : y = genericPoint (Spec (.of (FractionRing (U.presheaf.stalk s)))) :=
        Subsingleton.elim _ _
      rw [hy, hgenη]
      exact hgenWν
    set σ' : Γ(U', t ⁻¹ᵁ Wν) := t.appLE Wν (t ⁻¹ᵁ Wν) le_rfl ιa with hσ'def
    have htmem : t s' ∈ Wν := by
      rw [hts']
      exact hgenWν
    have hs'W' : s' ∈ t ⁻¹ᵁ Wν := htmem
    have happcomp : (ηst' ≫ t).appLE Wν ⊤ hle ιa =
        ηst'.appLE (t ⁻¹ᵁ Wν) ⊤ hle2 σ' := by
      have h := Scheme.Hom.appLE_comp_appLE ηst' t Wν (t ⁻¹ᵁ Wν) ⊤ le_rfl hle2
      have h2 := ConcreteCategory.congr_hom h ιa
      simp only [ConcreteCategory.comp_apply] at h2
      exact h2.symm
    -- Compute the stalk at `s` of the section corresponding to `σ'`.
    have hη'eq : η' = ηst' := by
      apply (cancel_mono ι').mp
      rw [hη'ι', hηst'ιU]
    set τ : Γ(U, ι' ''ᵁ (t ⁻¹ᵁ Wν)) := (ι'.appIso (t ⁻¹ᵁ Wν)).inv σ' with hτdef
    have hsΩ'' : s ∈ ι' ''ᵁ (t ⁻¹ᵁ Wν) := ⟨s', hs'W', hι's'⟩
    have hτapp : ι'.appLE (ι' ''ᵁ (t ⁻¹ᵁ Wν)) (t ⁻¹ᵁ Wν)
          (AlgebraicGeometry.Scheme.Hom.preimage_image_eq ι' (t ⁻¹ᵁ Wν)).ge τ = σ' := by
      rw [hτdef, ← AlgebraicGeometry.Scheme.Hom.appIso_hom']
      simpa using ConcreteCategory.congr_hom
        (CategoryTheory.Iso.hom_inv_id (ι'.appIso (t ⁻¹ᵁ Wν))) σ'
    have hleΩ'' : ⊤ ≤ ηU ⁻¹ᵁ (ι' ''ᵁ (t ⁻¹ᵁ Wν)) := by
      intro y _
      show ηU y ∈ ι' ''ᵁ (t ⁻¹ᵁ Wν)
      refine ⟨η' y, ?_, ?_⟩
      · show t (η' y) ∈ Wν
        rw [hη'eq]
        have hy : y = genericPoint (Spec (.of (FractionRing (U.presheaf.stalk s)))) :=
          Subsingleton.elim _ _
        rw [hy, hgenη]
        exact hgenWν
      · show ι' (η' y) = ηU y
        rw [← Scheme.Hom.comp_apply, hη'ιU]
    have hcompη : ι'.appLE (ι' ''ᵁ (t ⁻¹ᵁ Wν)) (t ⁻¹ᵁ Wν)
          (AlgebraicGeometry.Scheme.Hom.preimage_image_eq ι' (t ⁻¹ᵁ Wν)).ge ≫
          ηst'.appLE (t ⁻¹ᵁ Wν) ⊤ hle2 =
        ηU.appLE (ι' ''ᵁ (t ⁻¹ᵁ Wν)) ⊤ hleΩ'' := by
      have h := Scheme.Hom.appLE_comp_appLE ηst' ι' (ι' ''ᵁ (t ⁻¹ᵁ Wν)) (t ⁻¹ᵁ Wν)
        ⊤ (AlgebraicGeometry.Scheme.Hom.preimage_image_eq ι' (t ⁻¹ᵁ Wν)).ge hle2
      simpa [hηst'ιU] using h
    have hsΩ''ι : ι' s' ∈ ι' ''ᵁ (t ⁻¹ᵁ Wν) := by
      rw [hι's']
      exact hsΩ''
    have hgerm : (ι'.stalkMap s').hom
          (U.presheaf.germ (ι' ''ᵁ (t ⁻¹ᵁ Wν)) (ι' s') hsΩ''ι τ) =
        U'.presheaf.germ (t ⁻¹ᵁ Wν) s' hs'W' σ' := by
      have h := ConcreteCategory.congr_hom
        (Scheme.Hom.germ_stalkMap ι' (ι' ''ᵁ (t ⁻¹ᵁ Wν)) s' hsΩ''ι) τ
      rw [← hτapp]
      simp only [Scheme.Hom.appLE, ConcreteCategory.comp_apply,
        U'.presheaf.germ_res_apply]
      exact h
    -- The germ of `σ'` at `s'` is a unit: it is the stalk-map image of the germ of the unit
    -- section `ιa` at the generic point of the selected dense affine open of `ν.source`.
    have hgunits : IsUnit (U'.presheaf.germ (t ⁻¹ᵁ Wν) s' hs'W' σ') := by
      have h1 : U'.presheaf.germ (t ⁻¹ᵁ Wν) s' hs'W' σ' =
          (t.stalkMap s').hom (Vν.presheaf.germ Wν (t s') htmem ιa) := by
        have h := ConcreteCategory.congr_hom
          (Scheme.Hom.germ_stalkMap t Wν s' htmem) ιa
        simpa [hσ'def, Scheme.Hom.appLE] using h.symm
      rw [h1]
      exact RingHom.isUnit_map _ (RingHom.isUnit_map _ hιaunit)
    have hτunitι : IsUnit (U.presheaf.germ (ι' ''ᵁ (t ⁻¹ᵁ Wν)) (ι' s') hsΩ''ι τ) := by
      have hbij : Function.Bijective (ι'.stalkMap s').hom :=
        ConcreteCategory.bijective_of_isIso _
      have h2 : U.presheaf.germ (ι' ''ᵁ (t ⁻¹ᵁ Wν)) (ι' s') hsΩ''ι τ =
          (asIso (ι'.stalkMap s')).inv.hom (U'.presheaf.germ (t ⁻¹ᵁ Wν) s' hs'W' σ') := by
        apply hbij.injective
        rw [hgerm]
        have h := ConcreteCategory.congr_hom
          (CategoryTheory.Iso.inv_hom_id (asIso (ι'.stalkMap s')))
          (U'.presheaf.germ (t ⁻¹ᵁ Wν) s' hs'W' σ')
        simpa using h.symm
      rw [h2]
      exact hgunits.map _
    have hτunit : IsUnit (U.presheaf.germ (ι' ''ᵁ (t ⁻¹ᵁ Wν)) s hsΩ'' τ) :=
      hι's' ▸ hτunitι
    have hΘunit : Θ a = algebraMap (U.presheaf.stalk s) (FractionRing (U.presheaf.stalk s))
        (U.presheaf.germ (ι' ''ᵁ (t ⁻¹ᵁ Wν)) s hsΩ'' τ) := by
      have hΓ1 : (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom
            (ηst'.appLE (t ⁻¹ᵁ Wν) ⊤ hle2 σ') =
          (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom
            (ηU.appLE (ι' ''ᵁ (t ⁻¹ᵁ Wν)) ⊤ hleΩ'' τ) := by
        have h2 := ConcreteCategory.congr_hom hcompη τ
        refine congrArg _ ?_
        rw [← hτapp]
        simpa using h2
      rw [hΘa, happcomp, hΓ1, hηappLE _ hsΩ'' hleΩ'' τ]
    have hΘa2 : Θ a = ρ (ψv a) := by
      rw [hΘeq]
      rfl
    rw [← hΘa2, hΘunit]
    exact Ring.ordFrac_of_isUnit hτunit

/-- Horizontal case for one divisor on the normalization of a reduced inverse-image
component: if the divisor is not contained in the inverse image under the lift `g` of any
proper closed substack of the target normalization source, then every pulled-back rational
function has order zero along it. -/
@[blueprint "flat_pullback_normalized_divisor_component_horizontal"]
theorem flat_pullback_normalized_divisor_component_horizontal
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole g ψ)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (hHoriz : ∀ V : ClosedSubstack ν.source.X, V.objects.prop ≠ ⊤ →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X)) :
    ∀ (u : (substackFunctionField Y W)ˣ),
      divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
        (Additive.ofMul (Units.map
          (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u)) = 0 := by
  classical
  intro u
  -- The rational function on the source of `ν` corresponding to `u`.
  set a : substackFunctionField ν.source ν.sourceWhole :=
    ν.fieldIso (u : substackFunctionField Y W) with ha_def
  have hφa : N.fieldIso
      (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom)
        (u : substackFunctionField Y W)) = ψ a := by
    simp [ha_def, RingHom.comp_apply]
  -- An étale chart of `N.source` reaching `E` at a generic point of a component.
  obtain ⟨U, p, hEt, hSurj⟩ := N.sourceWhole.isDeligneMumford.exists_etale_atlas
  have hEbot : E.dimension ≠ ⊥ := by
    rw [(integerDimensionIndex X N.source Z E (k + (n : ℤ)) hd hE).2.2]
    simp
  obtain ⟨Zc, j, hClosed, e, hCompat, z, hGeneric⟩ :=
    exists_closed_atlas_genericPoint N.source E hEbot U p hEt hSurj
  set s : U := j z with hs_def
  have hIndex := integerDimensionIndex X N.source Z E (k + (n : ℤ)) hd hE
  have hLocal := chart_local_dvr K X (k + (n : ℤ)).toNat Z hIndex.2.1 N E hIndex.2.2
    U p hEt hSurj Zc j hClosed e hCompat z hGeneric
  letI : IsDomain (U.presheaf.stalk s) := hLocal.choose
  letI : IsDiscreteValuationRing (U.presheaf.stalk s) := hLocal.choose_spec
  have hChart := (intrinsicValuation_existsUnique K X Z (k + (n : ℤ)) hd N E hE).choose_spec.1
    U p hEt hSurj Zc j hClosed e hCompat z hGeneric
  -- Unpack the pullback-of-functions datum for `ψ`.
  have hψsub : SubstackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole
      (show (N.sourceWhole.W.toStackOver N.source).toOver ⟶
        (ν.sourceWhole.W.toStackOver ν.source).toOver from
        ClosedSubstack.inclusionOver N.source N.sourceWhole.W ≫ g) ψ := by
    rw [stackFunctionFieldPullback_eq_substack] at hψ
    exact hψ
  rw [substackFunctionFieldPullback_def] at hψsub
  obtain ⟨cψ, Uψ, iψ, jψ, hmodc, hchartc, hopenψ, hdenseψ, hIntψ, hDomIψ, hDomJψ, hψeq⟩ :=
    hψsub
  -- The chart point `s` is generic in `E`.
  have hξs : IsGenericPoint (StackPoints.ofScheme p s) (Set.range E.W.pointsMap) :=
    divisorChartGenericPoint_isGenericPoint N.source E U p hEt hSurj Zc j hClosed e hCompat z
      hGeneric
  -- The order along `E` of the pulled-back unit is the chart order of `ψ a` at `s`.
  have hUn : Ring.ordFrac (U.presheaf.stalk s)
      (chartRationalPullback X Z N U p hEt hSurj s (ψ a)) = 1 := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology ν.source.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.toOver.left) :=
      dmFiniteTypeProperStacks.pointsTopology ν.source.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology ν.sourceWhole.W.toStack
    -- The composite stack morphism from `N.source` to `ν.source` induced by `g`.
    let Φ : StackOver.Hom N.source ν.source :=
      (show N.source.toOver ⟶ ν.source.toOver from
        g ≫ ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W)
    obtain ⟨φΦ, hφΦcont, hφΦmk⟩ := exists_continuous_points_map_mk Φ.left
    -- Horizontality: the generic point of `E` maps to the generic point of `ν.source`.
    have hGen : IsGenericPoint (φΦ (StackPoints.ofScheme p s)) Set.univ := by
      by_contra hnot
      set η := φΦ (StackPoints.ofScheme p s) with hη_def
      set T : Set (dmFiniteTypeProperStacks.points ν.source.X) := closure {η} with hT_def
      obtain ⟨Dcl, hDcl⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible ν.source
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩
        T isClosed_closure isIrreducible_singleton.closure
      obtain ⟨ιD, -, hιDmk⟩ := Dcl.W.exists_isClosedEmbedding_points
      have hιD_eq : ιD = Dcl.W.pointsMap := by
        funext q
        induction q using Quot.ind with
        | _ a => exact hιDmk ⟨a.S, a.isSpecOfField, a.x⟩
      have hDrange : Set.range Dcl.W.pointsMap = T := by
        apply Set.Subset.antisymm
        · rintro _ ⟨q0, rfl⟩
          obtain ⟨⟨Sq, hSq, xq⟩, rfl⟩ := Quot.exists_rep q0
          rw [← hιD_eq, hιDmk ⟨Sq, hSq, xq⟩]
          exact (hDcl ⟨Sq, hSq, xq.obj⟩).mp xq.property
        · intro q hqT
          obtain ⟨⟨Sq, hSq, xq⟩, rfl⟩ := Quot.exists_rep q
          have hxD : Dcl.W.objects.prop ⟨Opposite.op Sq⟩ xq :=
            (hDcl ⟨Sq, hSq, xq⟩).mpr hqT
          refine ⟨Quot.mk _ ⟨Sq, hSq, ⟨xq, hxD⟩⟩, ?_⟩
          rw [← hιD_eq]
          exact hιDmk ⟨Sq, hSq, ⟨xq, hxD⟩⟩
      have hφξ : IsGenericPoint η (Set.range Dcl.W.pointsMap) := by
        show closure ({η} : Set (dmFiniteTypeProperStacks.points ν.source.X)) =
          Set.range Dcl.W.pointsMap
        rw [hDrange, hT_def]
      have hcont : IsContainedInInverseImage Φ.left Dcl.W E.W :=
        isContainedInInverseImage_of_generic_range_pointsMap Φ Dcl E
          (StackPoints.ofScheme p s) φΦ hφΦcont hφΦmk hξs hφξ
      have hproper : Dcl.W.objects.prop ≠ ⊤ := by
        intro htop
        apply hnot
        show closure ({η} : Set (dmFiniteTypeProperStacks.points ν.source.X)) = Set.univ
        apply Set.eq_univ_of_forall
        intro q
        obtain ⟨⟨Sq, hSq, xq⟩, rfl⟩ := Quot.exists_rep q
        have hxD : Dcl.W.objects.prop ⟨Opposite.op Sq⟩ xq := by
          rw [htop]
          trivial
        exact (hDcl ⟨Sq, hSq, xq⟩).mp hxD
      have hcont2 : IsContainedInInverseImage
          ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
            (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) Dcl.W
          (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X) := by
        refine (isContainedInInverseImage_iff _ Dcl.W _).mpr fun Tt x _ => ?_
        have hxE : E.W.objects.prop Tt x.obj := x.property
        have h2 := (isContainedInInverseImage_iff Φ.left Dcl.W E.W).mp hcont Tt x.obj hxE
        have h2' := (inverseImage_prop_iff Φ.left Dcl.W.objects Tt x.obj).mp h2
        exact (inverseImage_prop_iff _ Dcl.W.objects Tt x).mpr h2'
      exact hHoriz Dcl.W hproper hcont2
    -- Generic map for the chart pullback `ρ` at `s`.
    obtain ⟨ρ', pW, eN, hDomEN, hLift, hCoarseMod, hρ'⟩ :=
      chartRationalPullback_genericMap X Z N U p hEt hSurj s
    have hρeq : ρ' = chartRationalPullback X Z N U p hEt hSurj s :=
      (chartRationalPullback_existsUnique X Z N U p hEt hSurj s).unique
        (chartRationalPullback_representedValue X Z N U p hEt hSurj s ρ' pW eN hDomEN
          hLift hCoarseMod hρ')
        (chartRationalPullback_existsUnique X Z N U p hEt hSurj s).choose_spec.1
    -- A modification between strong transformations into an algebraic space is an equality.
    have mod_eq_algSpace : ∀ {F : SchPseudofunctor.{u}}
        {M : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
        {η θ : F.StrongTrans (ofAlgSpace M).toSchPseudofunctor},
        Nonempty (Pseudofunctor.StrongTrans.Modification η θ) → η = θ := by
      intro F M η θ ⟨Γ⟩
      apply strongTrans_eq_of_pt
      intro T x
      exact hom_eq M.obj ((Γ.app ⟨Opposite.op T⟩).toNatTrans.app x)
    -- Coarse data for the two normalization sources.
    let fN : yoneda.obj U ⟶ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).1.left.obj :=
      homOfStrongTrans (pW ≫ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.1.left)
    let fν : yoneda.obj U ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj :=
      homOfStrongTrans (pW ≫
        (((show (N.sourceWhole.W.toStackOver N.source).toOver ⟶
            (ν.sourceWhole.W.toStackOver ν.source).toOver from
            ClosedSubstack.inclusionOver N.source N.sourceWhole.W ≫ g).left) ≫
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left))
    have homOf_ofPresheaf : ∀ {X Y : Scheme.{u}ᵒᵖ ⥤ Type u} (φ : X ⟶ Y),
        homOfStrongTrans (HodgeAtoms.Stack.ofPresheafHom φ) = φ := by
      intro X Y φ
      ext T x
      rfl
    have hfNc : fN ≫ cψ.left.hom = fν := by
      have hmod := hmodc.map fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft pW ⟨Γ⟩).as
      obtain ⟨Γ⟩ := hmod
      ext T x
      show pt (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj
          (((pW.vcomp ((selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom cψ.left.hom))).app ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩) =
        pt (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj
          (((pW.vcomp (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.vcomp
            g.left).vcomp
            (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left)).app
            ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩)
      have hpt := hom_eq (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj
        ((Γ.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
      convert hpt using 2 <;> exact Eq.refl _
    -- The generic point morphism to `U` and its coarse compatibility.
    let ηU : Spec (.of (FractionRing (U.presheaf.stalk s))) ⟶ U :=
      Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
        (FractionRing (U.presheaf.stalk s)))) ≫ U.fromSpecStalk s
    have hηfN : yoneda.map ηU ≫ fN =
        yoneda.map eN ≫ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 := by
      obtain ⟨Γ⟩ := hCoarseMod
      ext T x
      show pt (selectedCoarseDenseAffineOpen N.source N.sourceWhole).1.left.obj
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map
              (Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
                (FractionRing (U.presheaf.stalk s)))) ≫ U.fromSpecStalk s))).vcomp
            (pW.vcomp (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.1.left)).app
            ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩) =
        pt (selectedCoarseDenseAffineOpen N.source N.sourceWhole).1.left.obj
          ((((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map eN ≫
              (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1)).app
            ⟨T⟩).toFunctor.obj ⟨⟨x⟩⟩))
      exact hom_eq (selectedCoarseDenseAffineOpen N.source N.sourceWhole).1.left.obj
        ((Γ.app ⟨T⟩).toNatTrans.app ⟨⟨x⟩⟩)
    -- The coarse points map for `ν.sourceWhole`, and its scheme-point formula.
    let πνS : StackInGroupoids.Hom ν.sourceWhole.W.toStack
        (ofAlgSpace (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left) :=
      (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left
    have discSub : ∀ (P : SchemePresheaf.{u}) (S : Scheme.{u})
        (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op S⟩) (f₁ f₂ : x ⟶ y),
        f₁ = f₂ := by
      intro P S x y f₁ f₂
      cases f₁; cases f₂; congr
    let πνpts : StackPoints ν.sourceWhole.W.toStack →
        Points (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj :=
      Quot.lift
        (fun a => Points.mk ⟨a.S, a.isSpecOfField,
          pt (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj
            (((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.app
              ⟨op a.S⟩).toFunctor.obj a.x)⟩)
        (by
          rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
          refine Points.sound ⟨L, hL, i, j, ?_⟩
          have h1 : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj.map i.op
              (pt (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj
                (((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.app
                  ⟨op a.S⟩).toFunctor.obj a.x)) =
              pt (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj
                (((ofAlgSpace (selectedCoarseDenseAffineOpen ν.source
                    ν.sourceWhole).1.left).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
                  (((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.app
                    ⟨op a.S⟩).toFunctor.obj a.x)) :=
            (pt_map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj i _).symm
          have h2 : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj.map j.op
              (pt (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj
                (((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.app
                  ⟨op b.S⟩).toFunctor.obj b.x)) =
              pt (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj
                (((ofAlgSpace (selectedCoarseDenseAffineOpen ν.source
                    ν.sourceWhole).1.left).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
                  (((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.app
                    ⟨op b.S⟩).toFunctor.obj b.x)) :=
            (pt_map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj j _).symm
          rw [h1, h2]
          exact hom_eq (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj
            ((Cat.Hom.toNatIso (πνS.naturality i.op.toLoc)).inv.app a.x ≫
              (πνS.app ⟨op L⟩).toFunctor.map e.hom ≫
              (Cat.Hom.toNatIso (πνS.naturality j.op.toLoc)).hom.app b.x))
    have hπ_scheme : ∀ {T : Scheme.{u}}
        (t : StackInGroupoids.Hom (schemeStack T) ν.sourceWhole.W.toStack) (y : T),
        πνpts (StackPoints.ofScheme t y) =
          Points.map (homOfStrongTrans
            (t.vcomp (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left))
            (schemePoint T y) := by
      intro T t y
      let c := T.fromSpecResidueField y
      simp only [schemePoint_eq, Points.map_mk]
      show Points.mk (FieldPoint.mk (Spec (T.residueField y)) _ _) =
        Points.mk (FieldPoint.mk (Spec (T.residueField y)) _ _)
      congr 1
      refine congrArg (FieldPoint.mk (Spec (T.residueField y)) _) ?_
      let idObj : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
        ULift.up (Discrete.mk (𝟙 T))
      let cObj : (schemeStack T).toSchPseudofunctor.obj ⟨op (Spec (T.residueField y))⟩ :=
        ULift.up (Discrete.mk c)
      have hcomp_id : ((schemeStack T).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idObj ≅
          cObj :=
        ⟨homOfEq (yoneda.obj T) (Category.comp_id c),
         homOfEq (yoneda.obj T) (Category.comp_id c).symm,
         discSub _ _ _ _ _ _, discSub _ _ _ _ _ _⟩
      have hnat := (Cat.Hom.toNatIso (t.naturality c.op.toLoc)).inv.app idObj
      exact hom_eq (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj
        (((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.app
          ⟨op (Spec (T.residueField y))⟩).toFunctor.map
          (hnat ≫ (t.app ⟨op (Spec (T.residueField y))⟩).toFunctor.map hcomp_id.hom))
    have hπ_cont : Continuous πνpts := by
      refine continuous_iSup_dom.2 fun T => continuous_iSup_dom.2 fun t => ?_
      rw [continuous_coinduced_dom]
      have hfun : πνpts ∘ StackPoints.ofScheme t =
          fun y : T => Points.map (homOfStrongTrans
            (t.vcomp (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left))
            (schemePoint T y) :=
        funext (hπ_scheme t)
      rw [hfun]
      exact continuous_iSup_rng (i := T)
        (continuous_iSup_rng
          (i := homOfStrongTrans (Pseudofunctor.StrongTrans.vcomp t πνS))
          continuous_coinduced_rng)
    have hCoarseν : coarseModuliSpaceDMStack (ν.sourceWhole.W.toStackOver ν.source)
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.2.1
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.2.2.1
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.2.2.2.1
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left :=
      (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.2.2.2.2.1
    have hπ_surj : Function.Surjective πνpts := by
      intro z
      induction z using Points.ind with
      | mk a =>
        rcases a with ⟨S, ⟨R, hR, ⟨e⟩⟩, m⟩
        let : Field R := hR.toField
        let K := AlgebraicClosure R
        let i : Spec (.of K) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ e.inv
        let m' : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj.obj
            (op (Spec (.of K))) :=
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj.map i.op m
        obtain ⟨x, hq⟩ := hCoarseν.2.exists_obj K m'
        let w : StackPoints ν.sourceWhole.W.toStack :=
          Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, x⟩
        refine ⟨w, ?_⟩
        have hpm : pt (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj
            (((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.app
              ⟨op (Spec (.of K))⟩).toFunctor.obj x) = m' := hq
        show Points.mk _ = Points.mk _
        refine Points.sound ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩,
          𝟙 _, i, ?_⟩
        simp [m', hpm]
    -- The image point of `s` in `ν.sourceWhole`, and its genericity.
    let tW : StackInGroupoids.Hom (schemeStack U) ν.sourceWhole.W.toStack :=
      pW.vcomp ((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.vcomp g.left)
    let ηW : dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack :=
      StackPoints.ofScheme tW s
    have hmap : ν.sourceWhole.W.pointsMap ηW = φΦ (StackPoints.ofScheme p s) := by
      have hpreps : StackPoints.ofScheme p s =
          Quot.mk _ ⟨Spec (U.residueField s), ⟨U.residueField s, Field.toIsField _,
            ⟨Iso.refl _⟩⟩,
            (N.source.X.toSchPseudofunctor.map (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((p.app (.mk (op U))).toFunctor.obj
                (ULift.up (Discrete.mk (𝟙 U))))⟩ := rfl
      obtain ⟨Γlift⟩ := hLift
      have hm := (Γlift.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U)))
      letI : IsIso hm := (N.source.X.isGroupoid U).all_isIso _
      have iso0 : ((pW.vcomp
              (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left).app
            ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) ≅
          (p.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) :=
        ⟨hm, inv hm, IsIso.hom_inv_id hm, IsIso.inv_hom_id hm⟩
      show ν.sourceWhole.W.pointsMap (StackPoints.ofScheme tW s) =
        φΦ (StackPoints.ofScheme p s)
      rw [ClosedSubstack.pointsMap_ofScheme]
      erw [hpreps,
        hφΦmk ⟨Spec (U.residueField s), ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (N.source.X.toSchPseudofunctor.map (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
            ((p.app (.mk (op U))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))))⟩]
      have hLHSrep : StackPoints.ofScheme
            (tW.vcomp (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) s =
          Quot.mk _ ⟨Spec (U.residueField s), ⟨U.residueField s, Field.toIsField _,
            ⟨Iso.refl _⟩⟩,
            (ν.source.X.toSchPseudofunctor.map (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
              (((tW.vcomp (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left).app
                (.mk (op U))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))))⟩ := rfl
      rw [hLHSrep]
      have hgNat : (g.left.app ⟨op (Spec (U.residueField s))⟩).toFunctor.obj
            ((N.source.X.toSchPseudofunctor.map
              (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
              (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.app
                ⟨op U⟩).toFunctor.obj
                ((pW.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U)))))) ≅
          (ν.sourceWhole.W.toStack.toSchPseudofunctor.map
              (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
            ((g.left.app ⟨op U⟩).toFunctor.obj
              (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.app
                ⟨op U⟩).toFunctor.obj
                ((pW.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U)))))) :=
        (Cat.Hom.toNatIso (g.left.naturality (U.fromSpecResidueField s).op.toLoc)).app _
      have hinclNat : ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.app
            ⟨op (Spec (U.residueField s))⟩).toFunctor.obj
            ((ν.sourceWhole.W.toStack.toSchPseudofunctor.map
              (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((g.left.app ⟨op U⟩).toFunctor.obj
                (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.app
                  ⟨op U⟩).toFunctor.obj
                  ((pW.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))))))) ≅
          (ν.source.X.toSchPseudofunctor.map
              (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
            (((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.app ⟨op U⟩).toFunctor.obj
              ((g.left.app ⟨op U⟩).toFunctor.obj
                (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.app
                  ⟨op U⟩).toFunctor.obj
                  ((pW.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))))))) :=
        (Cat.Hom.toNatIso
          ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.naturality
            (U.fromSpecResidueField s).op.toLoc)).app _
      refine Quot.sound ⟨Spec (U.residueField s),
        ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
          (ν.source.X.toSchPseudofunctor.mapId (.mk (op (Spec (U.residueField s)))))).app _ ≪≫
        (hinclNat.symm ≪≫
          ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.app
            (.mk (op (Spec (U.residueField s))))).toFunctor.mapIso
            (hgNat.symm ≪≫
              (g.left.app (.mk (op (Spec (U.residueField s))))).toFunctor.mapIso
                ((N.source.X.toSchPseudofunctor.map
                  (U.fromSpecResidueField s).op.toLoc).toFunctor.mapIso iso0))) ≪≫
        (Cat.Hom.toNatIso
          (ν.source.X.toSchPseudofunctor.mapId (.mk (op (Spec (U.residueField s)))))).symm.app _
    have hηWgen : IsGenericPoint ηW Set.univ := by
      have hιrange : Set.range ν.sourceWhole.W.pointsMap = Set.univ := by
        apply Set.eq_univ_of_forall
        intro q
        obtain ⟨⟨Sq, hSq, xq⟩, rfl⟩ := Quot.exists_rep q
        obtain ⟨ιD, -, hιDmk⟩ := ν.sourceWhole.W.exists_isClosedEmbedding_points
        have hιD_eq : ιD = ν.sourceWhole.W.pointsMap := by
          funext q0
          induction q0 using Quot.ind with
          | _ a => exact hιDmk ⟨a.S, a.isSpecOfField, a.x⟩
        have hxD : ν.sourceWhole.W.objects.prop ⟨op Sq⟩ xq := by
          rw [ν.source_is_whole]
          trivial
        refine ⟨Quot.mk _ ⟨Sq, hSq, ⟨xq, hxD⟩⟩, ?_⟩
        rw [← hιD_eq]
        exact hιDmk ⟨Sq, hSq, ⟨xq, hxD⟩⟩
      obtain ⟨ιD, hιDemb, hιDmk⟩ := ν.sourceWhole.W.exists_isClosedEmbedding_points
      have hιD_eq : ιD = ν.sourceWhole.W.pointsMap := by
        funext q
        induction q using Quot.ind with
        | _ a => exact hιDmk ⟨a.S, a.isSpecOfField, a.x⟩
      have hgenrange : IsGenericPoint (ν.sourceWhole.W.pointsMap ηW)
          (Set.range ν.sourceWhole.W.pointsMap) := by
        show closure ({ν.sourceWhole.W.pointsMap ηW} :
          Set (dmFiniteTypeProperStacks.points ν.source.X)) =
          Set.range ν.sourceWhole.W.pointsMap
        rw [hmap, hιrange]
        exact hGen.def
      show closure ({ηW} : Set (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack)) =
        Set.univ
      apply Set.eq_univ_of_forall
      intro q
      rw [hιDemb.isEmbedding.closure_eq_preimage_closure_image]
      have hcl : closure ({ιD ηW} :
          Set (dmFiniteTypeProperStacks.points ν.source.X)) = Set.range ιD := by
        rw [hιD_eq]
        exact hgenrange
      show ιD q ∈ closure (ιD '' {ηW})
      rw [Set.image_singleton, hcl]
      exact ⟨q, rfl⟩
    have hπgen : IsGenericPoint (πνpts ηW) Set.univ := by
      show closure ({πνpts ηW} :
        Set (Points (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj)) =
        Set.univ
      apply Set.eq_univ_of_forall
      intro q
      obtain ⟨w, hw⟩ := hπ_surj q
      have hwcl : w ∈ closure ({ηW} :
          Set (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack)) := by
        rw [hηWgen.def]
        exact Set.mem_univ w
      have h1 : πνpts w ∈ πνpts '' closure ({ηW} :
          Set (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack)) :=
        ⟨w, hwcl, rfl⟩
      have h2 := image_closure_subset_closure_image (s := ({ηW} :
        Set (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack))) hπ_cont h1
      have himg2 : πνpts '' {ηW} = {πνpts ηW} := Set.image_singleton
      rw [← hw]
      exact himg2 ▸ h2
    -- The coarse morphism from `U` to `Mν` agrees with the `tW` composite.
    have hfνeq : fν = homOfStrongTrans (tW.vcomp πνS) := by
      have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification (tW.vcomp πνS)
          (pW ≫ (((show (N.sourceWhole.W.toStackOver N.source).toOver ⟶
              (ν.sourceWhole.W.toStackOver ν.source).toOver from
              ClosedSubstack.inclusionOver N.source N.sourceWhole.W ≫ g).left) ≫
            (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left))) :=
        ⟨(Pseudofunctor.StrongTrans.associator pW _ _).hom.as⟩
      have heq := mod_eq_algSpace hmod
      exact (congrArg homOfStrongTrans heq).symm
    have hfνpt : Points.map fν (schemePoint U s) = πνpts ηW := by
      rw [hfνeq]
      exact (hπ_scheme tW s).symm
    -- Pullback of the dense open `Vν` along `fν`, and a point over `s`.
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.2.2.2.2.2.1.2.2
    have hjν : (@IsOpenImmersion).presheaf
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 :=
      (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.2.2.2.2.2.2.1
    let Rν : Scheme := hjν.rep.pullback fν
    let ιRν : Rν ⟶ U := hjν.rep.snd fν
    let tRν : Rν ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
      hjν.rep.fst' fν
    have hιRνopen : IsOpenImmersion ιRν := hjν.property_snd fν
    have htRν : yoneda.map tRν ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 =
        yoneda.map ιRν ≫ fν := by
      show yoneda.map (hjν.rep.fst' fν) ≫
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 =
        yoneda.map (hjν.rep.snd fν) ≫ fν
      simpa [hjν.rep.map_fst' fν] using hjν.rep.w fν
    have hπrange : πνpts ηW ∈
        Set.range (Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1) := by
      have hopenrange : IsOpen
          (Set.range (Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1)) :=
        presheafOpen_range_isOpen _ hjν
      have hnonempty : (Set.range
          (Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1)).Nonempty :=
        ⟨Points.map _ (schemePoint _ (genericPoint _)), ⟨schemePoint _ _, rfl⟩⟩
      by_contra hnot
      have hcl : closure ({πνpts ηW} :
          Set (Points (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj)) ⊆
          (Set.range
            (Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1))ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr hnot) (isClosed_compl_iff.mpr hopenrange)
      rw [hπgen.def] at hcl
      obtain ⟨x, hx⟩ := hnonempty
      exact hcl (Set.mem_univ x) hx
    obtain ⟨sRν, hsRν⟩ : ∃ sRν : Rν, ιRν sRν = s := by
      have hpre := chartPreimage_eq_sndRange
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 hjν.rep fν
      have hmem : s ∈ (fun y : U => Points.map fν (schemePoint U y)) ⁻¹'
          Set.range (Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1) := by
        show Points.map fν (schemePoint U s) ∈
          Set.range (Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1)
        rw [hfνpt]
        exact hπrange
      rw [hpre] at hmem
      exact hmem
    -- Restrict the chart to the irreducible component of `s` and an affine open.
    have hNormalU : IsNormalScheme U := N.normal U p hEt hSurj
    letI : IsNormalScheme U := hNormalU
    let fU : U ⟶ Spec (CommRingCat.of K) := N.source.str
      ((p.app (.mk (op U))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))))
    have hfU : LocallyOfFiniteType fU :=
      HodgeAtoms.Stack.IntegralSubstack.chart_locallyOfFiniteType
        N.source N.sourceWhole.isFiniteType U p hEt
    letI : LocallyOfFiniteType fU := hfU
    letI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian fU
    have hUdomain : ∀ x : U, IsDomain (U.presheaf.stalk x) ∧
        IsIntegrallyClosed (U.presheaf.stalk x) :=
      fun x => ⟨inferInstance, inferInstance⟩
    let C : Set U := irreducibleComponent s
    have hC : C ∈ irreducibleComponents U := irreducibleComponent_mem_irreducibleComponents s
    obtain ⟨hCOpen, hCIntegral, hCNormal⟩ :=
      irreducible_component_open_integral U hUdomain C hC
    let Ic : U.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal
      ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩
    let Vc : Scheme := Ic.subscheme
    let jc : Vc ⟶ U := Ic.subschemeι
    have hjcRange : Set.range jc = C := by
      change Set.range Ic.subschemeι = C
      rw [Scheme.IdealSheafData.range_subschemeι]
      rfl
    have hjcOpen : IsOpenImmersion jc :=
      Hironaka.Resolution.isOpenImmersion_of_isClosedImmersion_of_isOpen_range jc
        (hjcRange ▸ hCOpen)
    have hsC : s ∈ C := mem_irreducibleComponent
    have hsinter : s ∈ Set.range ιRν ∩ Set.range jc :=
      ⟨⟨sRν, hsRν⟩, hjcRange ▸ hsC⟩
    have hopeninter : IsOpen (Set.range ιRν ∩ Set.range jc) :=
      hιRνopen.isOpen_range.inter hjcOpen.isOpen_range
    obtain ⟨Ω'set, ⟨Ω'Opens, hΩ'Opensaff, rfl⟩, hsΩ', hΩ'sub⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open hsinter hopeninter
    let Ω' : U.Opens := Ω'Opens
    let U' : Scheme := Ω'.toScheme
    let ι' : U' ⟶ U := Ω'.ι
    haveI hι'open : IsOpenImmersion ι' := inferInstanceAs (IsOpenImmersion Ω'.ι)
    let s' : U' := ⟨s, hsΩ'⟩
    have hι'range : ∀ y : U', ι' y ∈ Set.range ιRν ∩ Set.range jc := fun y =>
      hΩ'sub y.2
    let ιR' : U' ⟶ Rν := IsOpenImmersion.lift ιRν ι' (fun y hy => by
      obtain ⟨y', rfl⟩ := hy
      exact (hι'range y').1)
    have hιR'ι : ιR' ≫ ιRν = ι' := IsOpenImmersion.lift_fac _ _ _
    have hιR'open : IsOpenImmersion ιR' := by
      have hcomp : IsOpenImmersion (ιR' ≫ ιRν) := hιR'ι.symm ▸ inferInstance
      letI := hcomp
      letI : IsOpenImmersion ιRν := hιRνopen
      exact IsOpenImmersion.of_comp ιR' ιRν
    let t : U' ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
      ιR' ≫ tRν
    have htjν : yoneda.map t ≫
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 =
        yoneda.map ι' ≫ fν := by
      calc yoneda.map t ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
          = yoneda.map ιR' ≫ (yoneda.map tRν ≫
              (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1) := by
            simp only [t, Functor.map_comp, CategoryTheory.Category.assoc]
        _ = yoneda.map ιR' ≫ (yoneda.map ιRν ≫ fν) := by rw [htRν]
        _ = yoneda.map ι' ≫ fν := by
            rw [← CategoryTheory.Category.assoc, ← Functor.map_comp, hιR'ι]
    haveI : Nonempty U' := ⟨s'⟩
    haveI : AlgebraicGeometry.IsIntegral U' := by
      let ιVc : U' ⟶ Vc := IsOpenImmersion.lift jc ι' (fun y hy => by
        obtain ⟨y', rfl⟩ := hy
        exact (hι'range y').2)
      have hιVcopen : IsOpenImmersion ιVc := by
        have hcomp : IsOpenImmersion (ιVc ≫ jc) :=
          (IsOpenImmersion.lift_fac jc ι' _).symm ▸ inferInstance
        letI := hcomp
        letI : IsOpenImmersion jc := hjcOpen
        exact IsOpenImmersion.of_comp ιVc jc
      letI : AlgebraicGeometry.IsIntegral Vc := hCIntegral
      exact isIntegral_of_isOpenImmersion ιVc
    haveI : IsAffine U' := hΩ'Opensaff
    haveI : IsLocallyNoetherian U' :=
      inferInstanceAs (IsLocallyNoetherian Ω'.toScheme)
    let η' : Spec (.of (FractionRing (U.presheaf.stalk s))) ⟶ U' :=
      IsOpenImmersion.lift ι' ηU (fun y hy => by
        obtain ⟨y', rfl⟩ := hy
        have hspec : (U.fromSpecStalk s).base
            ((Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
              (FractionRing (U.presheaf.stalk s))))).base y') ⤳ s := by
          have hmem : (U.fromSpecStalk s).base
              ((Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
                (FractionRing (U.presheaf.stalk s))))).base y') ∈
              Set.range (U.fromSpecStalk s) := ⟨_, rfl⟩
          rwa [Scheme.range_fromSpecStalk] at hmem
        have hmem : ηU y' ∈ (Ω' : Set U) := hspec.mem_open Ω'.isOpen hsΩ'
        exact ⟨⟨ηU y', hmem⟩, rfl⟩)
    have hη'ι' : η' ≫ ι' = ηU := IsOpenImmersion.lift_fac _ _ _
    have hts' : t s' = genericPoint (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 := by
      have hinj : Function.Injective (fun w =>
          Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
            (schemePoint _ w)) := by
        intro w1 w2 hEq
        have hmono : Mono (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 := by
          apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hjν
          intro _ _ g _
          exact inferInstance
        have hEq2 : Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
            (Points.mk ⟨Spec ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.residueField w1),
              ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w1⟩) =
          Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
            (Points.mk ⟨Spec ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.residueField w2),
              ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w2⟩) := by
          simpa only [schemePoint_eq] using hEq
        rw [Points.map_mk, Points.map_mk] at hEq2
        obtain ⟨L, hL, i, i2, he⟩ := (points_mk_eq_iff
          (X := (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj)
          (a := ⟨Spec ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.residueField w1),
            ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app _
              ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w1))⟩)
          (b := ⟨Spec ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.residueField w2),
            ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app _
              ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w2))⟩)).1 hEq2
        have he2 : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app (op L)
            (i ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w1) =
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app (op L)
            (i2 ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w2) := by
          calc (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app (op L)
                (i ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w1)
              = (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj.map i.op
                ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app _
                  ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w1)) :=
              ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1).naturality_apply
                i.op _
            _ = (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj.map i2.op
                ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app _
                  ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w2)) :=
              he
            _ = (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app (op L)
                (i2 ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w2) :=
              (((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1).naturality_apply
                i2.op _).symm
        have heq : i ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w1 =
            i2 ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w2 := by
          apply yoneda.map_injective
          apply (cancel_mono (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1).mp
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
          exact he2
        obtain ⟨l0⟩ := (isSpecOfField_subsingleton hL).2
        calc w1 = (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField
              w1 (i l0) :=
            (Scheme.fromSpecResidueField_apply w1 (i l0)).symm
          _ = (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField
              w2 (i2 l0) := by
            rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, heq]
          _ = w2 := Scheme.fromSpecResidueField_apply w2 (i2 l0)
      apply hinj
      show Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
          (schemePoint _ (t s')) =
        Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
          (schemePoint _ (genericPoint _))
      have h1 : Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
          (schemePoint _ (t s')) = πνpts ηW := by
        rw [← hfνpt, ← schemePoint_map, ← pointsMap_comp, htjν, pointsMap_comp,
          schemePoint_map]
        rfl
      have h2 : Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
          (schemePoint _ (genericPoint _)) = πνpts ηW := by
        have hsp : ∀ {T : Scheme.{u}} (u : yoneda.obj T ⟶
            (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj)
            (w : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1) (t : T),
            Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
                (schemePoint _ w) = Points.map u (schemePoint T t) ↔
              ∃ p : hjν.rep.pullback u, hjν.rep.fst' u p = w ∧ hjν.rep.snd u p = t := by
          intro T u w t
          constructor
          · intro heq
            let xy : Spec ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.residueField w) ⟶
                (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
              (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.fromSpecResidueField w
            let xz : Spec (T.residueField t) ⟶ T := T.fromSpecResidueField t
            obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff
              (X := (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj)
              (a := ⟨Spec ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.residueField w),
                ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
                ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app _ xy)⟩)
              (b := ⟨Spec (T.residueField t), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
                (u.app _ xz)⟩)).1
              (by simpa only [schemePoint_eq, Points.map_mk, xy, xz] using heq)
            have hEq : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app (op L)
                (i ≫ xy) = u.app (op L) (k ≫ xz) := by
              calc (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app (op L)
                    (i ≫ xy)
                  = (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1.app (op L)
                    ((yoneda.obj _).map i.op xy) := by simp
                _ = (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj.map i.op
                    (((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1).app _ xy) := by
                    simpa using ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1).naturality_apply i.op xy
                _ = (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj.map k.op
                    (u.app _ xz) := he
                _ = u.app (op L) ((yoneda.obj T).map k.op xz) := by
                    simpa using (u.naturality_apply k.op xz).symm
                _ = u.app (op L) (k ≫ xz) := by simp
            have hnat : yoneda.map (i ≫ xy) ≫
                  (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 =
                yoneda.map (k ≫ xz) ≫ u := by
              apply yonedaEquiv.injective
              rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map,
                yonedaEquiv_yoneda_map]
              exact hEq
            let ℓ : L ⟶ hjν.rep.pullback u := hjν.rep.lift' (i ≫ xy) (k ≫ xz) hnat
            let ptL : L := Classical.choice (isSpecOfField_subsingleton hL).2
            refine ⟨ℓ ptL, ?_, ?_⟩
            · rw [← Scheme.Hom.comp_apply ℓ (hjν.rep.fst' u),
                hjν.rep.lift'_fst (i ≫ xy) (k ≫ xz) hnat, Scheme.Hom.comp_apply]
              exact Scheme.fromSpecResidueField_apply w (i ptL)
            · rw [← Scheme.Hom.comp_apply ℓ (hjν.rep.snd u),
                hjν.rep.lift'_snd (i ≫ xy) (k ≫ xz) hnat, Scheme.Hom.comp_apply]
              exact Scheme.fromSpecResidueField_apply t (k ptL)
          · rintro ⟨p, hpy, hpz⟩
            have hw : yoneda.map (hjν.rep.fst' u) ≫
                  (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 =
                yoneda.map (hjν.rep.snd u) ≫ u := by
              simpa [hjν.rep.map_fst' u] using hjν.rep.w u
            calc Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
                  (schemePoint _ w)
                = Points.map (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
                    (schemePoint _ (hjν.rep.fst' u p)) := by rw [hpy]
              _ = Points.map u (schemePoint T (hjν.rep.snd u p)) := by
                  rw [← schemePoint_map (hjν.rep.fst' u) p,
                    ← schemePoint_map (hjν.rep.snd u) p, ← pointsMap_comp, hw,
                    pointsMap_comp]
              _ = Points.map u (schemePoint T t) := by rw [hpz]
        have hchart_open : ∀ {W : Set (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1},
            IsOpen W →
            IsOpen ((fun w => Points.map
              (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
              (schemePoint _ w)) '' W) := by
          intro W hW
          rw [isOpen_iSup_iff]
          intro U₀
          rw [isOpen_iSup_iff]
          intro u
          rw [isOpen_coinduced]
          have hset : (fun z : U₀ => Points.map u (schemePoint U₀ z)) ⁻¹'
                ((fun w => Points.map
                  (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
                  (schemePoint _ w)) '' W) =
              hjν.rep.snd u '' (hjν.rep.fst' u ⁻¹' W) := by
            ext z
            constructor
            · intro hz
              obtain ⟨w, hwW, hwz⟩ := hz
              obtain ⟨p, hpw, hpz⟩ := (hsp u w z).1 hwz
              refine ⟨p, ?_, hpz⟩
              rw [Set.mem_preimage, hpw]
              exact hwW
            · intro hz
              obtain ⟨p, hp, rfl⟩ := hz
              refine ⟨hjν.rep.fst' u p, hp, ?_⟩
              exact (hsp u (hjν.rep.fst' u p) (hjν.rep.snd u p)).2 ⟨p, rfl, rfl⟩
          rw [hset]
          have hpre : IsOpen (hjν.rep.fst' u ⁻¹' W) :=
            hW.preimage (hjν.rep.fst' u).continuous
          have hsnd : IsOpenImmersion (hjν.rep.snd u) := hjν.property_snd u
          letI := hsnd
          exact (AlgebraicGeometry.Scheme.Hom.isOpenEmbedding _).isOpenMap _ hpre
        have hgenV : IsGenericPoint (t s') Set.univ := by
          rw [isGenericPoint_def, ← dense_iff_closure_eq, dense_iff_inter_open]
          intro U hUopen hUne
          have hOopen : IsOpen
              ((fun w => Points.map
                (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
                (schemePoint _ w)) '' U) :=
            hchart_open hUopen
          have hOne : ((fun w => Points.map
                (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
                (schemePoint _ w)) '' U).Nonempty := hUne.image _
          have hmem : πνpts ηW ∈
              (fun w => Points.map
                (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
                (schemePoint _ w)) '' U := by
            by_contra hnot
            have hcl : closure ({πνpts ηW} :
                Set (Points (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1.left.obj)) ⊆
                ((fun w => Points.map
                  (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
                  (schemePoint _ w)) '' U)ᶜ :=
              closure_minimal (Set.singleton_subset_iff.mpr hnot)
                (isClosed_compl_iff.mpr hOopen)
            rw [hπgen.def] at hcl
            obtain ⟨x, hx⟩ := hOne
            exact hcl (Set.mem_univ x) hx
          obtain ⟨w, hwU, hw⟩ := hmem
          have hwt : w = t s' := hinj (hw.trans h1.symm)
          exact ⟨t s', hwt ▸ hwU, Set.mem_singleton_iff.mpr rfl⟩
        have hts'eq : t s' = genericPoint _ := IsGenericPoint.eq hgenV (genericPoint_spec _)
        rw [← hts'eq]
        exact h1
      rw [h1, h2]
    -- Abbreviations for the two selected coarse dense affine opens.
    haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 := (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    haveI : IsAffine (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 := (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
    haveI : IsAffine (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 := (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).1
    haveI : AlgebraicGeometry.IsIntegral Uψ := hIntψ
    haveI : IsOpenImmersion iψ := hopenψ
    haveI : IsDominant iψ := hDomIψ
    haveI : IsDominant jψ := hDomJψ
    haveI : IsDominant eN := hDomEN
    -- The lift `ē` of the chart generic map `eN` through the open immersion `iψ`.
    have heNgen : eN (genericPoint (Spec (.of (FractionRing (U.presheaf.stalk s))))) =
        genericPoint (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 :=
      eN.genericPoint_eq_of_isDominant
    have hgenmem : genericPoint (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 ∈ Set.range iψ := by
      have hopenrange : IsOpen (Set.range iψ) := hopenψ.isOpen_range
      have hne : (Set.range iψ).Nonempty :=
        ⟨iψ (genericPoint Uψ), ⟨genericPoint Uψ, rfl⟩⟩
      by_contra hnot
      have hcl : closure ({genericPoint (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1} : Set (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1) ⊆ (Set.range iψ)ᶜ :=
        closure_minimal (Set.singleton_subset_iff.mpr hnot) (isClosed_compl_iff.mpr hopenrange)
      rw [(genericPoint_spec (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1).def] at hcl
      obtain ⟨x, hx⟩ := hne
      exact hcl (Set.mem_univ x) hx
    let ē : Spec (.of (FractionRing (U.presheaf.stalk s))) ⟶ Uψ :=
      IsOpenImmersion.lift iψ eN (fun y hy => by
        obtain ⟨y', rfl⟩ := hy
        refine ⟨genericPoint Uψ, ?_⟩
        rw [Subsingleton.elim y' (genericPoint _), heNgen,
          genericPoint_eq_of_isOpenImmersion iψ])
    have hē : ē ≫ iψ = eN := IsOpenImmersion.lift_fac _ _ _
    haveI : IsDominant ē := by
      rw [isDominant_iff_genericPoint_eq]
      apply (Scheme.Hom.isOpenEmbedding iψ).injective
      show iψ (ē (genericPoint _)) = iψ (genericPoint Uψ)
      rw [← Scheme.Hom.comp_apply, hē, heNgen, genericPoint_eq_of_isOpenImmersion iψ]
    -- The lift `ηst` of `fromSpecStalk s` to `U'`, and its composite with the generic point map.
    let ηst : Spec (.of (U.presheaf.stalk s)) ⟶ U' :=
      IsOpenImmersion.lift ι' (U.fromSpecStalk s) (fun y hy => by
        obtain ⟨q, rfl⟩ := hy
        have hspec : (U.fromSpecStalk s) q ⤳ s := by
          have hmem : (U.fromSpecStalk s) q ∈ Set.range (U.fromSpecStalk s) := ⟨q, rfl⟩
          rwa [Scheme.range_fromSpecStalk] at hmem
        have hmem : (U.fromSpecStalk s) q ∈ (Ω' : Set U) := hspec.mem_open Ω'.isOpen hsΩ'
        exact ⟨⟨(U.fromSpecStalk s) q, hmem⟩, rfl⟩)
    have hηst : ηst ≫ ι' = U.fromSpecStalk s := IsOpenImmersion.lift_fac _ _ _
    let ηst' : Spec (.of (FractionRing (U.presheaf.stalk s))) ⟶ U' :=
      Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk s)
        (FractionRing (U.presheaf.stalk s)))) ≫ ηst
    have hηst'ι : ηst' ≫ ι' = ηU := by
      rw [Category.assoc, hηst]
    -- The two morphisms `Spec (Frac stalk) ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1` agree: both have the same composite to the
    -- coarse space.
    have hfspec : ē ≫ jψ = ηst' ≫ t := by
      haveI : Mono (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 := by
        apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hjν
        intro _ _ g _
        exact inferInstance
      apply yoneda.map_injective
      apply (cancel_mono (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1).mp
      calc yoneda.map (ē ≫ jψ) ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1
          = yoneda.map ē ≫ (yoneda.map jψ ≫
              (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1) := by
            simp only [Functor.map_comp, CategoryTheory.Category.assoc]
        _ = yoneda.map ē ≫ (yoneda.map iψ ≫
              (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫ cψ.left.hom) := by
            rw [← hchartc]
        _ = (yoneda.map ē ≫ yoneda.map iψ) ≫
              (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫ cψ.left.hom := by
            simp only [CategoryTheory.Category.assoc]
        _ = yoneda.map eN ≫ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫
              cψ.left.hom := by
            rw [← Functor.map_comp, hē]
        _ = yoneda.map ηU ≫ fN ≫ cψ.left.hom := by
            rw [← CategoryTheory.Category.assoc, ← hηfN, CategoryTheory.Category.assoc]
        _ = yoneda.map ηU ≫ fν := by
            rw [hfNc]
        _ = yoneda.map ηst' ≫ (yoneda.map t ≫
              (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1) := by
            rw [htjν, ← CategoryTheory.Category.assoc, ← Functor.map_comp, hηst'ι]
        _ = yoneda.map (ηst' ≫ t) ≫
              (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 := by
            simp only [Functor.map_comp, CategoryTheory.Category.assoc]
    haveI : Nonempty (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.1
    haveI : Nonempty (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    let ψv : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.functionField →+*
        (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1.functionField := ψ
    have hψeqv : ∀ x : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.functionField,
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap iψ) (ψv x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap jψ) x := hψeq
    haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen Y W).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties Y W).2.2
    haveI : Nontrivial (substackFunctionField Y W) := by
      rw [substackFunctionField_def]
      infer_instance
    have ha0 : a ≠ 0 := by
      rw [ha_def]
      exact (map_ne_zero_iff _ (EquivLike.injective ν.fieldIso)).mpr u.ne_zero
    have hρ : ∀ σ : Γ((selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1, ⊤),
        chartRationalPullback X Z N U p hEt hSurj s
            ((selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1.germToFunctionField ⊤ σ) =
          (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk s)))).hom (eN.appTop σ) := by
      intro σ
      rw [← hρeq]
      exact hρ' σ
    exact flat_pullback_normalized_divisor_component_horizontal_aux s iψ jψ eN ē hē ι' s' rfl
      ηst' η' hηst'ι hη'ι' t hts' hfspec ψv hψeqv
      (chartRationalPullback X Z N U p hEt hSurj s) hρ
      ((a : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.functionField)) ha0
  have hgoal : divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
        (Additive.ofMul (Units.map
          (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u)) =
      (WithZero.unitsWithZeroEquiv (Units.map
        ((intrinsicValuation_existsUnique K X Z (k + (n : ℤ)) hd N E hE).choose.toMonoidHom)
        (Units.map
          (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u))).toAdd :=
    rfl
  rw [hgoal]
  have hv1 : (intrinsicValuation_existsUnique K X Z (k + (n : ℤ)) hd N E hE).choose
        (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom)
          (u : substackFunctionField Y W)) =
      Ring.ordFrac (U.presheaf.stalk s)
        (chartRationalPullback X Z N U p hEt hSurj s (ψ a)) := by
    have h := DFunLike.congr_fun hChart
      (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom)
        (u : substackFunctionField Y W))
    simp only [MonoidWithZeroHom.comp_apply, RingHom.coe_toMonoidWithZeroHom,
      RingHom.comp_apply] at h
    have h3 : (chartRationalPullback X Z N U p hEt hSurj s).comp N.fieldIso.toRingHom
          (N.fieldIso.symm.toRingHom (ψ (ν.fieldIso.toRingHom (u : substackFunctionField Y W)))) =
        chartRationalPullback X Z N U p hEt hSurj s (ψ a) := by
      show chartRationalPullback X Z N U p hEt hSurj s
          (N.fieldIso (N.fieldIso.symm (ψ a))) =
        chartRationalPullback X Z N U p hEt hSurj s (ψ a)
      rw [RingEquiv.apply_symm_apply]
    rw [h3] at h
    exact h
  have hunit1 : Units.map
        ((intrinsicValuation_existsUnique K X Z (k + (n : ℤ)) hd N E hE).choose.toMonoidHom)
        (Units.map
          (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u) = 1 := by
    apply Units.ext
    show (intrinsicValuation_existsUnique K X Z (k + (n : ℤ)) hd N E hE).choose
        (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom)
          (u : substackFunctionField Y W)) = 1
    exact hv1.trans hUn
  rw [hunit1, map_one]
  rfl

end HodgeAtoms.Stack
