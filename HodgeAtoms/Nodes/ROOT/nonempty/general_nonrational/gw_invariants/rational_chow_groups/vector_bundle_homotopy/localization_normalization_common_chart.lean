module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_coarse_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Groupoid
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.chart_pullback_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_points_dense_range
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Auxiliary generic-lift field step for `localization_normalization_common_chart`: if
`βg` is a dominant morphism from the spectrum of the function field of `Sb` to `Wb` whose
presheaf composition with the coarse open immersion agrees with the generic point of `Sb`
followed by the coarse maps, and the chart equation for `ψ` holds on `T2`, then the
function-field pullback along `βg` is `ψ` followed by the generic stalk map of `Sb`. -/
private theorem locnormBetaFieldEq {Sb Wb T2 : Scheme.{u}} [AlgebraicGeometry.IsIntegral Sb] [AlgebraicGeometry.IsIntegral Wb]
    [AlgebraicGeometry.IsIntegral T2] {M1 M2 : TauCeti.AlgebraicGeometry.SchemePresheaf.{u}} (jSb : yoneda.obj Sb ⟶ M1)
    (jWb : yoneda.obj Wb ⟶ M2) (Φ : M1 ⟶ M2) (hjWb : (@IsOpenImmersion).presheaf jWb)
    (i2 : T2 ⟶ Sb) (g2 : T2 ⟶ Wb) [IsDominant i2] [IsDominant g2]
    (ψ : Wb.functionField ≃+* Sb.functionField)
    (hEbar : ∀ z : Wb.functionField,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2) (ψ z) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g2) z)
    (hpresh : yoneda.map i2 ≫ jSb ≫ Φ = yoneda.map g2 ≫ jWb)
    (βg : Spec Sb.functionField ⟶ Wb) [IsDominant βg]
    (hβgeq : yoneda.map βg ≫ jWb =
      yoneda.map (Sb.fromSpecStalk (genericPoint Sb)) ≫ jSb ≫ Φ) :
    ∀ z : Wb.functionField,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap βg) z =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Sb.fromSpecStalk (genericPoint Sb))) (ψ z) := by
  intro z
  set γSb := Sb.fromSpecStalk (genericPoint Sb) with hγSbdef
  set γT2 := T2.fromSpecStalk (genericPoint T2) with hγT2def
  have hγ : γT2 ≫ i2 =
      Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2) ≫ γSb :=
    (AlgebraicGeometry.Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk i2).symm
  have hm : γT2 ≫ g2 =
      Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2) ≫ βg := by
    haveI : Mono jWb :=
      MorphismProperty.presheaf_mono_of_le
        (fun _ _ f (_ : IsOpenImmersion f) => (inferInstance : Mono f)) hjWb
    apply yoneda.map_injective
    apply (cancel_mono jWb).mp
    calc yoneda.map (γT2 ≫ g2) ≫ jWb
        = yoneda.map γT2 ≫ (yoneda.map g2 ≫ jWb) := by
          rw [yoneda.map_comp, Category.assoc]
      _ = yoneda.map γT2 ≫ (yoneda.map i2 ≫ jSb ≫ Φ) := by rw [hpresh]
      _ = yoneda.map (γT2 ≫ i2) ≫ jSb ≫ Φ := by
          rw [yoneda.map_comp, Category.assoc]
      _ = yoneda.map (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2) ≫ γSb) ≫
            jSb ≫ Φ := by rw [hγ]
      _ = yoneda.map (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2)) ≫
            (yoneda.map γSb ≫ jSb ≫ Φ) := by
          rw [yoneda.map_comp, Category.assoc]
      _ = yoneda.map (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2) ≫ βg) ≫
            jWb := by
          rw [← hβgeq, yoneda.map_comp, Category.assoc]
  have hsub : ∀ (F : Type u) [Field F], Subsingleton (Spec (CommRingCat.of F)) := by
    intro F _
    constructor
    intro y1 y2
    apply PrimeSpectrum.ext
    have key : ∀ y : Spec (CommRingCat.of F), y.asIdeal = ⊥ := by
      intro y
      apply le_antisymm _ bot_le
      intro x hx
      rw [Ideal.mem_bot]
      by_contra hx0
      exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (isUnit_iff_ne_zero.mpr hx0))
    rw [key y1, key y2]
  haveI : Subsingleton (Spec Sb.functionField) := hsub _
  haveI : Subsingleton (Spec T2.functionField) := hsub _
  haveI : IsDominant (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2)) :=
    (AlgebraicGeometry.isDominant_iff _).mpr
      (Function.Surjective.denseRange (fun y => ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩))
  have hA : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
        (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2)))
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap βg) z) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap γT2)
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g2) z) := by
    have key : (AlgebraicGeometry.Scheme.Hom.functionFieldMap g2) ≫
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap γT2) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap βg) ≫
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2))) := by
      rw [← AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp,
        ← AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
      simp only [hm]
    have happ : ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g2) ≫
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap γT2)) z =
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap βg) ≫
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2)))) z := by
      rw [key]
    simp only [ConcreteCategory.comp_apply] at happ
    exact happ.symm
  have hB : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
        (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2)))
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap γSb) (ψ z)) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap γT2)
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g2) z) := by
    have key : (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2) ≫
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap γT2) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap γSb) ≫
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2))) := by
      rw [← AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp,
        ← AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
      simp only [hγ]
    have happ : ((AlgebraicGeometry.Scheme.Hom.functionFieldMap i2) ≫
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap γT2)) (ψ z) =
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap γSb) ≫
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2)))) (ψ z) := by
      rw [key]
    simp only [ConcreteCategory.comp_apply] at happ
    rw [hEbar z] at happ
    exact happ.symm
  have hinj : Function.Injective
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap
        (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap i2))) :=
    RingHom.injective _
  exact hinj (hA.trans hB.symm)

/-- Auxiliary generic-stalk computation for `localization_normalization_common_chart`:
the function-field pullback along the generic point morphism `Spec κ(X) → X` is the
canonical algebra map of `κ(X)` into the function field of `Spec κ(X)`. -/
private theorem locnormGammaFunctionFieldMapEqAlgebraMap {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] :
    AlgebraicGeometry.Scheme.Hom.functionFieldMap (X.fromSpecStalk (genericPoint X)) =
      CommRingCat.ofHom (algebraMap X.functionField
        (Spec (CommRingCat.of X.functionField)).functionField) := by
  rw [eq_comm, AlgebraicGeometry.Scheme.Hom.eq_functionFieldMap_iff]
  refine (cancel_mono (X.fromSpecStalk (genericPoint X))).mpr ?_
  rw [AlgebraicGeometry.Spec.fromSpecStalk_eq]
  congr 1

/-- Auxiliary key identity on the pullback `D` for `localization_normalization_common_chart`:
given the lifted generic point `ℓ` with `ℓ ≫ projV` equal to `Spec.map ρ` followed by the
generic point morphism of `Sb` and `ℓ ≫ projPa` the generic point of `Pa`, the pullback of
`νbarIso z` along `projV` equals the pullback of `z` along `projPa ≫ hmap`,
by injectivity of pullback along `ℓ` and the function-field equation for that composite. -/
private theorem locnormHidentOnD {Pa D Sb Wb Ssel : Scheme.{u}} [AlgebraicGeometry.IsIntegral Pa] [AlgebraicGeometry.IsIntegral D]
    [AlgebraicGeometry.IsIntegral Sb] [AlgebraicGeometry.IsIntegral Wb] [AlgebraicGeometry.IsIntegral Ssel]
    (ℓ : Spec Pa.functionField ⟶ D) (projV : D ⟶ Sb) (projPa : D ⟶ Pa) (hmap : Pa ⟶ Wb)
    (αa : Pa ⟶ Ssel) (ψ : Sb.functionField →+* Ssel.functionField)
    (νbarIso : Wb.functionField ≃+* Sb.functionField)
    (ρ : Sb.functionField →+* Pa.functionField)
    [IsDominant ℓ] [IsDominant projV] [IsDominant projPa] [IsDominant hmap] [IsDominant αa]
    [IsDominant (Spec.map (CommRingCat.ofHom ρ))]
    [IsDominant (Spec.map (CommRingCat.ofHom ρ) ≫ Sb.fromSpecStalk (genericPoint Sb))]
    [IsDominant (projPa ≫ hmap)]
    (hℓfst : ℓ ≫ projV =
      Spec.map (CommRingCat.ofHom ρ) ≫ Sb.fromSpecStalk (genericPoint Sb))
    (hℓsnd : ℓ ≫ projPa = Pa.fromSpecStalk (genericPoint Pa))
    (hρ : ∀ w, ρ w = (AlgebraicGeometry.Scheme.Hom.functionFieldMap αa) (ψ w))
    (hPaEq : ∀ z, (AlgebraicGeometry.Scheme.Hom.functionFieldMap αa) (ψ (νbarIso z)) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z) :
    ∀ z : Wb.functionField,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap projV) (νbarIso z) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (projPa ≫ hmap)) z := by
  intro z
  have hinj : Function.Injective (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ) :=
    RingHom.injective _
  apply hinj
  have e1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ)
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap projV) (νbarIso z)) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (Spec.map (CommRingCat.ofHom ρ) ≫ Sb.fromSpecStalk (genericPoint Sb))) (νbarIso z) := by
    have key : (AlgebraicGeometry.Scheme.Hom.functionFieldMap projV) ≫
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ) =
        AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Spec.map (CommRingCat.ofHom ρ) ≫ Sb.fromSpecStalk (genericPoint Sb)) := by
      have k2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap projV) ≫
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ) =
          AlgebraicGeometry.Scheme.Hom.functionFieldMap (ℓ ≫ projV) :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp ..).symm
      simp only [hℓfst] at k2
      exact k2
    have happ : ((AlgebraicGeometry.Scheme.Hom.functionFieldMap projV) ≫
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ)) (νbarIso z) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (Spec.map (CommRingCat.ofHom ρ) ≫ Sb.fromSpecStalk (genericPoint Sb))) (νbarIso z) := by
      rw [key]
    simpa only [ConcreteCategory.comp_apply] using happ
  have e2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ)
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap (projPa ≫ hmap)) z) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap
        (Pa.fromSpecStalk (genericPoint Pa)))
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z) := by
    have step1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (projPa ≫ hmap)) z =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap projPa)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z) := by
      have key : (AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) ≫
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap projPa) =
          AlgebraicGeometry.Scheme.Hom.functionFieldMap (projPa ≫ hmap) :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp ..).symm
      have happ : ((AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) ≫
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap projPa)) z =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap (projPa ≫ hmap)) z := by
        rw [key]
      simpa only [ConcreteCategory.comp_apply] using happ.symm
    have step2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap projPa)
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Pa.fromSpecStalk (genericPoint Pa)))
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z) := by
      have key : (AlgebraicGeometry.Scheme.Hom.functionFieldMap projPa) ≫
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ) =
          AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (Pa.fromSpecStalk (genericPoint Pa)) := by
        have k2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap projPa) ≫
              (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ) =
            AlgebraicGeometry.Scheme.Hom.functionFieldMap (ℓ ≫ projPa) :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp ..).symm
        simp only [hℓsnd] at k2
        exact k2
      have happ : ((AlgebraicGeometry.Scheme.Hom.functionFieldMap projPa) ≫
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ))
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (Pa.fromSpecStalk (genericPoint Pa)))
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z) := by
        rw [key]
      simpa only [ConcreteCategory.comp_apply] using happ
    rw [step1]
    exact step2
  have hδfield : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (Spec.map (CommRingCat.ofHom ρ) ≫ Sb.fromSpecStalk (genericPoint Sb))) (νbarIso z) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap
        (Pa.fromSpecStalk (genericPoint Pa)))
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z) := by
    have stepA : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (Spec.map (CommRingCat.ofHom ρ) ≫ Sb.fromSpecStalk (genericPoint Sb))) (νbarIso z) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (Spec.map (CommRingCat.ofHom ρ)))
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap
            (Sb.fromSpecStalk
              (genericPoint Sb)))
            (νbarIso z)) := by
      have happ := CategoryTheory.ConcreteCategory.congr_hom
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp
          (Spec.map (CommRingCat.ofHom ρ)) (Sb.fromSpecStalk (genericPoint Sb)))
        (νbarIso z)
      simpa only [ConcreteCategory.comp_apply] using happ
    have stepB : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Sb.fromSpecStalk
            (genericPoint Sb)))
          (νbarIso z) =
        algebraMap Sb.functionField
          (Spec (CommRingCat.of
            Sb.functionField)).functionField
          (νbarIso z) :=
      CategoryTheory.ConcreteCategory.congr_hom
        (locnormGammaFunctionFieldMapEqAlgebraMap (X := Sb))
        (νbarIso z)
    have stepC : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Spec.map (CommRingCat.ofHom ρ)))
          (algebraMap Sb.functionField
            (Spec (CommRingCat.of
              Sb.functionField)).functionField
            (νbarIso z)) =
        algebraMap Pa.functionField (Spec (CommRingCat.of Pa.functionField)).functionField
          (ρ (νbarIso z)) :=
      TauCeti.functionFieldMap_specMap_algebraMap Sb.functionField ρ (νbarIso z)
    have stepD : algebraMap Pa.functionField (Spec (CommRingCat.of Pa.functionField)).functionField
          (ρ (νbarIso z)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Pa.fromSpecStalk (genericPoint Pa))) (ρ (νbarIso z)) :=
      (CategoryTheory.ConcreteCategory.congr_hom
        (locnormGammaFunctionFieldMapEqAlgebraMap (X := Pa)) (ρ (νbarIso z))).symm
    have stepE : ρ (νbarIso z) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z := by
      rw [hρ (νbarIso z)]
      exact hPaEq z
    rw [stepA, stepB, stepC, stepD, stepE]
  exact e1.trans (hδfield.trans e2.symm)

/-- For two dominant morphisms of integral schemes into one integral scheme, there is an
algebraically closed field `L` and dominant morphisms from `Spec L` to both sources that agree
over the target. -/
private theorem locnormCommonDominantAlgClosedPoints
    {X Y S : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral S]
    (f : X ⟶ S) (g : Y ⟶ S) [IsDominant f] [IsDominant g] :
    ∃ (L : Type u) (_ : Field L) (_ : IsAlgClosed L)
      (a : Spec (.of L) ⟶ X) (b : Spec (.of L) ⟶ Y),
      IsDominant a ∧ IsDominant b ∧ a ≫ f = b ≫ g := by
  classical
  have hf : f (genericPoint X) = genericPoint S :=
    (AlgebraicGeometry.isDominant_iff_genericPoint_eq (f := f)).mp inferInstance
  have hg : g (genericPoint Y) = genericPoint S :=
    (AlgebraicGeometry.isDominant_iff_genericPoint_eq (f := g)).mp inferInstance
  have heq : f (genericPoint X) = g (genericPoint Y) := hf.trans hg.symm
  obtain ⟨z, hzX, hzY⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) (genericPoint X) (genericPoint Y) heq
  let a : Spec (.of (AlgebraicClosure ((Limits.pullback f g).residueField z))) ⟶ X :=
    (Limits.pullback f g).fromSpecAlgebraicClosure z ≫ Limits.pullback.fst f g
  let b : Spec (.of (AlgebraicClosure ((Limits.pullback f g).residueField z))) ⟶ Y :=
    (Limits.pullback f g).fromSpecAlgebraicClosure z ≫ Limits.pullback.snd f g
  have hcomp : a ≫ f = b ≫ g := by
    simp only [a, b, Category.assoc, Limits.pullback.condition]
  have ha : IsDominant a := by
    rw [AlgebraicGeometry.isDominant_iff_genericPoint_eq]
    change ((Limits.pullback f g).fromSpecAlgebraicClosure z ≫ Limits.pullback.fst f g)
        (genericPoint _) = genericPoint X
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecAlgebraicClosure_apply]
    exact hzX
  have hb : IsDominant b := by
    rw [AlgebraicGeometry.isDominant_iff_genericPoint_eq]
    change ((Limits.pullback f g).fromSpecAlgebraicClosure z ≫ Limits.pullback.snd f g)
        (genericPoint _) = genericPoint Y
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecAlgebraicClosure_apply]
    exact hzY
  exact ⟨AlgebraicClosure ((Limits.pullback f g).residueField z), inferInstance,
    AlgebraicClosure.isAlgClosed _, a, b, ha, hb, hcomp⟩

/-- Auxiliary fibre step for `localization_normalization_common_chart` (step 2 of
assessment 561, child 2 of assessment 622): in a categorical pullback of functors
`F : A ⟶ C` and `G : B ⟶ C`, if the second projection `π₂ F G` is fully faithful and
both `F x` and `F y` are isomorphic to `G v` for the same object `v` of `B`, then
`x` and `y` are isomorphic: the two pullback objects over `v` become isomorphic
under the fully faithful second projection (via the identity on `v`), and projecting
that isomorphism to the first component gives the result. -/
private theorem locnormCatPullbackFstIso {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ C} {G : B ⥤ C}
    [(CategoryTheory.Limits.CategoricalPullback.π₂ F G).Full]
    [(CategoryTheory.Limits.CategoricalPullback.π₂ F G).Faithful]
    {x y : A} {v : B} (ex : F.obj x ≅ G.obj v) (ey : F.obj y ≅ G.obj v) :
    Nonempty (x ≅ y) := by
  let P : CategoryTheory.Limits.CategoricalPullback F G := ⟨x, v, ex⟩
  let Q : CategoryTheory.Limits.CategoricalPullback F G := ⟨y, v, ey⟩
  exact ⟨(CategoryTheory.Limits.CategoricalPullback.π₁ F G).mapIso
    ((CategoryTheory.Limits.CategoricalPullback.π₂ F G).preimageIso (X := P) (Y := Q)
      (Iso.refl v))⟩

/-- Auxiliary fibre step for `localization_normalization_common_chart` (step 2 of
assessment 561): for a normalization datum `νbar` with source `Sbar`, whole closed
substack `Sbar'`, birational open `V` and open immersion `j : V ⟶ Wbar`, two objects
`s₁ s₂` of `Sbar'` over a scheme `T` (typed in the domain of the inclusion of `Sbar'`
into `Sbar`) whose images under `νbar` are both isomorphic to a common object `w` of
`Wbar` over `T`, where also `j v` is isomorphic to `w` for an object `v` of `V` over
`T`, are isomorphic over `T`: composing with the inverse of the `j v` isomorphism puts
both source images over the same `v`, the second projection of the fibre pullback is
an equivalence by `νbar.birationalProjectionEquivalence`, so
`locnormCatPullbackFstIso` gives an isomorphism of source images, which the fully
faithful whole-source inclusion lifts back. -/
private theorem locnormSourceWholeIsoOfCommonTarget
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    {X : StackOver B} {Wbar : IntegralClosedSubstack X}
    (νbar : normalizationDatum X Wbar) {T : Scheme.{u}}
    {s₁ s₂ : (νbar.sourceWhole.W.toStackOver νbar.source).X.toSchPseudofunctor.obj
      (.mk (Opposite.op T))}
    {v : νbar.birationalOpen.X.toSchPseudofunctor.obj (.mk (Opposite.op T))}
    {w : (Wbar.W.toStackOver X).X.toSchPseudofunctor.obj (.mk (Opposite.op T))}
    (e₁ : (νbar.nu.left.app ⟨Opposite.op T⟩).toFunctor.obj
        (((ClosedSubstack.inclusionOver νbar.source νbar.sourceWhole.W).left.app
          ⟨Opposite.op T⟩).toFunctor.obj s₁) ≅ w)
    (e₂ : (νbar.nu.left.app ⟨Opposite.op T⟩).toFunctor.obj
        (((ClosedSubstack.inclusionOver νbar.source νbar.sourceWhole.W).left.app
          ⟨Opposite.op T⟩).toFunctor.obj s₂) ≅ w)
    (f : (νbar.birationalOpenMap.left.app ⟨Opposite.op T⟩).toFunctor.obj v ≅ w) :
    Nonempty (s₁ ≅ s₂) := by
  let F := (νbar.nu.left.app ⟨Opposite.op T⟩).toFunctor
  let G := (νbar.birationalOpenMap.left.app ⟨Opposite.op T⟩).toFunctor
  let I := ((ClosedSubstack.inclusionOver νbar.source νbar.sourceWhole.W).left.app
    ⟨Opposite.op T⟩).toFunctor
  have hEq : (CategoryTheory.Limits.CategoricalPullback.π₂ F G).IsEquivalence :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff
      (X := twoFibreProductStack νbar.nu.left νbar.birationalOpenMap.left)
      (Y := νbar.birationalOpen.X) _).mp νbar.birationalProjectionEquivalence T
  haveI : (CategoryTheory.Limits.CategoricalPullback.π₂ F G).Full := hEq.full
  haveI : (CategoryTheory.Limits.CategoricalPullback.π₂ F G).Faithful := hEq.faithful
  obtain ⟨e⟩ := locnormCatPullbackFstIso (F := F) (G := G) (x := I.obj s₁) (y := I.obj s₂)
    (v := v) (e₁ ≪≫ f.symm) (e₂ ≪≫ f.symm)
  exact ⟨(closedSubstack_inclusionOver_fullyFaithful νbar.source νbar.sourceWhole.W
    (Opposite.op T)).preimageIso e⟩

/-- Auxiliary one-chart extraction for `localization_normalization_common_chart`
(step 1 of assessment 622): for one normalization datum `ν`, the field-pullback
chart consists of an integral scheme `T` with dominant maps `i` to the selected
source open and `g` to the selected target open satisfying the chart field
equation, such that for every `t : Q ⟶ T` there are a whole-source object `s`
and a birational-open object `v` over `Q` with `ν(incl s) ≅ j(v)`, whose coarse
source image is the open image of `t ≫ i` and whose coarse target image under
`ν ∘ incl` is the open image of `t ≫ g`. -/
private theorem locnormChartPoints {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
    (ν : normalizationDatum X W)
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1] :
    ∃ (T : Scheme.{u}) (_hT : AlgebraicGeometry.IsIntegral T)
      (i : T ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
      (g : T ⟶ (selectedCoarseDenseAffineOpen X W).2.2.1)
      (_hi : IsDominant i) (_hg : IsDominant g),
      letI : AlgebraicGeometry.IsIntegral T := _hT;
      (∀ z : (selectedCoarseDenseAffineOpen X W).2.2.1.functionField,
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (ν.fieldIso z) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) z) ∧
      ∀ {Q : Scheme.{u}} (t : Q ⟶ T),
        ∃ (s : (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor.obj
            (.mk (Opposite.op Q)))
          (v : ν.birationalOpen.X.toSchPseudofunctor.obj (.mk (Opposite.op Q))),
          Nonempty (((ν.nu.left.app ⟨Opposite.op Q⟩).toFunctor.obj
              (((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.app
                ⟨Opposite.op Q⟩).toFunctor.obj s)) ≅
            ((ν.birationalOpenMap.left.app ⟨Opposite.op Q⟩).toFunctor.obj v)) ∧
          pt _ (((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.app
              ⟨Opposite.op Q⟩).toFunctor.obj s) =
            pt _ (((ofPresheafHom (yoneda.map (t ≫ i) ≫
              (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1)).app
                ⟨Opposite.op Q⟩).toFunctor.obj (⟨⟨𝟙 Q⟩⟩ : (schemeStack Q).toSchPseudofunctor.obj ⟨Opposite.op Q⟩)) ∧
          pt _ (((selectedCoarseDenseAffineOpen X W).2.1.left.app
              ⟨Opposite.op Q⟩).toFunctor.obj
              ((ν.nu.left.app ⟨Opposite.op Q⟩).toFunctor.obj
                (((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.app
                  ⟨Opposite.op Q⟩).toFunctor.obj s))) =
            pt _ (((ofPresheafHom (yoneda.map (t ≫ g) ≫
              (selectedCoarseDenseAffineOpen X W).2.2.2.1)).app
                ⟨Opposite.op Q⟩).toFunctor.obj (⟨⟨𝟙 Q⟩⟩ : (schemeStack Q).toSchPseudofunctor.obj ⟨Opposite.op Q⟩)) := by
  classical
  have hν := ν.fieldIso_pullback
  rw [normalizationFieldPullback_eq] at hν
  obtain ⟨_, _, _, _, U, T, a, i, g, hTint, hiDom, hgDom, tProd, _hEt, _hSurj,
    tOpen, tS, _htOpenEt, _htSEt, hmod_snd, hmod_fst, hmod_g, hmod_i, hE⟩ := hν
  haveI : AlgebraicGeometry.IsIntegral T := hTint
  refine ⟨T, hTint, i, g, hiDom, hgDom, hE, ?_⟩
  intro Q t
  set y : (schemeStack T).toSchPseudofunctor.obj ⟨Opposite.op Q⟩ := ⟨⟨t⟩⟩ with hy
  set s : ν.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨Opposite.op Q⟩ :=
    (tS.app ⟨Opposite.op Q⟩).toFunctor.obj y with hs
  set v : ν.birationalOpen.X.toSchPseudofunctor.obj ⟨Opposite.op Q⟩ :=
    (tOpen.app ⟨Opposite.op Q⟩).toFunctor.obj y with hv
  set incl : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom ν.sourceWhole.W.toStack ν.source.X :=
    (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left with hincl
  set πS := (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left with hπS
  set πW := (selectedCoarseDenseAffineOpen X W).2.1.left with hπW
  set p : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.nu.left
      ν.birationalOpenMap.left).obj ⟨Opposite.op Q⟩ :=
    ((tProd.app ⟨Opposite.op Q⟩).toFunctor.obj
      (((ofPresheafHom (yoneda.map a)).app ⟨Opposite.op Q⟩).toFunctor.obj y)) with hp
  have hcomm : Pseudofunctor.StrongTrans.Modification
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left
        ν.birationalOpenMap.left).vcomp ν.nu.left)
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left
        ν.birationalOpenMap.left).vcomp ν.birationalOpenMap.left) :=
    (TauCeti.Stack.twoFiberProduct.iso ν.nu.left ν.birationalOpenMap.left).hom.as
  have hcell_prod := ((Pseudofunctor.StrongTrans.Modification.app hcomm
      ⟨Opposite.op Q⟩).toNatTrans.app p)
  have hiso_fst : ((incl.app ⟨Opposite.op Q⟩).toFunctor.obj s) ≅
      (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left
        ν.birationalOpenMap.left).app ⟨Opposite.op Q⟩).toFunctor.obj p) :=
    @asIso _ _ _ _ (((Classical.choice hmod_fst).app ⟨Opposite.op Q⟩).toNatTrans.app y) (CategoryTheory.IsGroupoid.all_isIso _)
  have hiso_mid : ((ν.nu.left.app ⟨Opposite.op Q⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left
          ν.birationalOpenMap.left).app ⟨Opposite.op Q⟩).toFunctor.obj p)) ≅
      ((ν.birationalOpenMap.left.app ⟨Opposite.op Q⟩).toFunctor.obj
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left
          ν.birationalOpenMap.left).app ⟨Opposite.op Q⟩).toFunctor.obj p)) :=
    @asIso _ _ _ _ hcell_prod (CategoryTheory.IsGroupoid.all_isIso _)
  have hiso_snd : (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left
        ν.birationalOpenMap.left).app ⟨Opposite.op Q⟩).toFunctor.obj p) ≅ v :=
    @asIso _ _ _ _ (((Classical.choice hmod_snd).app ⟨Opposite.op Q⟩).toNatTrans.app y) (CategoryTheory.IsGroupoid.all_isIso _)
  have hiso : ((ν.nu.left.app ⟨Opposite.op Q⟩).toFunctor.obj
        ((incl.app ⟨Opposite.op Q⟩).toFunctor.obj s)) ≅
      ((ν.birationalOpenMap.left.app ⟨Opposite.op Q⟩).toFunctor.obj v) :=
    ((ν.nu.left.app ⟨Opposite.op Q⟩).toFunctor.mapIso hiso_fst) ≪≫ hiso_mid ≪≫
      ((ν.birationalOpenMap.left.app ⟨Opposite.op Q⟩).toFunctor.mapIso hiso_snd)
  refine ⟨s, v, ⟨hiso⟩, ?_, ?_⟩
  · exact hom_eq _ (((Classical.choice hmod_i).app ⟨Opposite.op Q⟩).toNatTrans.app y)
  · calc pt _ (((πW).app ⟨Opposite.op Q⟩).toFunctor.obj
          ((ν.nu.left.app ⟨Opposite.op Q⟩).toFunctor.obj
            ((incl.app ⟨Opposite.op Q⟩).toFunctor.obj s)))
        = pt _ (((πW).app ⟨Opposite.op Q⟩).toFunctor.obj
            ((ν.nu.left.app ⟨Opposite.op Q⟩).toFunctor.obj
              (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left
                ν.birationalOpenMap.left).app ⟨Opposite.op Q⟩).toFunctor.obj p))) :=
          hom_eq _ ((((ν.nu.left.vcomp πW).app ⟨Opposite.op Q⟩).toFunctor.mapIso
            (@asIso _ _ _ _ (((Classical.choice hmod_fst).app ⟨Opposite.op Q⟩).toNatTrans.app y) (CategoryTheory.IsGroupoid.all_isIso _))).hom)
      _ = pt _ (((πW).app ⟨Opposite.op Q⟩).toFunctor.obj
            ((ν.birationalOpenMap.left.app ⟨Opposite.op Q⟩).toFunctor.obj
              (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left
                ν.birationalOpenMap.left).app ⟨Opposite.op Q⟩).toFunctor.obj p))) :=
          hom_eq _ (((πW.app ⟨Opposite.op Q⟩).toFunctor.mapIso (@asIso _ _ _ _ hcell_prod (CategoryTheory.IsGroupoid.all_isIso _))).hom)
      _ = pt _ (((πW).app ⟨Opposite.op Q⟩).toFunctor.obj
            ((ν.birationalOpenMap.left.app ⟨Opposite.op Q⟩).toFunctor.obj v)) :=
          hom_eq _ ((((ν.birationalOpenMap.left.vcomp πW).app
            ⟨Opposite.op Q⟩).toFunctor.mapIso
            (@asIso _ _ _ _ (((Classical.choice hmod_snd).app ⟨Opposite.op Q⟩).toNatTrans.app y) (CategoryTheory.IsGroupoid.all_isIso _))).hom)
      _ = pt _ (((ofPresheafHom (yoneda.map (t ≫ g) ≫
            (selectedCoarseDenseAffineOpen X W).2.2.2.1)).app
              ⟨Opposite.op Q⟩).toFunctor.obj
            (⟨⟨𝟙 Q⟩⟩ : (schemeStack Q).toSchPseudofunctor.obj ⟨Opposite.op Q⟩)) :=
          hom_eq _ (((Classical.choice hmod_g).app ⟨Opposite.op Q⟩).toNatTrans.app y)

/-- Common dominant chart for the two normalization sources and the open immersion:
pulling the three chart equations (for `ν`, for `e`, and for `ν̄`) back to a common
integral scheme `Ω` over the closures gives the equation for the composite field
isomorphism, with `α` and `β` compatible over the coarse spaces via `c`. This is the
common-chart step of `localization_normalization_function_field_pullback`. -/
@[blueprint "localization_normalization_common_chart"]
theorem localizationNormalizationCommonChart
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (ν : normalizationDatum (Z₀.openComplement X).1 W)
    (Wbar : IntegralClosedSubstack X)
    (νbar : normalizationDatum X Wbar)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (i : StackOver.Hom ν.source (νbar.sourceWhole.W.toStackOver νbar.source))
    (e : substackFunctionField X Wbar ≃+* substackFunctionField (Z₀.openComplement X).1 W)
    (hcart1 : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left
      (Z₀.openComplement X).2.left r.left (W.W.inclusionOver (Z₀.openComplement X).1).left))
    (hcart2 : Nonempty (TwoCartesianSquareAt νbar.nu.left r.left
      (i.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left) ν.nu.left))
    (he : SubstackFunctionFieldPullback X (Z₀.openComplement X).1 Wbar W r e.toRingHom)
    (c : (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1 ⟶
        (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).1)
    (hc : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
        (((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp i.left).vcomp
          (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).2.1.left))) :
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties νbar.source νbar.sourceWhole).2.2
    ∃ (Ω : Scheme.{u}) (_hΩ : AlgebraicGeometry.IsIntegral Ω)
        (α : Ω ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
        (β : Ω ⟶ (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).2.2.1)
        (_hα : IsDominant α) (_hβ : IsDominant β),
      yoneda.map α ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 ≫
          c.left.hom =
        yoneda.map β ≫ (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).2.2.2.1 ∧
      (∀ [AlgebraicGeometry.IsIntegral Ω] [IsDominant α] [IsDominant β]
        (x : substackFunctionField νbar.source νbar.sourceWhole),
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap α)
            ((νbar.fieldIso.symm.trans (e.trans ν.fieldIso)).toRingHom x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) x) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties _ _).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties _ _).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen (Z₀.openComplement X).1 W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties _ _).2.2
  haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen X Wbar).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties _ _).2.2
  rw [substackFunctionFieldPullback_def] at he
  obtain ⟨cr, Ue, ie, je, hmodr, hcoarse_e, hie_open, _hie_dense, hUe_int, hie_dom, hje_dom,
    hEe⟩ := he
  obtain ⟨T1, hT1int, i1, g1, hi1dom, hg1dom, hEν, hpt1⟩ := locnormChartPoints ν
  obtain ⟨T2, hT2int, i2, g2, hi2dom, hg2dom, hEbar, hpt2⟩ := locnormChartPoints νbar
  haveI : AlgebraicGeometry.IsIntegral T1 := hT1int
  haveI : AlgebraicGeometry.IsIntegral T2 := hT2int
  haveI : AlgebraicGeometry.IsIntegral Ue := hUe_int
  haveI : IsOpenImmersion ie := hie_open
  haveI : IsDominant ie := hie_dom
  haveI : IsDominant je := hje_dom
  haveI : IsDominant i1 := hi1dom
  haveI : IsDominant g1 := hg1dom
  haveI : IsDominant i2 := hi2dom
  haveI : IsDominant g2 := hg2dom
  have hie_presheaf : (@IsOpenImmersion).presheaf (yoneda.map ie) :=
    MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion ie)
  have hdW : DenseRange (Points.map (yoneda.map ie)) :=
    (schemePointsDenseRange_iff ie).mpr ((AlgebraicGeometry.isDominant_iff ie).mp ‹_›)
  have hg1pts : DenseRange (Points.map (yoneda.map g1 ≫ 𝟙 _)) := by
    simpa using (schemePointsDenseRange_iff g1).mpr ((AlgebraicGeometry.isDominant_iff g1).mp ‹_›)
  obtain ⟨Pa, pT, pU, hsq, hpTopen, _hpTdense, hPaint, hpTdom, hpUdom⟩ :=
    chartPullbackOpen_of_dense (yoneda.map g1) (yoneda.map ie) hie_presheaf hdW (𝟙 _) hg1pts
  have hpcomp : pT ≫ g1 = pU ≫ ie := by
    apply yoneda.map_injective
    simpa [Category.comp_id] using hsq
  haveI : AlgebraicGeometry.IsIntegral Pa := hPaint
  haveI : IsOpenImmersion pT := hpTopen
  haveI : IsDominant pT := hpTdom
  haveI : IsDominant pU := hpUdom
  set αa : Pa ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 := pT ≫ i1 with hαa
  set hmap : Pa ⟶ (selectedCoarseDenseAffineOpen X Wbar).2.2.1 := pU ≫ je with hhmap
  haveI : IsDominant αa := by rw [hαa]; infer_instance
  haveI : IsDominant hmap := by rw [hhmap]; infer_instance
  set ψ : substackFunctionField νbar.source νbar.sourceWhole →+*
      substackFunctionField ν.source ν.sourceWhole :=
    (νbar.fieldIso.symm.trans (e.trans ν.fieldIso)).toRingHom with hψdef
  have hψνbar : ∀ z : (selectedCoarseDenseAffineOpen X Wbar).2.2.1.functionField,
      ψ (νbar.fieldIso z) = ν.fieldIso (e z) := by
    intro z
    simp only [hψdef, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.trans_apply]
    exact congrArg (fun w => ν.fieldIso (e w)) (νbar.fieldIso.symm_apply_apply z)
  have hPaEq : ∀ z : (selectedCoarseDenseAffineOpen X Wbar).2.2.1.functionField,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap αa) (ψ (νbar.fieldIso z)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z := by
    intro z
    rw [hψνbar z]
    have eα : (AlgebraicGeometry.Scheme.Hom.functionFieldMap αa)
          (ν.fieldIso (e z)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap pT)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap i1)
            (ν.fieldIso (e z))) := by
      show (AlgebraicGeometry.Scheme.Hom.functionFieldMap (pT ≫ i1))
          (ν.fieldIso (e z)) = _
      rw [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]; rfl
    have eh : (AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap pU)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap je) z) := by
      show (AlgebraicGeometry.Scheme.Hom.functionFieldMap (pU ≫ je)) z = _
      rw [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]; rfl
    rw [eα, eh, hEν (e z)]
    have e2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap pT)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g1) (e z)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap pU)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap ie) (e z)) := by
      have key : (AlgebraicGeometry.Scheme.Hom.functionFieldMap g1) ≫
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap pT) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap ie) ≫
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap pU) := by
        rw [← AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp,
          ← AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
        simp only [hpcomp]
      have happ : ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g1) ≫
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap pT)) (e z) =
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap ie) ≫
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap pU)) (e z) := by
        rw [key]
      simp only [ConcreteCategory.comp_apply] at happ
      exact happ
    rw [e2]
    congr 1
    exact hEe z
  obtain ⟨L, hLfield, hLalg, a, b, haDom, hbDom, hab⟩ :=
    locnormCommonDominantAlgClosedPoints hmap g2
  letI : Field L := hLfield
  letI : IsAlgClosed L := hLalg
  haveI : IsDominant a := haDom
  haveI : IsDominant b := hbDom
  obtain ⟨s1, v1, ⟨hiso1⟩, hS1, hW1⟩ := hpt1 (a ≫ pT)
  obtain ⟨s2, v2, ⟨hiso2⟩, hS2, hW2⟩ := hpt2 b
  set inclS : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom ν.sourceWhole.W.toStack
      ν.source.X :=
    (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left with hinclS
  set inclSb : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom νbar.sourceWhole.W.toStack
      νbar.source.X :=
    (ClosedSubstack.inclusionOver νbar.source νbar.sourceWhole.W).left with hinclSb
  set πS := (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left with hπS
  set πSb := (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).2.1.left with hπSb
  set πW := (selectedCoarseDenseAffineOpen (Z₀.openComplement X).1 W).2.1.left with hπW
  set πWb := (selectedCoarseDenseAffineOpen X Wbar).2.1.left with hπWb
  have hptW1 : pt _ (((πW).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
        (((ν.birationalOpenMap.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj v1)) =
      pt _ (((ofPresheafHom (yoneda.map ((a ≫ pT) ≫ g1) ≫
        (selectedCoarseDenseAffineOpen (Z₀.openComplement X).1 W).2.2.2.1)).app
          ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
        (⟨⟨𝟙 (Spec (.of L))⟩⟩ : (schemeStack (Spec (.of L))).toSchPseudofunctor.obj
          ⟨Opposite.op (Spec (.of L))⟩)) :=
    (hom_eq _ (((πW.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.mapIso hiso1).hom)).symm.trans hW1
  have hcoarseEq : pt _ (((πWb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
        (((r.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
          (((ν.nu.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
            (((inclS).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj s1)))) =
      pt _ (((πWb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
        (((νbar.nu.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
          (((inclSb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj s2))) := by
    calc pt _ (((πWb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
            (((r.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
              (((ν.nu.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
                (((inclS).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj s1))))
        = pt _ (((πWb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
            (((r.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
              (((ν.birationalOpenMap.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj v1))) :=
          hom_eq _ ((((r.left.vcomp πWb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.mapIso
            hiso1).hom)
      _ = pt _ (((ofPresheafHom cr.left.hom).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
            (((πW).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
              (((ν.birationalOpenMap.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj v1))) :=
          (hom_eq _ (((Classical.choice hmodr).app ⟨Opposite.op (Spec (.of L))⟩).toNatTrans.app
            (((ν.birationalOpenMap.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj v1))).symm
      _ = pt _ (((ofPresheafHom cr.left.hom).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
            (((ofPresheafHom (yoneda.map ((a ≫ pT) ≫ g1) ≫
              (selectedCoarseDenseAffineOpen (Z₀.openComplement X).1 W).2.2.2.1)).app
                ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
              (⟨⟨𝟙 (Spec (.of L))⟩⟩ : (schemeStack (Spec (.of L))).toSchPseudofunctor.obj
                ⟨Opposite.op (Spec (.of L))⟩))) :=
          congrArg (cr.left.hom.app (Opposite.op (Spec (.of L)))) hptW1
      _ = pt _ (((ofPresheafHom cr.left.hom).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
            (((ofPresheafHom (yoneda.map ie ≫
              (selectedCoarseDenseAffineOpen (Z₀.openComplement X).1 W).2.2.2.1)).app
                ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
              (⟨⟨a ≫ pU⟩⟩ : (schemeStack Ue).toSchPseudofunctor.obj
                ⟨Opposite.op (Spec (.of L))⟩))) := by
          have hpt : ((yoneda.map ((a ≫ pT) ≫ g1)).app (Opposite.op (Spec (.of L))))
                (𝟙 (Spec (.of L))) =
              ((yoneda.map ie).app (Opposite.op (Spec (.of L))))
                (((yoneda.map (a ≫ pU)).app (Opposite.op (Spec (.of L)))) (𝟙 (Spec (.of L)))) := by
            have e : (a ≫ pT) ≫ g1 = (a ≫ pU) ≫ ie := by
              rw [Category.assoc, hpcomp, ← Category.assoc]
            calc ((yoneda.map ((a ≫ pT) ≫ g1)).app (Opposite.op (Spec (.of L))))
                  (𝟙 (Spec (.of L)))
                = ((yoneda.map ((a ≫ pU) ≫ ie)).app (Opposite.op (Spec (.of L))))
                    (𝟙 (Spec (.of L))) := by rw [e]
              _ = ((yoneda.map ie).app (Opposite.op (Spec (.of L))))
                    (((yoneda.map (a ≫ pU)).app (Opposite.op (Spec (.of L))))
                      (𝟙 (Spec (.of L)))) := by simp [yoneda.map_comp]
          exact congrArg (fun w => cr.left.hom.app (Opposite.op (Spec (.of L)))
            (((selectedCoarseDenseAffineOpen (Z₀.openComplement X).1 W).2.2.2.1).app
              (Opposite.op (Spec (.of L))) w)) hpt
      _ = pt _ (((ofPresheafHom (yoneda.map je ≫
            (selectedCoarseDenseAffineOpen X Wbar).2.2.2.1)).app
              ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
            (⟨⟨a ≫ pU⟩⟩ : (schemeStack Ue).toSchPseudofunctor.obj
              ⟨Opposite.op (Spec (.of L))⟩)) :=
          congrArg (fun φ => pt _ (((ofPresheafHom φ).app
            ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
            (⟨⟨a ≫ pU⟩⟩ : (schemeStack Ue).toSchPseudofunctor.obj
              ⟨Opposite.op (Spec (.of L))⟩))) hcoarse_e
      _ = pt _ (((ofPresheafHom (yoneda.map (b ≫ g2) ≫
            (selectedCoarseDenseAffineOpen X Wbar).2.2.2.1)).app
              ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
            (⟨⟨𝟙 (Spec (.of L))⟩⟩ : (schemeStack (Spec (.of L))).toSchPseudofunctor.obj
              ⟨Opposite.op (Spec (.of L))⟩)) := by
          have hpt : (a ≫ pU) ≫ je = b ≫ g2 := by
            rw [Category.assoc]; exact hab
          exact congrArg (fun w => pt _ (((ofPresheafHom (yoneda.map w ≫
            (selectedCoarseDenseAffineOpen X Wbar).2.2.2.1)).app
              ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
              (⟨⟨𝟙 (Spec (.of L))⟩⟩ : (schemeStack (Spec (.of L))).toSchPseudofunctor.obj
                ⟨Opposite.op (Spec (.of L))⟩))) hpt
      _ = pt _ (((πWb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
            (((νbar.nu.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
              (((inclSb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj s2))) := hW2.symm
  obtain ⟨hisoW⟩ := IsGeometricPointBijection.nonempty_iso_obj
    (selectedCoarseDenseAffineOpen X Wbar).2.2.2.2.2.2.2.1.2 L hcoarseEq
  obtain ⟨sq2⟩ := hcart2
  set iObj : (νbar.sourceWhole.W.toStackOver νbar.source).X.toSchPseudofunctor.obj
      ⟨Opposite.op (Spec (.of L))⟩ :=
    ((i.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
      (((inclS).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj s1) with hiObj
  have e1 : (((νbar.nu.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
        (((inclSb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj iObj)) ≅
      (((νbar.nu.left).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj
        (((inclSb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj s2)) :=
    (@asIso _ _ _ _ (((TwoCartesianSquareAt.comm sq2).hom.as.app
      ⟨Opposite.op (Spec (.of L))⟩).toNatTrans.app
        (((inclS).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj s1))
        (CategoryTheory.IsGroupoid.all_isIso _)) ≪≫ hisoW
  obtain ⟨hisoS⟩ := locnormSourceWholeIsoOfCommonTarget νbar e1 (Iso.refl _) hiso2.symm
  have hpt_id : (yoneda.map ((a ≫ pT) ≫ i1) ≫
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 ≫ c.left.hom).app
        (Opposite.op (Spec (.of L))) (𝟙 (Spec (.of L))) =
      (yoneda.map (b ≫ i2) ≫
        (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).2.2.2.1).app
        (Opposite.op (Spec (.of L))) (𝟙 (Spec (.of L))) := by
    calc (yoneda.map ((a ≫ pT) ≫ i1) ≫
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 ≫ c.left.hom).app
          (Opposite.op (Spec (.of L))) (𝟙 (Spec (.of L)))
        = c.left.hom.app (Opposite.op (Spec (.of L)))
            (pt _ (((πS).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj s1)) :=
          congrArg (c.left.hom.app (Opposite.op (Spec (.of L)))) hS1.symm
      _ = pt _ (((πSb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj iObj) :=
          hom_eq _ (((Classical.choice hc).app ⟨Opposite.op (Spec (.of L))⟩).toNatTrans.app s1)
      _ = pt _ (((πSb).app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj s2) :=
          hom_eq _ (((πSb.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.mapIso hisoS).hom)
      _ = (yoneda.map (b ≫ i2) ≫
            (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).2.2.2.1).app
            (Opposite.op (Spec (.of L))) (𝟙 (Spec (.of L))) := hS2
  have hpresh : yoneda.map ((a ≫ pT) ≫ i1) ≫
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 ≫ c.left.hom =
      yoneda.map (b ≫ i2) ≫
        (selectedCoarseDenseAffineOpen νbar.source νbar.sourceWhole).2.2.2.1 :=
    CategoryTheory.yonedaEquiv.injective (by
      simp only [CategoryTheory.yonedaEquiv_apply]; exact hpt_id)
  have hfield : ∀ x : substackFunctionField νbar.source νbar.sourceWhole,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap ((a ≫ pT) ≫ i1)) (ψ x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (b ≫ i2)) x := by
    intro x
    set z := νbar.fieldIso.symm x with hz
    have hx : νbar.fieldIso z = x := νbar.fieldIso.apply_symm_apply x
    calc (AlgebraicGeometry.Scheme.Hom.functionFieldMap ((a ≫ pT) ≫ i1)) (ψ x)
        = (AlgebraicGeometry.Scheme.Hom.functionFieldMap a)
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap pT)
              ((AlgebraicGeometry.Scheme.Hom.functionFieldMap i1) (ψ x))) := by
          rw [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp,
            AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]; rfl
      _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap a)
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap αa) (ψ x)) := by
          congr 1
          show (AlgebraicGeometry.Scheme.Hom.functionFieldMap pT)
              ((AlgebraicGeometry.Scheme.Hom.functionFieldMap i1) (ψ x)) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap (pT ≫ i1)) (ψ x)
          rw [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]; rfl
      _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap a)
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap hmap) z) := by
          congr 1
          rw [← hx]; exact hPaEq z
      _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (a ≫ hmap)) z :=
          (ConcreteCategory.congr_hom
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp a hmap) z).symm
      _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (b ≫ g2)) z := by
          simp only [hab]
      _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap b)
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g2) z) :=
          ConcreteCategory.congr_hom
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp b g2) z
      _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap b)
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap i2) x) := by
          congr 1
          rw [← hx]; exact (hEbar z).symm
      _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (b ≫ i2)) x :=
          (ConcreteCategory.congr_hom
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp b i2) x).symm
  refine ⟨Spec (.of L), inferInstance, (a ≫ pT) ≫ i1, b ≫ i2, inferInstance, inferInstance,
    hpresh, ?_⟩
  intro _ _ _ x
  exact hfield x

end HodgeAtoms.Stack
