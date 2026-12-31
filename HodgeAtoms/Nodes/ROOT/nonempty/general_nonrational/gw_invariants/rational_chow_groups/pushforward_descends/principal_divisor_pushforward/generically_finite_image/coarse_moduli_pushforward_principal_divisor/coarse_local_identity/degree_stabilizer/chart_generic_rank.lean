module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.spaceRep_cancel_of_fullyFaithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_coarse_factorisation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_local_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_baseChange_schemeStackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity.degree_stabilizer.fiber_stabilizer_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity.degree_stabilizer.two_cartesian_mod_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.KrullDimension.Field
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Generic-fibre rank formula for the local well-nigh affine chart `v0 : V0 ⟶ Wloc`:
the fibre rank `pA.finrank a₀` of `v0` over the DVR stalk `A = 𝒪_{πAU, p0}` is positive
and equals `genericStabilizerOrder ν.source ν.sourceWhole * qR.finrank ηR`. -/
@[blueprint "HodgeAtoms.Stack.chart_generic_rank_eq_stabilizer_mul"]
theorem chart_generic_rank_eq_stabilizer_mul
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {W : IntegralClosedSubstack X} (ν : normalizationDatum X W)
    (Wloc : StackInGroupoids.{u}) (hWloc : IsAlgebraicStack Wloc)
    (gC : StackInGroupoids.Hom Wloc ν.source.X)
    (hStab : IsStabilizerPreserving gC)
    (U0 V0 : Scheme.{u}) (v0 : StackInGroupoids.Hom (schemeStack V0) Wloc)
    (w0 : StackInGroupoids.Hom Wloc (schemeStack U0))
    (NC : AlgSpace.{u})
    (πC : StackInGroupoids.Hom ν.source.X (ofAlgSpace NC))
    (hπCinit : ∀ (A : AlgSpace.{u}) (ψ : StackInGroupoids.Hom ν.source.X (ofAlgSpace A)),
      ∃! dA : NC ⟶ A, Nonempty (Pseudofunctor.StrongTrans.Modification
        (πC.vcomp (ofPresheafHom dA.hom)) ψ))
    (fC : AlgSpace.ofScheme.obj U0 ⟶ NC)
    (hcart : IsTwoCartesian gC w0 πC (ofPresheafHom fC.hom))
    (hcommC : Nonempty (Pseudofunctor.StrongTrans.Modification
      (gC.vcomp πC) (w0.vcomp (ofPresheafHom fC.hom))))
    (q0 : V0 ⟶ U0) (hq0 : q0 = yoneda.preimage (homOfStrongTrans (v0.vcomp w0)))
    [IsFinite q0]
    (πAU : Scheme.{u}) (hNormalπA : IsNormalScheme πAU)
    (bA : StackInGroupoids.Hom (schemeStack πAU) Wloc)
    (hbAgC_et : IsRepresentableWith (HoldsViaSome @Etale) (bA.vcomp gC))
    (cA : πAU ⟶ U0) (hcA : cA = yoneda.preimage (homOfStrongTrans (bA.vcomp w0)))
    (πVU : Scheme.{u}) (α : πVU ⟶ V0) (β : πVU ⟶ πAU)
    [Etale α] [Surjective α]
    (hαq0 : α ≫ q0 = β ≫ cA)
    (hmodV : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.schemeStackMap β).vcomp bA)
      ((HodgeAtoms.schemeStackMap α).vcomp v0)))
    (u0 : U0)
    [IsDomain (U0.presheaf.stalk u0)] [IsDiscreteValuationRing (U0.presheaf.stalk u0)]
    [Flat (Limits.pullback.snd q0 (U0.fromSpecStalk u0))]
    (p0 : πAU) (hcAp0 : cA p0 = u0)
    [IsDomain (πAU.presheaf.stalk p0)] [IsDiscreteValuationRing (πAU.presheaf.stalk p0)]
    (hcAp0_inj : Function.Injective (cA.stalkMap p0).hom)
    (RA_fib : SpaceRep v0 ((HodgeAtoms.schemeStackMap (πAU.fromSpecStalk p0)).vcomp bA))
    (ZA : Scheme.{u}) (eZA : yoneda.obj ZA ≅ RA_fib.space)
    (pA : ZA ⟶ Spec (πAU.presheaf.stalk p0))
    (hpA : eZA.hom ≫ RA_fib.toBase = yoneda.map pA)
    [IsFinite pA] [Flat pA] [Surjective pA] :
    pA.finrank (IsLocalRing.closedPoint (πAU.presheaf.stalk p0)) =
      genericStabilizerOrder ν.source ν.sourceWhole *
        (Limits.pullback.snd q0 (U0.fromSpecStalk u0)).finrank
          (genericPoint (Spec (U0.presheaf.stalk u0))) ∧
      0 < pA.finrank (IsLocalRing.closedPoint (πAU.presheaf.stalk p0)) := by
  classical
  let R : CommRingCat.{u} := U0.presheaf.stalk u0
  let ρR : Spec R ⟶ U0 := U0.fromSpecStalk u0
  let qR : Limits.pullback q0 ρR ⟶ Spec R := Limits.pullback.snd q0 ρR
  let ηR : Spec R := genericPoint (Spec R)
  let A : CommRingCat.{u} := πAU.presheaf.stalk p0
  let ρA : Spec A ⟶ πAU := πAU.fromSpecStalk p0
  let a₀ : Spec A := IsLocalRing.closedPoint A
  let ηA : Spec A := genericPoint (Spec A)
  -- Step 1: `pA.finrank` is constant on `Spec A` and strictly positive.
  have hpos : 0 < pA.finrank a₀ := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hnot := (Scheme.Hom.finrank_eq_zero_iff_notMem_range pA a₀).mp hz
    exact hnot (Surjective.surj (f := pA) a₀)
  have hpA_const : pA.finrank a₀ = pA.finrank ηA := by
    have : IsAffine ZA := isAffine_of_isAffineHom pA
    let φA : A ⟶ Γ(ZA, ⊤) := (Scheme.ΓSpecIso A).inv ≫ pA.appTop
    have hpAeq : pA = ZA.isoSpec.hom ≫ Spec.map φA := by
      calc pA = pA ≫ (Spec A).isoSpec.hom ≫ (Spec A).isoSpec.inv := by
            rw [Iso.hom_inv_id, Category.comp_id]
        _ = ZA.isoSpec.hom ≫ Spec.map pA.appTop ≫ (Spec A).isoSpec.inv := by
            rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality pA, Category.assoc]
        _ = ZA.isoSpec.hom ≫ Spec.map φA := by
            rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv]
    let : Algebra A Γ(ZA, ⊤) := φA.hom.toAlgebra
    have hSpecFin : IsFinite (Spec.map φA) := by
      have h2 : Spec.map φA = ZA.isoSpec.inv ≫ pA := by rw [hpAeq, Iso.inv_hom_id_assoc]
      rw [h2]; infer_instance
    have hSpecFlat : Flat (Spec.map φA) := by
      have h2 : Spec.map φA = ZA.isoSpec.inv ≫ pA := by rw [hpAeq, Iso.inv_hom_id_assoc]
      rw [h2]; infer_instance
    have : Module.Finite A Γ(ZA, ⊤) := (IsFinite.SpecMap_iff φA).mp hSpecFin
    have : Module.Flat A Γ(ZA, ⊤) :=
      RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp hSpecFlat)
    have : Module.Free A Γ(ZA, ⊤) := Module.free_of_flat_of_isLocalRing
    have hfin : ∀ x : PrimeSpectrum A, pA.finrank x = Module.finrank A Γ(ZA, ⊤) := fun x => by
      rw [hpAeq, Scheme.Hom.finrank_comp_left_of_isIso]
      change Scheme.Hom.finrank (Spec.map (CommRingCat.ofHom (algebraMap A Γ(ZA, ⊤)))) x = _
      rw [Scheme.Hom.finrank_SpecMap_algebraMap A Γ(ZA, ⊤) x]
      exact congrFun (Module.rankAtStalk_eq_finrank_of_free (R := A) (M := Γ(ZA, ⊤))) x
    rw [hfin a₀, hfin ηA]
  refine ⟨?_, hpos⟩
  -- Step 2: Base change to the fraction field `F_η := FractionRing A`.
  let F_η : Type u := FractionRing A
  let xF : Spec (CommRingCat.of F_η) := IsLocalRing.closedPoint F_η
  let κ_η : Spec (CommRingCat.of F_η) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap A F_η))
  have hκ_η_pt : κ_η xF = ηA := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap A F_η) (IsLocalRing.maximalIdeal F_η) = ηA.asIdeal
    have hmax : IsLocalRing.maximalIdeal F_η = ⊥ := IsLocalRing.maximalIdeal_eq_bot
    rw [hmax]
    have hbot : Ideal.comap (algebraMap A F_η) (⊥ : Ideal F_η) = (⊥ : Ideal A) := by
      ext x
      rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot]
      exact map_eq_zero_iff (algebraMap A F_η) (IsFractionRing.injective A F_η)
    have hηA : ηA.asIdeal = ⊥ := by
      have hspec : ηA ⤳ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) :=
        (genericPoint_spec (Spec A)).specializes (Set.mem_univ _)
      exact le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes _ _).mpr hspec)
    rw [hbot, hηA]
  let tA : StackInGroupoids.Hom (schemeStack (Spec A)) Wloc :=
    (HodgeAtoms.schemeStackMap ρA).vcomp bA
  let r_η : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F_η))) Wloc :=
    (HodgeAtoms.schemeStackMap κ_η).vcomp tA
  let φ_η : Spec (CommRingCat.of F_η) ⟶ U0 := κ_η ≫ ρA ≫ cA
  -- `φ_η` factors through `ρR : Spec R ⟶ U0` hitting `ηR`.
  let eStalkU0 : R ≅ U0.presheaf.stalk (cA p0) :=
    U0.presheaf.stalkCongr (Inseparable.of_eq hcAp0.symm)
  let σA : Spec A ⟶ Spec R := Spec.map (eStalkU0.hom ≫ cA.stalkMap p0)
  have hρAcA : ρA ≫ cA = σA ≫ ρR := by
    have h1 := Scheme.SpecMap_stalkMap_fromSpecStalk (f := cA) (x := p0)
    have h2 : Spec.map eStalkU0.hom ≫ ρR = U0.fromSpecStalk (cA p0) := by
      have h : ∀ (u : U0) (hu : u = u0),
          Spec.map (U0.presheaf.stalkCongr (Inseparable.of_eq hu.symm)).hom ≫
            U0.fromSpecStalk u0 = U0.fromSpecStalk u := by
        rintro u rfl
        rw [TopCat.Presheaf.stalkCongr_hom]
        simp
      exact h (cA p0) hcAp0
    rw [← h1, ← h2, ← Category.assoc, ← Spec.map_comp]
  have hκσ_pt : (κ_η ≫ σA) xF = ηR := by
    apply PrimeSpectrum.ext
    have hinj : Function.Injective ((eStalkU0.hom ≫ cA.stalkMap p0).hom) := by
      rw [CommRingCat.hom_comp]
      have h1 : Function.Injective eStalkU0.hom.hom :=
        ((ConcreteCategory.isIso_iff_bijective eStalkU0.hom).mp inferInstance).1
      exact hcAp0_inj.comp h1
    have hcomp_inj : Function.Injective
        ((algebraMap A F_η).comp (eStalkU0.hom ≫ cA.stalkMap p0).hom) :=
      (IsFractionRing.injective A F_η).comp hinj
    have hmax : IsLocalRing.maximalIdeal F_η = ⊥ := IsLocalRing.maximalIdeal_eq_bot
    have hηR : ηR.asIdeal = ⊥ := by
      have hspec : ηR ⤳ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) :=
        (genericPoint_spec (Spec R)).specializes (Set.mem_univ _)
      exact le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes _ _).mpr hspec)
    change Ideal.comap ((eStalkU0.hom ≫ cA.stalkMap p0).hom)
      (Ideal.comap (algebraMap A F_η) (IsLocalRing.maximalIdeal F_η)) = ηR.asIdeal
    rw [hmax, hηR, Ideal.comap_comap]
    ext x
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot]
    exact map_eq_zero_iff _ hcomp_inj
  have hφ_η_fac : φ_η = (κ_η ≫ σA) ≫ ρR := by
    dsimp only [φ_η]
    rw [hρAcA, Category.assoc]
  have hS_η_finrank :
      (Limits.pullback.snd q0 φ_η).finrank xF = qR.finrank ηR := by
    let e1 : Limits.pullback q0 φ_η ≅ Limits.pullback q0 ((κ_η ≫ σA) ≫ ρR) :=
      Limits.pullback.congrHom rfl hφ_η_fac
    let e2 : Limits.pullback q0 ((κ_η ≫ σA) ≫ ρR) ≅ Limits.pullback qR (κ_η ≫ σA) :=
      (Limits.pullbackLeftPullbackSndIso q0 ρR (κ_η ≫ σA)).symm
    have hcomm : (e1 ≪≫ e2).hom ≫ Limits.pullback.snd qR (κ_η ≫ σA) =
        Limits.pullback.snd q0 φ_η := by
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, e1, e2, qR]
      rw [Limits.pullbackLeftPullbackSndIso_inv_snd_snd]
      simp only [Limits.pullback.congrHom_hom, Limits.pullback.lift_snd, Category.comp_id]
    have : IsFinite (Limits.pullback.snd qR (κ_η ≫ σA)) := inferInstance
    have : Flat (Limits.pullback.snd qR (κ_η ≫ σA)) := inferInstance
    rw [← hcomm, Scheme.Hom.finrank_comp_left_of_isIso,
      Scheme.Hom.finrank_pullback_snd qR (κ_η ≫ σA), hκσ_pt]
  -- Step 3: Base change `RA_fib` along `κ_η` to get `R_η : SpaceRep v0 r_η` represented by `T_η = pullback pA κ_η`.
  have hpA_pre : yoneda.preimage (eZA.hom ≫ RA_fib.toBase) = pA := by
    rw [hpA]; exact yoneda.preimage_map pA
  have hfin_pre : IsFinite (yoneda.preimage (eZA.hom ≫ RA_fib.toBase)) := by
    rw [hpA_pre]; infer_instance
  obtain ⟨R_η, eT_η_raw, hbase_raw⟩ :=
    spaceRep_baseChange_schemeStackMap v0 κ_η tA RA_fib ZA eZA hfin_pre
  let ePbA : Limits.pullback pA κ_η ≅
      Limits.pullback (yoneda.preimage (eZA.hom ≫ RA_fib.toBase)) κ_η :=
    Limits.pullback.congrHom hpA_pre.symm rfl
  let T_η : Scheme.{u} := Limits.pullback pA κ_η
  let eT_η : yoneda.obj T_η ≅ R_η.space := yoneda.mapIso ePbA ≪≫ eT_η_raw
  have hT_η_base : yoneda.preimage (eT_η.hom ≫ R_η.toBase) = Limits.pullback.snd pA κ_η := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    calc (yoneda.mapIso ePbA ≪≫ eT_η_raw).hom ≫ R_η.toBase
        = yoneda.map ePbA.hom ≫ (eT_η_raw.hom ≫ R_η.toBase) := by
          simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
      _ = yoneda.map ePbA.hom ≫ yoneda.map (yoneda.preimage (eT_η_raw.hom ≫ R_η.toBase)) := by
          rw [yoneda.map_preimage]
      _ = yoneda.map (ePbA.hom ≫ Limits.pullback.snd _ κ_η) := by
          rw [hbase_raw, ← Functor.map_comp]
      _ = yoneda.map (Limits.pullback.snd pA κ_η) := by
          congr 1
          simp [ePbA]
  -- Construct `k_η : T_η ⟶ Limits.pullback q0 φ_η`.
  have hnatU0 : ∀ {S T : Scheme.{u}} (f : StackInGroupoids.Hom (schemeStack T) Wloc)
      (g : S ⟶ T),
      pt (yoneda.obj U0) (((w0.app ⟨op S⟩).toFunctor.obj ((f.app ⟨op S⟩).toFunctor.obj ⟨⟨g⟩⟩))) =
        g ≫ yoneda.preimage (homOfStrongTrans (f.vcomp w0)) := fun {S T} f g => by
    have hn := hom_eq (yoneda.obj U0)
      (((Cat.Hom.toNatIso ((f.vcomp w0).naturality g.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).hom)
    have hcid : ((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) = ⟨⟨g⟩⟩ := by
      change (⟨⟨g ≫ 𝟙 T⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ T))) = ⟨⟨g⟩⟩
      rw [Category.comp_id]
    have hptf : pt (yoneda.obj U0)
        (((w0.app ⟨op T⟩).toFunctor.obj ((f.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))) =
        yoneda.preimage (homOfStrongTrans (f.vcomp w0)) := by
      have hy := yoneda.map_preimage (homOfStrongTrans (f.vcomp w0))
      have hc := congrArg (fun k : yoneda.obj T ⟶ yoneda.obj U0 => k.app (op T) (𝟙 T)) hy
      exact hc.symm.trans (show 𝟙 T ≫ _ = _ from Category.id_comp _)
    change pt (yoneda.obj U0)
        (((w0.app ⟨op S⟩).toFunctor.obj ((f.app ⟨op S⟩).toFunctor.obj
          (((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj ⟨⟨𝟙 T⟩⟩)))) =
        g ≫ pt (yoneda.obj U0)
          (((w0.app ⟨op T⟩).toFunctor.obj ((f.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))) at hn
    rw [hcid, hptf] at hn
    exact hn
  have hr_η_w0 : yoneda.preimage (homOfStrongTrans (r_η.vcomp w0)) = φ_η := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    ext S g
    cases S with | op S =>
    change pt (yoneda.obj U0)
        ((w0.app ⟨op S⟩).toFunctor.obj
          ((bA.app ⟨op S⟩).toFunctor.obj ⟨⟨(g ≫ κ_η) ≫ ρA⟩⟩)) = g ≫ φ_η
    rw [hnatU0 bA ((g ≫ κ_η) ≫ ρA), ← hcA]
    simp only [φ_η, Category.assoc]
  let fT_η : T_η ⟶ V0 := yoneda.preimage (eT_η.hom ≫ R_η.toSource)
  let gT_η : T_η ⟶ Spec (CommRingCat.of F_η) := yoneda.preimage (eT_η.hom ≫ R_η.toBase)
  have hfT_comm : fT_η ≫ q0 = gT_η ≫ φ_η := by
    let obj := R_η.objOf (eT_η.hom.app (op T_η) (𝟙 T_η))
    have hfst : pt (yoneda.obj V0) obj.fst = fT_η := by
      have h1 : pt (yoneda.obj V0) obj.fst =
          R_η.toSource.app (op T_η) (eT_η.hom.app (op T_η) (𝟙 T_η)) :=
        (R_η.toSource_app (op T_η) _).symm
      have hy := yoneda.map_preimage (eT_η.hom ≫ R_η.toSource)
      have hc := congrArg (fun k : yoneda.obj T_η ⟶ yoneda.obj V0 => k.app (op T_η) (𝟙 T_η)) hy
      exact h1.trans (hc.symm.trans (Category.id_comp fT_η))
    have hsnd : pt (yoneda.obj (Spec (CommRingCat.of F_η))) obj.snd = gT_η := by
      have h1 : pt (yoneda.obj (Spec (CommRingCat.of F_η))) obj.snd =
          R_η.toBase.app (op T_η) (eT_η.hom.app (op T_η) (𝟙 T_η)) :=
        (R_η.toBase_app (op T_η) _).symm
      have hy := yoneda.map_preimage (eT_η.hom ≫ R_η.toBase)
      have hc := congrArg (fun k : yoneda.obj T_η ⟶ yoneda.obj (Spec (CommRingCat.of F_η)) =>
        k.app (op T_η) (𝟙 T_η)) hy
      exact h1.trans (hc.symm.trans (Category.id_comp gT_η))
    have hiso := hom_eq (yoneda.obj U0) ((w0.app ⟨op T_η⟩).toFunctor.map obj.iso.hom)
    have hL : pt (yoneda.obj U0) ((w0.app ⟨op T_η⟩).toFunctor.obj
        ((v0.app ⟨op T_η⟩).toFunctor.obj obj.fst)) = fT_η ≫ q0 := by
      have h1 : obj.fst = ⟨⟨fT_η⟩⟩ := ULift.ext (Discrete.ext hfst)
      rw [h1, hnatU0 v0 fT_η, ← hq0]
    have hR : pt (yoneda.obj U0) ((w0.app ⟨op T_η⟩).toFunctor.obj
        ((r_η.app ⟨op T_η⟩).toFunctor.obj obj.snd)) = gT_η ≫ φ_η := by
      have h1 : obj.snd = ⟨⟨gT_η⟩⟩ := ULift.ext (Discrete.ext hsnd)
      rw [h1, hnatU0 r_η gT_η, hr_η_w0]
    exact hL.symm.trans (hiso.trans hR)
  let k_η : T_η ⟶ Limits.pullback q0 φ_η := Limits.pullback.lift fT_η gT_η hfT_comm
  have hk_snd_eq : k_η ≫ Limits.pullback.snd q0 φ_η = Limits.pullback.snd pA κ_η := by
    rw [Limits.pullback.lift_snd]; exact hT_η_base
  have hfin_ksnd : IsFinite (k_η ≫ Limits.pullback.snd q0 φ_η) := by
    rw [hk_snd_eq]; infer_instance
  have hT_η_finrank :
      (k_η ≫ Limits.pullback.snd q0 φ_η).finrank xF = pA.finrank a₀ := by
    rw [hk_snd_eq, Scheme.Hom.finrank_pullback_snd pA κ_η, hκ_η_pt, ← hpA_const]
  -- Step 4: Construct the generic point `rY : Spec F_η ⟶ ν.sourceWhole.W.toStack`.
  let ιWhole : StackInGroupoids.Hom ν.sourceWhole.W.toStack ν.source.X :=
    (ν.sourceWhole.W.inclusionOver ν.source).left
  let liftWhole : ∀ {G : StackInGroupoids.{u}},
      StackInGroupoids.Hom G ν.source.X → StackInGroupoids.Hom G ν.sourceWhole.W.toStack :=
    fun f => ClosedSubstack.lift ν.sourceWhole.W f (fun _ _ => by rw [ν.source_is_whole]; trivial)
  have hliftWhole_comp : ∀ {G : StackInGroupoids.{u}} (f : StackInGroupoids.Hom G ν.source.X),
      (liftWhole f).vcomp ιWhole = f := fun f =>
    ClosedSubstack.lift_comp_inclusion ν.sourceWhole.W f _
  let rY : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F_η))) ν.sourceWhole.W.toStack :=
    liftWhole (r_η.vcomp gC)
  have hrY_mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rY.vcomp ιWhole) (r_η.vcomp gC)) :=
    nonempty_modification_of_eq (hliftWhole_comp (r_η.vcomp gC))
  have hrY_gen : closure {StackPoints.ofScheme rY xF} = Set.univ := by
    -- `x_η := ρA ηA` has coheight 0 on `πAU`, hence maps to the unique generic point of `ν.source`.
    let x_η : πAU := ρA ηA
    have hx_η_coh0 : @Order.coheight πAU (specializationPreorder πAU) x_η = 0 := by
      have : IsIso (ρA.stalkMap ηA) := AlgebraicGeometry.Scheme.isIso_stalkMap_fromSpecStalk πAU p0 ηA
      have : ηA.asIdeal.IsPrime := ηA.isPrime
      let eStalk : πAU.presheaf.stalk x_η ≃+* Localization.AtPrime ηA.asIdeal :=
        (asIso (ρA.stalkMap ηA) ≪≫ Spec.stalkIso A ηA).commRingCatIsoToRingEquiv
      have hηA : ηA.asIdeal = ⊥ := by
        have hspec : ηA ⤳ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) :=
          (genericPoint_spec (Spec A)).specializes (Set.mem_univ _)
        exact le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes _ _).mpr hspec)
      have hfieldLoc : IsField (Localization.AtPrime ηA.asIdeal) := by
        refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
        induction a using Localization.induction_on with
        | H r =>
          have hr0 : r.1 ≠ 0 := by intro h0; apply ha; rw [h0, Localization.mk_zero]
          have hrMem : r.1 ∈ ηA.asIdeal.primeCompl :=
            fun h => hr0 (Ideal.mem_bot.mp (hηA ▸ h))
          refine ⟨Localization.mk r.2.1 ⟨r.1, hrMem⟩, ?_⟩
          rw [Localization.mk_mul, mul_comm r.1 r.2.1]
          exact Localization.mk_self ⟨r.2.1 * r.1, mul_mem r.2.2 hrMem⟩
      have hfieldSt : IsField (πAU.presheaf.stalk x_η) := by
        refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
        obtain ⟨b, hb⟩ := hfieldLoc.mul_inv_cancel
          (fun h => ha (eStalk.injective (h.trans (map_zero eStalk).symm)))
        exact ⟨eStalk.symm b, eStalk.injective
          (by rw [map_mul, eStalk.apply_symm_apply, hb, map_one])⟩
      have hdim0 : ringKrullDim (πAU.presheaf.stalk x_η) = 0 :=
        ringKrullDim_eq_zero_of_isField hfieldSt
      have h2 := AlgebraicGeometry.ringKrullDim_stalk_eq_coheight (X := πAU) x_η
      rw [hdim0] at h2
      exact WithBot.coe_eq_coe.mp (show ((Order.coheight x_η : ℕ∞) : WithBot ℕ∞) =
        ((0 : ℕ∞) : WithBot ℕ∞) by rw [← h2]; rfl)
    have hpt_eq : StackPoints.ofScheme (r_η.vcomp gC) xF =
        StackPoints.ofScheme (bA.vcomp gC) x_η := by
      have h1 := stackPointsMap_ofScheme_comp r_η gC xF
      have h2 : StackPoints.ofScheme r_η xF = StackPoints.ofScheme tA (κ_η xF) := by
        show StackPoints.ofScheme ((HodgeAtoms.schemeStackMap κ_η).vcomp tA) xF = _
        rw [HodgeAtoms.schemeStackMap_def]
        exact StackPoints.ofScheme_precomp tA κ_η xF
      have h3 : StackPoints.ofScheme tA (κ_η xF) = StackPoints.ofScheme bA (ρA (κ_η xF)) := by
        show StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ρA).vcomp bA) (κ_η xF) = _
        rw [HodgeAtoms.schemeStackMap_def]
        exact StackPoints.ofScheme_precomp bA ρA (κ_η xF)
      have h4 := stackPointsMap_ofScheme_comp bA gC x_η
      rw [← h1, h2, h3, hκ_η_pt, h4]
    -- Use `etaleChart_coheight` and irreducibility of `ν.sourceWhole`.
    let : TopologicalSpace (StackPoints ν.source.X) := dmFiniteTypeProperStacks.pointsTopology _
    let : TopologicalSpace (StackPoints ν.sourceWhole.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hcoh0 : @Order.coheight (StackPoints ν.source.X)
        (specializationPreorder (StackPoints ν.source.X))
        (StackPoints.ofScheme (r_η.vcomp gC) xF) = 0 := by
      rw [hpt_eq]
      have h1 := etaleChart_coheight ν.source
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩ (bA.vcomp gC) hbAgC_et x_η
      exact h1.symm.trans hx_η_coh0
    -- Every point of `ν.sourceWhole.W.toStack` is specialized from the generic point `ξ₀`.
    let : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    let : TopologicalSpace (dmFiniteTypeProperStacks.points ν.sourceWhole.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    obtain ⟨ξ₀, hξ₀⟩ := integral_points_generic ν.sourceWhole
    have hpm_inj : Function.Injective ν.sourceWhole.W.pointsMap :=
      (ClosedSubstack.pointsMap_embedding ν.sourceWhole.W).injective
    have hspec : ν.sourceWhole.W.pointsMap ξ₀ ⤳
        ν.sourceWhole.W.pointsMap (StackPoints.ofScheme rY xF) := by
      have hcont : Continuous ν.sourceWhole.W.pointsMap :=
        (ClosedSubstack.pointsMap_embedding ν.sourceWhole.W).continuous
      exact Specializes.map (specializes_iff_mem_closure.mpr (by rw [hξ₀]; trivial)) hcont
    have hpm_rY : ν.sourceWhole.W.pointsMap (StackPoints.ofScheme rY xF) =
        StackPoints.ofScheme (r_η.vcomp gC) xF := by
      rw [ClosedSubstack.pointsMap_ofScheme]
      exact congrArg (fun f => StackPoints.ofScheme f xF) (hliftWhole_comp (r_η.vcomp gC))
    rw [hpm_rY] at hspec
    let : Preorder (StackPoints ν.source.X) := specializationPreorder _
    have hmax : IsMax (StackPoints.ofScheme (r_η.vcomp gC) xF) :=
      Order.coheight_eq_zero.mp hcoh0
    have hspec2 : StackPoints.ofScheme (r_η.vcomp gC) xF ⤳
        ν.sourceWhole.W.pointsMap ξ₀ := hmax hspec
    have heqX : ν.sourceWhole.W.pointsMap ξ₀ =
        StackPoints.ofScheme (r_η.vcomp gC) xF :=
      rationalCycleBasisT0 ν.source
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩ _ _
        (inseparable_iff_closure_eq.mp (inseparable_iff_specializes_and.mpr ⟨hspec, hspec2⟩))
    have heq : ξ₀ = StackPoints.ofScheme rY xF :=
      hpm_inj (heqX.trans hpm_rY.symm)
    rw [← heq]
    exact hξ₀
  -- Step 5: Verify `hLocIso` via `genericChartFibre_localIso` + `modification_lift_of_isTwoCartesian`.
  let cW := selectedCoarseDenseAffineOpen ν.source ν.sourceWhole
  let M_W : AlgSpace.{u} := cW.1.left
  let π_W : StackInGroupoids.Hom ν.sourceWhole.W.toStack (ofAlgSpace M_W) := cW.2.1.left
  let A_W : Scheme.{u} := cW.2.2.1
  let j_W : yoneda.obj A_W ⟶ M_W.obj := cW.2.2.2.1
  have hAW_int : IsIntegral A_W := (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
  have hjW_open : (@IsOpenImmersion).presheaf j_W := cW.2.2.2.2.2.2.2.2.2.1
  have hjW_dense : DenseRange (Points.map j_W) := cW.2.2.2.2.2.2.2.2.2.2
  -- Canonical coarse-space comparison `eNW : NC ⟶ M_W`.
  let π_toW : StackInGroupoids.Hom ν.source.X (ofAlgSpace M_W) :=
    (liftWhole (𝟙 ν.source.X)).vcomp π_W
  obtain ⟨eNW, heNW_mod, -⟩ := hπCinit M_W π_toW
  have heNW_eq : πC.vcomp (ofPresheafHom eNW.hom) = π_toW :=
    strongTrans_eq_of_modification_ofAlgSpace heNW_mod
  -- Open subscheme `U_A ⊆ πAU` over `A_W`.
  let fU0_W : yoneda.obj U0 ⟶ M_W.obj := fC.hom ≫ eNW.hom
  let hπA_W : yoneda.obj πAU ⟶ M_W.obj := yoneda.map cA ≫ fU0_W
  let U_A : Scheme.{u} := hjW_open.rep.pullback hπA_W
  let ι_UA : U_A ⟶ πAU := hjW_open.rep.snd hπA_W
  let s_A : U_A ⟶ A_W := yoneda.preimage (hjW_open.rep.fst hπA_W)
  have hι_UA_open : IsOpenImmersion ι_UA := hjW_open.property_snd hπA_W
  have hUA_pb : yoneda.map s_A ≫ j_W = yoneda.map ι_UA ≫ hπA_W := by
    rw [yoneda.map_preimage]
    exact (hjW_open.rep.isPullback hπA_W).w
  have hUA_red : AlgebraicGeometry.IsReduced U_A := by
    have : ∀ x : πAU, _root_.IsReduced (πAU.presheaf.stalk x) := fun x =>
      letI := hNormalπA.isDomain_stalk x; inferInstance
    have : AlgebraicGeometry.IsReduced πAU := isReduced_of_isReduced_stalk πAU
    exact Stacks.AlgebraicGeometry.isReduced_of_etale ι_UA
  let a_UA : StackInGroupoids.Hom (schemeStack U_A) ν.sourceWhole.W.toStack :=
    liftWhole ((HodgeAtoms.schemeStackMap ι_UA).vcomp (bA.vcomp gC))
  have ha_UA_et : IsRepresentableWith (HoldsViaSome @Etale) a_UA := by
    have hι_rep : IsRepresentableWith (HoldsViaSome @Etale) (HodgeAtoms.schemeStackMap ι_UA) := by
      rw [HodgeAtoms.schemeStackMap_def, ← AlgSpace.ofScheme_map_hom ι_UA]
      exact isRepresentableEtale_of_presheaf (Y := U_A) (W := AlgSpace.ofScheme.obj πAU)
        (AlgSpace.ofScheme.map ι_UA).hom (by
          rw [AlgSpace.ofScheme_map_hom]
          exact MorphismProperty.relative_map (P := @Etale) (F := yoneda) (f := ι_UA) inferInstance)
    have hcomp_et : IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.schemeStackMap ι_UA).vcomp (bA.vcomp gC)) :=
      compositionRepresentableEtale (HodgeAtoms.schemeStackMap ι_UA) (bA.vcomp gC)
        hι_rep hbAgC_et
    have hcomp_eq : (show (schemeStack U_A).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
        a_UA ≫ ιWhole) = (HodgeAtoms.schemeStackMap ι_UA).vcomp (bA.vcomp gC) :=
      hliftWhole_comp _
    have hcomp_et' : IsRepresentableWith (HoldsViaSome @Etale)
        (show (schemeStack U_A).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
          a_UA ≫ ιWhole) := by
      rw [hcomp_eq]; exact hcomp_et
    refine ⟨(schemeStack U_A).isGroupoid, ν.sourceWhole.W.toStack.isGroupoid, fun T t => ?_⟩
    obtain ⟨R1, hR1⟩ := hcomp_et'.2.2 T (t.vcomp ιWhole)
    have hff : ∀ S : Scheme.{u},
        (ιWhole.app ⟨op S⟩).toFunctor.Full ∧ (ιWhole.app ⟨op S⟩).toFunctor.Faithful := fun S =>
      ⟨(ν.sourceWhole.W.objects.prop ⟨op S⟩).fullyFaithfulι.full,
       (ν.sourceWhole.W.objects.prop ⟨op S⟩).fullyFaithfulι.faithful⟩
    exact spaceRep_cancel_of_fullyFaithful a_UA ιWhole hff T t R1 hR1
  have hco_UA : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a_UA.vcomp π_W) (ofPresheafHom (yoneda.map s_A ≫ j_W))) := by
    apply nonempty_modification_of_eq
    have h1 : a_UA.vcomp π_W =
        ((HodgeAtoms.schemeStackMap ι_UA).vcomp (bA.vcomp gC)).vcomp π_toW := by
      apply strongTrans_eq_of_pt; intro T x; rfl
    have h2 : ((HodgeAtoms.schemeStackMap ι_UA).vcomp (bA.vcomp gC)).vcomp π_toW =
        ofPresheafHom (yoneda.map ι_UA ≫ hπA_W) := by
      obtain ⟨mc⟩ := hcommC
      have hcommEq : gC.vcomp πC = w0.vcomp (ofPresheafHom fC.hom) :=
        strongTrans_eq_of_modification_ofAlgSpace ⟨mc⟩
      have hbAw0 : bA.vcomp w0 = ofPresheafHom (yoneda.map cA) := by
        apply strongTrans_eq_of_pt; intro T x
        have hy := yoneda.map_preimage (homOfStrongTrans (bA.vcomp w0))
        rw [← hcA] at hy
        exact (congrArg (fun k : yoneda.obj πAU ⟶ yoneda.obj U0 => k.app (op T) x.down.as) hy).symm
      rw [← heNW_eq]
      apply strongTrans_eq_of_pt; intro T x
      have hA1 : pt M_W.obj ((((HodgeAtoms.schemeStackMap ι_UA).vcomp (bA.vcomp gC)).vcomp
          (πC.vcomp (ofPresheafHom eNW.hom))).app ⟨op T⟩ |>.toFunctor.obj x) =
          eNW.hom.app (op T) (pt NC.obj (((gC.vcomp πC).app ⟨op T⟩).toFunctor.obj
            ((bA.app ⟨op T⟩).toFunctor.obj ⟨⟨x.down.as ≫ ι_UA⟩⟩))) := rfl
      have hA2 : eNW.hom.app (op T) (pt NC.obj (((gC.vcomp πC).app ⟨op T⟩).toFunctor.obj
            ((bA.app ⟨op T⟩).toFunctor.obj ⟨⟨x.down.as ≫ ι_UA⟩⟩))) =
          eNW.hom.app (op T) (fC.hom.app (op T) (pt (yoneda.obj U0)
            (((bA.vcomp w0).app ⟨op T⟩).toFunctor.obj ⟨⟨x.down.as ≫ ι_UA⟩⟩))) := by
        rw [hcommEq]; rfl
      have hA3 : eNW.hom.app (op T) (fC.hom.app (op T) (pt (yoneda.obj U0)
            (((bA.vcomp w0).app ⟨op T⟩).toFunctor.obj ⟨⟨x.down.as ≫ ι_UA⟩⟩))) =
          pt M_W.obj (((ofPresheafHom (yoneda.map ι_UA ≫ hπA_W)).app ⟨op T⟩).toFunctor.obj x) := by
        rw [hbAw0]; rfl
      exact hA1.trans (hA2.trans hA3)
    rw [h1, h2, ← hUA_pb]
  -- Factor `rY ≫ π_W` through `j_W : A_W ⟶ M_W`.
  obtain ⟨φ_W, hφ_W_pt, hφ_W_mod⟩ :=
    genericChart_coarse_factorisation ν.sourceWhole A_W j_W hjW_open hjW_dense hAW_int F_η rY hrY_gen
  have hφ_W_eq : yoneda.map φ_W ≫ j_W = yoneda.map φ_η ≫ fU0_W := by
    have h1 := strongTrans_eq_of_modification_ofAlgSpace hφ_W_mod
    have h2 : rY.vcomp π_W = ofPresheafHom (yoneda.map φ_η ≫ fU0_W) := by
      obtain ⟨mc⟩ := hcommC
      have hcommEq : gC.vcomp πC = w0.vcomp (ofPresheafHom fC.hom) :=
        strongTrans_eq_of_modification_ofAlgSpace ⟨mc⟩
      have hrw0 : r_η.vcomp w0 = ofPresheafHom (yoneda.map φ_η) := by
        apply strongTrans_eq_of_pt; intro T x
        have hy := yoneda.map_preimage (homOfStrongTrans (r_η.vcomp w0))
        rw [hr_η_w0] at hy
        exact (congrArg (fun k : yoneda.obj (Spec (CommRingCat.of F_η)) ⟶ yoneda.obj U0 =>
          k.app (op T) x.down.as) hy).symm
      apply strongTrans_eq_of_pt; intro T x
      have hL : pt M_W.obj (((rY.vcomp π_W).app ⟨op T⟩).toFunctor.obj x) =
          eNW.hom.app (op T) (pt NC.obj (((gC.vcomp πC).app ⟨op T⟩).toFunctor.obj
            ((r_η.app ⟨op T⟩).toFunctor.obj x))) := by
        have := congrArg (fun k => pt M_W.obj ((k.app ⟨op T⟩).toFunctor.obj
          ((gC.app ⟨op T⟩).toFunctor.obj ((r_η.app ⟨op T⟩).toFunctor.obj x)))) heNW_eq
        exact this.symm
      have hR : eNW.hom.app (op T) (pt NC.obj (((gC.vcomp πC).app ⟨op T⟩).toFunctor.obj
            ((r_η.app ⟨op T⟩).toFunctor.obj x))) =
          pt M_W.obj (((ofPresheafHom (yoneda.map φ_η ≫ fU0_W)).app ⟨op T⟩).toFunctor.obj x) := by
        rw [hcommEq]
        change eNW.hom.app (op T) (fC.hom.app (op T) (pt (yoneda.obj U0)
            (((r_η.vcomp w0).app ⟨op T⟩).toFunctor.obj x))) = _
        rw [hrw0]
        rfl
      exact hL.trans hR
    have h3 : ofPresheafHom (yoneda.map φ_W ≫ j_W) = ofPresheafHom (yoneda.map φ_η ≫ fU0_W) :=
      h1.symm.trans h2
    ext T t
    cases T with | op T =>
    exact congrArg (fun k : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F_η)))
        (ofAlgSpace M_W) => pt M_W.obj ((k.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩)) h3
  -- `s_A : U_A ⟶ A_W` is dominant because `κ_η ≫ ρA` lifts to `U_A` and hits `genericPoint A_W`.
  have hs_A_dom : IsDominant s_A := by
    let pb := hjW_open.rep.isPullback hπA_W
    have hw : yoneda.map φ_W ≫ j_W = yoneda.map (κ_η ≫ ρA) ≫ hπA_W := by
      rw [hφ_W_eq]
      simp only [hπA_W, φ_η, Functor.map_comp, Category.assoc]
    let uF : Spec (CommRingCat.of F_η) ⟶ U_A :=
      yoneda.preimage (pb.lift (yoneda.map φ_W) (yoneda.map (κ_η ≫ ρA)) hw)
    have huF_sA : uF ≫ s_A = φ_W := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage]
      calc pb.lift (yoneda.map φ_W) (yoneda.map (κ_η ≫ ρA)) hw ≫ yoneda.map s_A
          = pb.lift (yoneda.map φ_W) (yoneda.map (κ_η ≫ ρA)) hw ≫ hjW_open.rep.fst hπA_W := by
            rw [yoneda.map_preimage]
        _ = yoneda.map φ_W := pb.lift_fst _ _ _
    have hgen_mem : genericPoint A_W ∈ Set.range s_A := by
      refine ⟨uF xF, ?_⟩
      change (uF ≫ s_A) xF = _
      rw [huF_sA, hφ_W_pt]
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro z
    have hsub : closure ({genericPoint A_W} : Set A_W) ⊆ closure (Set.range s_A) :=
      closure_mono (Set.singleton_subset_iff.mpr hgen_mem)
    exact hsub (by rw [genericPoint_spec A_W]; trivial)
  have hLocUA := genericChartFibre_localIso ν.sourceWhole U_A A_W s_A a_UA ha_UA_et j_W hjW_open
    hjW_dense hco_UA hUA_red hAW_int hs_A_dom F_η rY hrY_gen φ_W hφ_W_pt hφ_W_mod
  -- Step 6: Apply `fiber_stabilizer_rank_mul` to `T_η ⟶ pullback q0 φ_η ⟶ Spec F_η`.
  have hLocIso : ∀ x : (Limits.pullback q0 φ_η : Scheme.{u}),
      ∃ (V : Scheme.{u}) (v : V ⟶ (Limits.pullback q0 φ_η : Scheme.{u})),
        IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst q0 φ_η)).vcomp v0)
          ((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd q0 φ_η)).vcomp r_η)) := by
    intro x
    let Z_η : Scheme.{u} := Limits.pullback α (Limits.pullback.fst q0 φ_η)
    let α_η : Z_η ⟶ Limits.pullback q0 φ_η := Limits.pullback.snd α (Limits.pullback.fst q0 φ_η)
    have : Etale α_η := inferInstance
    have : Surjective α_η := inferInstance
    obtain ⟨z, hz⟩ := Surjective.surj (f := α_η) x
    let p_πV : Z_η ⟶ πVU := Limits.pullback.fst α (Limits.pullback.fst q0 φ_η)
    let p_F : Z_η ⟶ Spec (CommRingCat.of F_η) := α_η ≫ Limits.pullback.snd q0 φ_η
    have hZ_comm : (p_πV ≫ β) ≫ cA = p_F ≫ φ_η := by
      calc (p_πV ≫ β) ≫ cA = p_πV ≫ (β ≫ cA) := Category.assoc _ _ _
        _ = p_πV ≫ (α ≫ q0) := by rw [← hαq0]
        _ = (p_πV ≫ α) ≫ q0 := (Category.assoc _ _ _).symm
        _ = (α_η ≫ Limits.pullback.fst q0 φ_η) ≫ q0 := by
            rw [Limits.pullback.condition]
        _ = α_η ≫ (Limits.pullback.fst q0 φ_η ≫ q0) := Category.assoc _ _ _
        _ = α_η ≫ (Limits.pullback.snd q0 φ_η ≫ φ_η) := by rw [Limits.pullback.condition]
        _ = p_F ≫ φ_η := (Category.assoc _ _ _).symm
    -- Lift `p_πV ≫ β : Z_η ⟶ πAU` to `U_A` and hence to `pullback s_A φ_W`.
    have hwZ : yoneda.map (p_F ≫ φ_W) ≫ j_W = yoneda.map (p_πV ≫ β) ≫ hπA_W := by
      rw [Functor.map_comp, Category.assoc, hφ_W_eq]
      simp only [hπA_W, ← Category.assoc, ← Functor.map_comp, hZ_comm]
    let pb := hjW_open.rep.isPullback hπA_W
    let hZ_UA : Z_η ⟶ U_A :=
      yoneda.preimage (pb.lift (yoneda.map (p_F ≫ φ_W)) (yoneda.map (p_πV ≫ β)) hwZ)
    have hZ_UA_ι : hZ_UA ≫ ι_UA = p_πV ≫ β := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage]
      exact pb.lift_snd _ _ _
    have hZ_UA_sA : hZ_UA ≫ s_A = p_F ≫ φ_W := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage]
      calc pb.lift (yoneda.map (p_F ≫ φ_W)) (yoneda.map (p_πV ≫ β)) hwZ ≫ yoneda.map s_A
          = pb.lift (yoneda.map (p_F ≫ φ_W)) (yoneda.map (p_πV ≫ β)) hwZ ≫ hjW_open.rep.fst hπA_W := by
            rw [yoneda.map_preimage]
        _ = yoneda.map (p_F ≫ φ_W) := pb.lift_fst _ _ _
    let toPbW : Z_η ⟶ Limits.pullback s_A φ_W := Limits.pullback.lift hZ_UA p_F hZ_UA_sA
    obtain ⟨VW, vW, _, hvW_et, ⟨wW, hwW⟩, ⟨μW⟩⟩ := hLocUA (toPbW z)
    let Q : Scheme.{u} := Limits.pullback vW toPbW
    let qZ : Q ⟶ Z_η := Limits.pullback.snd vW toPbW
    let qV : Q ⟶ VW := Limits.pullback.fst vW toPbW
    have : Etale qZ := inferInstance
    obtain ⟨q0pt, hq0_vW, hq0_z⟩ :=
      Scheme.Pullback.exists_preimage_pullback wW z hwW
    obtain ⟨jΩ, q0', hq0'⟩ := Q.affineCover.exists_eq q0pt
    let Ω : Scheme.{u} := Q.affineCover.X jΩ
    let ιΩ : Ω ⟶ Q := Q.affineCover.f jΩ
    let v : Ω ⟶ Limits.pullback q0 φ_η := ιΩ ≫ qZ ≫ α_η
    have hv_et : Etale v :=
      MorphismProperty.comp_mem (@Etale) ιΩ (qZ ≫ α_η)
        (Etale.instOfIsOpenImmersion ιΩ)
        (MorphismProperty.comp_mem (@Etale) qZ α_η inferInstance inferInstance)
    refine ⟨Ω, v, inferInstance, hv_et, ⟨q0', ?_⟩, ?_⟩
    · change α_η (qZ (ιΩ q0')) = x
      rw [hq0', hq0_z, hz]
    · -- Lift modification from `ν.source.X` to `Wloc` via `modification_lift_of_isTwoCartesian`.
      let p1 : StackInGroupoids.Hom (schemeStack Ω) Wloc :=
        (HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst q0 φ_η)).vcomp v0
      let p2 : StackInGroupoids.Hom (schemeStack Ω) Wloc :=
        (HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd q0 φ_η)).vcomp r_η
      have hXmod : Nonempty (Pseudofunctor.StrongTrans.Modification (p1.vcomp gC) (p2.vcomp gC)) := by
        obtain ⟨mV⟩ := hmodV
        -- Use `mV` to replace `v ≫ fst ≫ v0` by `(ιΩ ≫ qZ ≫ p_πV ≫ β) ≫ bA`, then apply `μW`.
        have hf1 : v ≫ Limits.pullback.fst q0 φ_η = (ιΩ ≫ qZ ≫ p_πV) ≫ α := by
          simp only [v, Category.assoc]
          rw [← Limits.pullback.condition]
        have hf2 : (ιΩ ≫ qZ ≫ p_πV) ≫ β = (ιΩ ≫ qV ≫ vW ≫ Limits.pullback.fst s_A φ_W) ≫ ι_UA := by
          calc (ιΩ ≫ qZ ≫ p_πV) ≫ β = ιΩ ≫ qZ ≫ (p_πV ≫ β) := by simp only [Category.assoc]
            _ = ιΩ ≫ qZ ≫ (hZ_UA ≫ ι_UA) := by rw [← hZ_UA_ι]
            _ = ιΩ ≫ ((qZ ≫ toPbW) ≫ Limits.pullback.fst s_A φ_W) ≫ ι_UA := by
                simp only [toPbW, Limits.pullback.lift_fst, Category.assoc]
            _ = ιΩ ≫ ((qV ≫ vW) ≫ Limits.pullback.fst s_A φ_W) ≫ ι_UA := by
                rw [Limits.pullback.condition]
            _ = _ := by simp only [Category.assoc]
        have hs2 : v ≫ Limits.pullback.snd q0 φ_η = ιΩ ≫ qV ≫ vW ≫ Limits.pullback.snd s_A φ_W := by
          calc v ≫ Limits.pullback.snd q0 φ_η = ιΩ ≫ qZ ≫ p_F := by simp only [v, p_F, Category.assoc]
            _ = ιΩ ≫ (qZ ≫ toPbW) ≫ Limits.pullback.snd s_A φ_W := by
                simp only [toPbW, Limits.pullback.lift_snd, Category.assoc]
            _ = ιΩ ≫ (qV ≫ vW) ≫ Limits.pullback.snd s_A φ_W := by
                rw [Limits.pullback.condition]
            _ = _ := by simp only [Category.assoc]
        -- Build object-level isomorphism at `Ω` and use `yonedaEquiv`.
        let E := StackInGroupoids.yonedaEquiv Ω ν.source.X
        let h_mV_inv : ((v0.app ⟨op Ω⟩).toFunctor.obj ⟨⟨(ιΩ ≫ qZ ≫ p_πV) ≫ α⟩⟩) ≅
            ((bA.app ⟨op Ω⟩).toFunctor.obj ⟨⟨(ιΩ ≫ qZ ≫ p_πV) ≫ β⟩⟩) :=
          (@asIso _ _ _ _ ((mV.app ⟨op Ω⟩).toNatTrans.app ⟨⟨ιΩ ≫ qZ ≫ p_πV⟩⟩)
            (Wloc.isGroupoid Ω |>.all_isIso _)).symm
        let h_μW_obj :
            ((gC.app ⟨op Ω⟩).toFunctor.obj
              ((bA.app ⟨op Ω⟩).toFunctor.obj
                ⟨⟨(ιΩ ≫ qV ≫ vW ≫ Limits.pullback.fst s_A φ_W) ≫ ι_UA⟩⟩)) ≅
            ((gC.app ⟨op Ω⟩).toFunctor.obj
              ((r_η.app ⟨op Ω⟩).toFunctor.obj
                ⟨⟨ιΩ ≫ qV ≫ vW ≫ Limits.pullback.snd s_A φ_W⟩⟩)) :=
          (ιWhole.app ⟨op Ω⟩).toFunctor.mapIso
            (@asIso _ _ _ _ ((μW.app ⟨op Ω⟩).toNatTrans.app ⟨⟨ιΩ ≫ qV⟩⟩)
              (ν.sourceWhole.W.toStack.isGroupoid Ω |>.all_isIso _))
        have hstep1 : E.functor.obj (p1.vcomp gC) =
            (gC.app ⟨op Ω⟩).toFunctor.obj
              ((v0.app ⟨op Ω⟩).toFunctor.obj ⟨⟨(ιΩ ≫ qZ ≫ p_πV) ≫ α⟩⟩) := by
          change (gC.app ⟨op Ω⟩).toFunctor.obj
            ((v0.app ⟨op Ω⟩).toFunctor.obj ⟨⟨𝟙 Ω ≫ v ≫ Limits.pullback.fst q0 φ_η⟩⟩) = _
          rw [Category.id_comp, hf1]
        have hstep2 : (gC.app ⟨op Ω⟩).toFunctor.obj
              ((bA.app ⟨op Ω⟩).toFunctor.obj ⟨⟨(ιΩ ≫ qZ ≫ p_πV) ≫ β⟩⟩) =
            (gC.app ⟨op Ω⟩).toFunctor.obj
              ((bA.app ⟨op Ω⟩).toFunctor.obj
                ⟨⟨(ιΩ ≫ qV ≫ vW ≫ Limits.pullback.fst s_A φ_W) ≫ ι_UA⟩⟩) := by
          rw [hf2]
        have hstep3 : (gC.app ⟨op Ω⟩).toFunctor.obj
              ((r_η.app ⟨op Ω⟩).toFunctor.obj
                ⟨⟨ιΩ ≫ qV ≫ vW ≫ Limits.pullback.snd s_A φ_W⟩⟩) =
            E.functor.obj (p2.vcomp gC) := by
          change _ = (gC.app ⟨op Ω⟩).toFunctor.obj
            ((r_η.app ⟨op Ω⟩).toFunctor.obj ⟨⟨𝟙 Ω ≫ v ≫ Limits.pullback.snd q0 φ_η⟩⟩)
          rw [Category.id_comp, hs2]
        let isoObj : E.functor.obj (p1.vcomp gC) ≅ E.functor.obj (p2.vcomp gC) :=
          eqToIso hstep1 ≪≫ (gC.app ⟨op Ω⟩).toFunctor.mapIso h_mV_inv ≪≫
            eqToIso hstep2 ≪≫ h_μW_obj ≪≫ eqToIso hstep3
        exact ⟨(E.fullyFaithfulFunctor.preimage (X := p1.vcomp gC) (Y := p2.vcomp gC) isoObj.hom).as⟩
      have hUeq : yoneda.preimage (homOfStrongTrans (p1.vcomp w0)) =
          yoneda.preimage (homOfStrongTrans (p2.vcomp w0)) := by
        have h1 : yoneda.preimage (homOfStrongTrans (p1.vcomp w0)) =
            v ≫ Limits.pullback.fst q0 φ_η ≫ q0 := by
          apply yoneda.map_injective; rw [yoneda.map_preimage]
          ext T t
          cases T with | op T =>
          change pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj
            ((v0.app ⟨op T⟩).toFunctor.obj ⟨⟨t ≫ v ≫ Limits.pullback.fst q0 φ_η⟩⟩)) = _
          rw [hnatU0 v0 _, ← hq0]; simp only [Category.assoc]; rfl
        have h2 : yoneda.preimage (homOfStrongTrans (p2.vcomp w0)) =
            v ≫ Limits.pullback.snd q0 φ_η ≫ φ_η := by
          apply yoneda.map_injective; rw [yoneda.map_preimage]
          ext T t
          cases T with | op T =>
          change pt (yoneda.obj U0) ((w0.app ⟨op T⟩).toFunctor.obj
            ((r_η.app ⟨op T⟩).toFunctor.obj ⟨⟨t ≫ v ≫ Limits.pullback.snd q0 φ_η⟩⟩)) = _
          rw [hnatU0 r_η _, hr_η_w0]; simp only [Category.assoc]; rfl
        rw [h1, h2, Limits.pullback.condition]
      exact modification_lift_of_isTwoCartesian gC w0 πC (ofPresheafHom fC.hom) hcart p1 p2
        hXmod hUeq
  have hRank := fiber_stabilizer_rank_mul ν.sourceWhole Wloc hWloc gC hStab V0 U0 q0 F_η φ_η
    v0 r_η rY hrY_mod hrY_gen R_η T_η eT_η k_η (Limits.pullback.lift_fst _ _ _).symm
    (Limits.pullback.lift_snd _ _ _).symm hLocIso
  change (k_η ≫ Limits.pullback.snd q0 φ_η).finrank xF =
      genericStabilizerOrder ν.source ν.sourceWhole *
        (Limits.pullback.snd q0 φ_η).finrank xF at hRank
  rw [hT_η_finrank, hS_η_finrank] at hRank
  exact hRank

end HodgeAtoms.Stack
