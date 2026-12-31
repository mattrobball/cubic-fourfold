module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity.degree_stabilizer.dvr_cartier_finrank
import Hironaka.Scheme.Smooth.GraphDiagonalPair
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.LocalRing.Quotient
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
import StacksFrontier.AlgebraicGeometry.Flatness.StalkIdealSheaf
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.ChartStalkBridge
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormulaHub.GenericStalkEtaleLocalRing
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.RingTheory.Flat.NonZeroDivisors

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

private lemma stalkMap_comp_congr {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X) {z : Z} (hz : z = (f ≫ g) x) :
    (Z.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ (f ≫ g).stalkMap x =
      (Z.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ g.stalkMap (f x) ≫ f.stalkMap x := by
  rw [Scheme.Hom.stalkMap_comp]
  rfl

/-- For a finite flat scheme `qR : VR ⟶ Spec R` over a DVR `R = 𝒪_{U0, u0}`, and the closed
subscheme `ιD : Z_D ↪ VR` pulled back from an integral divisor `D` of a separated finite-type DM
stack `S`, if an étale-surjective/flat common refinement `ZR` compares `VR` with a normal étale
chart `πAU ⟶ S` having uniform ramification index `eRam > 0` at every point over `u0`, then
`maximalIdeal R` vanishes on `Z_D` and `qR.finrank s₀ = eRam * dim_κ Γ(Z_D, ⊤)`. -/
@[blueprint "chart_divisor_fibre_len"]
theorem chart_divisor_fibre_len
    {K : Type u} [Field K]
    (S : StackOver (Spec (CommRingCat.of K)))
    (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (D : IntegralSubstack.IntegralClosedSubstack S)
    (ηD : StackPoints S.X)
    (hηD_gen : IsGenericPoint ηD (Set.range D.W.pointsMap))
    (hηD_coh : @Order.coheight (StackPoints S.X) (specializationPreorder (StackPoints S.X)) ηD = 1)
    {U0 V0 πAU πVU : Scheme.{u}}
    (u0 : U0)
    (hDomU0 : IsDomain (U0.presheaf.stalk u0))
    (hDVR_u0 : IsDiscreteValuationRing (U0.presheaf.stalk u0))
    (q0 : V0 ⟶ U0) [IsFinite q0]
    (WcX : StackInGroupoids.{u})
    (vC : StackInGroupoids.Hom (schemeStack V0) WcX)
    (bA : StackInGroupoids.Hom (schemeStack πAU) WcX)
    (gC : StackInGroupoids.Hom WcX S.X)
    (hbAgC_et : IsRepresentableWith (HoldsViaSome @Etale) (bA.vcomp gC))
    (hNormalπA : IsNormalScheme πAU)
    (hπA_ln : IsLocallyNoetherian πAU)
    (cA : πAU ⟶ U0)
    (α : πVU ⟶ V0) [Etale α] [Surjective α]
    (β : πVU ⟶ πAU) [Flat β]
    (hmodV : Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map β)).vcomp bA)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map α)).vcomp vC))
    (hαq0_eq : α ≫ q0 = β ≫ cA)
    (hx_eq_ηD : ∀ x : πAU, cA x = u0 → StackPoints.ofScheme (bA.vcomp gC) x = ηD)
    (eRam : ℕ) (heRam : 0 < eRam)
    (hRam : ∀ (x : πAU) (hx : cA x = u0)
        (hDomX : IsDomain (πAU.presheaf.stalk x))
        (hDVRX : IsDiscreteValuationRing (πAU.presheaf.stalk x))
        (ϖ : U0.presheaf.stalk u0) (t : πAU.presheaf.stalk x),
        Irreducible ϖ → Irreducible t →
        Ideal.span {((U0.presheaf.stalkCongr (Inseparable.of_eq hx.symm)).hom ≫
          cA.stalkMap x).hom ϖ} = Ideal.span {t ^ eRam})
    (hFlat_qR : Flat (Limits.pullback.snd q0 (U0.fromSpecStalk u0)))
    (Z_D : Scheme.{u})
    (ιD : Z_D ⟶ Limits.pullback q0 (U0.fromSpecStalk u0))
    [AlgebraicGeometry.IsClosedImmersion ιD]
    (hZD_mem : ∀ (T : Scheme.{u}) (u : T ⟶ Limits.pullback q0 (U0.fromSpecStalk u0)),
      (∃ v : T ⟶ Z_D, v ≫ ιD = u) ↔
        D.W.objects.prop ⟨op T⟩
          (((vC.vcomp gC).app ⟨op T⟩).toFunctor.obj
            ⟨⟨u ≫ Limits.pullback.fst q0 (U0.fromSpecStalk u0)⟩⟩)) :
    let R := U0.presheaf.stalk u0
    let κ := IsLocalRing.ResidueField R
    let qR : Limits.pullback q0 (U0.fromSpecStalk u0) ⟶ Spec R :=
      Limits.pullback.snd q0 (U0.fromSpecStalk u0)
    let φD : R ⟶ Γ(Z_D, ⊤) := (Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop
    ∃ hMaxKer : IsLocalRing.maximalIdeal R ≤ RingHom.ker φD.hom,
      letI : Algebra κ Γ(Z_D, ⊤) :=
        (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R) φD.hom
          (fun r hr => RingHom.mem_ker.mp (hMaxKer hr))).toAlgebra
      qR.finrank (IsLocalRing.closedPoint R) = eRam * Module.finrank κ Γ(Z_D, ⊤) := by
  classical
  have : IsDomain (U0.presheaf.stalk u0) := hDomU0
  have : IsDiscreteValuationRing (U0.presheaf.stalk u0) := hDVR_u0
  have : IsLocallyNoetherian πAU := hπA_ln
  have : IsNormalScheme πAU := hNormalπA
  let R := U0.presheaf.stalk u0
  let κ := IsLocalRing.ResidueField R
  let ρR : Spec R ⟶ U0 := U0.fromSpecStalk u0
  let s₀ : PrimeSpectrum R := IsLocalRing.closedPoint R
  let VR : Scheme.{u} := Limits.pullback q0 ρR
  let qR : VR ⟶ Spec R := Limits.pullback.snd q0 ρR
  let pVR : VR ⟶ V0 := Limits.pullback.fst q0 ρR
  have : Flat qR := hFlat_qR
  have : IsFinite qR := inferInstance
  have : IsAffineHom qR := inferInstance
  have : IsAffine VR := isAffine_of_isAffineHom qR
  have : IsAffine Z_D := isAffine_of_isAffineHom ιD
  let B : CommRingCat.{u} := Γ(VR, ⊤)
  let φR : R ⟶ B := (Scheme.ΓSpecIso R).inv ≫ qR.appTop
  let _ : Algebra R B := φR.hom.toAlgebra
  have hqReq : qR = VR.isoSpec.hom ≫ Spec.map φR := by
    calc qR = qR ≫ (Spec R).isoSpec.hom ≫ (Spec R).isoSpec.inv := by
          rw [Iso.hom_inv_id, Category.comp_id]
      _ = VR.isoSpec.hom ≫ Spec.map qR.appTop ≫ (Spec R).isoSpec.inv := by
          rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality qR, Category.assoc]
      _ = VR.isoSpec.hom ≫ Spec.map φR := by
          rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv]
  have hSpecFin : IsFinite (Spec.map φR) := by
    have h2 : Spec.map φR = VR.isoSpec.inv ≫ qR := by rw [hqReq, Iso.inv_hom_id_assoc]
    rw [h2]; infer_instance
  have hSpecFlat : Flat (Spec.map φR) := by
    have h2 : Spec.map φR = VR.isoSpec.inv ≫ qR := by rw [hqReq, Iso.inv_hom_id_assoc]
    rw [h2]; infer_instance
  have : Module.Finite R B := (IsFinite.SpecMap_iff φR).mp hSpecFin
  have : Module.Flat R B :=
    RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp hSpecFlat)
  have : Module.Free R B := Module.free_of_flat_of_isLocalRing
  -- Step 1: Pull back `D.W` along `pA := bA.vcomp gC : schemeStack πAU ⟶ S.X` to get reduced `ιA : Z_A ↪ πAU`.
  let pA : StackInGroupoids.Hom (schemeStack πAU) S.X := bA.vcomp gC
  let _ : D.W.objects.IsClosedUnderIsomorphisms := D.W.isClosedUnderIsomorphisms
  let _ : D.W.objects.IsClosedUnderMapObj := D.W.isClosedUnderMapObj
  obtain ⟨RA, hRA⟩ := IsClosedImmersion.exists_spaceRep (X := D.W.toStack) (Y := S.X)
    (i := D.W.objects.ι) D.W.isClosedImmersion πAU pA
  let Z_A : Scheme.{u} := hRA.rep.pullback (𝟙 (yoneda.obj πAU))
  let ιA : Z_A ⟶ πAU := hRA.rep.snd (𝟙 (yoneda.obj πAU))
  have hιA_ci : AlgebraicGeometry.IsClosedImmersion ιA := hRA.property_snd (𝟙 (yoneda.obj πAU))
  have hpbA : IsPullback (hRA.rep.fst (𝟙 (yoneda.obj πAU))) (yoneda.map ιA)
      RA.toBase (𝟙 (yoneda.obj πAU)) := hRA.rep.isPullback (𝟙 (yoneda.obj πAU))
  let eA : yoneda.obj Z_A ≅ RA.space :=
    hpbA.isoIsPullback RA.space (yoneda.obj πAU) (IsPullback.id_horiz RA.toBase)
  have heA : eA.hom ≫ RA.toBase = yoneda.map ιA :=
    hpbA.isoIsPullback_hom_snd RA.space (yoneda.obj πAU) (IsPullback.id_horiz RA.toBase)
  -- Functor-of-points characterization of `ιA : Z_A ↪ πAU`.
  have hZA_mem : ∀ (T : Scheme.{u}) (u : T ⟶ πAU),
      (∃ v : T ⟶ Z_A, v ≫ ιA = u) ↔
        D.W.objects.prop ⟨op T⟩ ((pA.app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩) := by
    intro T u
    constructor
    · rintro ⟨v, rfl⟩
      let w : RA.space.obj (op T) := eA.hom.app (op T) v
      have hw_base : RA.toBase.app (op T) w = v ≫ ιA := by
        have h := congrArg (fun α : yoneda.obj Z_A ⟶ yoneda.obj πAU => α.app (op T) v) heA
        simpa [w] using h
      let c := RA.objOf w
      have hc_snd : c.snd = ULift.up (Discrete.mk (v ≫ ιA)) := by
        have htb := RA.toBase_app (op T) w
        have hE : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj πAU) (op T) c.snd = v ≫ ιA :=
          htb.symm.trans hw_base
        exact (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj πAU) (op T)).injective hE
      have hiso : c.fst.obj ≅ (pA.app ⟨op T⟩).toFunctor.obj ⟨⟨v ≫ ιA⟩⟩ :=
        c.iso ≪≫ eqToIso (congrArg (pA.app ⟨op T⟩).toFunctor.obj hc_snd)
      have _ := D.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
      exact ((D.W.objects.prop ⟨op T⟩).prop_iff_of_iso hiso).mp c.fst.property
    · intro hW
      let c : CategoryTheory.Limits.CategoricalPullback (D.W.objects.ι.app ⟨op T⟩).toFunctor
          (pA.app ⟨op T⟩).toFunctor :=
        ⟨⟨(pA.app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩, hW⟩, ULift.up (Discrete.mk u), Iso.refl _⟩
      let w : RA.space.obj (op T) := RA.pointOf c
      let v : T ⟶ Z_A := eA.inv.app (op T) w
      refine ⟨v, ?_⟩
      have h1 : eA.hom.app (op T) v = w := by
        change (eA.inv ≫ eA.hom).app (op T) w = w
        rw [Iso.inv_hom_id]; rfl
      have h2 : RA.toBase.app (op T) w = u := by
        have htb := RA.toBase_app (op T) w
        obtain ⟨eIso⟩ := (RA.pointOf_eq_iff).mp (SpaceRep.pointOf_objOf RA w)
        have h3 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj πAU) (op T)
            (RA.objOf w).snd = u :=
          hom_eq (yoneda.obj πAU) eIso.hom.snd
        exact htb.trans h3
      have h3 := congrArg (fun α : yoneda.obj Z_A ⟶ yoneda.obj πAU => α.app (op T) v) heA
      change (eA.hom ≫ RA.toBase).app (op T) v = v ≫ ιA at h3
      rw [← h3]
      change RA.toBase.app (op T) (eA.hom.app (op T) v) = u
      rw [h1, h2]
  -- `Z_A` is reduced, via `fullSubstack_pullback_atlas` and `D.etaleAtlas_exists`.
  have hZA_red : AlgebraicGeometry.IsReduced Z_A := by
    obtain ⟨bZA, -, hbZA⟩ := IntegralSubstack.fullSubstack_pullback_atlas (Z := S)
      D.W.objects D.W.isStack pA ιA RA eA.symm heA
    have hbZA_et : IsRepresentableWith (HoldsViaSome @Etale) bZA :=
      hbZA (HoldsViaSome @Etale) hbAgC_et
    obtain ⟨UD, pD, hpDE, hpDS⟩ := D.etaleAtlas_exists
    have : AlgebraicGeometry.IsReduced UD := D.etaleAtlases_reduced UD pD hpDE hpDS
    obtain ⟨RS, πS, hπSE⟩ := hpDE.2.2 Z_A bZA
    obtain ⟨RS₂, hRS₂S⟩ := hpDS.2.2 Z_A bZA
    have hS_surj : HoldsViaSome @Surjective RS.toBase :=
      (representation_invariance (P := HoldsViaSome @Surjective) (Or.inr (Or.inl rfl))
        RS₂ RS).mp hRS₂S
    have hπSS : Surjective (yoneda.preimage (πS.a ≫ RS.toBase)) :=
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
        RS.isAlgebraicSpace RS.toBase).mp hS_surj πS
    obtain ⟨RS', hRS'⟩ := hbZA_et.2.2 UD pD
    have hRS'Smooth : HoldsViaSome @Smooth RS'.toBase := by
      obtain ⟨π', hπ'⟩ := hRS'
      refine ⟨π', ?_⟩
      have := hπ'
      infer_instance
    obtain ⟨O', hspace, -⟩ :=
      atlas_pair_common_smooth_refinement_chart_projection_swapped_representation pD bZA RS
    have hO'Smooth : HoldsViaSome @Smooth O'.toBase :=
      (representation_invariance (Or.inl rfl) RS' O').mp hRS'Smooth
    let eO : RS.space ≅ O'.space := eqToIso hspace.symm
    let π' : EtalePresentation O'.space :=
      ⟨πS.U, πS.a ≫ eO.hom, πS.isEtaleAtlas.comp_iso eO⟩
    have hπ'Smooth : Smooth (yoneda.preimage (π'.a ≫ O'.toBase)) :=
      (holdsViaSome_iff_holdsViaEvery (Or.inl rfl)
        O'.isAlgebraicSpace O'.toBase).mp hO'Smooth π'
    have : Etale (yoneda.preimage (πS.a ≫ RS.toBase)) := hπSE
    have : Surjective (yoneda.preimage (πS.a ≫ RS.toBase)) := hπSS
    have : AlgebraicGeometry.IsReduced πS.U :=
      Stacks.AlgebraicGeometry.isReduced_of_smooth (yoneda.preimage (π'.a ≫ O'.toBase))
    exact Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective
      (yoneda.preimage (πS.a ≫ RS.toBase))
  -- Lift `Z_A ⟶ πAU ⟶ S` to `D.W.toStack` so every point of `Z_A` maps into `Set.range D.W.pointsMap`.
  have hZA_pt_in_D : ∀ zA : Z_A,
      StackPoints.ofScheme pA (ιA zA) ∈ Set.range D.W.pointsMap := by
    intro zA
    have hliftA : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (w : (schemeStack Z_A).toSchPseudofunctor.obj T),
        D.W.objects.prop T
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιA)).vcomp pA).app T).toFunctor.obj w) := by
      rintro ⟨⟨T⟩⟩ ⟨⟨u⟩⟩
      exact (hZA_mem T (u ≫ ιA)).mp ⟨u, rfl⟩
    let tW : StackInGroupoids.Hom (schemeStack Z_A) D.W.toStack :=
      D.W.lift ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιA)).vcomp pA) hliftA
    refine ⟨StackPoints.ofScheme tW zA, ?_⟩
    rw [ClosedSubstack.pointsMap_ofScheme S D.W Z_A tW zA]
    have hcomp : tW.vcomp (ClosedSubstack.inclusionOver S D.W).left =
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιA)).vcomp pA :=
      D.W.lift_comp_inclusion _ hliftA
    rw [hcomp]
    exact StackPoints.ofScheme_precomp pA ιA zA
  -- Step 2: At any `xA : πAU` with `cA xA = u0` and `zA : Z_A` with `ιA zA = xA`,
  -- `𝒪_{πAU, xA}` is a DVR and `ker (ιA.stalkMap zA) = maximalIdeal (𝒪_{πAU, xA})`.
  have hDVR_πA : ∀ (xA : πAU), cA xA = u0 →
      ∃ (_ : IsDomain (πAU.presheaf.stalk xA)),
        IsDiscreteValuationRing (πAU.presheaf.stalk xA) := by
    intro xA hxA
    have hcoh1 : @Order.coheight πAU (specializationPreorder πAU) xA = 1 :=
      (etaleChart_coheight S hS pA hbAgC_et xA).trans
        ((congrArg (@Order.coheight (StackPoints S.X) (specializationPreorder (StackPoints S.X)))
          (hx_eq_ηD xA hxA)).trans hηD_coh)
    exact ⟨hNormalπA.isDomain_stalk xA,
      IsNormalScheme.isDiscreteValuationRing_stalk (X := πAU) xA hcoh1⟩
  have hKer_ιA : ∀ (xA : πAU) (hxA : cA xA = u0) (zA : Z_A) (hzA : ιA zA = xA),
      RingHom.ker (ιA.stalkMap zA).hom = IsLocalRing.maximalIdeal (πAU.presheaf.stalk (ιA zA)) := by
    intro xA hxA zA hzA
    subst hzA
    obtain ⟨hDomX, hDVRX⟩ := hDVR_πA (ιA zA) hxA
    have : IsDomain (πAU.presheaf.stalk (ιA zA)) := hDomX
    have : IsDiscreteValuationRing (πAU.presheaf.stalk (ιA zA)) := hDVRX
    have : IsReduced (Z_A.presheaf.stalk zA) := inferInstance
    have hsurj : Function.Surjective (ιA.stalkMap zA).hom := ιA.stalkMap_surjective zA
    have hneTop : RingHom.ker (ιA.stalkMap zA).hom ≠ ⊤ := by
      intro htop
      have h1 : (1 : πAU.presheaf.stalk (ιA zA)) ∈ RingHom.ker (ιA.stalkMap zA).hom :=
        htop ▸ Submodule.mem_top
      rw [RingHom.mem_ker, map_one] at h1
      exact one_ne_zero h1
    have hrad : (RingHom.ker (ιA.stalkMap zA).hom).IsRadical := by
      intro a ⟨n, hn⟩
      rw [RingHom.mem_ker, map_pow] at hn
      rw [RingHom.mem_ker]
      exact IsReduced.eq_zero _ ⟨n, hn⟩
    obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (πAU.presheaf.stalk (ιA zA))
    by_cases hbot : RingHom.ker (ιA.stalkMap zA).hom = ⊥
    · exfalso
      have hinj : Function.Injective (ιA.stalkMap zA).hom :=
        (RingHom.injective_iff_ker_eq_bot _).mpr hbot
      let eSt : πAU.presheaf.stalk (ιA zA) ≃+* Z_A.presheaf.stalk zA :=
        RingEquiv.ofBijective (ιA.stalkMap zA).hom ⟨hinj, hsurj⟩
      have : IsDomain (Z_A.presheaf.stalk zA) :=
        Function.Injective.isDomain eSt.symm.toRingHom eSt.symm.injective
      let ξ : Spec (Z_A.presheaf.stalk zA) := genericPoint (Spec (Z_A.presheaf.stalk zA))
      have hξ_bot : ξ.asIdeal = ⊥ := by
        have hsp : ξ ⤳ (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Z_A.presheaf.stalk zA)) :=
          (genericPoint_spec (Spec (Z_A.presheaf.stalk zA))).specializes (Set.mem_univ _)
        exact le_bot_iff.mp ((PrimeSpectrum.le_iff_specializes _ _).mpr hsp)
      let z1 : Z_A := Z_A.fromSpecStalk zA ξ
      let x1 : πAU := ιA z1
      have hx1_eq : x1 = πAU.fromSpecStalk (ιA zA) ((Spec.map (ιA.stalkMap zA)) ξ) := by
        have h := congrArg (fun f : Spec (Z_A.presheaf.stalk zA) ⟶ πAU => f ξ)
          (Scheme.SpecMap_stalkMap_fromSpecStalk (f := ιA) (x := zA))
        exact h.symm
      have hηX_bot : ((Spec.map (ιA.stalkMap zA)) ξ).asIdeal = ⊥ := by
        rw [Spec.map_apply]
        change Ideal.comap (ιA.stalkMap zA).hom ξ.asIdeal = ⊥
        rw [hξ_bot]
        ext a
        rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.mem_bot]
        exact map_eq_zero_iff _ hinj
      have hcohx1_0 : @Order.coheight πAU (specializationPreorder πAU) x1 = 0 := by
        let q0X := (Spec.map (ιA.stalkMap zA)) ξ
        have : IsIso ((πAU.fromSpecStalk (ιA zA)).stalkMap q0X) :=
          AlgebraicGeometry.Scheme.isIso_stalkMap_fromSpecStalk πAU (ιA zA) q0X
        let e1 : πAU.presheaf.stalk (πAU.fromSpecStalk (ιA zA) q0X) ≃+*
            Localization.AtPrime q0X.asIdeal :=
          (asIso ((πAU.fromSpecStalk (ιA zA)).stalkMap q0X) ≪≫
            Spec.stalkIso (πAU.presheaf.stalk (ιA zA)) q0X).commRingCatIsoToRingEquiv
        have hfieldLoc : IsField (Localization.AtPrime q0X.asIdeal) := by
          refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
          induction a using Localization.induction_on with
          | H r =>
            have hr0 : r.1 ≠ 0 := fun h0 => ha (by rw [h0, Localization.mk_zero])
            have hrMem : r.1 ∈ q0X.asIdeal.primeCompl := fun h => hr0 (by
              have : r.1 ∈ (⊥ : Ideal _) := hηX_bot ▸ h
              exact Ideal.mem_bot.mp this)
            refine ⟨Localization.mk r.2.1 ⟨r.1, hrMem⟩, ?_⟩
            rw [Localization.mk_mul, mul_comm r.1 r.2.1]
            exact Localization.mk_self ⟨r.2.1 * r.1, mul_mem r.2.2 hrMem⟩
        have hfieldSt : IsField (πAU.presheaf.stalk x1) := by
          rw [hx1_eq]
          refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
          obtain ⟨b, hb⟩ := hfieldLoc.mul_inv_cancel
            (fun h => ha (e1.injective (h.trans (map_zero e1).symm)))
          exact ⟨e1.symm b, e1.injective (by rw [map_mul, e1.apply_symm_apply, hb, map_one])⟩
        have hdim0 : ringKrullDim (πAU.presheaf.stalk x1) = 0 :=
          ringKrullDim_eq_zero_of_isField hfieldSt
        have h2 := AlgebraicGeometry.ringKrullDim_stalk_eq_coheight (X := πAU) x1
        rw [hdim0] at h2
        exact WithBot.coe_eq_coe.mp (show ((Order.coheight x1 : ℕ∞) : WithBot ℕ∞) =
          ((0 : ℕ∞) : WithBot ℕ∞) by rw [← h2]; rfl)
      have hx1_spec : x1 ⤳ ιA zA := by
        rw [hx1_eq]
        exact Stacks.Chow.specializes_fromSpecStalk (ιA zA) _
      have hcont : Continuous (StackPoints.ofScheme pA) := by
        rw [continuous_def]
        intro U hU
        exact (StackPoints.isOpen_iff_ofScheme.mp hU) πAU pA
      have hsp1 : StackPoints.ofScheme pA x1 ⤳ ηD := by
        rw [← hx_eq_ηD (ιA zA) hxA]
        exact hx1_spec.map hcont
      have hsp2 : ηD ⤳ StackPoints.ofScheme pA x1 :=
        hηD_gen.specializes (hZA_pt_in_D z1)
      have hpt_eq : StackPoints.ofScheme pA x1 = ηD :=
        rationalCycleBasisT0 S hS _ _
          (inseparable_iff_closure_eq.mp (inseparable_iff_specializes_and.mpr ⟨hsp1, hsp2⟩))
      have hcohx1_1 : @Order.coheight πAU (specializationPreorder πAU) x1 = 1 :=
        (etaleChart_coheight S hS pA hbAgC_et x1).trans
          ((congrArg (@Order.coheight (StackPoints S.X) (specializationPreorder (StackPoints S.X)))
            hpt_eq).trans hηD_coh)
      rw [hcohx1_0] at hcohx1_1
      norm_num at hcohx1_1
    · obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hbot ht
      have hn0 : n ≠ 0 := by
        rintro rfl; rw [pow_zero, Ideal.span_singleton_one] at hn; exact hneTop hn
      have ht_mem : t ∈ RingHom.ker (ιA.stalkMap zA).hom :=
        hrad ⟨n, by rw [hn]; exact Ideal.subset_span rfl⟩
      have hle : IsLocalRing.maximalIdeal (πAU.presheaf.stalk (ιA zA)) ≤
          RingHom.ker (ιA.stalkMap zA).hom := by
        rw [ht.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem]; exact ht_mem
      exact ((IsLocalRing.maximalIdeal.isMaximal _).eq_of_le hneTop hle).symm
  -- Step 3: Build the common refinement `ZR` comparing `VR` and `πAU` over `Spec R`,
  -- and identify the pullbacks of `Z_D ↪ VR` and `Z_A ↪ πAU` to `ZR`.
  let YR : Scheme.{u} := Limits.pullback cA ρR
  let cAR : YR ⟶ Spec R := Limits.pullback.snd cA ρR
  let pYR : YR ⟶ πAU := Limits.pullback.fst cA ρR
  have hpYR_flat : Flat pYR :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback cA ρR).flip
      (Stacks.AlgebraicGeometry.flat_fromSpecStalk U0 u0)
  let ZR : Scheme.{u} := Limits.pullback α pVR
  let αR : ZR ⟶ VR := Limits.pullback.snd α pVR
  let pZ : ZR ⟶ πVU := Limits.pullback.fst α pVR
  have : Etale αR := inferInstance
  have : Surjective αR := inferInstance
  let ZR' : Scheme.{u} := Limits.pullback β pYR
  let βR' : ZR' ⟶ YR := Limits.pullback.snd β pYR
  have : Flat βR' := inferInstance
  let e1 : ZR ≅ Limits.pullback (α ≫ q0) ρR := Limits.pullbackRightPullbackFstIso q0 ρR α
  let e2 : Limits.pullback (α ≫ q0) ρR ≅ Limits.pullback (β ≫ cA) ρR :=
    Limits.pullback.congrHom hαq0_eq rfl
  let e3 : Limits.pullback (β ≫ cA) ρR ≅ ZR' :=
    (Limits.pullbackRightPullbackFstIso cA ρR β).symm
  let eZR : ZR ≅ ZR' := e1 ≪≫ e2 ≪≫ e3
  have heZR_snd : eZR.hom ≫ βR' ≫ cAR = αR ≫ qR := by
    simp only [eZR, Iso.trans_hom, Iso.symm_hom, Category.assoc, e1, e2, e3, βR', cAR, αR, qR, pYR]
    rw [Limits.pullbackRightPullbackFstIso_inv_snd_snd]
    simp only [Limits.pullback.congrHom_hom, Limits.pullback.lift_snd, Category.comp_id]
    exact Limits.pullbackRightPullbackFstIso_hom_snd q0 ρR α
  have heZR_fst : eZR.hom ≫ Limits.pullback.fst β pYR = pZ := by
    simp only [eZR, Iso.trans_hom, Iso.symm_hom, Category.assoc, e1, e2, e3, pZ, pYR]
    rw [Limits.pullbackRightPullbackFstIso_inv_fst]
    simp only [Limits.pullback.congrHom_hom, Limits.pullback.lift_fst, Category.comp_id]
    exact Limits.pullbackRightPullbackFstIso_hom_fst q0 ρR α
  let gA : ZR ⟶ πAU := eZR.hom ≫ βR' ≫ pYR
  have hgA_eq : gA = pZ ≫ β := by
    calc gA = eZR.hom ≫ (βR' ≫ pYR) := rfl
      _ = eZR.hom ≫ (Limits.pullback.fst β pYR ≫ β) := by rw [Limits.pullback.condition]
      _ = (eZR.hom ≫ Limits.pullback.fst β pYR) ≫ β := by rw [← Category.assoc]
      _ = pZ ≫ β := by rw [heZR_fst]
  have hgA_flat : Flat gA := by
    dsimp [gA]
    have : Flat (βR' ≫ pYR) := MorphismProperty.comp_mem _ βR' pYR inferInstance inferInstance
    exact MorphismProperty.comp_mem _ eZR.hom (βR' ≫ pYR) inferInstance inferInstance
  have hgA_cA : gA ≫ cA = αR ≫ qR ≫ ρR := by
    calc gA ≫ cA = eZR.hom ≫ βR' ≫ (pYR ≫ cA) := by simp [gA, Category.assoc]
      _ = eZR.hom ≫ βR' ≫ (cAR ≫ ρR) := by rw [Limits.pullback.condition]
      _ = (eZR.hom ≫ βR' ≫ cAR) ≫ ρR := by simp [Category.assoc]
      _ = (αR ≫ qR) ≫ ρR := by rw [heZR_snd]
      _ = αR ≫ qR ≫ ρR := by rw [Category.assoc]
  -- Compare the two closed subschemes `Z_D ×_{VR} ZR` and `Z_A ×_{πAU} ZR` of `ZR`.
  let P_D : Scheme.{u} := Limits.pullback ιD αR
  let jD : P_D ⟶ ZR := Limits.pullback.snd ιD αR
  let P_A : Scheme.{u} := Limits.pullback ιA gA
  let jA : P_A ⟶ ZR := Limits.pullback.snd ιA gA
  have hjD_ci : AlgebraicGeometry.IsClosedImmersion jD := inferInstance
  have hjA_ci : AlgebraicGeometry.IsClosedImmersion jA := inferInstance
  have hjD_mono : Mono jD := inferInstance
  have hjA_mono : Mono jA := inferInstance
  have hMod_at : ∀ (T : Scheme.{u}) (u : T ⟶ ZR),
      Nonempty (((pA.app ⟨op T⟩).toFunctor.obj ⟨⟨u ≫ gA⟩⟩) ≅
        ((vC.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨u ≫ αR ≫ pVR⟩⟩) := by
    intro T u
    have h1 : u ≫ gA = (u ≫ pZ) ≫ β := by rw [hgA_eq, Category.assoc]
    have h2 : u ≫ αR ≫ pVR = (u ≫ pZ) ≫ α := by
      rw [← Limits.pullback.condition (f := α) (g := pVR), Category.assoc]
    rw [h1, h2]
    let e0 := (hmodV.app ⟨op T⟩).toNatTrans.app
      (show ULift.{u + 1} (Discrete (T ⟶ πVU)) from ⟨⟨u ≫ pZ⟩⟩)
    exact ⟨@asIso _ _ _ _ ((gC.app ⟨op T⟩).toFunctor.map e0)
      (S.X.isGroupoid T |>.all_isIso _)⟩
  have hFactor_iff : ∀ (T : Scheme.{u}) (u : T ⟶ ZR),
      (∃ v : T ⟶ P_D, v ≫ jD = u) ↔ (∃ v : T ⟶ P_A, v ≫ jA = u) := by
    intro T u
    have hD_iff : (∃ v : T ⟶ P_D, v ≫ jD = u) ↔
        D.W.objects.prop ⟨op T⟩ (((vC.vcomp gC).app ⟨op T⟩).toFunctor.obj ⟨⟨u ≫ αR ≫ pVR⟩⟩) := by
      constructor
      · rintro ⟨v, rfl⟩
        refine (hZD_mem T (v ≫ jD ≫ αR)).mp ⟨v ≫ Limits.pullback.fst ιD αR, ?_⟩
        rw [Category.assoc, Limits.pullback.condition]
      · intro hW
        obtain ⟨w, hw⟩ := (hZD_mem T (u ≫ αR)).mpr (by simpa [Category.assoc] using hW)
        exact ⟨Limits.pullback.lift w u hw, Limits.pullback.lift_snd _ _ _⟩
    have hA_iff : (∃ v : T ⟶ P_A, v ≫ jA = u) ↔
        D.W.objects.prop ⟨op T⟩ ((pA.app ⟨op T⟩).toFunctor.obj ⟨⟨u ≫ gA⟩⟩) := by
      constructor
      · rintro ⟨v, rfl⟩
        refine (hZA_mem T (v ≫ jA ≫ gA)).mp ⟨v ≫ Limits.pullback.fst ιA gA, ?_⟩
        rw [Category.assoc, Limits.pullback.condition]
      · intro hW
        obtain ⟨w, hw⟩ := (hZA_mem T (u ≫ gA)).mpr hW
        exact ⟨Limits.pullback.lift w u hw, Limits.pullback.lift_snd _ _ _⟩
    rw [hD_iff, hA_iff]
    obtain ⟨e⟩ := hMod_at T u
    have _ := D.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
    exact ((D.W.objects.prop ⟨op T⟩).prop_iff_of_iso e.symm)
  obtain ⟨fDA, hfDA⟩ := (hFactor_iff P_D jD).mp ⟨𝟙 P_D, Category.id_comp _⟩
  obtain ⟨fAD, hfAD⟩ := (hFactor_iff P_A jA).mpr ⟨𝟙 P_A, Category.id_comp _⟩
  let ePB : P_D ≅ P_A :=
    { hom := fDA
      inv := fAD
      hom_inv_id := by
        apply (cancel_mono jD).mp
        rw [Category.assoc, hfAD, hfDA, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono jA).mp
        rw [Category.assoc, hfDA, hfAD, Category.id_comp] }
  -- Step 4: Verify the local hypothesis of `dvrFiniteFlat_finrank_quot_eq_mul_of_etaleLocal_power`.
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hιD_surj : Function.Surjective ιD.appTop.hom :=
    Scheme.Hom.app_surjective ιD ⊤ (isAffineOpen_top VR)
  let I : Ideal B := RingHom.ker ιD.appTop.hom
  have hloc : ∀ (q : Ideal B) [q.IsMaximal],
      ∃ (C : Type u) (_ : CommRing C) (_ : IsLocalRing C)
        (_ : Algebra (Localization.AtPrime q) C)
        (_ : Module.FaithfullyFlat (Localization.AtPrime q) C) (t : C),
        (∀ c : C, t * c = 0 → c = 0) ∧
        I.map ((algebraMap (Localization.AtPrime q) C).comp
          (algebraMap B (Localization.AtPrime q))) = Ideal.span {t} ∧
        (Ideal.span {algebraMap R B ϖ}).map ((algebraMap (Localization.AtPrime q) C).comp
          (algebraMap B (Localization.AtPrime q))) = Ideal.span {t ^ eRam} := by
    intro q hq
    let pq : PrimeSpectrum B := ⟨q, hq.isPrime⟩
    let v : VR := (isAffineOpen_top VR).fromSpec pq
    have hv_spec : VR.isoSpec.hom v = pq := by
      change VR.isoSpec.hom ((isAffineOpen_top VR).fromSpec pq) = pq
      rw [IsAffineOpen.fromSpec_top]
      exact congrArg (fun f : Spec B ⟶ Spec B => f pq) VR.isoSpec.inv_hom_id
    have hqRv : qR v = s₀ := by
      have hcomap : (qR v).asIdeal = q.comap (algebraMap R B) := by
        have h1 : qR v = (Spec.map φR) pq := by
          rw [hqReq]; exact congrArg (Spec.map φR) hv_spec
        rw [h1]
        exact congrArg PrimeSpectrum.asIdeal (Spec.map_apply φR pq)
      have hInt : (algebraMap R B).IsIntegral := fun b =>
        Algebra.IsIntegral.isIntegral (R := R) b
      have hMax : (q.comap (algebraMap R B)).IsMaximal :=
        Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap R B) hInt q
      apply PrimeSpectrum.ext
      rw [hcomap]
      exact IsLocalRing.eq_maximalIdeal hMax
    obtain ⟨z, hz⟩ := Surjective.surj (f := αR) v
    let C := ZR.presheaf.stalk z
    -- Local faithfully flat algebra `Localization.AtPrime q →+* C`.
    have : IsLocalization.AtPrime (VR.presheaf.stalk v) q :=
      Scheme.isLocalization_stalk_fromSpecTop VR q
    let eLoc : Localization.AtPrime q ≃ₐ[B] VR.presheaf.stalk v :=
      IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (VR.presheaf.stalk v)
    let ψ_vC : VR.presheaf.stalk v ⟶ C :=
      (VR.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom ≫ αR.stalkMap z
    let algQC : Algebra (Localization.AtPrime q) C :=
      (ψ_vC.hom.comp eLoc.toRingHom).toAlgebra
    let _ : Algebra (Localization.AtPrime q) C := algQC
    have hcomp_BC : (algebraMap (Localization.AtPrime q) C).comp
        (algebraMap B (Localization.AtPrime q)) =
        (VR.presheaf.germ ⊤ (αR z) trivial ≫ αR.stalkMap z).hom := by
      ext b
      change ψ_vC.hom (eLoc (algebraMap B (Localization.AtPrime q) b)) =
        (VR.presheaf.germ ⊤ (αR z) trivial ≫ αR.stalkMap z).hom b
      rw [AlgEquiv.commutes]
      have hgerm : VR.presheaf.germ ⊤ v trivial ≫
          (VR.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom =
          VR.presheaf.germ ⊤ (αR z) trivial := by
        rw [TopCat.Presheaf.stalkCongr_hom]
        exact TopCat.Presheaf.germ_stalkSpecializes VR.presheaf trivial
          (Inseparable.of_eq hz.symm).symm.specializes
      have h1 := congrArg (fun f : B ⟶ C => f.hom b)
        (by rw [← Category.assoc, hgerm] :
          VR.presheaf.germ ⊤ v trivial ≫ ψ_vC =
            VR.presheaf.germ ⊤ (αR z) trivial ≫ αR.stalkMap z)
      exact h1
    have hFlatQC : Module.Flat (Localization.AtPrime q) C := by
      apply RingHom.flat_algebraMap_iff.mp
      change (ψ_vC.hom.comp eLoc.toRingHom).Flat
      have h1 : eLoc.toRingHom.Flat := RingHom.Flat.of_bijective eLoc.bijective
      have h2 : (VR.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom.hom.Flat :=
        RingHom.Flat.of_bijective ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)
      have h3 : (αR.stalkMap z).hom.Flat := AlgebraicGeometry.Flat.stalkMap αR z
      exact RingHom.Flat.comp h1 (RingHom.Flat.comp h2 h3)
    have hLocHomQC : IsLocalHom (algebraMap (Localization.AtPrime q) C) := by
      change IsLocalHom (ψ_vC.hom.comp eLoc.toRingHom)
      have : IsLocalHom eLoc.toRingHom :=
        isLocalHom_of_isIso eLoc.toRingEquiv.toCommRingCatIso.hom
      have : IsLocalHom (VR.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom.hom :=
        isLocalHom_of_isIso _
      have : IsLocalHom (αR.stalkMap z).hom := αR.toLRSHom.prop z
      change IsLocalHom (((αR.stalkMap z).hom.comp
        (VR.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom.hom).comp eLoc.toRingHom)
      infer_instance
    have hFF_QC : Module.FaithfullyFlat (Localization.AtPrime q) C :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    -- Lift `xA := gA z` into `Z_A` and `z` into `P_A` and `P_D`.
    let xA : πAU := gA z
    have hcAxA : cA xA = u0 := by
      have h1 := congrArg (fun f : ZR ⟶ U0 => f z) hgA_cA
      change cA xA = ρR (qR (αR z)) at h1
      rw [hz, hqRv, Scheme.fromSpecStalk_closedPoint] at h1
      exact h1
    obtain ⟨hDomX, hDVRX⟩ := hDVR_πA xA hcAxA
    have : IsDomain (πAU.presheaf.stalk xA) := hDomX
    have : IsDiscreteValuationRing (πAU.presheaf.stalk xA) := hDVRX
    obtain ⟨t_x, ht_x⟩ := IsDiscreteValuationRing.exists_irreducible (πAU.presheaf.stalk xA)
    -- Show `xA ∈ Set.range ιA` from `StackPoints.ofScheme pA xA = ηD ∈ Set.range D.W.pointsMap`.
    obtain ⟨zA, hzA⟩ : ∃ zA : Z_A, ιA zA = xA := by
      have hηD_mem : ηD ∈ Set.range D.W.pointsMap := by
        have hcl : closure ({ηD} : Set (StackPoints S.X)) = Set.range D.W.pointsMap := hηD_gen
        rw [← hcl]; exact subset_closure (Set.mem_singleton ηD)
      obtain ⟨ηD', hηD'⟩ := hηD_mem
      obtain ⟨bD, hbD⟩ := StackPoints.exists_rep ηD'
      let aX : StackFieldPoint S.X.toSchPseudofunctor :=
        ⟨Spec (πAU.residueField xA),
          ⟨πAU.residueField xA, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (pA.app ⟨op (Spec (πAU.residueField xA))⟩).toFunctor.obj
            ⟨⟨πAU.fromSpecResidueField xA⟩⟩⟩
      let bX : StackFieldPoint S.X.toSchPseudofunctor :=
        ⟨bD.S, bD.isSpecOfField,
          ((D.W.objects.ι.app ⟨op bD.S⟩).toFunctor.obj bD.x)⟩
      have hmk_eq : StackPoints.mk aX = StackPoints.mk bX := by
        have h1 : StackPoints.mk aX = StackPoints.ofScheme pA xA := by
          rw [StackPoints.mk_eq_quot_mk, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
          refine Quot.sound ⟨Spec (πAU.residueField xA),
            ⟨πAU.residueField xA, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
          have hcid : ((schemeStack πAU).toSchPseudofunctor.map
              (πAU.fromSpecResidueField xA).op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (πAU ⟶ πAU)) from ⟨⟨𝟙 πAU⟩⟩) =
              ⟨⟨πAU.fromSpecResidueField xA⟩⟩ := by
            change (⟨⟨πAU.fromSpecResidueField xA ≫ 𝟙 πAU⟩⟩ :
              ULift.{u + 1} (Discrete (Spec (πAU.residueField xA) ⟶ πAU))) = _
            rw [Category.comp_id]
          exact (Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapId _)).app _ ≪≫
            eqToIso (congrArg (pA.app ⟨op (Spec (πAU.residueField xA))⟩).toFunctor.obj hcid.symm) ≪≫
            (Cat.Hom.toNatIso (pA.naturality (πAU.fromSpecResidueField xA).op.toLoc)).app _ ≪≫
            (Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapId _)).symm.app _
        have h2 : StackPoints.mk bX = D.W.pointsMap ηD' := by
          rw [← hbD, StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk]; rfl
        rw [h1, h2, hηD', hx_eq_ηD xA hcAxA]
      obtain ⟨L, hL, iL, jL, ⟨eL⟩⟩ := StackPoints.rel_iff.mp
        (StackPoints.eqvGen_rel_iff.mp (StackPoints.mk_eq_mk.mp hmk_eq))
      have hW_b : D.W.objects.prop ⟨op L⟩
          ((S.X.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj bX.x) :=
        ((D.W.toStack.toSchPseudofunctor.map jL.op.toLoc).toFunctor.obj bD.x).property
      have hW_a : D.W.objects.prop ⟨op L⟩
          ((S.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj aX.x) := by
        have _ := D.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op L⟩
        exact ((D.W.objects.prop ⟨op L⟩).prop_iff_of_iso eL.symm).mp hW_b
      have hnat_iL : (S.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj aX.x ≅
          (pA.app ⟨op L⟩).toFunctor.obj ⟨⟨iL ≫ πAU.fromSpecResidueField xA⟩⟩ :=
        ((Cat.Hom.toNatIso (pA.naturality iL.op.toLoc)).symm.app
          (show ULift.{u + 1} (Discrete (Spec (πAU.residueField xA) ⟶ πAU)) from
            ⟨⟨πAU.fromSpecResidueField xA⟩⟩))
      have hW_pA : D.W.objects.prop ⟨op L⟩
          ((pA.app ⟨op L⟩).toFunctor.obj ⟨⟨iL ≫ πAU.fromSpecResidueField xA⟩⟩) := by
        have _ := D.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op L⟩
        exact ((D.W.objects.prop ⟨op L⟩).prop_iff_of_iso hnat_iL).mp hW_a
      obtain ⟨vL, hvL⟩ := (hZA_mem L (iL ≫ πAU.fromSpecResidueField xA)).mpr hW_pA
      obtain ⟨kL, hkL, ⟨eSpecL⟩⟩ := hL
      let _ : Field kL := hkL.toField
      let ℓ : L := eSpecL.inv (IsLocalRing.closedPoint kL)
      refine ⟨vL ℓ, ?_⟩
      have h1 := congrArg (fun f : L ⟶ πAU => f ℓ) hvL
      change ιA (vL ℓ) = (πAU.fromSpecResidueField xA) (iL ℓ) at h1
      rw [h1]
      exact Scheme.fromSpecResidueField_apply xA (iL ℓ)
    -- Lift `(zA, z)` to `P_A`, transport via `ePB.inv` to `P_D`, and compare stalk kernels.
    obtain ⟨z_ZA, hz_ZA_fst, hz_ZA_snd⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := ιA) (g := gA) zA z hzA
    let z_ZD : P_D := ePB.inv z_ZA
    have hz_ZD_snd : jD z_ZD = z := by
      have h := congrArg (fun f : P_A ⟶ ZR => f z_ZA) hfAD
      exact h.trans hz_ZA_snd
    let wD : Z_D := Limits.pullback.fst ιD αR z_ZD
    have hcond_D : ιD wD = αR (jD z_ZD) :=
      congrArg (fun f : P_D ⟶ VR => f z_ZD) (Limits.pullback.condition (f := ιD) (g := αR))
    -- Compute `ker (jD.stalkMap z_ZD)` via `ker_stalkMap_of_isPullback` + `ker_stalkMap_eq_map_germ`.
    have hker_P_D : RingHom.ker (jD.stalkMap z_ZD).hom =
        I.map (VR.presheaf.germ ⊤ (αR (jD z_ZD)) trivial ≫ αR.stalkMap (jD z_ZD)).hom := by
      have hpb_D := Stacks.Flatness.ker_stalkMap_of_isPullback
        (IsPullback.of_hasPullback ιD αR).flip z_ZD hcond_D
      have happLE_eq : ιD.appLE ⊤ ⊤ (by simp) = ιD.appTop := by
        simpa [Scheme.Hom.appTop] using Scheme.Hom.appLE_eq_app ιD (U := ⊤)
      have hιD_stalk := Stacks.Flatness.ker_stalkMap_eq_map_germ ιD (x := wD)
        (isAffineOpen_top VR) (isAffineOpen_top Z_D) (by simp) trivial trivial
        (by rw [happLE_eq]; exact hιD_surj)
      rw [happLE_eq] at hιD_stalk
      rw [hpb_D, hιD_stalk, Ideal.map_map]
      congr 1
      ext b
      have hgerm : VR.presheaf.germ ⊤ (ιD wD) trivial ≫
          (VR.presheaf.stalkCongr (Inseparable.of_eq hcond_D)).hom =
          VR.presheaf.germ ⊤ (αR (jD z_ZD)) trivial := by
        rw [TopCat.Presheaf.stalkCongr_hom]
        exact TopCat.Presheaf.germ_stalkSpecializes VR.presheaf trivial
          (Inseparable.of_eq hcond_D).symm.specializes
      have h1 := congrArg (fun f : B ⟶ ZR.presheaf.stalk (jD z_ZD) => f.hom b)
        (by rw [← Category.assoc, hgerm] :
          VR.presheaf.germ ⊤ (ιD wD) trivial ≫
            (VR.presheaf.stalkCongr (Inseparable.of_eq hcond_D)).hom ≫ αR.stalkMap (jD z_ZD) =
          VR.presheaf.germ ⊤ (αR (jD z_ZD)) trivial ≫ αR.stalkMap (jD z_ZD))
      exact h1
    have hcond_A : ιA (Limits.pullback.fst ιA gA z_ZA) = gA (jA z_ZA) :=
      congrArg (fun f : P_A ⟶ πAU => f z_ZA) (Limits.pullback.condition (f := ιA) (g := gA))
    have hzA_fst' : ιA (Limits.pullback.fst ιA gA z_ZA) = xA := by
      rw [hz_ZA_fst]; exact hzA
    let eCongrA := πAU.presheaf.stalkCongr (Inseparable.of_eq hzA_fst'.symm)
    let t_jA := ((πAU.presheaf.stalkCongr (Inseparable.of_eq hcond_A)).hom ≫
      gA.stalkMap (jA z_ZA)).hom (eCongrA.hom.hom t_x)
    have hker_P_A : RingHom.ker (jA.stalkMap z_ZA).hom = Ideal.span {t_jA} := by
      have hpb_A := Stacks.Flatness.ker_stalkMap_of_isPullback
        (IsPullback.of_hasPullback ιA gA).flip z_ZA hcond_A
      have hkerA := hKer_ιA xA hcAxA (Limits.pullback.fst ιA gA z_ZA) hzA_fst'
      rw [hpb_A, hkerA]
      have hmax_span : IsLocalRing.maximalIdeal
          (πAU.presheaf.stalk (ιA (Limits.pullback.fst ιA gA z_ZA))) =
          Ideal.span {eCongrA.hom.hom t_x} := by
        let eqA := eCongrA.commRingCatIsoToRingEquiv
        have h1 : Ideal.map eqA.toRingHom (IsLocalRing.maximalIdeal (πAU.presheaf.stalk xA)) =
            IsLocalRing.maximalIdeal (πAU.presheaf.stalk (ιA (Limits.pullback.fst ιA gA z_ZA))) := by
          ext y
          rw [Ideal.mem_map_iff_of_surjective eqA.toRingHom eqA.surjective]
          constructor
          · rintro ⟨a, ha, rfl⟩
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
            intro hu
            obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
            exact ha (isUnit_iff_exists_inv.mpr ⟨eqA.symm u,
              eqA.injective (by rw [map_mul, eqA.apply_symm_apply, map_one]; exact hu)⟩)
          · intro hy
            refine ⟨eqA.symm y, ?_, eqA.apply_symm_apply y⟩
            rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
            intro hu
            obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
            exact hy (isUnit_iff_exists_inv.mpr ⟨eqA u,
              eqA.symm.injective (by rw [map_mul, eqA.symm_apply_apply, hu, map_one])⟩)
        rw [← h1, ht_x.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
        rfl
      rw [hmax_span, Ideal.map_span, Set.image_singleton]
    -- Transport `hker_P_D = hker_P_A` to `C = ZR.presheaf.stalk z` via `stalkCongr` and `ePB`.
    let t : C := (gA.stalkMap z).hom t_x
    have ht_reg : ∀ c : C, t * c = 0 → c = 0 := by
      have ht_nzd : t_x ∈ nonZeroDivisors (πAU.presheaf.stalk xA) :=
        mem_nonZeroDivisors_of_ne_zero ht_x.ne_zero
      have hflat_gA : (gA.stalkMap z).hom.Flat := AlgebraicGeometry.Flat.stalkMap gA z
      have ht_nzd_C : t ∈ nonZeroDivisors C :=
        RingHom.Flat.map_mem_nonZeroDivisors hflat_gA ht_nzd
      intro c hc
      exact (mem_nonZeroDivisors_iff.mp ht_nzd_C).1 c hc
    have hIC : I.map ((algebraMap (Localization.AtPrime q) C).comp
        (algebraMap B (Localization.AtPrime q))) = Ideal.span {t} := by
      rw [hcomp_BC]
      let eD_z := ZR.presheaf.stalkCongr (Inseparable.of_eq hz_ZD_snd)
      let eA_z := ZR.presheaf.stalkCongr (Inseparable.of_eq hz_ZA_snd)
      have hker_eq_z : Ideal.map eD_z.hom.hom (RingHom.ker (jD.stalkMap z_ZD).hom) =
          Ideal.map eA_z.hom.hom (RingHom.ker (jA.stalkMap z_ZA).hom) := by
        have hlink : eA_z.inv ≫ jA.stalkMap z_ZA =
            eD_z.inv ≫ jD.stalkMap z_ZD ≫ ePB.inv.stalkMap z_ZA := by
          have h1 : (ZR.presheaf.stalkCongr (Inseparable.of_eq hz_ZA_snd.symm)).hom ≫
              jA.stalkMap z_ZA =
              (ZR.presheaf.stalkCongr (Inseparable.of_eq hz_ZD_snd.symm)).hom ≫
                (ePB.inv ≫ jD).stalkMap z_ZA := by
            ext s
            exact AlgebraicGeometry.stalkMap_stalkCongr_eq_of_eq hfAD.symm z_ZA hz_ZA_snd hz_ZD_snd s
          have h2 := stalkMap_comp_congr ePB.inv jD z_ZA hz_ZD_snd.symm
          exact h1.trans h2
        have hIsoSt : IsIso (ePB.inv.stalkMap z_ZA) :=
          ((AlgebraicGeometry.isIso_iff_isIso_stalkMap ePB.inv).mp (Iso.isIso_inv ePB)).2 z_ZA
        have hinjE : Function.Injective (ePB.inv.stalkMap z_ZA).hom :=
          ((ConcreteCategory.isIso_iff_bijective _).mp hIsoSt).1
        have hker_inv : RingHom.ker (eA_z.inv ≫ jA.stalkMap z_ZA).hom =
            RingHom.ker (eD_z.inv ≫ jD.stalkMap z_ZD).hom := by
          rw [hlink, ← Category.assoc, CommRingCat.hom_comp, RingHom.ker_comp_of_injective _ hinjE]
        have hmap_ker : ∀ {R1 R2 R3 : CommRingCat.{u}} (e : R1 ≅ R2) (f : R1 ⟶ R3),
            Ideal.map e.hom.hom (RingHom.ker f.hom) = RingHom.ker (e.inv ≫ f).hom := by
          intro R1 R2 R3 e f
          ext r
          constructor
          · intro hr
            rw [Ideal.mem_map_iff_of_surjective _
              ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).2] at hr
            obtain ⟨a, ha, rfl⟩ := hr
            rw [RingHom.mem_ker] at ha ⊢
            change f.hom ((e.hom ≫ e.inv).hom a) = 0
            rw [Iso.hom_inv_id]; exact ha
          · intro hr
            rw [RingHom.mem_ker] at hr
            rw [Ideal.mem_map_iff_of_surjective _
              ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).2]
            refine ⟨e.inv.hom r, hr, ?_⟩
            change (e.inv ≫ e.hom).hom r = r
            rw [Iso.inv_hom_id]; rfl
        rw [hmap_ker eD_z, hmap_ker eA_z, hker_inv]
      have hLHS : Ideal.map eD_z.hom.hom (RingHom.ker (jD.stalkMap z_ZD).hom) =
          I.map (VR.presheaf.germ ⊤ (αR z) trivial ≫ αR.stalkMap z).hom := by
        rw [hker_P_D, Ideal.map_map]
        congr 1
        ext b
        have h1 : (VR.presheaf.germ ⊤ (αR (jD z_ZD)) trivial ≫ αR.stalkMap (jD z_ZD)) ≫ eD_z.hom =
            VR.presheaf.germ ⊤ (αR z) trivial ≫ αR.stalkMap z := by
          have hgm1 := Scheme.Hom.germ_stalkMap αR ⊤ (jD z_ZD) (by trivial)
          have hgm2 := Scheme.Hom.germ_stalkMap αR ⊤ z (by trivial)
          rw [hgm1, Category.assoc]
          have hsp : ZR.presheaf.germ (αR ⁻¹ᵁ ⊤) (jD z_ZD) (by trivial) ≫ eD_z.hom =
              ZR.presheaf.germ (αR ⁻¹ᵁ ⊤) z (by trivial) := by
            rw [TopCat.Presheaf.stalkCongr_hom]
            exact TopCat.Presheaf.germ_stalkSpecializes ZR.presheaf (by trivial)
              (Inseparable.of_eq hz_ZD_snd).symm.specializes
          rw [hsp, ← hgm2]
        exact congrArg (fun f : B ⟶ C => f.hom b) h1
      have hRHS : Ideal.map eA_z.hom.hom (RingHom.ker (jA.stalkMap z_ZA).hom) = Ideal.span {t} := by
        rw [hker_P_A, Ideal.map_span, Set.image_singleton]
        congr 1
        have hnat : eCongrA.hom ≫
            (πAU.presheaf.stalkCongr (Inseparable.of_eq hcond_A)).hom ≫
            gA.stalkMap (jA z_ZA) ≫ eA_z.hom = gA.stalkMap z := by
          have hss : eCongrA.hom ≫ (πAU.presheaf.stalkCongr (Inseparable.of_eq hcond_A)).hom =
              (πAU.presheaf.stalkCongr (Inseparable.of_eq (congrArg gA hz_ZA_snd.symm))).hom := by
            rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkCongr_hom,
              TopCat.Presheaf.stalkCongr_hom]
            exact TopCat.Presheaf.stalkSpecializes_comp πAU.presheaf _ _
          rw [← Category.assoc, ← Category.assoc, hss, Category.assoc]
          refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
          have hsp1 : πAU.presheaf.germ U xA hU ≫
              (πAU.presheaf.stalkCongr (Inseparable.of_eq (congrArg gA hz_ZA_snd.symm))).hom =
              πAU.presheaf.germ U (gA (jA z_ZA)) (by rw [hz_ZA_snd]; exact hU) := by
            rw [TopCat.Presheaf.stalkCongr_hom]
            exact TopCat.Presheaf.germ_stalkSpecializes πAU.presheaf hU
              (Inseparable.of_eq (congrArg gA hz_ZA_snd.symm)).symm.specializes
          have hsp2 : ZR.presheaf.germ (gA ⁻¹ᵁ U) (jA z_ZA) (by rw [hz_ZA_snd]; exact hU) ≫ eA_z.hom =
              ZR.presheaf.germ (gA ⁻¹ᵁ U) z hU := by
            rw [TopCat.Presheaf.stalkCongr_hom]
            exact TopCat.Presheaf.germ_stalkSpecializes ZR.presheaf (by rw [hz_ZA_snd]; exact hU)
              (Inseparable.of_eq hz_ZA_snd).symm.specializes
          rw [← Category.assoc, hsp1, Scheme.Hom.germ_stalkMap_assoc, hsp2, ← Scheme.Hom.germ_stalkMap]
        simpa [t_jA, t, CommRingCat.hom_comp] using
          congrArg (fun f : πAU.presheaf.stalk xA ⟶ C => f.hom t_x) hnat
      rw [← hLHS, hker_eq_z, hRHS]
    -- Show `(ϖ) · C = (t ^ eRam)` using `hRam` and `gA ≫ cA = αR ≫ qR ≫ ρR`.
    have hϖC : (Ideal.span {algebraMap R B ϖ}).map ((algebraMap (Localization.AtPrime q) C).comp
        (algebraMap B (Localization.AtPrime q))) = Ideal.span {t ^ eRam} := by
      rw [hcomp_BC, Ideal.map_span, Set.image_singleton]
      have h1 : (VR.presheaf.germ ⊤ (αR z) trivial ≫ αR.stalkMap z).hom (algebraMap R B ϖ) =
          (((U0.presheaf.stalkCongr (Inseparable.of_eq hcAxA.symm)).hom ≫
            cA.stalkMap xA) ≫ gA.stalkMap z).hom ϖ := by
        have hleft_eq : u0 = (αR ≫ qR ≫ ρR) z := by
          have h := congrArg (fun f : ZR ⟶ U0 => f z) hgA_cA
          exact hcAxA.symm.trans h
        have hleft : φR ≫ VR.presheaf.germ ⊤ (αR z) trivial ≫ αR.stalkMap z =
            (U0.presheaf.stalkCongr (Inseparable.of_eq hleft_eq)).hom ≫
              (αR ≫ qR ≫ ρR).stalkMap z := by
          have hspec_germ : (Scheme.ΓSpecIso R).inv ≫
              (Spec R).presheaf.germ ⊤ s₀ trivial = (AlgebraicGeometry.stalkClosedPointIso R).inv := by
            apply (Iso.cancel_iso_hom_right _ _ (Spec.stalkIso R s₀)).mp
            ext r
            have hL : (Spec.stalkIso R s₀).hom ((Spec R).presheaf.germ ⊤ s₀ trivial
                ((Scheme.ΓSpecIso R).inv r)) =
                algebraMap R (Localization.AtPrime s₀.asIdeal) r :=
              Stacks.AlgebraicGeometry.Spec.stalkIso_hom_toStalk R s₀ r
            have hR : ((AlgebraicGeometry.stalkClosedPointIso R).inv ≫ (Spec.stalkIso R s₀).hom) r =
                algebraMap R (Localization.AtPrime s₀.asIdeal) r := by
              have hc : (AlgebraicGeometry.stalkClosedPointIso R).inv ≫ (Spec.stalkIso R s₀).hom =
                  (IsLocalization.atUnits R s₀.asIdeal.primeCompl
                    fun _ => not_not.mp).toRingEquiv.toCommRingCatIso.hom := by
                dsimp [AlgebraicGeometry.stalkClosedPointIso, s₀]
                rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
              rw [hc]
              rfl
            exact hL.trans hR.symm
          have hqR_αRz : qR (αR z) = s₀ := hz ▸ hqRv
          have hstep1 : φR ≫ VR.presheaf.germ ⊤ (αR z) trivial ≫ αR.stalkMap z =
              (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ (qR (αR z)) trivial ≫
                qR.stalkMap (αR z) ≫ αR.stalkMap z := by
            dsimp [φR]
            rw [Category.assoc]
            congr 1
            have hgm := Scheme.Hom.germ_stalkMap_assoc qR ⊤ (αR z) (by trivial) (αR.stalkMap z)
            exact hgm.symm
          have hstep2 : (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ (qR (αR z)) trivial =
              (U0.presheaf.stalkCongr (Inseparable.of_eq hleft_eq)).hom ≫
                ρR.stalkMap (qR (αR z)) := by
            have hsc : (U0.presheaf.stalkCongr (Inseparable.of_eq hleft_eq)).hom ≫
                ρR.stalkMap (qR (αR z)) =
                (AlgebraicGeometry.stalkClosedPointIso R).inv ≫
                  eqToHom (by rw [hqR_αRz]) :=
              Stacks.AlgebraicGeometry.Space.stalkCongr_hom_comp_stalkMap_fromSpecStalk
                (g := ρR) u0 rfl hqR_αRz (Inseparable.of_eq hleft_eq)
            refine Eq.trans ?_ hsc.symm
            clear hsc
            rw [← hspec_germ, Category.assoc]
            congr 1
            generalize hx : qR (αR z) = x at hqR_αRz ⊢
            subst hqR_αRz
            simp
          have hcomp2 : (U0.presheaf.stalkCongr (Inseparable.of_eq hleft_eq)).hom ≫
              (αR ≫ qR ≫ ρR).stalkMap z =
              (U0.presheaf.stalkCongr (Inseparable.of_eq hleft_eq)).hom ≫
              ρR.stalkMap (qR (αR z)) ≫ qR.stalkMap (αR z) ≫ αR.stalkMap z := by
            have hc1 := stalkMap_comp_congr αR (qR ≫ ρR) z hleft_eq
            rw [hc1, Scheme.Hom.stalkMap_comp qR ρR (αR z)]
            exact congrArg ((U0.presheaf.stalkCongr (Inseparable.of_eq hleft_eq)).hom ≫ ·)
              (Category.assoc _ _ _)
          calc φR ≫ VR.presheaf.germ ⊤ (αR z) trivial ≫ αR.stalkMap z
              = ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ (qR (αR z)) trivial) ≫
                  (qR.stalkMap (αR z) ≫ αR.stalkMap z) := by
                rw [hstep1, Category.assoc]
            _ = ((U0.presheaf.stalkCongr (Inseparable.of_eq hleft_eq)).hom ≫
                  ρR.stalkMap (qR (αR z))) ≫ (qR.stalkMap (αR z) ≫ αR.stalkMap z) := by
                rw [hstep2]
            _ = (U0.presheaf.stalkCongr (Inseparable.of_eq hleft_eq)).hom ≫
                  ρR.stalkMap (qR (αR z)) ≫ qR.stalkMap (αR z) ≫ αR.stalkMap z :=
                Category.assoc _ _ _
            _ = (U0.presheaf.stalkCongr (Inseparable.of_eq hleft_eq)).hom ≫
                  (αR ≫ qR ≫ ρR).stalkMap z := hcomp2.symm
        have hright : (U0.presheaf.stalkCongr (Inseparable.of_eq hleft_eq)).hom ≫
            (αR ≫ qR ≫ ρR).stalkMap z =
            (U0.presheaf.stalkCongr (Inseparable.of_eq hcAxA.symm)).hom ≫
              cA.stalkMap xA ≫ gA.stalkMap z := by
          have h1 : (U0.presheaf.stalkCongr (Inseparable.of_eq hleft_eq)).hom ≫
              (αR ≫ qR ≫ ρR).stalkMap z =
              (U0.presheaf.stalkCongr (Inseparable.of_eq hcAxA.symm)).hom ≫
                (gA ≫ cA).stalkMap z := by
            ext s
            exact AlgebraicGeometry.stalkMap_stalkCongr_eq_of_eq hgA_cA.symm z hleft_eq.symm hcAxA s
          have h2 := stalkMap_comp_congr gA cA z hcAxA.symm
          exact h1.trans h2
        exact congrArg (fun f : R ⟶ C => f.hom ϖ) (hleft.trans hright)
      rw [h1]
      have hram_x := hRam xA hcAxA hDomX hDVRX ϖ t_x hϖ ht_x
      have hmap_ram := congrArg (Ideal.map (gA.stalkMap z).hom) hram_x
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton, map_pow] at hmap_ram
      exact hmap_ram
    exact ⟨C, inferInstance, inferInstance, algQC, hFF_QC, t, ht_reg, hIC, hϖC⟩
  -- Step 5: Apply `dvrFiniteFlat_finrank_quot_eq_mul_of_etaleLocal_power`.
  have hIe : I ^ eRam = Ideal.span {algebraMap R B ϖ} := by
    apply Ideal.eq_of_localization_maximal
    intro q hq
    obtain ⟨C, _, _, _, _, t, -, hIC, hϖC⟩ := hloc q
    apply Ideal.map_injective_of_faithfullyFlat (A := Localization.AtPrime q) (B := C)
    rw [Ideal.map_map, Ideal.map_map, Ideal.map_pow, hIC, Ideal.span_singleton_pow, hϖC]
  have hϖ_mem : algebraMap R B ϖ ∈ I := by
    have hle : I ^ eRam ≤ I := by
      calc I ^ eRam ≤ I ^ 1 := Ideal.pow_le_pow_right heRam
        _ = I := pow_one I
    exact hle (hIe ▸ Ideal.subset_span rfl)
  have hMaxKer : IsLocalRing.maximalIdeal R ≤
      RingHom.ker ((Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop).hom := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact hϖ_mem
  refine ⟨hMaxKer, ?_⟩
  have hMain := dvrFiniteFlat_finrank_quot_eq_mul_of_etaleLocal_power hϖ I eRam heRam hloc
  dsimp only at hMain
  let _ : Algebra κ (B ⧸ Ideal.span {algebraMap R B ϖ}) :=
    (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
      ((Ideal.Quotient.mk (Ideal.span {algebraMap R B ϖ})).comp (algebraMap R B)) fun r hr => by
        rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hr
        obtain ⟨a, rfl⟩ := hr
        rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)).toAlgebra
  let _ : Algebra κ (B ⧸ I) :=
    (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
      ((Ideal.Quotient.mk I).comp (algebraMap R B)) fun r hr => by
        rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hr
        obtain ⟨a, rfl⟩ := hr
        rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ hϖ_mem).toAlgebra
  let _ : Algebra κ Γ(Z_D, ⊤) :=
    (Ideal.Quotient.lift (IsLocalRing.maximalIdeal R)
      ((Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop).hom
      (fun r hr => RingHom.mem_ker.mp (hMaxKer hr))).toAlgebra
  -- Step 6: Identify `qR.finrank s₀ = finrank κ (B ⧸ ϖ B)` and `finrank κ (B ⧸ I) = finrank κ Γ(Z_D, ⊤)`.
  have hLHS : qR.finrank s₀ = Module.finrank κ (B ⧸ Ideal.span {algebraMap R B ϖ}) := by
    have hqR_fin : qR.finrank s₀ = Module.finrank R B := by
      rw [hqReq, Scheme.Hom.finrank_comp_left_of_isIso]
      change Scheme.Hom.finrank (Spec.map (CommRingCat.ofHom (algebraMap R B))) s₀ = _
      rw [Scheme.Hom.finrank_SpecMap_algebraMap R B s₀]
      exact congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := B)) s₀
    have hmap : Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R) =
        Ideal.span {algebraMap R B ϖ} := by
      rw [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    have hfin_quot : Module.finrank R B =
        Module.finrank κ (B ⧸ Ideal.span {algebraMap R B ϖ}) := by
      rw [← IsLocalRing.finrank_quotient_map (R := R) (S := B)]
      refine Algebra.finrank_eq_of_equiv_equiv
        (R₀ := R ⧸ IsLocalRing.maximalIdeal R)
        (S₀ := B ⧸ Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R))
        (R₁ := κ)
        (S₁ := B ⧸ Ideal.span {algebraMap R B ϖ})
        ({ Equiv.refl _ with
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl } : (R ⧸ IsLocalRing.maximalIdeal R) ≃+* κ)
        (Ideal.quotientEquivAlgOfEq R hmap).toRingEquiv ?_
      ext r
      change Ideal.Quotient.mk (Ideal.span {algebraMap R B ϖ}) (algebraMap R B r) =
        Ideal.quotientEquivAlgOfEq R hmap
          (Ideal.Quotient.mk (Ideal.map (algebraMap R B) (IsLocalRing.maximalIdeal R))
            (algebraMap R B r))
      exact (Ideal.quotientEquivAlgOfEq_mk R hmap (algebraMap R B r)).symm
    exact hqR_fin.trans hfin_quot
  have hRHS : Module.finrank κ (B ⧸ I) = Module.finrank κ Γ(Z_D, ⊤) := by
    let eBI : (B ⧸ I) ≃+* Γ(Z_D, ⊤) := RingHom.quotientKerEquivOfSurjective hιD_surj
    let eBI_lin : (B ⧸ I) ≃ₗ[κ] Γ(Z_D, ⊤) :=
      { eBI.toAddEquiv with
        map_smul' := fun k x => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective k
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
          change ιD.appTop.hom (algebraMap R B r * b) =
            ((Scheme.ΓSpecIso R).inv ≫ qR.appTop ≫ ιD.appTop).hom r * ιD.appTop.hom b
          rw [map_mul]
          rfl }
    exact eBI_lin.finrank_eq
  rw [hLHS, ← hRHS]
  exact hMain

end HodgeAtoms.Stack
