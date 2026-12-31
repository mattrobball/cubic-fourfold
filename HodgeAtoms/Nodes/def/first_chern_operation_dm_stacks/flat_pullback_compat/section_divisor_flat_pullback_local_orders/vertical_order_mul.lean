module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_points_dense_preimage
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_public.sectionOrderChartData_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q_local_unit_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.exists_tensorPower_frame_chart_generic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.exists_pointed_pullback_frame
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.sectionOrder_zero_of_pointed_frame
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.dominant_rational_section_pullback_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_tensor_power
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section
attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism

/-- The pullback of a framed tensor-power section has order zero at a vertical
divisor `E` whose chart maps to the generic point of the dominating divisor `D`. -/
theorem sectionOrder_pullback_frame_eq_zero
    {K : Type u} [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (ν : normalizationDatum Y W) (N : normalizationDatum X Z)
    (gNorm : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (qStack : StackOver.Hom N.source ν.source)
    (hqStack : qStack.left =
      gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
    (qPts : dmFiniteTypeProperStacks.points N.source.X →
      dmFiniteTypeProperStacks.points ν.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology N.source.X)
      (dmFiniteTypeProperStacks.pointsTopology ν.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) N.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme N.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme ν.source.X T
          (Pseudofunctor.StrongTrans.vcomp t qStack.left) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points ν.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology N.source.X) (qPts ⁻¹' A))
    (E : IntegralClosedSubstack N.source) (D : IntegralClosedSubstack ν.source)
    (PowF : SheafOfModules.{u + 1} (structureSheaf ν.source.X.toSchPseudofunctor))
    (hPowF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf ν.source.X.toSchPseudofunctor) PowF)
    (r : rationalSectionRepresentative ν.source.X PowF)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) ν.source.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hU : ∀ (L : Scheme.{u}) (g : AlgSpace.ofScheme.obj L ⟶ AlgSpace.ofScheme.obj U) (l : L),
      dmFiniteTypeProperStacks.pointOfScheme ν.source.X L
        ((ofPresheafHom g.hom).vcomp p) l ∈ r.denseOpen.val)
    (hgen : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D.W.toStack) (x : T),
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack T t x) Set.univ →
      dmFiniteTypeProperStacks.pointOfScheme ν.source.X T
        (t.vcomp (D.W.inclusionOver ν.source).left) x ∈
          Set.range (dmFiniteTypeProperStacks.pointOfScheme ν.source.X U p))
    (hframe : ∀ {A : AlgebraicSpaceEtaleObject ν.source.X.toSchPseudofunctor}
      (k : A ⟶ ⟨AlgSpace.ofScheme.obj U, p, hp⟩) (m : PowF.val.obj (op A)),
      let z : PowF.val.obj (op A) :=
        r.sectionData.val (op ⟨A, denseOpenEtale_mem_of_hom r.denseOpen.val k hU⟩)
      ∃! b : (structureSheaf ν.source.X.toSchPseudofunctor).obj.obj (op A), b • z = m)
    (t₂ : rationalSection ν.source.X PowF) (ht₂def : t₂ = rationalSection.mk r)
    (ht₂Pull : rationalSectionPullback qStack.left N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford PowF qPts hqPts hqPtsEq hPullQ t₂ ≠
      zeroRationalSection N.source.X _)
    (cU : sectionOrderChartEtale X Z N E) (cV : sectionOrderChartEtale Y W ν D)
    (θ₀ : cU.U ⟶ cV.U) (hθ₀u₀ : θ₀ cU.u = cV.u)
    (hη : Nonempty ((cU.p ≫ gNorm.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left :
        (schemeStack cU.U).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor) ≅
      HodgeAtoms.schemeStackMap θ₀ ≫ cV.p)) :
    @sectionOrder _ _ _ _ X Z N _
        (isInvertible_rationalSectionPullbackTarget qStack.left
          N.sourceWhole.isDeligneMumford ν.sourceWhole.isDeligneMumford PowF hPowF)
        (rationalSectionPullback qStack.left N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford PowF qPts hqPts hqPtsEq hPullQ t₂) ht₂Pull E = 0 := by
  classical
  subst ht₂def
  let q := qStack.left
  obtain ⟨TD, tD, xD, hxD, hcV⟩ := cV.hGeneric
  obtain ⟨TE, tE, xE, hxE, hcU⟩ := cU.hGeneric
  obtain ⟨η⟩ := hη
  have hη' : StackPoints.ofScheme
        (cU.p.vcomp (gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)) cU.u =
      StackPoints.ofScheme ((HodgeAtoms.schemeStackMap θ₀).vcomp cV.p) cU.u :=
    StackPoints.ofScheme_eq_of_modification η.hom.as cU.u
  have hpre : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap θ₀).vcomp cV.p) cU.u =
      StackPoints.ofScheme cV.p cV.u :=
    (StackPoints.ofScheme_precomp cV.p θ₀ cU.u).trans
      (congrArg (StackPoints.ofScheme cV.p) hθ₀u₀)
  have h2 : dmFiniteTypeProperStacks.pointOfScheme ν.source.X cU.U
        (cU.p.vcomp qStack.left) cU.u =
      dmFiniteTypeProperStacks.pointOfScheme ν.source.X cV.U cV.p cV.u := by
    rw [hqStack]
    exact hη'.trans hpre
  have hy : qPts (dmFiniteTypeProperStacks.pointOfScheme N.source.X cU.U cU.p cU.u) ∈
      Set.range (dmFiniteTypeProperStacks.pointOfScheme ν.source.X U p) := by
    rw [hqPtsEq cU.U cU.p cU.u, h2, hcV]
    exact hgen TD tD xD hxD
  obtain ⟨v, P, i, hi, y, hP, hv, hy', hvframe⟩ :=
    exists_pointed_pullback_frame q N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford PowF qPts hqPts hqPtsEq hPullQ r U p hp hU
      hframe (rationalSection.mk r) rfl
      (dmFiniteTypeProperStacks.pointOfScheme N.source.X cU.U cU.p cU.u) hy
  let Mq := rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
    ν.sourceWhole.isDeligneMumford PowF
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf N.source.X.toSchPseudofunctor) Mq :=
    isInvertible_rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford PowF hPowF
  let s2 : rationalSection N.source.X Mq :=
    rationalSectionPullback q N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford PowF qPts hqPts hqPtsEq hPullQ (rationalSection.mk r)
  have hs2 : s2 ≠ zeroRationalSection N.source.X Mq := ht₂Pull
  have key : sectionOrder X Z N Mq s2 hs2 E = 0 :=
    sectionOrder_zero_of_pointed_frame X Z N Mq s2 hs2 v hv E TE tE xE hxE
      P i hi y (hy'.trans hcU) hP hvframe
  exact key

/-- Step 2 (order scaling along `q`): for every nonzero `t` of `F_ν`, the section order
of `q^* t` at `E` is `e` times the order of `t` at `D`. Proved by the difference trick
against a frame section of a tensor power (order `0` at `D`, pullback order `0` at `E`). -/
theorem sectionOrder_pullback_eq_mul
    {K : Type u} [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (k : ℤ) (hk0 : 0 ≤ k) (n : ℕ)
    (W : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) (N : normalizationDatum X Z)
    (g : StackOver.Hom X Y)
    (gNorm : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hgNorm : Nonempty
      ((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ g.left))
    (fZhom : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
    (hfZiso : Nonempty
      (((show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
          fZhom.left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver Y W.W).left)) ≅
      ((show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver X Z.W).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (φff : substackFunctionField Y W →+* substackFunctionField X Z)
    (hφffPull : SubstackFunctionFieldPullback Y X W Z fZhom φff)
    (hφffEq : φff = ((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom))
    (qStack : StackOver.Hom N.source ν.source)
    (hqStack : qStack.left =
      gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left)
    (qPts : dmFiniteTypeProperStacks.points N.source.X →
      dmFiniteTypeProperStacks.points ν.source.X)
    (hqPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology N.source.X)
      (dmFiniteTypeProperStacks.pointsTopology ν.source.X) qPts)
    (hqPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) N.source.X) (x : T),
      qPts (dmFiniteTypeProperStacks.pointOfScheme N.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme ν.source.X T
          (Pseudofunctor.StrongTrans.vcomp t qStack.left) x)
    (hPullQ : ∀ A : Set (dmFiniteTypeProperStacks.points ν.source.X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology ν.source.X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology N.source.X) (qPts ⁻¹' A))
    (Fν : SheafOfModules.{u + 1} (structureSheaf ν.source.X.toSchPseudofunctor))
    (hFν : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf ν.source.X.toSchPseudofunctor) Fν)
    (sν' : rationalSection ν.source.X Fν)
    (hsν' : sν' ≠ zeroRationalSection ν.source.X Fν)
    (hsq' : rationalSectionPullback qStack.left N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford Fν qPts hqPts hqPtsEq hPullQ sν' ≠
      zeroRationalSection N.source.X _)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (cU : sectionOrderChartEtale X Z N E)
    (cV : sectionOrderChartEtale Y W ν D)
    (θ₀ : cU.U ⟶ cV.U) (e : ℕ) (he : e ≠ 0)
    (hθ₀u₀ : θ₀ cU.u = cV.u)
    (hη : Nonempty ((cU.p ≫ gNorm.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left :
        (schemeStack cU.U).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor) ≅
      HodgeAtoms.schemeStackMap θ₀ ≫ cV.p))
    (hdiv_order : ∀ u : (substackFunctionField Y W)ˣ,
      divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
          (Additive.ofMul (Units.map
            (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) u)) =
        (e : ℤ) * divisorialOrder K Y W k hW ν D hD (Additive.ofMul u)) :
    @sectionOrder _ _ _ _ X Z N _
        (isInvertible_rationalSectionPullbackTarget qStack.left N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford Fν hFν)
        (rationalSectionPullback qStack.left N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford Fν qPts hqPts hqPtsEq hPullQ sν') hsq' E =
      (e : ℤ) * sectionOrder Y W ν Fν sν' hsν' D := by
  classical
  let q := qStack.left
  have hcodim : ν.sourceWhole.dimension ≤ D.dimension + 1 := by
    have h1 : ((k.toNat + 1 : ℕ) : WithBot ℕ∞) = (k.toNat : WithBot ℕ∞) + 1 := by
      change ((↑(k.toNat + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) = _
      rw [Nat.cast_add, Nat.cast_one, WithBot.coe_add, WithBot.coe_one]
      rfl
    have h2 : ν.sourceWhole.dimension = D.dimension + 1 := by
      rw [source_dimension_eq Y W ν, hW, hD, if_pos (show (0 : ℤ) ≤ k + 1 by omega),
        if_pos hk0, show (k + 1).toNat = k.toNat + 1 from by omega]
      exact h1
    exact h2.le
  obtain ⟨Npow, hNpow, r, U, p, hp, hU, hgen, hframe⟩ :=
    exists_tensorPower_frame_chart_generic W ν Fν hFν D hcodim
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf ν.source.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison ν.source.X).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing ν.source.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison ν.source.X).hom).obj Fν) Npow).1) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison ν.source.X).inv _
      (hM := isInvertible_nFoldSheafTensorPower
        (structureSheafCommRing ν.source.X.toSchPseudofunctor) _ Npow hNpow
        (hE := isInvertible_restrictScalars_of_isIso
          (structureSheafComparison ν.source.X).hom Fν (hM := hFν)))
  obtain ⟨TD, tD, xD, hxD, hcV⟩ := cV.hGeneric
  obtain ⟨u, hu⟩ := hgen TD tD xD hxD
  set t₂ := rationalSection.mk r with ht₂def
  have ht₂ : t₂ ≠ zeroRationalSection ν.source.X _ := by
    rw [ht₂def]
    exact rationalSection_mk_ne_zero_of_chart_frame ν.source ν.sourceWhole _
      r U p hp u hU hframe
  have hordD0 : sectionOrder Y W ν _ t₂ ht₂ D = 0 :=
    sectionOrder_zero_of_pointed_frame Y W ν _ t₂ ht₂ r rfl D TD tD xD hxD U p hp u hu hU hframe
  set t₁ := tensorPowerRationalSection Fν Npow sν' with ht₁def
  have ht₁ : t₁ ≠ zeroRationalSection ν.source.X _ := by
    rw [ht₁def]
    exact tensorPowerRationalSection_ne_zero ν.sourceWhole ν.source_is_whole Fν hFν
      Npow hNpow sν' hsν'
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf N.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison ν.source.X).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing ν.source.X.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison ν.source.X).hom).obj Fν) Npow).1)) :=
    isInvertible_rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford _
      (isInvertible_restrictScalars_of_isIso (structureSheafComparison ν.source.X).inv _
        (hM := isInvertible_nFoldSheafTensorPower
          (structureSheafCommRing ν.source.X.toSchPseudofunctor) _ Npow hNpow
          (hE := isInvertible_restrictScalars_of_isIso
            (structureSheafComparison ν.source.X).hom Fν (hM := hFν))))
  have ht₁Pull : rationalSectionPullback q N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ t₁ ≠
      zeroRationalSection N.source.X _ :=
    pullback_ne_zero_of_dense_ambient N.sourceWhole ν.sourceWhole
      N.source_is_whole ν.source_is_whole N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford q _
      qPts hqPts hqPtsEq hPullQ t₁ ht₁
  have ht₂Pull : rationalSectionPullback q N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ t₂ ≠
      zeroRationalSection N.source.X _ :=
    pullback_ne_zero_of_dense_ambient N.sourceWhole ν.sourceWhole
      N.source_is_whole ν.source_is_whole N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford q _
      qPts hqPts hqPtsEq hPullQ t₂ ht₂
  have hdivφff : ∀ u : (substackFunctionField Y W)ˣ,
      divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
          (Additive.ofMul (Units.map φff.toMonoidHom u)) =
        (e : ℤ) * divisorialOrder K Y W k hW ν D hD (Additive.ofMul u) := by
    intro u
    rw [hφffEq]
    exact hdiv_order u
  have hqcomm' : Nonempty (((show N.source.X.toSchPseudofunctor ⟶
          Z.W.toStack.toSchPseudofunctor from N.nu.left) ≫
          (show Z.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
            fZhom.left)) ≅
        ((show N.source.X.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            qStack.left) ≫
          (show ν.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
            ν.nu.left))) := by
    obtain ⟨hg⟩ := hgNorm
    obtain ⟨hc⟩ := hfZiso
    rw [hqStack]
    have step1 : (((N.nu.left ≫ fZhom.left) ≫ (ClosedSubstack.inclusionOver Y W.W).left :
        N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        (N.nu.left ≫ (fZhom.left ≫ (ClosedSubstack.inclusionOver Y W.W).left) :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)) :=
      CategoryTheory.Bicategory.associator _ _ _
    have step2 : ((N.nu.left ≫ (fZhom.left ≫ (ClosedSubstack.inclusionOver Y W.W).left) :
        N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        (N.nu.left ≫ ((ClosedSubstack.inclusionOver X Z.W).left ≫ g.left) :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)) :=
      CategoryTheory.Bicategory.whiskerLeftIso _ hc
    have step3 : ((N.nu.left ≫ ((ClosedSubstack.inclusionOver X Z.W).left ≫ g.left) :
        N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        (gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)) :=
      hg.symm
    have step4 : ((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫
          ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
        N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        (((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left) ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor)) :=
      (CategoryTheory.Bicategory.associator _ _ _).symm.trans
        (CategoryTheory.Bicategory.associator _ _ _).symm
    have h1 : (((N.nu.left ≫ fZhom.left) ≫ (ClosedSubstack.inclusionOver Y W.W).left :
        N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        (((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
          ν.nu.left) ≫ (ClosedSubstack.inclusionOver Y W.W).left)) :=
      ((step1.trans step2).trans step3).trans step4
    exact cancel_fullyFaithful_iso (N.nu.left ≫ fZhom.left)
      ((gNorm.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫ ν.nu.left)
      (ClosedSubstack.inclusionOver Y W.W).left
      (fun S => closedSubstack_inclusionOver_fullyFaithful Y W.W S.as) h1
  have hdiff := sectionOrder_sub_pullback_eq_mul k hk0 n W Z hW hd ν N fZhom φff
    hφffPull qStack hqcomm' qPts hqPts hqPtsEq hPullQ _ t₁ t₂ ht₁ ht₂ ht₁Pull ht₂Pull
    D hD E hE e hdivφff
  have hordE2 : sectionOrder X Z N
        (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford _)
        (rationalSectionPullback q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ t₂) ht₂Pull E = 0 :=
    sectionOrder_pullback_frame_eq_zero W Z ν N gNorm qStack hqStack qPts hqPts hqPtsEq
      hPullQ E D _
      (isInvertible_restrictScalars_of_isIso (structureSheafComparison ν.source.X).inv _
        (hM := isInvertible_nFoldSheafTensorPower
          (structureSheafCommRing ν.source.X.toSchPseudofunctor) _ Npow hNpow
          (hE := isInvertible_restrictScalars_of_isIso
            (structureSheafComparison ν.source.X).hom Fν (hM := hFν))))
      r U p hp hU hgen hframe t₂ ht₂def ht₂Pull cU cV θ₀ hθ₀u₀ hη
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf N.source.X.toSchPseudofunctor)
      (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford Fν) :=
    isInvertible_rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford Fν hFν
  obtain ⟨ι, hι⟩ := rationalSectionPullback_tensorPowerRationalSection q
    N.sourceWhole.isDeligneMumford ν.sourceWhole.isDeligneMumford Fν Npow
    qPts hqPts hqPtsEq hPullQ sν'
  have htensq' : tensorPowerRationalSection
        (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford Fν) Npow
        (rationalSectionPullback q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford Fν qPts hqPts hqPtsEq hPullQ sν') ≠
      zeroRationalSection N.source.X _ :=
    tensorPowerRationalSection_ne_zero N.sourceWhole N.source_is_whole
      (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford Fν)
      (isInvertible_rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
        ν.sourceWhole.isDeligneMumford Fν hFν) Npow hNpow _ hsq'
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf N.source.X.toSchPseudofunctor)
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison N.source.X).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing N.source.X.toSchPseudofunctor)
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison N.source.X).hom).obj
            (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
              ν.sourceWhole.isDeligneMumford Fν)) Npow).1) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison N.source.X).inv _
      (hM := isInvertible_nFoldSheafTensorPower
        (structureSheafCommRing N.source.X.toSchPseudofunctor) _ Npow hNpow
        (hE := isInvertible_restrictScalars_of_isIso
          (structureSheafComparison N.source.X).hom _
          (hM := isInvertible_rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford Fν hFν)))
  have hordE1 : sectionOrder X Z N
        (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford _)
        (rationalSectionPullback q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ t₁) ht₁Pull E =
      (Npow : ℤ) * sectionOrder X Z N
        (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford Fν)
        (rationalSectionPullback q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford Fν qPts hqPts hqPtsEq hPullQ sν') hsq' E := by
    calc sectionOrder X Z N
          (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford _)
          (rationalSectionPullback q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ t₁) ht₁Pull E
        = sectionOrder X Z N
          (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison ν.source.X).inv).obj
            (TauCeti.SheafOfModules.nFoldSheafTensorPower
              (structureSheafCommRing ν.source.X.toSchPseudofunctor)
              ((SheafOfModules.restrictScalars.{u + 1}
                (structureSheafComparison ν.source.X).hom).obj Fν) Npow).1))
          (rationalSectionMapIso ι
            (tensorPowerRationalSection
              (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
                ν.sourceWhole.isDeligneMumford Fν) Npow
              (rationalSectionPullback q N.sourceWhole.isDeligneMumford
                ν.sourceWhole.isDeligneMumford Fν qPts hqPts hqPtsEq hPullQ sν'))) _ E := by
          have hEq : rationalSectionPullback q N.sourceWhole.isDeligneMumford
                ν.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ t₁ =
              rationalSectionMapIso ι
                (tensorPowerRationalSection
                  (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
                    ν.sourceWhole.isDeligneMumford Fν) Npow
                  (rationalSectionPullback q N.sourceWhole.isDeligneMumford
                    ν.sourceWhole.isDeligneMumford Fν qPts hqPts hqPtsEq hPullQ sν')) := by
            rw [ht₁def]
            exact hι
          congr 1
      _ = sectionOrder X Z N
          ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison N.source.X).inv).obj
            (TauCeti.SheafOfModules.nFoldSheafTensorPower
              (structureSheafCommRing N.source.X.toSchPseudofunctor)
              ((SheafOfModules.restrictScalars.{u + 1}
                (structureSheafComparison N.source.X).hom).obj
                (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
                  ν.sourceWhole.isDeligneMumford Fν)) Npow).1)
          (tensorPowerRationalSection
            (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
              ν.sourceWhole.isDeligneMumford Fν) Npow
            (rationalSectionPullback q N.sourceWhole.isDeligneMumford
              ν.sourceWhole.isDeligneMumford Fν qPts hqPts hqPtsEq hPullQ sν')) htensq' E :=
        sectionOrder_rationalSectionMapIso X Z N ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison N.source.X).inv).obj
            (TauCeti.SheafOfModules.nFoldSheafTensorPower
              (structureSheafCommRing N.source.X.toSchPseudofunctor)
              ((SheafOfModules.restrictScalars.{u + 1}
                (structureSheafComparison N.source.X).hom).obj
                (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
                  ν.sourceWhole.isDeligneMumford Fν)) Npow).1)
          (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison ν.source.X).inv).obj
            (TauCeti.SheafOfModules.nFoldSheafTensorPower
              (structureSheafCommRing ν.source.X.toSchPseudofunctor)
              ((SheafOfModules.restrictScalars.{u + 1}
                (structureSheafComparison ν.source.X).hom).obj Fν) Npow).1)) ι _ htensq' E
      _ = (Npow : ℤ) * sectionOrder X Z N
          (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford Fν)
          (rationalSectionPullback q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford Fν qPts hqPts hqPtsEq hPullQ sν') hsq' E :=
        sectionOrder_tensorPowerRationalSection X Z N
          (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford Fν)
          (rationalSectionPullback q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford Fν qPts hqPts hqPtsEq hPullQ sν') hsq'
          Npow hNpow htensq' E
  have hordD1 : sectionOrder Y W ν _ t₁ ht₁ D =
      (Npow : ℤ) * sectionOrder Y W ν Fν sν' hsν' D :=
    sectionOrder_tensorPowerRationalSection Y W ν Fν sν' hsν' Npow hNpow ht₁ D
  have hscale : sectionOrder X Z N
        (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford Fν)
        (rationalSectionPullback q N.sourceWhole.isDeligneMumford
          ν.sourceWhole.isDeligneMumford Fν qPts hqPts hqPtsEq hPullQ sν') hsq' E =
      (e : ℤ) * sectionOrder Y W ν Fν sν' hsν' D := by
    have hNne : (Npow : ℤ) ≠ 0 := by exact_mod_cast (by omega : Npow ≠ 0)
    apply mul_left_cancel₀ hNne (a := (Npow : ℤ))
    calc (Npow : ℤ) * sectionOrder X Z N
          (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford Fν)
          (rationalSectionPullback q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford Fν qPts hqPts hqPtsEq hPullQ sν') hsq' E
        = sectionOrder X Z N
          (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford _)
          (rationalSectionPullback q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ t₁) ht₁Pull E -
          sectionOrder X Z N
          (rationalSectionPullbackTarget q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford _)
          (rationalSectionPullback q N.sourceWhole.isDeligneMumford
            ν.sourceWhole.isDeligneMumford _ qPts hqPts hqPtsEq hPullQ t₂) ht₂Pull E := by
          rw [hordE1, hordE2, sub_zero]
      _ = (e : ℤ) * (sectionOrder Y W ν _ t₁ ht₁ D - sectionOrder Y W ν _ t₂ ht₂ D) := hdiff
      _ = (e : ℤ) * ((Npow : ℤ) * sectionOrder Y W ν Fν sν' hsν' D) := by
          rw [hordD1, hordD0, sub_zero]
      _ = (Npow : ℤ) * ((e : ℤ) * sectionOrder Y W ν Fν sν' hsν' D) := by ring
  exact hscale

end

end HodgeAtoms.Stack
