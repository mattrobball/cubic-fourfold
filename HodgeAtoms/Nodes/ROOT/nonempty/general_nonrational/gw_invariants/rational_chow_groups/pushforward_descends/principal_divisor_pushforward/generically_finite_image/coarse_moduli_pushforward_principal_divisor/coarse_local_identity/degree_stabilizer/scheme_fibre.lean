module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_degree_stabilizer_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_chart_coarse_factorisation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_chart_dimension_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_neighborhood_scheme_packaging
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_coarse_restrict_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_restriction_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite_of_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_rank_open_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_rank_pos_iso_precomp
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Scheme-side generic fibre formula (third decomposition step of
`coarseLocalIdentity_degree_stabilizer`): for `r' : D' ⟶ V₂` and any
positive natural `Φ` equal to the finite fibre degree at every field-valued
generic point of `V₂`, `D'` and `V₂` have the same dimension and `Φ`
times `e(D')` equals `d'` times `e(V₂)`. This is
`genericFiberDegree_mul_stabilizer_at_genericPoint` applied to `r'`: a
nonzero finite fibre over the generic point makes the generic fibre finite,
hence the dimensions agree (both are the transcendence degree of the
function fields in the coarse-degree charts), and then the generic-fibre
degree formula gives the identity. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_local_identity.degree_stabilizer.scheme_fibre"]
theorem coarseLocalIdentity_scheme_fibre {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (hπ : IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ hM π)
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMtop : MWhole.W.objects.prop = ⊤)
    (hMdim : MWhole.dimension =
      if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MWhole)
    (hstab : genericStabilizerOrder X W =
      genericStabilizerOrder ν.source ν.sourceWhole)
    (e : substackFunctionField X W ≃+*
      substackFunctionField (StackOver.ofAlgSpace M) MWhole)
    (he : ∃ π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
        π.left) ∧
      StackFunctionFieldPullback (StackOver.ofAlgSpace M) ν.source MWhole ν.sourceWhole π₀
        (ν.fieldIso.toRingHom.comp e.symm.toRingHom)) :
    ∀ (i : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (j : {D : IntegralClosedSubstack νM.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (V₁ V₂ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (r : StackOver.Hom (i.1.W.toStackOver ν.source)
        (V₁.W.toStackOver (StackOver.ofAlgSpace M))) (d : ℕ)
      (r' : StackOver.Hom (j.1.W.toStackOver νM.source)
        (V₂.W.toStackOver (StackOver.ofAlgSpace M))) (d' : ℕ),
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties ν.source i.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₁) r ∧
        Nonempty (((show i.1.W.toStack.toSchPseudofunctor ⟶
            V₁.W.toStack.toSchPseudofunctor from r.left) ≫
            (show V₁.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show i.1.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (i.1.W.inclusionOver ν.source).left) ≫
            (show ν.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
          {y | ∃ a : StackFieldPoint i.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree i.1 V₁ r d) →
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM.source j.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₂) r' ∧
        Nonempty (((show j.1.W.toStack.toSchPseudofunctor ⟶
            V₂.W.toStack.toSchPseudofunctor from r'.left) ≫
            (show V₂.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₂.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show j.1.W.toStack.toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from
            (j.1.W.inclusionOver νM.source).left) ≫
            (show νM.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₂.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₂.W.toStack)
          {y | ∃ a : StackFieldPoint j.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₂.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree j.1 V₂ r' d') →
      V₁ = V₂ →
      ∀ Φ : ℕ,
        (∀ (F : Type u) [Field F]
          (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V₂.W.toStack),
          @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V₂.W.toStack)
              (dmFiniteTypeProperStacks.pointOfScheme V₂.W.toStack
                (Spec (CommRingCat.of F)) rV (IsLocalRing.closedPoint F)) Set.univ →
          finitePointFiberDegree r'.left rV = Φ) →
        0 < Φ →
        j.1.dimension = V₂.dimension ∧
          Φ * genericStabilizerOrder νM.source j.1 =
            d' * genericStabilizerOrder (StackOver.ofAlgSpace M) V₂ := by
  intro i j V₁ V₂ r d r' d' h₁ h₂ hV Φ hΦ hΦpos
  obtain ⟨A, B, g, hA, hB, hg, f, jA, jB, hfdense, hπf, hAaff, hAne, hBaff, hBne,
    hjA, hjAdense, hjB, hjBdense, hgcomm, hdeq⟩ := h₂.2.2.2
  obtain ⟨U_V, sV, aV, hUV, hUVne, hdsV, haV, hcoarseV, hposV, hgenU⟩ :=
    genericFiberChartCoarseFactorisation_exists V₂ B hB jB hjB hjBdense
  haveI : AlgebraicGeometry.IsIntegral U_V := hUV
  let ψ : Spec (CommRingCat.of ↥U_V.functionField) ⟶ U_V :=
    U_V.fromSpecStalk (genericPoint U_V)
  let rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of ↥U_V.functionField)))
      V₂.W.toStack := (HodgeAtoms.schemeStackMap ψ).vcomp aV
  have hofScheme_comp : ∀ {S T : Scheme.{u}} {Z : StackInGroupoids.{u}}
      (gg : S ⟶ T) (t : StackInGroupoids.Hom (schemeStack T) Z) (s : S),
      StackPoints.ofScheme ((HodgeAtoms.schemeStackMap gg).vcomp t) s =
        StackPoints.ofScheme t (gg.base s) := by
    intro S T Z gg t s
    let Ks : Scheme.{u} := Spec (S.residueField s)
    let cs : Ks ⟶ S := S.fromSpecResidueField s
    let rr : Ks ⟶ Spec (T.residueField (gg.base s)) := Spec.map (gg.residueFieldMap s)
    have hr : rr ≫ T.fromSpecResidueField (gg.base s) = cs ≫ gg :=
      gg.SpecMap_residueFieldMap_fromSpecResidueField s
    refine Quot.sound ⟨Ks, ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 Ks, rr, ⟨?_⟩⟩
    let ZF := Z.toSchPseudofunctor
    have i1 : (ZF.map (𝟙 Ks).op.toLoc).toFunctor.obj
          ((ZF.map cs.op.toLoc).toFunctor.obj
            ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S ≫ gg))))) ≅
        (ZF.map cs.op.toLoc).toFunctor.obj
          ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk gg))) :=
      (Cat.Hom.toNatIso (ZF.mapId ⟨op Ks⟩)).app _ ≪≫
        (ZF.map cs.op.toLoc).toFunctor.mapIso
          (eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (Category.id_comp gg))))
    have htNat : (t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk gg)) ≅
        (ZF.map gg.op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) := by
      have hcid : ((schemeStack T).toSchPseudofunctor.map gg.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 T))) = ULift.up (Discrete.mk gg) := by
        change ULift.up (Discrete.mk (gg ≫ 𝟙 T)) = ULift.up (Discrete.mk gg)
        rw [Category.comp_id]
      exact eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj hcid.symm) ≪≫
        (Cat.Hom.toNatIso (t.naturality gg.op.toLoc)).app _
    have i2 : (ZF.map cs.op.toLoc).toFunctor.obj
          ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk gg))) ≅
        (ZF.map (cs ≫ gg).op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
      (ZF.map cs.op.toLoc).toFunctor.mapIso htNat ≪≫
        ((Cat.Hom.toNatIso (ZF.mapComp gg.op.toLoc cs.op.toLoc)).app _).symm
    have i3 : (ZF.map (cs ≫ gg).op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
        (ZF.map rr.op.toLoc).toFunctor.obj
          ((ZF.map (T.fromSpecResidueField (gg.base s)).op.toLoc).toFunctor.obj
            ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) :=
      eqToIso (congrArg (fun m : Ks ⟶ T =>
        (ZF.map m.op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) hr.symm) ≪≫
        (Cat.Hom.toNatIso (ZF.mapComp (T.fromSpecResidueField (gg.base s)).op.toLoc rr.op.toLoc)).app _
    exact i1 ≪≫ i2 ≪≫ i3
  haveI : Subsingleton ↥(Spec (CommRingCat.of ↥U_V.functionField)) :=
    (isSpecOfField_subsingleton ⟨U_V.functionField, Field.toIsField _, ⟨Iso.refl _⟩⟩).1
  have hψ : ψ.base (IsLocalRing.closedPoint ↥U_V.functionField) = genericPoint U_V := by
    have h1 := Stacks.AlgebraicGeometry.fromSpecStalk_genericPoint (X := U_V) (genericPoint U_V)
    have hsub : (genericPoint (Spec (U_V.presheaf.stalk (genericPoint U_V))) :
        Spec (CommRingCat.of ↥U_V.functionField)) =
        IsLocalRing.closedPoint ↥U_V.functionField := Subsingleton.elim _ _
    rw [← hsub]
    exact h1
  have hgenrV : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint ↥U_V.functionField)} =
      Set.univ := by
    have heq : StackPoints.ofScheme rV (IsLocalRing.closedPoint ↥U_V.functionField) =
        StackPoints.ofScheme aV (genericPoint U_V) := by
      have hcc := hofScheme_comp ψ aV (IsLocalRing.closedPoint ↥U_V.functionField)
      rw [hψ] at hcc
      exact hcc
    rw [heq]; exact hgenU
  have hgenIs : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V₂.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme V₂.W.toStack
        (Spec (CommRingCat.of ↥U_V.functionField)) rV
        (IsLocalRing.closedPoint ↥U_V.functionField)) Set.univ := hgenrV
  have hΦrV : finitePointFiberDegree r'.left rV = Φ := hΦ ↥U_V.functionField rV hgenIs
  have hne : finitePointFiberDegree r'.left rV ≠ 0 := by
    rw [hΦrV]; omega
  obtain ⟨R0, T0, e0, hfin0, -⟩ := exists_nonempty_finite_fiber_of_ne_zero r'.left rV hne
  have hchart : ∃ (U_W U_V' : Scheme.{u}) (h : U_W ⟶ U_V') (sV' : U_V' ⟶ B)
      (aW : StackInGroupoids.Hom (schemeStack U_W) j.1.W.toStack)
      (aV' : StackInGroupoids.Hom (schemeStack U_V') V₂.W.toStack)
      (_ : AlgebraicGeometry.IsReduced U_W) (_ : AlgebraicGeometry.IsIntegral U_V'),
      Nonempty U_V' ∧ IsDominant h ∧ IsFinite h ∧ IsDominant sV' ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV' ∧
      IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) r'.left aV' ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV'.vcomp (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₂).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV' ≫ jB))) ∧
      0 < (letI : Algebra B.functionField
              ((Limits.pullback (sV') (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
              ((Scheme.ΓSpecIso B.functionField).inv ≫
                (Limits.pullback.snd (sV') (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
          Module.finrank B.functionField
            ((Limits.pullback (sV') (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) ∧
      closure {StackPoints.ofScheme aV' (genericPoint U_V')} = Set.univ := by
    obtain ⟨U1, hint1, i1, P, h0, aW0, aV1, hi1, _hne1, hgen1map, haV1eq, haV1rep, hgen1,
      hPred, h0lft, h0qs, h0qc, hcart0, hgf0, hne0⟩ :=
      genericChartPullbackScheme j.1 V₂ r' h₂.1 h₂.2.2.1 U_V hUV hUVne aV haV hgenU
        ↥U_V.functionField rV hgenrV ⟨R0, T0, e0, hfin0⟩
    haveI : AlgebraicGeometry.IsIntegral U_V := hUV
    haveI : AlgebraicGeometry.IsIntegral U1 := hint1
    haveI : IsOpenImmersion i1 := hi1
    haveI : AlgebraicGeometry.IsReduced P := hPred
    haveI : LocallyOfFiniteType h0 := h0lft
    haveI : QuasiSeparated h0 := h0qs
    haveI : QuasiCompact h0 := h0qc
    obtain ⟨U_W, U_V', hintU', h, iW, iU2, hWred, hUne, hfin, hdom, hiW, hiU2, _hcompat,
      hpb, hgenU2⟩ := finiteNeighborhoodSchemePackaging h0 hgf0 ⟨⊤, trivial, inferInstance⟩ hne0
    haveI : AlgebraicGeometry.IsIntegral U_V' := hintU'
    haveI : IsOpenImmersion iW := hiW
    haveI : IsOpenImmersion iU2 := hiU2
    have hcoarse1 : Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV1.vcomp (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₂).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (i1 ≫ sV) ≫ jB))) := by
      rw [haV1eq]
      exact genericChartCoarseRestrictMap V₂ B jB U_V aV sV hcoarseV U1 i1
    obtain ⟨aW, aV', haV', hcart, hcoarse', hgen'⟩ :=
      chartRestrictionTwoCartesian j.1 V₂ r' B jB U1 hint1 (i1 ≫ sV) aV1 haV1rep hcoarse1 hgen1
        P h0 aW0 hcart0 U_W U_V' h iW iU2 hpb hgenU2
    have hcoarse'' : Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV'.vcomp (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) V₂).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ((iU2 ≫ i1) ≫ sV) ≫ jB))) := by
      rw [CategoryTheory.Category.assoc iU2 i1 sV]
      exact hcoarse'
    have hgenfinal : (iU2 ≫ i1).base (genericPoint U_V') = genericPoint U_V := by
      have hcomp : (iU2 ≫ i1).base (genericPoint U_V') =
          i1.base (iU2.base (genericPoint U_V')) := rfl
      rw [hcomp, hgenU2, hgen1map]
    haveI : AlgebraicGeometry.IsIntegral B := hB
    have hfinV : IsFinite (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))) :=
      genericFibreFiniteOfEtaleChart V₂ B hB jB hjB U_V hUV aV sV haV hcoarseV
    have hgenmemΩ : genericPoint U_V ∈ (iU2 ≫ i1).opensRange := by
      have hmem : genericPoint U_V ∈ Set.range ⇑(iU2 ≫ i1) :=
        ⟨genericPoint U_V', hgenfinal⟩
      rwa [← Scheme.Hom.coe_opensRange] at hmem
    haveI : Nonempty (iU2 ≫ i1).opensRange.toScheme := ⟨⟨genericPoint U_V, hgenmemΩ⟩⟩
    have hintΩ : AlgebraicGeometry.IsIntegral (iU2 ≫ i1).opensRange.toScheme :=
      isIntegral_of_isOpenImmersion (iU2 ≫ i1).opensRange.ι
    have hposΩ := (genericRankOpenRestrict (K := B.functionField) B hB U_V hUV sV hdsV
      hfinV hposV (iU2 ≫ i1).opensRange hgenmemΩ hintΩ
      ((iU2 ≫ i1).opensRange.ι ≫ sV) rfl).2
    have hpos' := genericRankPosIsoPrecomp ((iU2 ≫ i1).opensRange.ι ≫ sV)
      (iU2 ≫ i1).isoOpensRange hposΩ
    have heq : (iU2 ≫ i1).isoOpensRange.hom ≫ ((iU2 ≫ i1).opensRange.ι ≫ sV) =
        (iU2 ≫ i1) ≫ sV := by
      rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
    rw [heq] at hpos'
    have hiUdom : IsDominant (iU2 ≫ i1) := by
      refine ⟨fun y => ?_⟩
      have hgenmem : (genericPoint U_V : U_V) ∈ closure (Set.range ⇑(iU2 ≫ i1)) :=
        subset_closure ⟨genericPoint U_V', hgenfinal⟩
      have hycl : y ∈ closure ({(genericPoint U_V : U_V)} : Set U_V) :=
        specializes_iff_mem_closure.mp
          ((genericPoint_spec U_V).specializes (Set.mem_univ y))
      exact closure_minimal (Set.singleton_subset_iff.mpr hgenmem) isClosed_closure hycl
    haveI : IsDominant (iU2 ≫ i1) := hiUdom
    haveI : IsDominant sV := hdsV
    have hdsV' : IsDominant ((iU2 ≫ i1) ≫ sV) := inferInstance
    exact ⟨U_W, U_V', h, (iU2 ≫ i1) ≫ sV, aW, aV', hWred, hintU', hUne, hdom, hfin, hdsV',
      haV', hcart, hcoarse'', hpos', hgen'⟩
  obtain ⟨U_W, U_V', h, sV', aW, aV', hWred, hintU', hUne, hdom, hfin, hdsV', haV', hcart,
    hcoarse', hpos', hgen'⟩ := hchart
  haveI : IsFinite h := hfin
  obtain ⟨x, hx⟩ : ∃ x : U_W, h.base x = genericPoint U_V' := by
    have hclosed : IsClosed (Set.range ⇑h) := by
      have hc := h.isClosedMap Set.univ isClosed_univ
      simpa using hc
    haveI := hdom
    have hdense : Dense (Set.range ⇑h) := h.denseRange
    have hrange : Set.range ⇑h = Set.univ := by
      rw [← hclosed.closure_eq, hdense.closure_eq]
    have hmem : genericPoint U_V' ∈ Set.range ⇑h := by
      rw [hrange]; trivial
    obtain ⟨x, hx⟩ := hmem
    exact ⟨x, hx⟩
  have hdim : j.1.dimension = V₂.dimension :=
    coarseChartDimensionEq j.1 V₂ r' h₂.2.2.1 U_W U_V' A B h sV' g
      hWred hintU' hUne hA hB hdom hdsV' hg hfin f jA jB hπf hjA hjB hjAdense
      hgcomm aW aV' haV' hcart hcoarse' hpos' hgen' x hx
  have hform := genericFiberDegree_mul_stabilizer_at_genericPoint j.1 V₂ r' h₂.1 h₂.2.2.1
    hdim d' h₂.2.2.2 ↥U_V.functionField rV hgenIs hne
  rw [hΦrV] at hform
  exact ⟨hdim, hform⟩

end HodgeAtoms.Stack
