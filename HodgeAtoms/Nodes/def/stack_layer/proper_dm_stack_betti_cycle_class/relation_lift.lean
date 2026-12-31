module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.projective_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.integral_dm_stack_finite_normal_scheme_cover
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_cover_topologicalKrullDim_eq
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_normal_scheme_cover_pullback_principal_divisor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.principal_divisor_pow_smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_proper_of_stack_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.chow_scheme_cover_single.scheme_whole_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.toOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness
import Mathlib.RingTheory.Norm.Defs

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" U ")" => (⟨schemeStack (Over.left U), schemeStackMap (Over.hom U)⟩ : StackOver S)
set_option quotPrecheck false in
local notation3 "PointCycle(" U ", " d ", " x ", " β ")" =>
  (∃ hx : x ∈ Chow.pointsOfDimension (Over.left U) ((d : ℕ) : ℤ),
    LinearMap.lTensor ℚ (exists_addEquiv_cyclesOfDimension_schemeStack (Over.left U)
          ((d : ℕ) : ℤ)).choose.toAddMonoidHom.toIntLinearMap
        ((rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) ((d : ℕ) : ℤ)).choose β) =
      (1 : ℚ) ⊗ₜ[ℤ] ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)

variable {G : StackOver S}

/-- Every rational equivalence relation on a proper DM stack is a rational combination of
pushforwards of rational equivalence relations on projective varieties. -/
theorem rationalEquivalence_le_span_scheme_pushforwards (hG : IsSeparatedDMFiniteType G)
    (hproper : dmFiniteTypeProperStacks.IsProperStack G) (d : ℕ) :
    rationalEquivalenceSubspace ℂ G hG (d : ℤ) ≤
      Submodule.span ℚ {z | ∃ (U : Over S) (_ : AlgebraicGeometry.IsIntegral U.left)
        (_ : IsProjective U.hom) (h : StackOver.Hom Rep(U) G)
        (hp : IsProperMorphismDMStacks (schemeStackOver_dm_ft U) hG h)
        (β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
          (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ)),
        β ∈ rationalEquivalenceSubspace ℂ Rep(U) (schemeStackOver_dm_ft U) (d : ℤ) ∧
          z = cyclePushforward (schemeStackOver_dm_ft U) hG h hp (d : ℤ) β} := by
  have hd : (0 : ℤ) ≤ (d : ℤ) := by exact_mod_cast Nat.zero_le d
  have hd1 : (0 : ℤ) ≤ (d : ℤ) + 1 := by omega
  conv_lhs => rw [rationalEquivalenceSubspace_eq ℂ G hG (d : ℤ)]
  refine Submodule.span_le.mpr fun z hz => ?_
  obtain ⟨W, hW, ν, f, rfl⟩ := hz
  let hνsrc : IsSeparatedDMFiniteType ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
  let hνhom : StackOver.Hom ν.source G :=
    show ν.source.toOver ⟶ G.toOver from
      ν.nu ≫ ClosedSubstack.inclusionOver G W.W
  have hνproper : IsProperMorphismDMStacks hνsrc hG hνhom :=
    normalization_pushforward_proper G W ν
  let divf : rationalCycleGroupDMStack ν.source hνsrc.1 hνsrc.2.1 hνsrc.2.2 (d : ℤ) :=
    IntegralSubstack.principalDivisor ℂ G (d : ℤ) W hW ν f
  let z0 : rationalCycleGroupDMStack G hG.1 hG.2.1 hG.2.2 (d : ℤ) :=
    cyclePushforward hνsrc hG hνhom hνproper (d : ℤ) divf
  change z0 ∈ Submodule.span ℚ
      {z : rationalCycleGroupDMStack G hG.1 hG.2.1 hG.2.2 (d : ℤ) |
        ∃ (U : Over S) (_ : AlgebraicGeometry.IsIntegral U.left) (_ : IsProjective U.hom)
          (h : StackOver.Hom Rep(U) G)
          (hp : IsProperMorphismDMStacks (schemeStackOver_dm_ft U) hG h)
          (β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
            (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ)),
          β ∈ rationalEquivalenceSubspace ℂ Rep(U) (schemeStackOver_dm_ft U) (d : ℤ) ∧
            z = cyclePushforward (schemeStackOver_dm_ft U) hG h hp (d : ℤ) β}
  obtain ⟨Z, p, hZint, hZnorm, hpCover⟩ :=
    integralDMStack_exists_finiteNormalSchemeCover ν.source ν.sourceWhole ν.source_is_whole
  haveI : IsIntegral Z.left := hZint
  haveI : IsNormalScheme Z.left := hZnorm
  have hdimZ := finiteCover_topologicalKrullDim_eq G (d : ℤ) hd W hW ν Z p hpCover
  have hcast : ((d : ℤ) + 1).toNat = d + 1 := by
    have e : ((d : ℤ) + 1) = ((d + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, Int.toNat_natCast]
  have hZdim : topologicalKrullDim Z.left = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ite_eq_left hd1] at hdimZ
    rwa [hcast] at hdimZ
  obtain ⟨hZ, hp, ZW, hZWtop, hZW_dim, νZ, g, q, hq, heq⟩ :=
    finiteNormalSchemeCover_exists_pullback_principalDivisor G (d : ℤ) hd W hW ν Z p hpCover f
  letI : Z.left.Over S := CategoryTheory.OverClass.fromOver Z
  let XZ : StackOver S :=
    StackOver.ofAlgSpace (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map Z.hom))
  let hZgood : IsSeparatedDMFiniteType XZ := hZ
  have hZstack : (StackOver.ofAlgSpace (Over.mk
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Z.left ↘ S)))) = XZ := rfl
  have hZstack2 : (StackOver.ofAlgSpace (Over.mk
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
        (Z.left ↘ Spec (.of ℂ))))) = XZ := rfl
  let XZ2 : StackOver S :=
    StackOver.ofAlgSpace (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
      (Z.left ↘ Spec (.of ℂ))))
  -- The scheme `Z` is proper over `Spec ℂ` (through properness of its stack).
  let TSpecStack : StackOver S :=
    StackOver.ofAlgSpace (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (S ↘ S)))
  have hSS : (S ↘ S) = 𝟙 S := by
    rw [AlgebraicGeometry.specOverSpec_over]
    simp [Algebra.algebraMap_self, AlgebraicGeometry.Spec.map_id]
  have hTspec : IsSeparatedDMFiniteType TSpecStack := by
    have hmap : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (S ↘ S) =
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (𝟙 S) := by rw [hSS]
    haveI : IsSeparated (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (IsSeparated (𝟙 S))
    haveI : LocallyOfFiniteType (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    haveI : QuasiCompact (Over.mk (𝟙 S)).hom :=
      inferInstanceAs (QuasiCompact (𝟙 S))
    change IsDeligneMumford TSpecStack.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack TSpecStack ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack TSpecStack
    simp only [TSpecStack, hmap]
    simpa [IsSeparatedDMFiniteType, StackOver.ofAlgSpace,
      HodgeAtoms.Stack.ofAlgSpace, TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme,
      schemeStack, schemeStackMap]
      using (schemeStackOver_dm_ft (Over.mk (𝟙 S)))
  have hTSbase : TSpecStack.toBase = 𝟙 TSpecStack.X := by
    change HodgeAtoms.schemeStackMap (S ↘ S) =
      Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    rw [hSS]
    exact schemeStackMap_id_eq
  have hGbase : StackOver.Hom G TSpecStack :=
    StackOver.Hom.mk' G.toBase (fun T x => by
      change pt (yoneda.obj S)
        ((TSpecStack.toBase.app (.mk (op T))).toFunctor.obj
          ((G.toBase.app (.mk (op T))).toFunctor.obj x)) =
        pt (yoneda.obj S) ((G.toBase.app (.mk (op T))).toFunctor.obj x)
      rw [hTSbase]
      rfl)
  have hGbaseProper : IsProperMorphismDMStacks hG hTspec hGbase :=
    properDMStack_hom_isProper hG hTspec hproper hGbase
  have hpνcomp : IsProperMorphismDMStacks hZgood hG
      (show XZ.toOver ⟶ G.toOver from p ≫ hνhom) :=
    dmStackProperComposition hZgood hνsrc hG p hνhom hp hνproper
  have hDproper : IsProperMorphismDMStacks hZgood hTspec
      (show XZ.toOver ⟶ TSpecStack.toOver from (p ≫ hνhom) ≫ hGbase) :=
    dmStackProperComposition hZgood hG hTspec
      (show XZ.toOver ⟶ G.toOver from p ≫ hνhom) hGbase hpνcomp hGbaseProper
  have hZprop : IsProper Z.hom := by
    let fStack : StackOver.Hom XZ TSpecStack :=
      show XZ.toOver ⟶ TSpecStack.toOver from (p ≫ hνhom) ≫ hGbase
    have hf_eq : fStack.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map Z.hom) := by
      have hw := Over.w fStack
      change fStack.left ≫ TSpecStack.toBase = XZ.toBase at hw
      have hleft : fStack.left = XZ.toBase := by
        have h1 : fStack.left = fStack.left ≫ (𝟙 TSpecStack.X) :=
          (Category.comp_id fStack.left).symm
        have h2 : fStack.left ≫ 𝟙 TSpecStack.X = fStack.left ≫ TSpecStack.toBase := by
          rw [hTSbase]
          rfl
        have h3 : fStack.left ≫ TSpecStack.toBase = XZ.toBase := hw
        exact h1.trans (h2.trans h3)
      simpa [XZ, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme, HodgeAtoms.Stack.ofPresheafHom]
        using hleft
    exact @schemeProper_of_stackProper S Z.left (Spec (CommRingCat.of ℂ))
      inferInstance inferInstance Z.hom hZgood hTspec fStack hf_eq hDproper
  haveI : IsProper Z.hom := hZprop
  obtain ⟨U, gU, hUint, hUnorm, hUproj, hgproper, hgdom, hgover, hUdim⟩ :=
    exists_smoothProjective_cover_of_proper_scheme Z d hZdim
  letI : U.left.Over S := CategoryTheory.OverClass.fromOver U
  haveI : IsIntegral U.left := hUint
  haveI : IsNormalScheme U.left := hUnorm
  haveI : IsProjective U.hom := hUproj
  haveI : IsProper U.hom := inferInstance
  haveI : IsSeparated U.hom := inferInstance
  haveI : LocallyOfFiniteType U.hom := inferInstance
  haveI : QuasiCompact U.hom := inferInstance
  haveI : IsSeparated Z.hom := inferInstance
  haveI : LocallyOfFiniteType Z.hom := inferInstance
  haveI : QuasiCompact Z.hom := inferInstance
  haveI hZsep' : IsSeparated (Z.left ↘ S) := by
    change IsSeparated Z.hom
    infer_instance
  haveI hZlft' : LocallyOfFiniteType (Z.left ↘ S) := by
    change LocallyOfFiniteType Z.hom
    infer_instance
  haveI hZqc' : QuasiCompact (Z.left ↘ S) := by
    change QuasiCompact Z.hom
    infer_instance
  haveI : IsProper gU := hgproper
  haveI : IsDominant gU := hgdom
  haveI : gU.IsOver S := ⟨hgover⟩
  let XU : StackOver S :=
    StackOver.ofAlgSpace (Over.mk (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map U.hom))
  have hUstack2 : (StackOver.ofAlgSpace (Over.mk
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map
        (U.left ↘ Spec (.of ℂ))))) = XU := rfl
  have hUgood : IsSeparatedDMFiniteType XU := by
    simpa [XU, IsSeparatedDMFiniteType, StackOver.ofAlgSpace,
      HodgeAtoms.Stack.ofAlgSpace, TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme, schemeStack, schemeStackMap]
      using (schemeStackOver_dm_ft U)
  have hUsep : IsSeparated (U.left ↘ S) := by
    change IsSeparated U.hom
    infer_instance
  have hUlft : LocallyOfFiniteType (U.left ↘ S) := by
    change LocallyOfFiniteType U.hom
    infer_instance
  have hUqc : QuasiCompact (U.left ↘ S) := by
    change QuasiCompact U.hom
    infer_instance
  obtain ⟨USW, hUSWtop, hUSWdimScheme⟩ :=
    chowSchemeCover_single_schemeWholeSubstack (B := S) U.left hUsep hUlft hUqc
  have hUSWdim : USW.dimension =
      if 0 ≤ (d : ℤ) + 1 then (((d : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥ := by
    rw [ite_eq_left hd1, hcast]
    rw [hUSWdimScheme, hUdim]
  obtain ⟨νU⟩ := IntegralSubstack.dmStackNormalization_exists ℂ XU USW
  let gStack : StackOver.Hom XU XZ :=
    Over.homMk (HodgeAtoms.schemeStackMap gU) (by
      show (HodgeAtoms.schemeStackMap gU).vcomp (HodgeAtoms.schemeStackMap Z.hom) =
        HodgeAtoms.schemeStackMap U.hom
      rw [← schemeStackMap_comp_eq gU Z.hom, hgover])
  have hgStack_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map gU) := rfl
  have hUproperStack : dmFiniteTypeProperStacks.IsProperStack XU := by
    simpa [XU, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace, TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme,
      schemeStack, schemeStackMap] using (schemeStackOver_isProper U)
  have hgStackProper : IsProperMorphismDMStacks hUgood hZgood gStack :=
    properDMStack_hom_isProper hUgood hZgood hUproperStack gStack
  have hUdimIf : topologicalKrullDim U.left =
      if 0 ≤ (d : ℤ) + 1 then (((d : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥ := by
    rw [ite_eq_left hd1, hcast, hUdim]
  have hZdimIf : topologicalKrullDim Z.left =
      if 0 ≤ (d : ℤ) + 1 then (((d : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥ := by
    rw [ite_eq_left hd1, hcast, hZdim]
  obtain ⟨sU, sZ, hnorm⟩ :=
    schemeStack_pushforward_principalDivisor_norm (K := ℂ) (k := (d : ℤ)) hd
      U.left Z.left hUdimIf hZdimIf gU hUgood hZgood
      USW hUSWtop hUSWdim νU ZW hZWtop hZW_dim νZ
      gStack hgStack_eq hgStackProper
  letI : Algebra Z.left.functionField U.left.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap gU).hom.toAlgebra
  haveI : Module.Free Z.left.functionField U.left.functionField :=
    Module.Free.of_divisionRing _ _
  haveI hfinExt : Module.Finite Z.left.functionField U.left.functionField := by
    change gU.functionFieldMap.hom.Finite
    exact gU.finite_functionFieldMap_of_topologicalKrullDim_eq (k := ℂ)
      (hUdim.trans hZdim.symm)
  let n : ℕ := Module.finrank Z.left.functionField U.left.functionField
  have hnpos : 0 < n := by
    exact (Module.finrank_pos_iff_of_free Z.left.functionField U.left.functionField).mpr inferInstance
  let gZ : (substackFunctionField XZ2 ZW)ˣ := by
    change (substackFunctionField XZ ZW)ˣ
    exact g
  let v : Z.left.functionFieldˣ := Units.map sZ.toMonoidHom gZ
  let u : U.left.functionFieldˣ :=
    Units.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap gU).hom.toMonoidHom v
  let r : (substackFunctionField XU USW)ˣ :=
    Units.map sU.symm.toMonoidHom u
  have hnormu :
      (Algebra.norm Z.left.functionField : U.left.functionField →* Z.left.functionField)
          (sU (r : substackFunctionField XU USW)) =
        (sZ (gZ : substackFunctionField XZ2 ZW)) ^ n := by
    have hrval : sU (r : substackFunctionField XU USW) =
        algebraMap Z.left.functionField U.left.functionField
          (sZ (gZ : substackFunctionField XZ2 ZW)) := by
      change sU (sU.symm (u : U.left.functionField)) =
        algebraMap Z.left.functionField U.left.functionField
          (sZ (gZ : substackFunctionField XZ2 ZW))
      rw [sU.apply_symm_apply]
      rfl
    rw [hrval]
    exact Algebra.norm_algebraMap (sZ (gZ : substackFunctionField XZ2 ZW))
  have hUnitEq :
      Units.map sZ.symm.toMonoidHom
        (Units.map (Algebra.norm Z.left.functionField :
            U.left.functionField →* Z.left.functionField)
          (Units.map sU.toMonoidHom r)) = gZ ^ n := by
    apply Units.ext
    apply sZ.injective
    change sZ (sZ.symm ((Algebra.norm Z.left.functionField :
        U.left.functionField →* Z.left.functionField)
      ((Units.map sU.toMonoidHom r :
        U.left.functionFieldˣ) : U.left.functionField))) =
      sZ ((gZ : substackFunctionField XZ2 ZW) ^ n)
    rw [sZ.apply_symm_apply]
    change (Algebra.norm Z.left.functionField : U.left.functionField →* Z.left.functionField)
        (sU (r : substackFunctionField XU USW)) =
      sZ ((gZ : substackFunctionField XZ2 ZW) ^ n)
    rw [hnormu, map_pow]
  let divZ : rationalCycleGroupDMStack νZ.source νZ.sourceWhole.isDeligneMumford
      νZ.sourceWhole.isSeparated νZ.sourceWhole.isFiniteType (d : ℤ) :=
    IntegralSubstack.principalDivisor ℂ XZ (d : ℤ) ZW hZW_dim νZ g
  let innerZ : rationalCycleGroupDMStack XZ hZgood.1 hZgood.2.1 hZgood.2.2 (d : ℤ) :=
    cyclePushforward
      ⟨νZ.sourceWhole.isDeligneMumford, νZ.sourceWhole.isSeparated,
        νZ.sourceWhole.isFiniteType⟩
      hZgood
      (show νZ.source.toOver ⟶ XZ.toOver from
        νZ.nu ≫ ClosedSubstack.inclusionOver XZ ZW.W)
      (normalization_pushforward_proper XZ ZW νZ) (d : ℤ) divZ
  let divU : rationalCycleGroupDMStack νU.source νU.sourceWhole.isDeligneMumford
      νU.sourceWhole.isSeparated νU.sourceWhole.isFiniteType (d : ℤ) :=
    IntegralSubstack.principalDivisor ℂ XU (d : ℤ) USW hUSWdim νU r
  let βU : rationalCycleGroupDMStack XU hUgood.1 hUgood.2.1 hUgood.2.2 (d : ℤ) :=
    cyclePushforward
      ⟨νU.sourceWhole.isDeligneMumford, νU.sourceWhole.isSeparated,
        νU.sourceWhole.isFiniteType⟩
      hUgood
      (show νU.source.toOver ⟶ XU.toOver from
        νU.nu ≫ ClosedSubstack.inclusionOver XU USW.W)
      (normalization_pushforward_proper XU USW νU) (d : ℤ) divU
  have hpow := principalDivisor_pow_smul XZ2 (d : ℤ) ZW hZW_dim νZ gZ n
  have hnorm_eq' : cyclePushforward hUgood hZgood gStack hgStackProper (d : ℤ) βU =
      (n : ℚ) • innerZ := by
    have h := hnorm r
    rw [hUnitEq, hpow, map_smul] at h
    exact h
  have hβUmem : βU ∈ rationalEquivalenceSubspace ℂ XU hUgood (d : ℤ) := by
    rw [rationalEquivalenceSubspace_eq]
    exact Submodule.subset_span ⟨USW, hUSWdim, νU, r, rfl⟩
  let hFinal : StackOver.Hom XU G :=
    show XU.toOver ⟶ G.toOver from gStack ≫
      (show XZ.toOver ⟶ G.toOver from p ≫ hνhom)
  have hpFinal : IsProperMorphismDMStacks hUgood hG hFinal :=
    properDMStack_hom_isProper hUgood hG hUproperStack hFinal
  let Wcycle : rationalCycleGroupDMStack G hG.1 hG.2.1 hG.2.2 (d : ℤ) :=
    cyclePushforward hUgood hG hFinal hpFinal (d : ℤ) βU
  have hWcycle_eq : Wcycle = (n : ℚ) • ((q : ℚ) • z0) := by
    have hfun_UXZ := (properCyclePushforwardFunctoriality XU hUgood (d : ℤ)).2
      XZ G hZgood hG gStack (show XZ.toOver ⟶ G.toOver from p ≫ hνhom)
      hgStackProper hpνcomp hpFinal
    have hfun_UXZ_β := LinearMap.congr_fun hfun_UXZ βU
    have hfun_XZG := (properCyclePushforwardFunctoriality XZ hZgood (d : ℤ)).2
      ν.source G hνsrc hG p hνhom hp hνproper hpνcomp
    calc
      Wcycle = cyclePushforward hZgood hG (show XZ.toOver ⟶ G.toOver from p ≫ hνhom)
          hpνcomp (d : ℤ)
          (cyclePushforward hUgood hZgood gStack hgStackProper (d : ℤ) βU) := hfun_UXZ_β
      _ = cyclePushforward hZgood hG (show XZ.toOver ⟶ G.toOver from p ≫ hνhom)
          hpνcomp (d : ℤ) ((n : ℚ) • innerZ) := by rw [hnorm_eq']
      _ = (n : ℚ) • cyclePushforward hZgood hG (show XZ.toOver ⟶ G.toOver from p ≫ hνhom)
          hpνcomp (d : ℤ) innerZ := by rw [map_smul]
      _ = (n : ℚ) • cyclePushforward hνsrc hG hνhom hνproper (d : ℤ)
          (cyclePushforward hZgood hνsrc p hp (d : ℤ) innerZ) := by
            rw [LinearMap.congr_fun hfun_XZG innerZ]
            rfl
      _ = (n : ℚ) • cyclePushforward hνsrc hG hνhom hνproper (d : ℤ)
          ((q : ℚ) • divf) := by rw [heq]
      _ = (n : ℚ) • ((q : ℚ) • z0) := by
            rw [map_smul]
  have hWcycle_mem : Wcycle ∈ Submodule.span ℚ
      {z : rationalCycleGroupDMStack G hG.1 hG.2.1 hG.2.2 (d : ℤ) |
        ∃ (U : Over S) (_ : AlgebraicGeometry.IsIntegral U.left) (_ : IsProjective U.hom)
          (h : StackOver.Hom Rep(U) G)
          (hp : IsProperMorphismDMStacks (schemeStackOver_dm_ft U) hG h)
          (β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
            (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ)),
          β ∈ rationalEquivalenceSubspace ℂ Rep(U) (schemeStackOver_dm_ft U) (d : ℤ) ∧
            z = cyclePushforward (schemeStackOver_dm_ft U) hG h hp (d : ℤ) β} :=
    Submodule.subset_span ⟨U, hUint, hUproj, hFinal, hpFinal, βU, hβUmem, rfl⟩
  have hnq_ne : ((n : ℚ) * (q : ℚ)) ≠ 0 := by
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hnpos)) (ne_of_gt hq)
  have hz0_eq : z0 = (((n : ℚ) * (q : ℚ))⁻¹) • Wcycle := by
    have hW' : Wcycle = ((n : ℚ) * (q : ℚ)) • z0 := by
      rw [hWcycle_eq, mul_smul]
    calc
      z0 = (1 : ℚ) • z0 := by rw [one_smul]
      _ = (((n : ℚ) * (q : ℚ))⁻¹ * ((n : ℚ) * (q : ℚ))) • z0 := by
            rw [inv_mul_cancel₀ hnq_ne]
      _ = ((n : ℚ) * (q : ℚ))⁻¹ • (((n : ℚ) * (q : ℚ)) • z0) := by
            rw [smul_smul]
      _ = ((n : ℚ) * (q : ℚ))⁻¹ • Wcycle := by rw [← hW']
  rw [hz0_eq]
  exact Submodule.smul_mem _ _ hWcycle_mem


end HodgeAtoms.Stack
