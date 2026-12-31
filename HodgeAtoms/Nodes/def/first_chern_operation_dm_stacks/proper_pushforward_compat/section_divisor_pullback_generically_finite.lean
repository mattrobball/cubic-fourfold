module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_package
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.lift_q
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_generically_finite.coeff_q

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Generically finite cycle-level projection formula for section divisors: if `p : X ⟶ Y` is
proper, `W` is an integral closed substack of `X` of dimension `m ≥ 0` whose reduced image `V` in
`Y` via a proper dominant morphism `factor : W ⟶ V` of coarse degree `d` also has dimension `m`,
then for any invertible sheaf `F` on `V`, any nonzero rational section `s` of `F`, and any
normalizations `aW` of `W` and `aV` of `V`, pushing forward the degree-`(m - 1)` normalized section
divisor of `factor^* s` along `p ∘ i_W ∘ aW.nu` equals `(d · e(V) / e(W))` times the pushforward
of the degree-`(m - 1)` normalized section divisor of `s` along `i_V ∘ aV.nu`. -/
@[blueprint "section_divisor_pullback_generically_finite"]
theorem sectionDivisor_pullback_generically_finite
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (m : ℤ)
    (W : IntegralClosedSubstack X)
    (hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞)) (hm : 0 ≤ m)
    (V : IntegralClosedSubstack Y)
    (hVdim : V.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hfactor : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties X W)
      (closedSubstack_inherits_stack_properties Y V) factor)
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (d : ℕ) (hCoarse : HasCoarseDegree W V factor d)
    (F : SheafOfModules.{u + 1} (structureSheaf V.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf V.W.toStack.toSchPseudofunctor) F)
    (hWDM : IsDeligneMumford W.W.toStack)
    (hVDM : IsDeligneMumford V.W.toStack)
    (φ : StackInGroupoids.Hom W.W.toStack V.W.toStack)
    (hφ : φ = factor.left)
    (fPts : dmFiniteTypeProperStacks.points W.W.toStack →
      dmFiniteTypeProperStacks.points V.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points V.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (fPts ⁻¹' A))
    (s : rationalSection V.W.toStack F)
    (hs : s ≠ zeroRationalSection V.W.toStack F)
    (hsPull : rationalSectionPullback φ hWDM hVDM F fPts hfPts hfPtsEq hPullDense s ≠
      zeroRationalSection W.W.toStack _)
    (aW : normalizationDatum X W)
    (aV : normalizationDatum Y V) :
    cyclePushforward hX hY p hp (m - 1)
      (cyclePushforward
        ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated, aW.sourceWhole.isFiniteType⟩
        hX
        (show aW.source.toOver ⟶ X.toOver from aW.nu ≫ ClosedSubstack.inclusionOver X W.W)
        (normalization_pushforward_proper X W aW)
        (m - 1)
        (firstChernNormalizedDivisor X W hWDM _
          (isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF)
          _ hsPull aW (m - 1))) =
      ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) / (genericStabilizerOrder X W : ℚ)) •
        cyclePushforward
          ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated, aV.sourceWhole.isFiniteType⟩
          hY
          (show aV.source.toOver ⟶ Y.toOver from aV.nu ≫ ClosedSubstack.inclusionOver Y V.W)
          (normalization_pushforward_proper Y V aV)
          (m - 1)
          (firstChernNormalizedDivisor Y V hVDM F hF s hs aV (m - 1)) := by
  rcases (by omega : m = 0 ∨ 1 ≤ m) with hm0 | hm1
  · subst hm0
    apply Finsupp.ext
    rintro ⟨T, -, hT⟩
    exact absurd hT (by norm_num)
  · -- Lift `aW.nu ≫ factor` to a proper morphism `q : W̃ ⟶ Ṽ` of normalizations.
    have hlift : ∃ q : StackOver.Hom aW.source aV.source,
        IsProperMorphismDMStacks
          ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
            aW.sourceWhole.isFiniteType⟩
          ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
            aV.sourceWhole.isFiniteType⟩ q ∧
        Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
              W.W.toStack.toSchPseudofunctor from aW.nu.left) ≫
              (show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
                factor.left)) ≅
            ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
                q.left) ≫
              (show aV.source.X.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
                aV.nu.left))) :=
      sectionDivisor_pullback_generically_finite_lift_q
        hX hY p hp m W hWdim hm V hVdim factor hfactor hcomm hdense d hCoarse aW aV
    obtain ⟨q, hqprop, ⟨η⟩⟩ := hlift
    obtain ⟨θ⟩ := hcomm
    -- The two composite morphisms `W̃ ⟶ Y` agree up to 2-isomorphism.
    have hiso : Nonempty (((show aW.source.X.toSchPseudofunctor ⟶
            X.X.toSchPseudofunctor from
            (show aW.source.toOver ⟶ X.toOver from
              aW.nu ≫ ClosedSubstack.inclusionOver X W.W).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)) ≅
        ((show aW.source.X.toSchPseudofunctor ⟶ aV.source.X.toSchPseudofunctor from
            q.left) ≫
          (show aV.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (show aV.source.toOver ⟶ Y.toOver from
              aV.nu ≫ ClosedSubstack.inclusionOver Y V.W).left))) :=
      ⟨(α_ _ _ _) ≪≫ Bicategory.whiskerLeftIso _ θ.symm ≪≫ (α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso η _ ≪≫ (α_ _ _ _)⟩
    have hcomp := cyclePushforward_comp_eq_of_iso
      ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
        aW.sourceWhole.isFiniteType⟩ hX
      ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
        aV.sourceWhole.isFiniteType⟩ hY
      (show aW.source.toOver ⟶ X.toOver from
        aW.nu ≫ ClosedSubstack.inclusionOver X W.W) p q
      (show aV.source.toOver ⟶ Y.toOver from
        aV.nu ≫ ClosedSubstack.inclusionOver Y V.W)
      (normalization_pushforward_proper X W aW) hp hqprop
      (normalization_pushforward_proper Y V aV) hiso (m - 1)
    have h := LinearMap.congr_fun hcomp (firstChernNormalizedDivisor X W hWDM _
      (isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF)
      _ hsPull aW (m - 1))
    simp only [LinearMap.comp_apply] at h
    -- The coefficient identity along `q`.
    have hcoeff : cyclePushforward
          ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
            aW.sourceWhole.isFiniteType⟩
          ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
            aV.sourceWhole.isFiniteType⟩ q hqprop (m - 1)
          (firstChernNormalizedDivisor X W hWDM _
            (isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF)
            _ hsPull aW (m - 1)) =
        ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
            (genericStabilizerOrder X W : ℚ)) •
          (firstChernNormalizedDivisor Y V hVDM F hF s hs aV (m - 1)) :=
      sectionDivisor_pullback_generically_finite_coeff_q
        m W hWdim hm V hVdim factor d hCoarse F hF hWDM hVDM φ hφ fPts hfPts hfPtsEq
        hPullDense s hs hsPull aW aV q hqprop ⟨η⟩
    calc cyclePushforward hX hY p hp (m - 1)
          (cyclePushforward
            ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
              aW.sourceWhole.isFiniteType⟩
            hX
            (show aW.source.toOver ⟶ X.toOver from
              aW.nu ≫ ClosedSubstack.inclusionOver X W.W)
            (normalization_pushforward_proper X W aW)
            (m - 1)
            (firstChernNormalizedDivisor X W hWDM _
              (isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF)
              _ hsPull aW (m - 1))) =
        cyclePushforward
          ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
            aV.sourceWhole.isFiniteType⟩
          hY
          (show aV.source.toOver ⟶ Y.toOver from
            aV.nu ≫ ClosedSubstack.inclusionOver Y V.W)
          (normalization_pushforward_proper Y V aV)
          (m - 1)
          (cyclePushforward
            ⟨aW.sourceWhole.isDeligneMumford, aW.sourceWhole.isSeparated,
              aW.sourceWhole.isFiniteType⟩
            ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
              aV.sourceWhole.isFiniteType⟩ q hqprop (m - 1)
            (firstChernNormalizedDivisor X W hWDM _
              (isInvertible_rationalSectionPullbackTarget φ hWDM hVDM F hF)
              _ hsPull aW (m - 1))) := h
      _ = ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
            (genericStabilizerOrder X W : ℚ)) •
          cyclePushforward
            ⟨aV.sourceWhole.isDeligneMumford, aV.sourceWhole.isSeparated,
              aV.sourceWhole.isFiniteType⟩
            hY
            (show aV.source.toOver ⟶ Y.toOver from
              aV.nu ≫ ClosedSubstack.inclusionOver Y V.W)
            (normalization_pushforward_proper Y V aV)
            (m - 1)
            (firstChernNormalizedDivisor Y V hVDM F hF s hs aV (m - 1)) := by
        rw [hcoeff, map_smul]

end HodgeAtoms.Stack
