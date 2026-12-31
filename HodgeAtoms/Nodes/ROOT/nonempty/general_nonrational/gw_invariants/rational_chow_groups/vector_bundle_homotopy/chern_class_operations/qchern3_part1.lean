module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_cap_generator_eq_of_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.open_immersion_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.projective_bundle_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Properties of the first Chern class cap operation `c₁(L) ∩ -` on separated finite-type
Deligne–Mumford stacks over a field `K`: (a) independence of the choice of `N ≥ 1`, nonzero
rational section `s` of `(L|_W)^{⊗N}`, and normalization on each integral closed substack `W`;
(b) vanishing on the rational-equivalence subspace `R_m(Y)_ℚ`, inducing a `ℚ`-linear endomorphism
`CH_m(Y)_ℚ → CH_{m-1}(Y)_ℚ`; (c) additivity in `L ⊗ M` and commutativity of `c₁(L) ∩` and
`c₁(M) ∩`; (d) the projection formula for proper morphisms `u : Y' → Y`; and (e) compatibility
with flat pullback along representable open immersions and projective bundle projections
`P(G) → Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1"]
theorem firstChernOperation_properties
    {K : Type u} [Field K] :
    let B := Spec (CommRingCat.of K)
    let Good (X : StackOver B) := IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X
    -- (b) Vanishing on R_m(Y)_ℚ, inducing c₁(L) ∩ - : CH_m(Y)_ℚ →ₗ[ℚ] CH_{m-1}(Y)_ℚ
    ∃ hvan : ∀ (Y : StackOver B) (hY : Good Y)
        (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
        [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
        (m : ℤ),
        rationalEquivalenceSubspace K Y hY m ≤
          LinearMap.ker (firstChernOperationDMStacks Y hY L m),
      ∀ (Y : StackOver B) (hY : Good Y)
        (L M : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
        [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
        [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) M]
        (m : ℤ),
        -- (a) Independence of N ≥ 1, nonzero rational section s of L^{⊗N}|_W, and normalization
        (∀ (W : IntegralClosedSubstack Y)
          (hWdim : W.dimension = WithBot.some (Int.toNat m : ℕ∞)) (hm : 0 ≤ m)
          (N : ℕ) (hN : 1 ≤ N),
          let hW := wholeIntegralClosedSubstack Y W
          let hWDM := hW.isDeligneMumford
          let LW := restrictLineBundleToSubstack
            (ClosedSubstack.inclusionOver Y W.W).left hY.1 hWDM L
          let LN_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N).1
          let LN : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
            (SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison W.W.toStack).inv).obj LN_pow
          ∀ (s : rationalSection W.W.toStack LN)
            (hs : s ≠ zeroRationalSection W.W.toStack LN)
            (a : normalizationDatum Y W),
            let hLNInv := isInvertible_restrictScalars_of_isIso
              (structureSheafComparison W.W.toStack).inv LN_pow
              (hM := isInvertible_nFoldSheafTensorPower
                (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N hN
                (hE := isInvertible_restrictLineBundleToSubstack Y hY.1 L W))
            let divCycle := firstChernNormalizedDivisor Y W hWDM LN hLNInv s hs a (m - 1)
            let pushed := cyclePushforward
              ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated,
                a.sourceWhole.isFiniteType⟩
              hY
              (show a.source.toOver ⟶ Y.toOver from a.nu ≫ ClosedSubstack.inclusionOver Y W.W)
              (normalization_pushforward_proper Y W a)
              (m - 1)
              divCycle
            ((N : ℚ)⁻¹) • (rationalChowQuotientComparison Y hY (m - 1)).exists.choose
                (Submodule.Quotient.mk pushed) =
              firstChernOperationDMStacks Y hY L m (Finsupp.single ⟨W, hWdim, hm⟩ 1)) ∧
        -- (c) Additivity in L ⊗ M and commutativity
        (let toCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
         let fromCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
         let LM := fromCommY.obj (TauCeti.SheafOfModules.tensorProduct
           (structureSheafCommRing Y.X.toSchPseudofunctor) (toCommY.obj L) (toCommY.obj M))
         haveI : TauCeti.SheafOfModules.IsInvertible
             (R := TauCeti.SheafOfModules.ringCatSheaf
               (structureSheafCommRing Y.X.toSchPseudofunctor))
             (toCommY.obj L) :=
           isInvertible_restrictScalars_of_isIso
             (structureSheafComparison Y.X).hom L (hM := hL)
         haveI : TauCeti.SheafOfModules.IsInvertible
             (R := TauCeti.SheafOfModules.ringCatSheaf
               (structureSheafCommRing Y.X.toSchPseudofunctor))
             (toCommY.obj M) :=
           isInvertible_restrictScalars_of_isIso
             (structureSheafComparison Y.X).hom M (hM := hM)
         haveI : TauCeti.SheafOfModules.IsInvertible
             (R := structureSheaf Y.X.toSchPseudofunctor) LM :=
           isInvertible_restrictScalars_of_isIso
             (structureSheafComparison Y.X).inv _
             (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
               (R := structureSheafCommRing Y.X.toSchPseudofunctor)
               (M := toCommY.obj L) (N := toCommY.obj M))
         firstChernChowOperation Y hY LM m = firstChernChowOperation Y hY L m + firstChernChowOperation Y hY M m ∧
         ∀ γ : rationalChowGroup Y.X m,
           firstChernChowOperation Y hY L (m - 1) (firstChernChowOperation Y hY M m γ) = firstChernChowOperation Y hY M (m - 1) (firstChernChowOperation Y hY L m γ)) ∧
        -- (d) Projection formula for proper morphisms u : Y' → Y
        (∀ (Y' : StackOver B) (hY' : Good Y')
          (u : StackOver.Hom Y' Y) (hu : IsProperMorphismDMStacks hY' hY u)
          (γ : rationalChowGroup Y'.X m),
          let uL := rationalSectionPullbackTarget u.left hY'.1 hY.1 L
          haveI : TauCeti.SheafOfModules.IsInvertible
              (R := structureSheaf Y'.X.toSchPseudofunctor) uL :=
            isInvertible_rationalSectionPullbackTarget u.left hY'.1 hY.1 L hL
          chowProperPushforward K (m - 1) hY' hY u hu (firstChernChowOperation Y' hY' uL m γ) =
            firstChernChowOperation Y hY L m (chowProperPushforward K m hY' hY u hu γ)) ∧
        -- (e) Flat pullback for open immersions and projective bundle projections
        ((∀ (Y' : StackOver B) (hY' : Good Y') (g : StackOver.Hom Y' Y),
          representableOpenImmersion Y.X.toSchPseudofunctor Y'.X.toSchPseudofunctor g.left →
          ∃ (hgFlat : IsFlatMorphismDMStacks g.left)
            (hgDim : IsPureRelativeDimensionDMStacks g.left 0),
            let gL := rationalSectionPullbackTarget g.left hY'.1 hY.1 L
            haveI : TauCeti.SheafOfModules.IsInvertible
                (R := structureSheaf Y'.X.toSchPseudofunctor) gL :=
              isInvertible_rationalSectionPullbackTarget g.left hY'.1 hY.1 L hL
            ∀ γ : rationalChowGroup Y.X m,
              cast (congrArg (rationalChowGroup Y'.X) (sub_add_eq_add_sub m 1 (0 : ℕ)))
                (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim (m - 1) (firstChernChowOperation Y hY L m γ)) =
              firstChernChowOperation Y' hY' gL (m + (0 : ℕ))
                (rationalChowFlatPullback hY' hY g hgFlat 0 hgDim m γ)) ∧
        (∀ {ρ : ℕ} (_hρ : 1 ≤ ρ)
          (G : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
          (hG : EtaleModuleHasRank G ρ),
          let P := (stackProjectiveBundleStack Y hY.1 G hG)
          let p := (stackProjectiveBundleProj Y hY.1 G hG)
          ∃ (hP : Good P)
            (hpFlat : IsFlatMorphismDMStacks p.left)
            (hpDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1)),
            let pL := rationalSectionPullbackTarget p.left hP.1 hY.1 L
            haveI : TauCeti.SheafOfModules.IsInvertible
                (R := structureSheaf P.X.toSchPseudofunctor) pL :=
              isInvertible_rationalSectionPullbackTarget p.left hP.1 hY.1 L hL
            ∀ γ : rationalChowGroup Y.X m,
              cast (congrArg (rationalChowGroup P.X)
                  (sub_add_eq_add_sub m 1 ((ρ - 1 : ℕ) : ℤ)))
                (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim (m - 1) (firstChernChowOperation Y hY L m γ)) =
              firstChernChowOperation P hP pL (m + ((ρ - 1 : ℕ) : ℤ))
                (rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim m γ))) := by
  refine ⟨by
    intro Y hY L hL m
    exact firstChernOperationDMStacks_vanishes_on_rational_equivalence Y hY L m, ?_⟩
  intro Y hY L M hL hM m
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro W hWdim hm N hN hW hWDM LW LN_pow LN s hs a hLNInv divCycle pushed
    have hInd := firstChernCapGenerator_eq_of_choice Y hY L W m N hN s hs a
    have hGen : firstChernOperationDMStacks Y hY L m (Finsupp.single ⟨W, hWdim, hm⟩ 1) =
        firstChernCapGenerator Y hY L W m := by
      unfold firstChernOperationDMStacks
      rw [Finsupp.linearCombination_single, one_smul]
    have hChoose : (rationalChowQuotientComparison Y hY (m - 1)).choose =
        (rationalChowQuotientComparison Y hY (m - 1)).exists.choose :=
      (rationalChowQuotientComparison Y hY (m - 1)).unique
        ((rationalChowQuotientComparison Y hY (m - 1)).choose_eq_iff.mp rfl)
        (rationalChowQuotientComparison Y hY (m - 1)).exists.choose_spec
    have hInd' : firstChernCapGenerator Y hY L W m =
        ((N : ℚ)⁻¹) • (rationalChowQuotientComparison Y hY (m - 1)).exists.choose
          (Submodule.Quotient.mk pushed) := by
      rw [← hChoose]
      exact hInd
    rw [hGen]
    exact hInd'.symm
  · exact firstChernChowOperation_tensor_additivity Y hY L M m
  · intro γ
    exact firstChernChowOperation_commutativity Y hY L M m γ
  · intro Y' hY' u hu γ
    exact firstChernChowOperation_proper_pushforward Y hY L m Y' hY' u hu γ
  · intro Y' hY' g hOpen
    exact firstChernChowOperation_openImmersionPullback Y hY L m Y' hY' g hOpen
  · intro ρ hρ G hG
    exact firstChernChowOperation_projectiveBundlePullback Y hY L m hρ G hG

end HodgeAtoms.Stack
