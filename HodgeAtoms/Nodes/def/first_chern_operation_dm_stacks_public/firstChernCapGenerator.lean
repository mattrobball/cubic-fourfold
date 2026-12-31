module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_n_fold_tensor_power
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_exists
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.restrictLineBundleToSubstack.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u







/-- The degree-`(m - 1)` component in `CH_{m-1}(Y)_ℚ` of the chosen section-divisor construction
on an integral closed substack `W` of `Y`: use a chosen `(N, s)` from
`exists_tensorPower_nonzero_rationalSection`, a chosen normalization `ν : W̃ ⟶ W`, the degree-
`(m - 1)` section divisor `div(ν^* s)` (`firstChernNormalizedDivisor`), proper pushforward along
`i_W ∘ ν`, the rational Chow quotient comparison, and scalar multiplication by `N⁻¹`. By
`firstChernCapGenerator_eq_of_choice` (`first_chern_cap_generator_eq_of_choice`), this class in
`CH_{m-1}(Y)_ℚ` is independent of the choice of `N`, `s`, and `ν` for every integer `m`. When
`dim W = m`, this is the generator value `c₁(L) ∩ [W]`; for other `m`, it is only the indicated
degree component (which vanishes), not the value on the generator `[W]`. -/
def firstChernCapGenerator
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (W : IntegralClosedSubstack Y) (m : ℤ) :
    rationalChowGroup Y.X (m - 1) :=
  let hW := wholeIntegralClosedSubstack Y W
  have hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (W.W.toStackOver Y).X.toSchPseudofunctor.obj T), hW.W.objects.prop T x :=
    fun T x => by
      change (ClosedSubstack.top W.W.toStack).objects.prop T x
      rw [ClosedSubstack.top_objects_prop]
      trivial
  have hWDM : IsDeligneMumford W.W.toStack := hW.isDeligneMumford
  let LW := restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hY.1 hWDM L
  have hLWInv := isInvertible_restrictLineBundleToSubstack Y hY.1 L W
  have hSec := @exists_tensorPower_nonzero_rationalSection _ (W.W.toStackOver Y) hW hall LW hLWInv
  let N : ℕ := Classical.choose hSec
  have hN : 1 ≤ N := Classical.choose (Classical.choose_spec hSec)
  let LN_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
    (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N).1
  let LN : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison W.W.toStack).inv).obj
      LN_pow
  have hSec' : ∃ s : rationalSection W.W.toStack LN, s ≠ zeroRationalSection W.W.toStack LN :=
    (congrArg
      (fun f =>
        let M := (SheafOfModules.restrictScalars.{u + 1} f).obj LN_pow
        ∃ s : rationalSection W.W.toStack M, s ≠ zeroRationalSection W.W.toStack M)
      (structureSheaf_to_ringCatSheaf_isIso W.W.toStack hWDM).2).mp
      (Classical.choose_spec (Classical.choose_spec hSec))
  let s : rationalSection W.W.toStack LN := Classical.choose hSec'
  have hs : s ≠ zeroRationalSection W.W.toStack LN := Classical.choose_spec hSec'
  have hPowInv := isInvertible_nFoldSheafTensorPower
    (structureSheafCommRing W.W.toStack.toSchPseudofunctor) LW N hN (hE := hLWInv)
  have hLNInv := isInvertible_restrictScalars_of_isIso
    (structureSheafComparison W.W.toStack).inv LN_pow (hM := hPowInv)
  let a : normalizationDatum Y W := Classical.choice (private_decl% (dmStackNormalization_exists K Y W))
  let divCycle := firstChernNormalizedDivisor Y W hWDM LN hLNInv s hs a (m - 1)
  let pushed := cyclePushforward
    ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated, a.sourceWhole.isFiniteType⟩
    hY
    (show a.source.toOver ⟶ Y.toOver from a.nu ≫ ClosedSubstack.inclusionOver Y W.W)
    (normalization_pushforward_proper Y W a)
    (m - 1)
    divCycle
  let e := (rationalChowQuotientComparison Y hY (m - 1)).choose
  ((N : ℚ)⁻¹) • e (Submodule.Quotient.mk pushed)

/-- The first Chern class cap operation `c₁(L) ∩ - : Z_m(Y)_ℚ →ₗ[ℚ] CH_{m-1}(Y)_ℚ`
for an invertible `𝒪_Y`-module `L` on a separated finite-type Deligne–Mumford stack `Y`
over a field `K`. On a generator `[W]` of dimension `m`, it restricts `L` along `i_W : W ⟶ Y`,
chooses `N ≥ 1` and a nonzero rational section `s` of `(L|_W)^{⊗N}`, pulls `s` back along a
normalization `ν : W̃ ⟶ W`, takes the degree-`(m - 1)` section divisor `div(ν^* s)`, pushes it
forward along `i_W ∘ ν`, maps to `CH_{m-1}(Y)_ℚ` via the rational Chow quotient comparison, and
scales by `N⁻¹`. -/
@[blueprint "def.first_chern_operation_dm_stacks"]
def firstChernOperationDMStacks
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) :
    rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m →ₗ[ℚ]
      rationalChowGroup Y.X (m - 1) :=
  Finsupp.linearCombination ℚ fun w => firstChernCapGenerator Y hY L w.1 m

end HodgeAtoms.Stack
