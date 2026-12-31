module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback.first_chern
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback.reindex
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

section

variable {K : Type u} [Field K] {Y' Y Z : StackOver (Spec (CommRingCat.of K))}

/-- Refined Gysin pullback commutes with transport along an equality of degrees. -/
theorem refinedGysin_reindex
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left) {m n : ℤ} (h : m = n)
    (h' : m - (d : ℤ) = n - (d : ℤ)) (x : rationalChowGroup Z.X m) :
    refinedGysin hY' hY hZ i g d hi n (rationalChowReindex h x) =
      rationalChowReindex h' (refinedGysin hY' hY hZ i g d hi m x) := by
  subst h
  exact (congrArg _ (rationalChowReindex_rfl x)).trans (rationalChowReindex_rfl _).symm

/-- Refined Gysin pullback commutes with the first Chern operation of a rank-one module on the test
stack. -/
@[blueprint "refined_gysin_first_chern"]
theorem refinedGysin_firstChern
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (L : StackFiniteLocallyFreeModule Z.X)
    (hL : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (s : x.base), (L.pullback x).rank s = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L)]
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (StackOver.twoFibreProduct g i).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left L))]
    {a b c : ℤ} (ha : a - 1 = b) (hc : a - (d : ℤ) - 1 = c) (hbc : b - (d : ℤ) = c)
    (x : rationalChowGroup Z.X a) :
    rationalChowReindex hbc (refinedGysin hY' hY hZ i g d hi b (rationalChowReindex ha
        (firstChernChowOperation Z hZ (stackFiniteLocallyFree_toEtale L) a x))) =
      rationalChowReindex hc (firstChernChowOperation (StackOver.twoFibreProduct g i) hW
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left L))
        (a - (d : ℤ)) (refinedGysin hY' hY hZ i g d hi a x)) := by
  obtain ⟨F, hF⟩ := refinedGysin_eq_gysin hY' hY hZ i g d hi
  obtain rfl : a = b + 1 := by omega
  subst hbc
  have h := normalConeBundleVirtualPullback_firstChern F.toNormalConeEmbeddingInBundle hZ L hL b x
  rw [hF b, hF (b + 1)]
  exact (rationalChowReindex_rfl _).trans h

/-- Refined Gysin pullback commutes with the iterated first Chern operation of a rank-one module on
the test stack. -/
theorem refinedGysin_firstChernIter
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z) (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (d : ℕ) (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
    (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (L : StackFiniteLocallyFreeModule Z.X)
    (hL : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (s : x.base), (L.pullback x).rank s = 1)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale L)]
    [hLW : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (StackOver.twoFibreProduct g i).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left L))]
    (a : ℤ) (x : rationalChowGroup Z.X a) (e : ℕ)
    (he : a - (e : ℤ) - (d : ℤ) = a - (d : ℤ) - (e : ℤ)) :
    rationalChowReindex he (refinedGysin hY' hY hZ i g d hi (a - (e : ℤ))
        (firstChernChowOperationIter Z hZ (stackFiniteLocallyFree_toEtale L) e a x)) =
      firstChernChowOperationIter (StackOver.twoFibreProduct g i) hW
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left L)) e
        (a - (d : ℤ)) (refinedGysin hY' hY hZ i g d hi a x) := by
  induction e with
  | zero =>
    have h₀ : a = a - ((0 : ℕ) : ℤ) := by omega
    have h₁ : a - (d : ℤ) = a - (d : ℤ) - ((0 : ℕ) : ℤ) := by omega
    have h₂ : a - (d : ℤ) = a - ((0 : ℕ) : ℤ) - (d : ℤ) := by omega
    have s₁ := (firstChernChowOperationIter_zero Z hZ (stackFiniteLocallyFree_toEtale L) a h₀ x).trans
      (cast_eq_rationalChowReindex h₀ x)
    have s₂ := refinedGysin_reindex hY' hY hZ i g d hi h₀ h₂ x
    have s₃ := (firstChernChowOperationIter_zero (StackOver.twoFibreProduct g i) hW
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (StackOver.twoFibreProductFst g i).left L)) (a - (d : ℤ)) h₁
      (refinedGysin hY' hY hZ i g d hi a x)).trans (cast_eq_rationalChowReindex h₁ _)
    exact (congrArg (fun y => rationalChowReindex he
      (refinedGysin hY' hY hZ i g d hi (a - ((0 : ℕ) : ℤ)) y)) s₁).trans
        ((congrArg (rationalChowReindex he) s₂).trans ((rationalChowReindex_trans h₂ he _).trans
          s₃.symm))
  | succ e ih =>
    have k₁ : a - (e : ℤ) - 1 = a - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
    have k₂ : a - (d : ℤ) - (e : ℤ) - 1 = a - (d : ℤ) - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
    have k₃ : a - (e : ℤ) - (d : ℤ) = a - (d : ℤ) - (e : ℤ) := by omega
    have k₄ : a - (e : ℤ) - (d : ℤ) - 1 = a - (d : ℤ) - (e : ℤ) - 1 := by omega
    have k₅ : a - (e : ℤ) - (d : ℤ) - 1 = a - (d : ℤ) - ((e + 1 : ℕ) : ℤ) := by push_cast; omega
    let LW := stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left L)
    have hLW' : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf (StackOver.twoFibreProduct g i).X.toSchPseudofunctor) LW := hLW
    let y := firstChernChowOperationIter Z hZ (stackFiniteLocallyFree_toEtale L) e a x
    let z := refinedGysin hY' hY hZ i g d hi (a - (e : ℤ)) y
    have s₁ := (firstChernChowOperationIter_succ Z hZ (stackFiniteLocallyFree_toEtale L) e a k₁
      x).trans (cast_eq_rationalChowReindex k₁ _)
    have s₂ := refinedGysin_firstChern hY' hY hZ i g d hi hW L hL k₁ k₅ he y
    have s₃ := (firstChernChowOperationIter_succ (StackOver.twoFibreProduct g i) hW LW e
      (a - (d : ℤ)) k₂ (refinedGysin hY' hY hZ i g d hi a x)).trans
        (cast_eq_rationalChowReindex k₂ _)
    have s₄ := firstChernChowOperation_reindex (StackOver.twoFibreProduct g i) hW LW k₃ k₄ z
    calc
      _ = rationalChowReindex he (refinedGysin hY' hY hZ i g d hi (a - ((e + 1 : ℕ) : ℤ))
            (rationalChowReindex k₁ (firstChernChowOperation Z hZ
              (stackFiniteLocallyFree_toEtale L) (a - (e : ℤ)) y))) :=
          congrArg (fun w => rationalChowReindex he
            (refinedGysin hY' hY hZ i g d hi (a - ((e + 1 : ℕ) : ℤ)) w)) s₁
      _ = rationalChowReindex k₅ (firstChernChowOperation (StackOver.twoFibreProduct g i) hW LW
            (a - (e : ℤ) - (d : ℤ)) z) := s₂
      _ = rationalChowReindex k₂ (rationalChowReindex k₄ (firstChernChowOperation
            (StackOver.twoFibreProduct g i) hW LW (a - (e : ℤ) - (d : ℤ)) z)) :=
          (rationalChowReindex_trans k₄ k₂ _).symm
      _ = rationalChowReindex k₂ (firstChernChowOperation (StackOver.twoFibreProduct g i) hW LW
            (a - (d : ℤ) - (e : ℤ)) (firstChernChowOperationIter (StackOver.twoFibreProduct g i) hW
              LW e (a - (d : ℤ)) (refinedGysin hY' hY hZ i g d hi a x))) :=
          congrArg (rationalChowReindex k₂) (s₄.symm.trans (congrArg (firstChernChowOperation
            (StackOver.twoFibreProduct g i) hW LW (a - (d : ℤ) - (e : ℤ))) (ih k₃)))
      _ = _ := s₃.symm

end

end HodgeAtoms.Stack
