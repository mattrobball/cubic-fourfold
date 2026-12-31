module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Given the geometric pullback chart for one reduced inverse-image component, every
divisor on the normalization of the component is either horizontal (all pulled-back
orders vanish) or vertical over a divisor of the normalization of `W` with a nonzero
ramification index scaling all pulled-back orders. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_valuation"]
theorem flat_pullback_normalized_divisor_local_orders_valuation
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (φ : substackFunctionField Y W →+* substackFunctionField X Z)
    (hPull :
      let AW := selectedCoarseDenseAffineOpen Y W
      let AZ := selectedCoarseDenseAffineOpen X Z
      letI : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W).2.2
      letI : AlgebraicGeometry.IsIntegral AZ.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Z).2.2
      ∃ (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
        (c : AZ.1 ⟶ AW.1)
        (U : Scheme.{u}) (i : U ⟶ AZ.2.2.1) (j : U ⟶ AW.2.2.1),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
          ((ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (AZ.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
          (fZ.left.vcomp AW.2.1.left)) ∧
        yoneda.map i ≫ AZ.2.2.2.1 ≫ c.left.hom = yoneda.map j ≫ AW.2.2.2.1 ∧
        IsOpenImmersion i ∧ DenseRange i ∧ AlgebraicGeometry.IsIntegral U ∧ IsDominant i ∧ IsDominant j ∧
        ∀ [AlgebraicGeometry.IsIntegral U] [IsDominant i] [IsDominant j] (x : substackFunctionField Y W),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (φ x) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x) :
    let IW := {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    let IZ := {E : IntegralClosedSubstack N.source //
      E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}
    ∃ (img : IZ → Option IW) (ram : IZ → ℕ),
      ∀ E : IZ,
        (img E = none →
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z (k + (n : ℤ)) hd N E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map φ.toMonoidHom u)) = 0) ∧
        (∀ D : IW, img E = some D →
          ram E ≠ 0 ∧
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z (k + (n : ℤ)) hd N E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map φ.toMonoidHom u)) =
            (ram E : ℤ) *
              divisorialOrder K Y W k hW ν D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul u)) := by
  classical
  obtain ⟨g, ψ, hg, hψ, hφ⟩ :=
    flat_pullback_normalized_divisor_local_orders_lift K hX hY f hf n hn k hk W hW ν Z hZ N hd
      φ hPull
  obtain ⟨_s, _hs, hcomp⟩ :=
    flat_pullback_normalized_divisor_component K hX hY f hf n hn k hk W hW ν 1 Z hZ N hd g hg ψ
      hψ
  have hex : ∀ E : {E : IntegralClosedSubstack N.source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)},
      ∃ (o : Option {D : IntegralClosedSubstack ν.source //
          D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) (e : ℕ),
        (o = none →
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z (k + (n : ℤ)) hd N E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map φ.toMonoidHom u)) = 0) ∧
        (∀ D : {D : IntegralClosedSubstack ν.source //
            D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, o = some D →
          e ≠ 0 ∧
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z (k + (n : ℤ)) hd N E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map φ.toMonoidHom u)) =
            (e : ℤ) * divisorialOrder K Y W k hW ν D.1
              (by simpa [D.2.2] using D.2.1) (Additive.ofMul u)) := by
    intro E
    have hE : E.1.dimension =
        if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥ := by
      simpa [E.2.2] using E.2.1
    have hc := hcomp E.1 hE
    rw [← hφ] at hc
    rcases hc with h0 | ⟨D, hD, e, he, hord, _hsE⟩
    · refine ⟨none, 0, fun _ => h0, ?_⟩
      intro D' hEq
      simp at hEq
    · have hDdim : D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k := by
        refine ⟨?_, hk⟩
        simpa [hk] using hD
      refine ⟨some ⟨D, hDdim⟩, e, fun h => by simp at h, ?_⟩
      intro D' hEq
      have hDD : D' = ⟨D, hDdim⟩ := (Option.some.inj hEq).symm
      subst hDD
      exact ⟨he, hord⟩
  choose img ram himg using hex
  exact ⟨img, ram, himg⟩

end HodgeAtoms.Stack
