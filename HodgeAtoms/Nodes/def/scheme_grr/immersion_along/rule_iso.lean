module

public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionDeformationTop

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow

universe u
namespace HodgeAtoms.SchemeGRR

attribute [local instance 10000] HasDerivedCategory.standard

/-- **The power sum components of two objects whose pullbacks to `Y` agree operate alike on
test schemes over `Y`.** For `e : Y ⟶ W` and `φ : Y ⟶ P` over the base and `Le^*Q ≅ Lφ^*G`, the
operation of `P_p(Q)` on `T ⟶ Y ⟶ W` is that of `P_p(G)` on `T ⟶ Y ⟶ P`: both are the operation
of `P_p(Le^*Q) = P_p(Lφ^*G)` on `T ⟶ Y`, power sums commuting with restriction. -/
theorem powerSumRuleIso (C : ChowSituation.{u}) {Y W P : Scheme.{u}} (sW : W ⟶ C.S)
    [LocallyOfFiniteType sW] (sP : P ⟶ C.S) [LocallyOfFiniteType sP]
    {Q : DerivedCategory W.Modules} (hQ : HasDefinedChernClasses Q)
    {G : DerivedCategory P.Modules} (hG : HasDefinedChernClasses G)
    (e : Y ⟶ W) [LocallyOfFiniteType e] (φ : Y ⟶ P) [LocallyOfFiniteType φ]
    (hφ : φ ≫ sP = e ≫ sW)
    (ψ : (Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback e.toLRSHom.toShHom).obj Q ≅
      (Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback φ.toLRSHom.toShHom).obj G)
    (p : ℕ) {T : Scheme.{u}} (y : T ⟶ Y) [LocallyOfFiniteType y] [LocallyOfFiniteType (y ≫ e)]
    [LocallyOfFiniteType (y ≫ φ)] (k : ℤ) (γ : chowGroup C ((y ≫ e) ≫ sW) k)
    (γ' : chowGroup C ((y ≫ φ) ≫ sP) k) (hγ : γ ≍ γ') :
    (perfectPowerSumComponent C sW hQ p).idRule C sW (gysinSystemOfInvertible C) (y ≫ e) k γ ≍
      (perfectPowerSumComponent C sP hG p).idRule C sP (gysinSystemOfInvertible C) (y ≫ φ) k γ' := by
  have hQE := hQ.derivedPullback e
  have hGE := hG.derivedPullback φ
  have hs : (y ≫ e) ≫ sW = y ≫ e ≫ sW := Category.assoc _ _ _
  set γ₀ := chowGroupCongr C hs k γ
  have hγ₀ : γ₀ ≍ γ := chowGroupCongr_heq C hs k γ
  unfold perfectPowerSumComponent
  refine (TotalChowClass.idRule_res_apply_heq e rfl (perfectPowerSum C sW hQ p) p y k γ₀ γ
    hγ₀).symm.trans ?_
  rw [res_perfectPowerSum_derivedPullback C sW hQ e rfl hQE p,
    perfectPowerSum_eq_of_iso C (e ≫ sW) hQE hGE ψ p,
    ← res_perfectPowerSum_derivedPullback C sP hG φ hφ hGE p]
  exact TotalChowClass.idRule_res_apply_heq φ hφ (perfectPowerSum C sP hG p) p y k γ₀ γ'
    (hγ₀.trans hγ)

end HodgeAtoms.SchemeGRR
