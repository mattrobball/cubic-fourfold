module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_weight_push
public section
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "Laur" => LaurentPolynomial ℂ

/-- Solve the Euler equation on the component. Its solution pushes to the
tower solution by the projection formula and uniqueness there. -/
theorem bigJFixed_cap_euler_transport
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (Base(F)))
    (G : FppfSliceStack SpecC) (hg : IsSeparatedDMFiniteType (Base(G)))
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) d)
    {dF : _} (hdF : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) dF) :
    let X := trivialEquivariantDMStack G hg 1
    let Z := trivialEquivariantDMStack F hF 1
    let q := (trivialActionQuotientProjection T G d hd).left
    let π := (trivialActionQuotientProjection T F dF hdF).left
    ∀ (f : X.action.action ⟶ Z.action.action) (g : StackOver.Hom (Base(G)) (Base(F))),
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π) →
    ∀ (hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f))
      (proper : IsProperMorphismDMStacks hg hF g) (l : ℤ)
      (ξ : rationalChowGroup (Base(G)).X l)
      (L : List (Fin 1 →₀ ℤ)) (_hn : 0 ∉ L)
      (B₁ B₀ : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (Base(F)).X)
      (c₁ c₀ : (Fin 1 →₀ ℤ) → ℕ)
      (_h₁ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = c₁ i)
      (_h₀ : ∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = c₀ i)
      (zQ : LocalizedEquivariantChow Z),
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let push := localizedEquivariantChowPushforward X Z f hf
    let D := fun (B : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (Base(F)).X) i =>
      stackFiniteLocallyFree_pullback g.left (B i)
    let p := fun (B : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (Base(G)).X)
        (ρ : (Fin 1 →₀ ℤ) → ℕ) => (L.map fun i => localizedEquivariantChowCap X
          (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback q (B i)) (ρ i) (χ i))).prod
    let pQ := fun (B : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (Base(F)).X)
        (ρ : (Fin 1 →₀ ℤ) → ℕ) => (L.map fun i => localizedEquivariantChowCap Z
          (characterWeightEulerFactor Z (stackFiniteLocallyFree_pullback π (B i)) (ρ i) (χ i))).prod
    let y := localizedHomogeneousChowClass X l (trivialEquivariantChowLift 1 G hg hd l ξ)
    let image := chowProperPushforward ℂ l hg hF g proper ξ
    let yQ := localizedHomogeneousChowClass Z l (trivialEquivariantChowLift 1 F hF hdF l image)
    pQ B₀ c₀ zQ = pQ B₁ c₁ yQ →
    ∃ z, p (D B₀) c₀ z = p (D B₁) c₁ y ∧ push z = zQ := by
  intro X Z q π f g cell hf proper l ξ L hn B₁ B₀ c₁ c₀ h₁ h₀ zQ χ push D p pQ y image yQ hzQ
  have bij : Function.Bijective ⇑(p (D B₀) c₀) :=
    bigJFixed_weight_product_unit G hg hd L hn (D B₀) c₀
      (fun i => stackFiniteLocallyFree_pullback_rank g.left _ _ (h₀ i))
  obtain ⟨z,hz⟩ := bij.2 (p (D B₁) c₁ y)
  refine ⟨z,hz,(bigJFixed_weight_product_unit F hF hdF L hn B₀ c₀ h₀).1 ?_⟩
  have hy : push y = yQ := bigJFixed_trivial_push F hF G hg hd hdF f g cell hf proper l ξ
  exact (bigJFixed_cap_weight_push F hF G hg hd hdF f g cell hf L B₀ c₀ h₀ z).symm.trans
    ((congrArg push hz).trans ((bigJFixed_cap_weight_push F hF G hg hd hdF f g cell hf L B₁ c₁ h₁ y).trans
      ((congrArg (pQ B₁ c₁) hy).trans hzQ.symm)))

end HodgeAtoms
