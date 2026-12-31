module
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_simultaneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.suffix_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_product_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_id
public noncomputable section
open CategoryTheory
open scoped MonObj
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct
namespace HodgeAtoms
open QRR
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (Base(A)).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B

set_option cleanup.letToHave false

local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "P(" X ")" => Polynomial (OrdinaryCohomologyRing (ComplexPoint X) ℂ)
local notation "pb(" p ")" => ((fun {X X' : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ X') =>
  show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
    ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom) p)
local notation "pm(" f ")" => Polynomial.mapRingHom (pb(f)).toRingHom
local notation "Hom" => StackOver.Hom
local notation "cmp(" f "," g ")" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _ f g

/-- The empty product retains the last arm’s bundles and scalar, including its signed
flag powers. The cleared equation determines the corrected class uniquely. -/
theorem bigJFixed_seed_bundles (F : FppfSliceStack S₀) (hF : IsSeparatedDMFiniteType (Base(F)))
    (pr : dmFiniteTypeProperStacks.IsProperStack (Base(F)))
    (Y : Over (AlgSpace.ofScheme.obj S₀)) (π : Hom (Base(F)) (StackOver.ofAlgSpace Y))
    (hc : coarseModuliSpaceDMStack (Base(F)) hF.1 hF.2.1 hF.2.2 Y.left π.left)
    {δ : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
      (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) δ)
    (coeff : Λ →+* Laur) (K : Over S₀) (g : Hom (Base(F)) (schemeOverStack K))
    (V : Σ d : ℤ, rationalChowGroup (Base(F)).X d)
    (B₁ B₀ : Wts(F)) (r₁ r₀ : Idx → ℕ)
    (hr₁ : ∀ i z y, ((B₁ i).pullback z).rank y = r₁ i)
    (hr₀ : ∀ i z y, ((B₀ i).pullback z).rank y = r₀ i)
    (L : List Idx) (hn : 0 ∉ L) :
    let Z := fun (G : FppfSliceStack S₀) (hg : IsSeparatedDMFiniteType (Base(G))) =>
      trivialEquivariantDMStack G hg 1
    let eu := fun (G : FppfSliceStack S₀) (hg : IsSeparatedDMFiniteType (Base(G))) {b : _}
      (hb : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
        (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) b) (B : Wts(G)) (r : Idx → ℕ) =>
      let p := (trivialActionQuotientProjection Tgrp G b hb).left
      (L.map fun j => localizedEquivariantChowCap (Z G hg)
        (characterWeightEulerFactor (Z G hg) (PB(p,B j)) (r j)
          (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-j)))).prod
    let val := fun (G : FppfSliceStack S₀) (hg : IsSeparatedDMFiniteType (Base(G)))
      (pg : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
      (p : Hom (Base(G)) (StackOver.ofAlgSpace Y))
      (hp : coarseModuliSpaceDMStack (Base(G)) hg.1 hg.2.1 hg.2.2 Y.left p.left)
      (a : Hom (Base(G)) (schemeOverStack K)) (z : LocalizedEquivariantChow (Z G hg)) (P : P(K)) =>
      let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap K (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id K)
      let r := cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map
        (coarseModuliFactorOver hg p hp a).val).hom
      bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj Y)
        (localizedTrivialActionBettiCycleClass 1 G hg pg p hp coeff z)
        (P.map (ordinaryCohomologyPullback ℂ r).toRingHom)
    ∀ (y : LocalizedEquivariantChow (Z F hF)),
    eu F hF hd B₀ r₀ y = eu F hF hd B₁ r₁ (localizedHomogeneousChowClass (Z F hF) V.1
      (trivialEquivariantChowLift 1 F hF hd V.1 V.2)) →
    ∀ (M : StackOver S₀) (G : FppfSliceStack S₀) (dm : IsSeparatedDMFiniteType M)
      (hg : IsSeparatedDMFiniteType (Base(G))) (pg : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
      (ρ : Hom M (Base(G))) (hρ : IsProperMorphismDMStacks dm hg ρ)
      (E : Hom (Base(G)) M) (c : Hom M (Base(F))) (C : Σ d : ℤ, rationalChowGroup M.X d),
    M = Base(F) → G = F → HEq ρ (𝟙 (Base(F)).toOver) → HEq E (𝟙 (Base(F)).toOver) →
    HEq c (𝟙 (Base(F)).toOver) → HEq C V →
    ∃ (p : Hom (Base(G)) (StackOver.ofAlgSpace Y))
      (hp : coarseModuliSpaceDMStack (Base(G)) hg.1 hg.2.1 hg.2.2 Y.left p.left)
      (b : _) (hb : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
        (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) b)
      (f : Hom M (schemeOverStack K)) (a : Hom (Base(G)) (schemeOverStack K))
      (A₁ A₀ : Wts(G)),
      HEq A₁ B₁ ∧ HEq A₀ B₀ ∧
      (∀ i z y, ((A₁ i).pullback z).rank y = r₁ i) ∧ (∀ i z y, ((A₀ i).pullback z).rank y = r₀ i) ∧
      (∀ x, (pt(f,⟨op S₀⟩).obj x) = pt(a,⟨op S₀⟩).obj (pt(ρ,⟨op S₀⟩).obj x)) ∧
      (∀ T z, (pt(f,T).obj z).down.as ≫ (𝟙 K : K ⟶ K).left = (pt(g,T).obj (pt(c,T).obj z)).down.as) ∧
      ∀ (z : LocalizedEquivariantChow (Z G hg)),
        eu G hg hb A₀ r₀ z = eu G hg hb A₁ r₁ (localizedHomogeneousChowClass (Z G hg) C.1
          (trivialEquivariantChowLift 1 G hg hb C.1 (chowProperPushforward ℂ C.1 dm hg ρ hρ C.2))) →
      ∀ (n : ℕ) (N : Fin (n+1) → StackFiniteLocallyFreeModule (Base(F)).X)
        (ξ : Fin (n+1) → ULift.{0} (Fin 1) →₀ ℤ),
      let arm := fun i => localizedEquivariantChowCap (Z F hF) (characterWeightEulerFactor (Z F hF)
        (PB((trivialActionQuotientProjection Tgrp F δ hd).left,PB(𝟙 (Base(F)).X.toSchPseudofunctor,N i))) 1 (ξ i))
      let seed := fun i => localizedEquivariantChowCap (Z G hg) (characterWeightEulerFactor (Z G hg)
        (PB((trivialActionQuotientProjection Tgrp G b hb).left,PB(E.left.vcomp c.left,N i))) 1 (ξ i))
      ∀ (x : (Cap(Z F hF))ˣ) (u : (Cap(Z G hg))ˣ),
      ↑x = arm (Fin.last n) → ↑u = seed (Fin.last n) →
      ∀ (t : ℕ) (d : Fin n → ℕ) (P : P(K)),
      val G hg pg p hp a (((-1 : Cap(Z G hg)) ^ (t+1) * (↑(u ^ (-(t : ℤ) - 1)) : Cap(Z G hg)) *
        (List.ofFn fun i : Fin n => seed i.castSucc ^ d i).reverse.prod) z) (pm(𝟙 K) P) =
      val F hF pr π hc g (((-1 : Cap(Z F hF)) ^ (t+1) * (↑(x ^ (-(t : ℤ) - 1)) : Cap(Z F hF)) *
        (List.ofFn fun i : Fin n => arm i.castSucc ^ d i).reverse.prod) y) P := by
  intro Z eu val y hy M G dm hg pg ρ hρ E c C hm hG hρ' he hcc hC
  subst M G
  cases eq_of_heq hρ'
  cases eq_of_heq he
  cases eq_of_heq hcc
  cases eq_of_heq hC
  refine ⟨π,hc,δ,hd,g,g,B₁,B₀,HEq.rfl,HEq.rfl,hr₁,hr₀,fun _ => rfl,?_,?_⟩
  · intro T z
    exact Category.comp_id _
  intro z hz n N ξ arm seed x u hx hu t d P
  rw [(chowProperPushforward_id ℂ V.1 hF).2] at hz
  have zy := (bigJFixed_weight_product_unit F hF hd L hn B₀ r₀ hr₀).1 (hz.trans hy.symm)
  have hs : seed = arm := by
    funext i
    let p := (trivialActionQuotientProjection Tgrp F δ hd).left
    let l : StackInGroupoids.Hom (Base(F)).X (Base(F)).X := 𝟙 (Base(F)).X.toSchPseudofunctor
    obtain ⟨e⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso p (l.vcomp l) (p.vcomp l)
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p
        (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) l)) (N i)
    exact congrArg (localizedEquivariantChowCap (Z F hF))
      (characterWeightEulerFactor_eq_of_carrierIso (Z F hF) (PB(p,PB(l.vcomp l,N i)))
        (PB(p,PB(l,N i))) (rfl : 1 = 1) ⟨e ≪≫ (stackFiniteLocallyFree_pullbackCompIso p l (N i)).symm⟩ (ξ i))
  have ex : u = x := Units.ext (hu.trans (by rw [hs,hx]))
  have hp : pm(𝟙 K) P = P := by
    change P.map (pb(𝟙 K)).toRingHom = P
    dsimp only
    rw [complexAnalytification.map_id]
    have h : (ordinaryCohomologyPullback ℂ (ContinuousMap.id (ComplexPoint K))).toRingHom =
        RingHom.id _ := by apply RingHom.ext; intro a; exact ordinaryCohomologyPullback_id _ a
    exact (congrArg (fun f => P.map f) h).trans Polynomial.map_id
  rw [ex,hs,zy,hp]
end HodgeAtoms
