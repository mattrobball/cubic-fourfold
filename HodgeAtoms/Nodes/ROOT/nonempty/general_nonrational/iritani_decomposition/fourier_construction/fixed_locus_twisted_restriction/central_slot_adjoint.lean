module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_slot_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_polynomial
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
set_option quotPrecheck false
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
open scoped Bicategory MonObj

open QRR
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
/-- The Euler cap from one evaluation slot preserves the span of lifted cycles
and acts on polynomial tests by insertion of the Euler polynomial at that slot. -/
theorem bigJFixed_central_slot_adjoint (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') G G
      (trivialCoherentAction (yonedaGrp.obj T') G.val) (𝟙 _) d)
    {Q : StackOver S} (hQ : IsSeparatedDMFiniteType Q) (hp : dmFiniteTypeProperStacks.IsProperStack Q)
    (ρ : StackOver.Hom Q (Base(G))) (hρ : IsProperMorphismDMStacks hQ hG ρ)
    (F : SmoothProjectiveComplexVariety) {n : ℕ} (pos : Fin n)
    (hP : IsSeparatedDMFiniteType Rep(schemePower F.over n))
    (ev : StackOver.Hom Q Rep(schemePower F.over n)) (hev : IsProperMorphismDMStacks hQ hP ev)
    (fev : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace
      ((Over.post AlgSpace.ofScheme).obj (schemePower F.over n))))
    (he : ∀ x, (ev.left.app ⟨op S⟩).toFunctor.obj x =
      (fev.left.app ⟨op S⟩).toFunctor.obj ((ρ.left.app ⟨op S⟩).toFunctor.obj x))
    {W : Finset ℤ} (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (e : Polynomial (CohomologyRing F)) (heul : e.toLaurent = gradedBundleEquivariantEulerClass F W V)
    (χ : ULift.{0} (Fin 1) →₀ ℤ) (z : Λˣ)
    (hz : (z : Λ) = algebraMap _ Λ (equivariantChowCharacterGenerator χ))
    (hf : coeff z = LaurentPolynomial.T 1)
    (B : W → StackFiniteLocallyFreeModule (Base(G)).X)
    (E₀ : W → StackFiniteLocallyFreeModule (schemeStack F.scheme))
    (hB : ∀ j x t, ((B j).pullback x).rank t = (V j).rank (genericPoint F.scheme))
    (hr₀ : ∀ j x t, ((E₀ j).pullback x).rank t = (V j).rank (genericPoint F.scheme))
    (cmp₀ : ∀ j, (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale (E₀ j)) ≅ (normalChartEtaleModule F.scheme).obj (V j).obj) :
    let P := schemePower F.over n
    let p : StackInGroupoids.Hom (schemeStack P.left) (schemeStack F.scheme) :=
      schemeStackMap (Limits.WidePullback.π (fun _ : Fin n => F.over.hom) pos)
    let E := fun j => stackFiniteLocallyFree_pullback p (E₀ j)
    ∀ (_ : ∀ j, stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρ.left (B j)) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev.left (E j))),
    let cmp := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap P (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id P)
    let f := cmp.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hG π hc fev).val).hom
    let g := (ordinaryCohomologyPullback ℂ f).toRingHom
    let X := trivialEquivariantDMStack G hG 1
    let L := fun i (y : rationalChowGroup Q.X i) => localizedHomogeneousChowClass X i
      (trivialEquivariantChowLift 1 G hG hd i (chowProperPushforward ℂ i hQ hG ρ hρ y))
    let test := fun x => bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj M)
      (localizedTrivialActionBettiCycleClass 1 G hG hproper π hc coeff x)
    let D := Submodule.span Λ {x | ∃ i y, L i y = x}
    let l := (Finset.univ : Finset W).sort (· ≤ ·)
    let π' := (trivialActionQuotientProjection T' G d hd).left
    let A := localizedEquivariantChowCap X (l.map fun j => characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback π' (B j)) ((V j).rank (genericPoint F.scheme)) (j.val • χ)).prod
    ∀ x ∈ D, A x ∈ D ∧ ∀ w : Polynomial (OrdinaryCohomologyRing (ComplexPoint P) ℂ),
      test (A x) (w.map g) = test x ((w * e.map
        (ordinaryCohomologyPullback ℂ (schemePowerProjTop F.over n pos).hom).toRingHom).map g) := by
  intro P p E iso cmp f g X L test D l π' A
  let _ : AlgebraicGeometry.IsIntegral P.left := (schemePower_projective_integral F n).1
  let _ : IsLocallyNoetherian P.left := (schemePower_projective_integral F n).2.1
  let _ : IsProjective P.hom := (schemePower_projective_integral F n).2.2.1
  let _ : LocallyOfFiniteType (P.left ↘ S) := (schemePower_projective_integral F n).2.2.2.1
  let r := fun j => (V j).rank (genericPoint F.scheme)
  let c := fun j (i : ℕ) => DirectSum.of (cohomologyPart F) (2 * i)
    ((algebraicBundleSingularChernCharacter F.over (r j)
      ⟨V j, isConstantRank_rank_genericPoint (V j)⟩ ℂ).1 i)
  have eq : e = (l.map fun j => ∑ i ∈ Finset.range (r j + 1),
      Polynomial.C ((j.val : ℂ) ^ (r j-i) • c j i) * Polynomial.X ^ (r j-i)).prod := by
    apply Polynomial.toLaurent_injective
    rw [heul, gradedBundleEquivariantEulerClass_list_prod, map_list_prod, List.map_map]
    simp only [Function.comp_def, map_sum, Polynomial.toLaurent_C_mul_X_pow]
    rfl
  rw [eq]
  let proj := (ordinaryCohomologyPullback ℂ (schemePowerProjTop F.over n pos).hom).toRingHom
  let B' : W → StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X :=
    fun j => stackFiniteLocallyFree_pullback π' (B j)
  have span := bigJFixed_central_slot_span G hG hproper π hc coeff χ z hz hf hw proj g r c l
    B' {x | ∃ i y, L i y = x}
  dsimp only [B', X, D, test, A, proj, r] at span ⊢
  with_reducible_and_instances refine span ?_
  intro j k hk x hx
  obtain ⟨i,y,rfl⟩ := hx
  have hr := stackFiniteLocallyFree_pullback_rank p (E₀ j) (r j) (hr₀ j)
  constructor
  · have h := bigJFixed_localized_cap_lift G hG hd hQ ρ hρ (B j)
      (stackFiniteLocallyFree_pullback ev.left (E j)) (r j) (hB j)
      (stackFiniteLocallyFree_pullback_rank ev.left (E j) (r j) hr) (iso j) k rfl y _ rfl
    exact ⟨_,_,h.symm⟩
  intro w
  refine bigJFixed_central_chern_lift G hG hproper π hc coeff hd hQ hp ρ hρ P hP ev hev w fev he
    (B j) (E j) (r j) (hB j) hr (iso j) k (proj (c j k)) i y ?_
  intro pair a b
  exact bigJFixed_central_chern pos F (V j) k (E₀ j) (r j) (hr₀ j)
    ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp (isConstantRank_rank_genericPoint (V j)))
    (cmp₀ j) a i hk hP b

end HodgeAtoms
