module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_euler.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_padding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_relabel
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms
open Stack TauCeti.AlgebraicGeometry
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

attribute [local instance] smallEtaleHasDerivedCategory
set_option cleanup.letToHave false

/-- A single ambient presentation and support serve every common refinement,
every ordinary input cycle and every compatible collection of marked caps. -/
theorem bigJFixed_cap_ambient (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (c e : Λ →+* Laur) (ρ : T' ⟶ T') (hρ : TauCeti.GroupScheme.IsIsogeny ρ)
    (χ χ' : Wt) (hχ : ρ ≫ ch χ = ch χ')
    (hc₀ : c (algebraMap _ Λ (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1)
    (he₀ : e (algebraMap _ Λ (equivariantChowCharacterGenerator (r := 1) χ')) = LaurentPolynomial.T 1)
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') G G
      (trivialCoherentAction (yonedaGrp.obj T') G.val) (𝟙 _) desc)
    [ConnectedSpace (StackPoints (Base(G)).X)]
    (E : DerivedCategory (DifferentialStackModules (Base(G)).X))
    (δ : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X
      hG.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) G) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (Base(G)) hG.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (Base(G)) hG.1)
      (smallEtaleHasDerivedCategory _)) :
    let X := trivialEquivariantDMStack G hG 1
    let lift := fun n (x : rationalChowGroup (Base(G)).X n) =>
      localizedHomogeneousChowClass X n (trivialEquivariantChowLift 1 G hG hd n x)
    let z := localizedTrivialActionBettiCycleClass 1 G hG hproper π hc
    let pull := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left
    let w := fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let q := (trivialActionQuotientProjection T' G desc hd).left
    ∀ (corr : LocalizedEquivariantChow X → LocalizedEquivariantChow X),
      (∀ y, RestrictedMovingEulerCorrection 1 G hG E δ X q y (corr y)) →
      ∃ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hG.1
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) G)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (Base(G)) hG.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (Base(G)) hG.1)
        E δ,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) ∧
        ∃ (B : ℤ → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (Base(G)).X)
          (ρ₀ : ℤ → (Fin 1 →₀ ℤ) → ℕ) (support : List (Fin 1 →₀ ℤ)),
          0 ∉ support ∧ (∀ l χ x, ∀ t : x.base, ((B l χ).pullback x).rank t = ρ₀ l χ) ∧
          (∀ l χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
            (Base(G)).X).hom).obj (stackFiniteLocallyFree_toEtale (B l χ)) ≅
            (moduleWeightSubsheaf 1 G hG.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
              (Multiplicative.ofAdd χ)).dual)) ∧
    ∀ (s : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) (_ : s 0 = 0) (_ : ∀ i, ρ ≫ ch (w i) = ch (w (s i)))
      (L : List (Fin 1 →₀ ℤ)), L.Nodup → 0 ∉ L → support.map s ⊆ L →
    let C := fun l => Function.extend s (B l) (fun _ => stackFiniteLocallyFree_zero _)
    let r := fun l => Function.extend s (ρ₀ l) (fun _ => 0)
    let p := fun l => (L.map fun i => localizedEquivariantChowCap X
      (characterWeightEulerFactor X (pull (C l i)) (r l i) (w i))).prod
    (∀ l i x t, ((C l i).pullback x).rank t = r l i) ∧
    let eu := fun E d a => localizedEquivariantChowCap X (characterWeightEulerFactor X (pull E) d a)
    ∀ {b : ℕ} (m m' : Fin b → Cap(X)) (k : Fin b → ℕ),
    (∀ i, ∃ E a a', ρ ≫ ch a = ch a' ∧ m i = eu E 1 a ∧ m' i = eu E 1 a') →
    ∀ n v, ∃ x', p 0 x' = p (-1) (lift n v) ∧
      z c ((List.ofFn fun i => m i ^ k i).reverse.prod (corr (lift n v))) =
      z e ((List.ofFn fun i => m' i ^ k i).reverse.prod x') := by
  intro X lift z pull w q corr hcorr
  obtain ⟨V,hV,B,r,supp,h0,hr,hB,he⟩ := bigJFixed_arm_euler G hG E δ q corr hcorr
  refine ⟨V,hV,B,r,supp,h0,hr,hB,?_⟩
  intro s hs hw L hL hn hsub C t p
  obtain ⟨l,hl,hl0,hsl,hp⟩ := bigJFixed_cap_padding s hs supp L hL hn hsub
  have h j := hp X q (B j) (r j) (hr j)
  refine ⟨fun j => (h j).1,?_⟩
  intro eu b m m' k hm n v
  obtain ⟨x',hx,hz⟩ := bigJFixed_cap_relabel G hG hproper π hc c e ρ hρ χ χ' hχ hc₀ he₀ hd
    s hw l hl0 (B (-1)) (B 0) (r (-1)) (r 0) (hr (-1)) (hr 0) m m' k hm n v
    (corr (lift n v)) (he l hl hl0 hsl (lift n v))
  refine ⟨x',?_,hz⟩
  exact (congrArg (fun a : Cap(X) => a x') (h 0).2).trans
    (hx.trans (congrArg (fun a : Cap(X) => a (lift n v)) (h (-1)).2.symm))

end HodgeAtoms
