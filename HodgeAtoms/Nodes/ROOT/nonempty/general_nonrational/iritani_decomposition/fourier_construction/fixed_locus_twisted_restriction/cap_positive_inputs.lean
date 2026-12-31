module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_positive_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_positive_test
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open AlgebraicTopology.Singular
open scoped Pseudofunctor.StrongTrans TensorProduct Classical
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "rep(" f ")" => StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map f)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators 1))
  (LocalizedEquivariantChow X)

local notation "Laur" => LaurentPolynomial ℂ
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2

/-- Compute the test on the actual marked tower from the scheme projections and
the arm evaluation laws, retaining the evaluations on families for gluing. -/
theorem BigJAssembly.capPositiveInputs (F Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (i : F.over ⟶ Y.over)
    (hi : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • Point.map i x = Point.map i x)
    (H : FppfSliceStack S) (hB : IsSeparatedDMFiniteType (Base(H)))
    (pr : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(H)) hB.1 hB.2.1 hB.2.2 M.left π.left)
    {n m h : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h → Fin m)
    (b : Fin h → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (δ : Fin h → ℕ)
    (hb : ∀ a k, k ≠ δ a → b a k = 0) (z : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    {W L R : Over S} (evH : StackOver.Hom (Base(H)) Rep(W)) (l : W ⟶ L) (r : W ⟶ R)
    (L₀ : Fin n → Over S) (projections : ∀ j, L ⟶ L₀ j)
    (A : ∀ j, Polynomial (OrdinaryCohomologyRing (ComplexPoint (L₀ j)) ℂ))
    (p : ∀ j, Fin (Finset.univ.filter fun a => σ a = u j).card → (L₀ j ⟶ Y.over))
    (cproj : Fin (m+1) → (R ⟶ F.over))
    (centre : Fin (m+1) → StackOver.Hom (Base(H)) Rep(F.over))
    (arm : ∀ j, Fin (Finset.univ.filter fun a => σ a = u j).card → StackOver.Hom (Base(H)) Rep(Y.over))
    (hcen : ∀ V x k, (pt(evH,V).obj x).down.as ≫ (r ≫ cproj k).left =
      (pt(centre k,V).obj x).down.as)
    (harm : ∀ j a V x, (pt(evH,V).obj x).down.as ≫ ((l ≫ projections j) ≫ p j a).left =
      (pt(arm j a,V).obj x).down.as) :
    let B := Base(H)
    let ZF := ComplexPoint F.over
    letI : MulAction ℂˣ ZF := Action.instMulAction (Action.trivial (V := Type) ℂˣ ZF)
    letI : ContinuousSMul ℂˣ ZF := trivialTorusAction_continuousSMul ZF
    let hF : ∀ (t : ℂˣ) (x : ZF), Point.continuousMap i (t • x) = t • Point.continuousMap i x :=
      fun t x => (hi t x).symm
    let res := fun y => (borelTrivialActionPolynomialEquiv ZF (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) hF y)
    let H' := complexAlgebraicSpaceRealization.obj M
    letI : MulAction ℂˣ H' := Action.instMulAction (Action.trivial (V := Type) ℂˣ H')
    letI : ContinuousSMul ℂˣ H' := trivialTorusAction_continuousSMul H'
    let ev := fun (Z : Over S) (g : StackOver.Hom B Rep(Z)) =>
      (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hB π hc g).val).hom
    let slots := fun k => Finset.univ.filter fun a => σ a = k
    let ord := fun k => (slots k).orderEmbOfFin rfl
    let src₀ := Fin.snoc (α := fun _ => Polynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ))
      (fun k => ∑ a ∈ slots k, res (b a)) (res z)
    (∀ k, k ∉ Set.range u → (slots k).card = 1) →
    (∀ j a (t : ℂˣ) (x : H'),
      ev Y.over (cmp evH rep((l ≫ projections j) ≫ p j a)) (t • x) =
        t • ev Y.over (cmp evH rep((l ≫ projections j) ≫ p j a)) x) →
    (∀ j (g : StackOver.Hom B Rep(L₀ j))
      (e : Fin (slots (u j)).card → StackOver.Hom B Rep(Y.over)),
      (∀ a x, (pt(g,⟨op S⟩).obj x).down.as ≫ (p j a).left = (pt(e a,⟨op S⟩).obj x).down.as) →
      ∀ he : ∀ a (t : ℂˣ) (x : H'), ev Y.over (e a) (t • x) = t • ev Y.over (e a) x,
        (A j).map (ordinaryCohomologyPullback ℂ (ev (L₀ j) g)).toRingHom =
          (List.ofFn fun a => (borelTrivialActionPolynomialEquiv H' (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev Y.over (e a)) (he a)
              (b (ord (u j) a)))).prod) →
      let rH := ev W evH
      let pull := fun {X X' : Over S} (f : X ⟶ X') =>
        show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ]
            OrdinaryCohomologyRing (ComplexPoint X) ℂ from
          ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom
      let insA := (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rH).toRingHom).comp
        (Polynomial.mapRingHom (pull l).toRingHom)
      let P' := (Polynomial.mapRingHom (ordinaryCohomologyPullback ℂ rH).toRingHom).comp
        (Polynomial.mapRingHom (pull r).toRingHom)
      let free := fun k => (src₀ k).map (pull (cproj k)).toRingHom
      let pol := fun j => Polynomial.mapRingHom (pull (projections j)).toRingHom (A j)
      let w' := Function.extend (u.trans Fin.castSuccEmb) (fun j => insA (pol j))
        (fun k => P' (free k))
      let inv := ∑ a : Fin h, ∑ c : Fin h, if a < c ∧ σ c < σ a then δ a * δ c else 0
      let Q := trivialEquivariantDMStack H hB 1
      ∀ (scalar : LocalizedEquivariantChow Q →+ Laur),
      (∀ c, scalar c = bigJFixed_componentScalar H'
        (localizedTrivialActionBettiCycleClass 1 H hB pr π hc coeff c) (List.ofFn w').prod) →
      ∀ (k : Fin h → ℕ) (marks : Fin h → EndCap[Q])
        (A₀ : Fin h → StackFiniteLocallyFreeModule (Quo[Q]).X),
      let unused := (Finset.univ.map u)ᶜ
      (∀ i, σ i ∉ unused → marks i = localizedEquivariantChernCap Q (A₀ i) 1) →
      let marked := (List.ofFn fun a => if σ a ∈ unused then (1 : EndCap[Q]) else marks a ^ k a).prod
      let test := ((-1 : ℂ)^inv) • (scalar.comp marked.toAddMonoidHom)
      let other := (List.ofFn fun a => if σ a ∈ unused then 1 else
        localizedEquivariantChernCap Q (A₀ a) 1 ^ k a).prod
    ∃ qY : Fin (h+1) → StackOver.Hom B Rep(Y.over),
      (∀ V x, (pt(centre (Fin.last m),V).obj x).down.as ≫ i.left =
        (pt(qY (Fin.last h),V).obj x).down.as) ∧
      (∀ a, σ a ∉ Set.range u → ∀ V x, (pt(centre (σ a).castSucc,V).obj x).down.as ≫ i.left =
        (pt(qY a.castSucc,V).obj x).down.as) ∧
      (∀ j a V x, (pt(arm j a,V).obj x).down.as =
        (pt(qY (ord (u j) a).castSucc,V).obj x).down.as) ∧
      ∃ hq : ∀ k (t : ℂˣ) (x : H'), ev Y.over (qY k) (t • x) = t • ev Y.over (qY k) x,
      let sA := fun k y => (borelTrivialActionPolynomialEquiv H' (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) (ev Y.over (qY k)) (hq k) y)
      let pQw := (List.ofFn fun k : Fin h => sA k.castSucc (b k)).prod * sA (Fin.last h) z
      ∀ x, test x = bigJFixed_componentScalar H'
        (localizedTrivialActionBettiCycleClass 1 H hB pr π hc coeff (other x)) pQw := by
  refine fun card heq law scalar orig k marks A₀ ha => ?_
  have word := bigJFixed_cap_positive_word F Y i hi hB π hc u σ b δ hb z
    evH l r L₀ projections A p cproj centre arm hcen harm card heq law
  refine word.elim fun qY out => ?_
  refine out.2.2.2.elim fun hq sign => ?_
  refine ⟨qY,out.1,out.2.1,out.2.2.1,hq,?_⟩
  exact BigJAssembly.capPositiveTest (trivialEquivariantDMStack H hB 1) σ _ k marks A₀ ha _ scalar
    (localizedTrivialActionBettiCycleClass 1 H hB pr π hc coeff)
    (fun d => bigJFixed_componentScalar _ d _) (fun d => bigJFixed_componentScalar _ d _)
    orig sign

end HodgeAtoms
