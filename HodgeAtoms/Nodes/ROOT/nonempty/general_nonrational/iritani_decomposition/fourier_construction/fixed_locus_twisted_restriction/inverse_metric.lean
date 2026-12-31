module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.signed_metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_arm
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj MonoidalCategory
namespace HodgeAtoms
open QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ



local notation "Λ" => Polynomial ℂ

open MonoidalCategory CartesianMonoidalCategory QRR
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
open scoped TensorProduct

open AlgebraicTopology.Singular


open Stack TauCeti.AlgebraicGeometry.Spaces Opposite
open scoped Pseudofunctor.StrongTrans
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)



open scoped Classical


attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option cleanup.letToHave false
open scoped Bicategory
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _


set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

set_option quotPrecheck false in
local notation "K₁" => Localization (equivariantChowDenominators.{0} 1)

/-- A single inverse branch gives a smooth target and a polynomial on it.
Its marked evaluations upstairs and the signed metric coefficients at the node
are computed from the same polynomial. -/
theorem bigJFixed_inverse_metric :
    ∀ (Y : SmoothProjectiveComplexVariety) [_actY : ModObj (T₀).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T).X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q),
        let B := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        let res := fun x : B => (borelTrivialActionPolynomialEquiv (ComplexPoint F.over)
          (fun _ _ => rfl)).symm (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap i) heq x)
    ∀ {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
      {N : ℕ},
    letI : Module Λ B := Module.compHom B
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) Λ B) (bd : Fin N → B)
      (_hbd : ∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
        (if i = j then 1 else 0))
      (δ : Fin N → ℕ) (_hb : ∀ j k, k ≠ δ j → (b j) k = 0)
      (deg : I → ℕ) (_hφ : ∀ r, φ r ∈ DirectSum.summand ℂ (cohomologyPart F) (deg r)),
    let coord := fun x r => TensorProduct.rid ℂ Laur
      ((φ.coord r).lTensor Laur (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))

    ∀ (hT : IsSplitTorusOver T) (ρ : {b : T ⟶ T // TauCeti.GroupScheme.IsIsogeny b})
      (m : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)),
    letI : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.val.hom.hom Y.over
    ∀ {Z : StackOver S}
      (π₀ : StackOver.Hom Z (stableMapEquivariantChowStack Y T hT (m+1) β (𝟙 T)).toStackOver)
      {c : ConnectedComponents (StackPoints Z.X)}
      (inc : FixedComponentLocalizationInclusion
        (stableMapEquivariantChowStack Y T hT (m+1) β (𝟙 T)) π₀ c),
    let B₁ := inc.stack
    let X := StackOver.ofSlice B₁.val B₁.property.1 B₁.property.2
    let hX := inc.isDM
    let f := fun j : Fin (m+1) =>
      cmp inc.component (cmp π₀ (stableMapMarkedEvaluationOver Y T hT (m+1) β (𝟙 T) j))
    ∀ (proper : dmFiniteTypeProperStacks.IsProperStack X)
      {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom X (StackOver.ofAlgSpace M))
      (hπ : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left π.left)
      (g : StackOver.Hom X Rep(F.over)),
    let map := StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map i)
    (∀ U z, pt(map,U).obj (pt(g,U).obj z) = pt(f (Fin.last m),U).obj z) →
    let A := complexAlgebraicSpaceRealization.obj M
    letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
    letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
    let ev := fun (Z : Over S) (g : StackOver.Hom X Rep(Z)) =>
      (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hX π hπ g).val).hom
    ∀ (he : ∀ a (q : ℂˣ) (v : A), ev Y.over (f a) (q • v) = q • ev Y.over (f a) v)
      (coeff : K₁ →+* Laur),
    let Q := trivialEquivariantDMStack B₁ hX 1
    ∀ (x : LocalizedEquivariantChow Q) (cap : Fin (m+1) → Module.End K₁ (LocalizedEquivariantChow Q))
      (ψ : (Module.End K₁ (LocalizedEquivariantChow Q))ˣ)
      (H : (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → Laur),
    let pull := fun a l => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (ev Y.over (f a)) (he a) (b l))
    let z := fun (k : Fin m → ℕ) (t : ℤ) =>
      localizedTrivialActionBettiCycleClass 1 B₁ hX proper π hπ coeff
        ((↑(ψ ^ (-t - 1)) : Module.End K₁ (LocalizedEquivariantChow Q))
          (((List.ofFn fun a : Fin m => cap a.castSucc ^ k a).reverse.prod) x))
    (∀ idx k t, H idx k t = bigJFixed_componentScalar A (z k t)
      (List.ofFn fun a => pull a (idx a)).prod) →
    ∀ (k : Fin m → ℕ) (w : Fin m → Fin N),
    ∃ (L : SmoothProjectiveComplexVariety) (D : ℕ) (a : L.over ⟶ F.over)
        (p : Fin m → (L.over ⟶ Y.over)) (h : StackOver.Hom X (schemeOverStack L.over))
        (P : Polynomial (OrdinaryCohomologyRing (ComplexPoint L.over) ℂ)),
      Flat a.left ∧ (∃ l, SmoothOfRelativeDimension l a.left) ∧ IsProper a.left ∧ SmoothOfRelativeDimension D L.over.hom ∧
      (∀ V z, (pt(h,V).obj z).down.as ≫ a.left = (pt(g,V).obj z).down.as ∧
        ∀ i, (pt(h,V).obj z).down.as ≫ (p i).left = (pt(f i.castSucc,V).obj z).down.as) ∧
      P.map (ordinaryCohomologyParity (ComplexPoint L.over)).toRingEquiv.toRingHom =
        (-1 : ℂ)^(∑ i, δ (w i)) • P ∧
      (∀ {B : StackOver S} (hB : IsSeparatedDMFiniteType B)
        {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom B (StackOver.ofAlgSpace M))
        (hc : coarseModuliSpaceDMStack B hB.1 hB.2.1 hB.2.2 M.left π.left)
        (r : StackOver.Hom B Rep(L.over)) (e : Fin m → StackOver.Hom B Rep(Y.over)),
      let A := complexAlgebraicSpaceRealization.obj M
      letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
      letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
      let ev := fun (Z : Over S) (u : StackOver.Hom B Rep(Z)) =>
        (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
          (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
          (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hB π hc u).val).hom
      (∀ i z, (pt(r,⟨op S⟩).obj z).down.as ≫ (p i).left = (pt(e i,⟨op S⟩).obj z).down.as) →
      ∀ (he : ∀ i (t : ℂˣ) (x : A), ev Y.over (e i) (t • x) = t • ev Y.over (e i) x),
        P.map (ordinaryCohomologyPullback ℂ (ev L.over r)).toRingHom =
          (List.ofFn fun i => (borelTrivialActionPolynomialEquiv A (fun _ _ => rfl)).symm
            (borelCohomologyRingPullback (R := ℂ) (ev Y.over (e i)) (he i) (b (w i)))).prod) ∧
    let R := Module.End K₁ (LocalizedEquivariantChow Q)
    let op := fun t : ℕ => (-1 : R)^(t+1) *
      (↑(ψ ^ (-(t : ℤ) - 1)) : R) * (List.ofFn fun a : Fin m => cap a.castSucc ^ k a).reverse.prod
    let val := fun t p => bigJFixed_componentScalar A
      (localizedTrivialActionBettiCycleClass 1 B₁ hX proper π hπ coeff (op t x))
      (Polynomial.map (ordinaryCohomologyPullback ℂ (ev L.over h)).toRingHom p)
    ∃ arm : ℕ → I → Laur, ∀ (t : ℕ) (r : I),
    val t (P * Polynomial.C (ordinaryCohomologyPullback ℂ (Point.continuousMap a) (φ r))) =
      (-1 : Laur)^(t+1) * arm t r ∧
    (-1 : Laur)^(t+1) * (∑ j, (-1 : Laur)^δ j *
      H (Fin.snoc (α := fun _ => Fin N) w j) k t * coord (bd j) r) =
    (-1 : Laur)^(t+1) * ∑ l, (-1 : Laur)^deg l *
      TensorProduct.rid ℂ Laur ((φ.coord r).lTensor Laur
        (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ l))) * arm t l := by
  classical
  intro Y actY
  let : MulAction (𝟙_ (Over S) ⟶ (T₀).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let act : ModObj (T).X Y.over := liftedTorusModObj Y.over
  intro F i hi hf Wt hw V hV
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro heq B res I _ _ φ N
  let : Module Λ B := Module.compHom B
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro b bd hbd δ hb deg hφ coord hT ρ m β
  let : ModObj (T).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.val.hom.hom Y.over
  intro Z π₀ c inc B₁ X hX f proper M π hπ g map hg A
  let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  intro ev he coeff Q x cap ψ H pull z hH k w
  obtain ⟨L,D,a,p,h,P,flat,sm,pr,dim,hg',par,word,hp⟩ :=
    bigJFixed_cap_arm Y hT ρ m β π₀ inc F g (fun i => b (w i)) (fun i => δ (w i))
      (fun i => hb (w i))
  refine ⟨L,D,a,p,h,P,flat,sm,pr,dim,hg',par,word,?_⟩
  exact bigJFixed_signed_metric Y F i hf hw V hV heq φ b bd hbd δ hb deg hφ
    B₁ hX proper π hπ f g hg he coeff x cap ψ H hH k w L a h P
    (hp hX π hπ (fun i => he i.castSucc))
end HodgeAtoms
