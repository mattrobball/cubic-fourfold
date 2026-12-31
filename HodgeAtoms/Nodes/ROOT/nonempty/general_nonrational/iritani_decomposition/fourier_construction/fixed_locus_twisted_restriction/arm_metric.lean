module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_tuples
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.inverse_component
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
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

/-- Evaluate the occupied coordinate of an incident inverse component for
every smoothing power using the same corrected cycle and endpoint. -/
theorem bigJFixed_arm_metric :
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

    ∀ (B₁ : FppfSliceStack S),
    let X := StackOver.ofSlice B₁.val B₁.property.1 B₁.property.2
    ∀ (hX : IsSeparatedDMFiniteType X) (proper : dmFiniteTypeProperStacks.IsProperStack X)
      {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom X (StackOver.ofAlgSpace M))
      (hπ : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left π.left)
      {m : ℕ} (f : Fin (m+1) → StackOver.Hom X Rep(Y.over))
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
    ∀ (k : Fin m → ℕ) (w : Fin m → Fin N) (t : ℕ) (r : I),
    let arm := fun l => bigJFixed_componentScalar A (z k t)
      ((List.ofFn fun a : Fin m => pull a.castSucc (w a)).prod *
        Polynomial.C (ordinaryCohomologyPullback ℂ (ev F.over g) (φ l)))
    (-1 : Laur)^(t+1) * (∑ j, (-1 : Laur)^δ j *
      H (Fin.snoc (α := fun _ => Fin N) w j) k t * coord (bd j) r) =
    (-1 : Laur)^(t+1) * ∑ l, (-1 : Laur)^deg l *
      TensorProduct.rid ℂ Laur ((φ.coord r).lTensor Laur
        (equivariantEulerClass F hw V * (1 ⊗ₜ[ℂ] dualVectors F φ l))) * arm l := by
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
  intro b bd hbd δ hb deg hφ coord B₁ X hX proper M π hπ m f g map hg A
  let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  intro ev he coeff Q x cap ψ H pull z hH k w t r arm
  refine congrArg ((-1 : Laur)^(t+1) * ·) ?_
  refine (bigJFixed_inverse_component Y F i hf hw V hV heq φ b bd hbd δ hb deg hφ
    hX π hπ f he (z k t) w (fun j => H (Fin.snoc (α := fun _ => Fin N) w j) k t)
    (fun j => hH _ _ _) r).2 g ?_
  intro y
  have hh := hg ⟨op S⟩ y
  dsimp only [map] at hh
  rw [StackOver.ofAlgSpaceMap_left] at hh
  exact congrArg (fun z => z.down.as) hh

end HodgeAtoms
