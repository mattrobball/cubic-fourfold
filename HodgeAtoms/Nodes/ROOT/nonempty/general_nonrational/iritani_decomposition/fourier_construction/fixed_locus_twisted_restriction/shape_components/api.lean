module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_components
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_components

public section


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
/-- The identity required on each stable allocation of marks and degrees. -/
theorem bigJFixed_shapeStable_iff : bigJFixed_shapeStable ↔
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left],
        IsTorusFixedComponent Y F i →
      ∀ {Wt : Finset ℤ} (hw : 0 ∉ Wt) (V : Wt → FiniteLocallyFreeSheaf F.scheme),
        IsNormalWeightDecomposition Y F i Wt V →
      ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
        (deg : ν → ℕ), (∀ j, φ j ∈ DirectSum.summand ℂ (cohomologyPart F) (deg j)) →
        letI : MulAction ℂˣ (ComplexPoint F.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint F.over)
        let _H := CohomologyRing F
        ∀ (heq : ∀ (t : ℂˣ) (q : ComplexPoint F.over),
            Point.continuousMap i (t • q) = t • Point.continuousMap i q)
          {N : ℕ},
        let M := BorelCohomologyRing (ComplexPoint Y.over) ℂ
        letI : Module (Polynomial ℂ) M := Module.compHom M (Polynomial.aeval (R := ℂ)
          (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
        ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) M) (δ : Fin N → ℕ) (bd : Fin N → M),
        (∀ i k, k ≠ δ i → (b i) k = 0) →
        (∀ i j, IsGeometricBorelDescendantValue Y 3 0 ![b j, bd i, 1] (fun _ => 0)
          (if i = j then 1 else 0)) →
        let Γ := effectiveNumericalCurveClasses Y.over.hom
        ∀ (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ), IsBigJFixedInverse Y b D →
        let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
        let emb := numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i)
        ∀ j : ℕ,
        let res := fun x : M => E.symm (borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap i) heq x)
        ∀ (p : ℕ), p < 2 → ∀ c : Fin N → Polynomial ℂ,
          (∀ l, δ l % 2 ≠ p → c l = 0) →
        ∀ (m₀ : ℕ) (d₀ : Γ), (d₀ ≠ 0 ∨ 3 ≤ m₀+1) →
        let Centre := effectiveNumericalCurveClasses F.over.hom
        let coord := fun (x : M) (r : ν) => TensorProduct.rid ℂ (LaurentPolynomial ℂ)
          ((φ.coord r).lTensor (LaurentPolynomial ℂ)
            (TauCeti.toLaurentTensor ℂ (CohomologyRing F) (res x)))
          ∀ (s : ℕ) (e : Centre) (σ : Fin m₀ → Fin s) (d : Fin s → Γ)
            (w : Fin m₀ → Fin N) (k : Fin m₀ → ℕ),
          let I := ↥(representedStableMapNumericalFiber Y d₀)
          ∀ (C : I → Type) [∀ a, Fintype (C a)] (selected : ∀ a, C a → Prop)
            (fixed : ∀ a, C a → Laur),
          (∀ a, bigJFixed_shapeComponents Y F i b (∑ l, c l • b l) m₀ a.val.2 e σ d w
            (Fin.snoc (α := fun _ => ℕ) k j) (C a) (selected a) (fixed a)) →
          let good := (e ≠ 0 ∨ 3 ≤ s + 1) ∧ (show Γ from emb e) + ∑ i, d i = d₀

          good → ∀ {q : ℕ} (u : Fin q ↪ Fin s),
          (∀ i, i ∉ Set.range u ↔ (univ.filter fun a => σ a = i).card = 1 ∧ d i = 0) →
          let last := coord (∑ l, c l • b l)
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let _ord := fun i => (slots i).orderEmbOfFin rfl
    ∀ _stable : ∀ l, d (u l) ≠ 0 ∨ 3 ≤ (slots (u l)).card + 1,

    let count := (univ.filter fun τ : Equiv.Perm (Fin s) =>
      τ ∘ σ = σ ∧ d ∘ τ.symm = d).card
    (∑ a, ∑ c, if selected a c then (count : ℚ) • fixed a c else 0) =
      ∑ᶠ t, bigJFixed_rawContraction (Γ := ↥Γ) (Centre := ↥Centre) (ν := ν) (N := N)
        emb δ (fun l => coord (b l)) (fun l => coord (bd l)) last D
        (fun s d u => eulerNormalizationTwistedCorrelator F hw V s d (fun i => φ (u i)))
        m₀ d₀ j w k s e t σ d := Iff.rfl

end HodgeAtoms
