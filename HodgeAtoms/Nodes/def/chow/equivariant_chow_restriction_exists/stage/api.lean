module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.descended_op
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_transport
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induction_comparison
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped DirectSum MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}
local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
set_option quotPrecheck false in
local notation "Q" W:max => stackActionQuotient (Torus r) (W).stack (W).action
set_option quotPrecheck false in
local notation "Mix" a:max Z:max =>
  (a).mixed (stackActionQuotientForget (Torus s) (Z).stack (Z).action)
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Compute one graded component using a linear operation on a mixed space. -/
def stageRestrict (Z : AffineEquivariantDMStack k s) (j p : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) s j Z.toStackOver.chowDimension)
    (ha : Z.toStackOver.chowDimension - (j - p) < a.codim)
    (D : rationalChowGroup (Mix a Z).X (j + a.pair.dimension - s) →ₗ[ℚ]
      rationalChowGroup (Mix a Z).X (j + a.pair.dimension - s - p)) :
    EquivariantChowGroup Z j →ₗ[ℚ] EquivariantChowGroup Z (j - p) :=
  (equivariantChowEval Z (j - p) hZ
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩).symm.toLinearMap.comp
      ((rationalChowReindex (X := (Mix a Z).X)
        (by omega : j + a.pair.dimension - s - p = j - p + a.pair.dimension - s)).comp
          (D.comp (equivariantChowEval Z j hZ a).toLinearMap))

theorem stageRestrict_eval (Z : AffineEquivariantDMStack k s) (j p : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) s j Z.toStackOver.chowDimension)
    (ha : Z.toStackOver.chowDimension - (j - p) < a.codim)
    (D : rationalChowGroup (Mix a Z).X (j + a.pair.dimension - s) →ₗ[ℚ]
      rationalChowGroup (Mix a Z).X (j + a.pair.dimension - s - p))
    (x : EquivariantChowGroup Z j) :
    equivariantChowEval Z (j - p) hZ ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
        (stageRestrict Z j p hZ a ha D x) =
      rationalChowReindex (by omega : j + a.pair.dimension - s - p = j - p + a.pair.dimension - s)
        (D (equivariantChowEval Z j hZ a x)) :=
  LinearEquiv.apply_symm_apply _ _

theorem torsorComp_inc_reindex (W : AffineEquivariantDMStack k r)
    (M : StackOver (Spec (CommRingCat.of k))) (hM : IsSeparatedDMFiniteType M)
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (Q W) M) (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    {m n : ℤ} (h : m = n) (x : rationalChowGroup M.X m) :
    inc[W, n + r] (torsorComp W M hM hW e he n (rationalChowReindex h x)) =
      inc[W, m + r] (torsorComp W M hM hW e he m x) := by
  subst n
  rw [rationalChowReindex_self]

/-- The testwise transport equation is precisely the stage formula for the descended operation. -/
theorem equivariantChowTransport_iff_stageRestrict
    {X : AffineEquivariantDMStack k r} {p : ℤ} (c : EquivariantOperationalChowClass X p)
    (Z : AffineEquivariantDMStack k s) (j : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (a : EdidinGrahamStablePair (K := k) s j Z.toStackOver.chowDimension)
    (ha : Z.toStackOver.chowDimension - (j - p) < a.codim)
    (w : EquivariantChowTest X) (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
    (e : StackOver.Hom (Q w.source) (Mix a Z))
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (u : Module.End ℚ (equivariantChowTotalModule Z : Type _)) :
    EquivariantChowTransport Z w.source j p a.pair.dimension
      (equivariantChowInducedTestComparison Z w.source j a hZ hW e he)
      (equivariantChowInducedTestComparison Z w.source (j - p)
        ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ hZ hW e he)
      u (c.val w) ↔
    ∀ x : EquivariantChowGroup Z j, u (inc[Z, j] x) =
      inc[Z, j - p] (stageRestrict Z j p hZ a ha
        (torsorChowOperation c w.source w.hom (Mix a Z) ((Z.comparisons j).mixedDM a)
          hW e he (j + a.pair.dimension - s)) x) := by
  let D := torsorChowOperation c w.source w.hom (Mix a Z) ((Z.comparisons j).mixedDM a)
    hW e he (j + a.pair.dimension - s)
  let B := stageRestrict Z j p hZ a ha D
  let F := equivariantChowInducedTestComparison Z w.source j a hZ hW e he
  let G := equivariantChowInducedTestComparison Z w.source (j - p)
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩ hZ hW e he
  have eqn (x : EquivariantChowGroup Z j) :
      c.val w (inc[w.source, j + a.pair.dimension - s + r] (F x)) =
        inc[w.source, j - p + a.pair.dimension - s + r] (G (B x)) := by
    let a' : EdidinGrahamStablePair (K := k) s (j - p) Z.toStackOver.chowDimension :=
      ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
    let n : ℤ := j + a.pair.dimension - s
    let m : ℤ := j - p + a.pair.dimension - s
    let t := torsorComp w.source (Mix a Z) ((Z.comparisons j).mixedDM a) hW e he
    let y := equivariantChowEval Z j hZ a x
    have h₁ : F x = t n y := by
      unfold F
      rw [equivariantChowInducedTestComparison_eq_trans]
      rfl
    have h₂ : G (B x) = t m (equivariantChowEval Z (j - p) hZ a' (B x)) := by
      exact DFunLike.congr_fun (equivariantChowInducedTestComparison_eq_trans Z w.source
        (j - p) a' hZ hW e he) (B x)
    rw [h₁, h₂]
    refine (torsorChowOperation_spec c w.source w.hom (Mix a Z) ((Z.comparisons j).mixedDM a)
      hW e he n y).trans ?_
    refine (torsorComp_inc_reindex w.source (Mix a Z) ((Z.comparisons j).mixedDM a)
      hW e he (show n - p = m by unfold n m; omega) (D y)).symm.trans ?_
    exact congrArg (fun z => inc[w.source, m + r] (t m z)) (stageRestrict_eval Z j p hZ a ha D x).symm
  constructor
  · intro h x
    obtain ⟨y, hy, hy'⟩ := h x
    have ey : y = B x := by
      apply G.injective
      apply DirectSum.of_injective (β := fun i => EquivariantChowGroup w.source i)
        (j - p + a.pair.dimension - s + r)
      exact hy'.symm.trans (eqn x)
    exact Eq.trans hy (congrArg (inc[Z, j - p]) ey)
  · intro h x
    exact ⟨B x, h x, eqn x⟩

end HodgeAtoms.Stack
