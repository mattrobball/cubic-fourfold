module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.stage.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {s : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin s))
set_option quotPrecheck false in
local notation "qMap" Z:max => stackActionQuotientForget Tgrp (Z).stack (Z).action

theorem equivariantChowEval_common (Z : AffineEquivariantDMStack k s) (j : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (a b : EdidinGrahamStablePair (K := k) s j Z.toStackOver.chowDimension)
    (x : EquivariantChowGroup Z j) :
    (Z.comparisons j).fstPullback a b (equivariantChowEval Z j hZ a x) =
      (Z.comparisons j).sndPullback a b (equivariantChowEval Z j hZ b x) := by
  rw [equivariantChowEval_apply, equivariantChowEval_apply]
  have hx : ∀ a b, (Z.comparisons j).fstPullback a b (x.val a) =
      (Z.comparisons j).sndPullback a b (x.val b) := by
    have h := x.property
    simp only [equivariantChowGroup_eq_of_nonempty Z j hZ] at h
    exact h
  exact hx a b

theorem rationalChowOperation_reindex {Y : StackInGroupoids.{u}} {p : ℤ}
    (D : ∀ n : ℤ, rationalChowGroup Y n →ₗ[ℚ] rationalChowGroup Y (n - p))
    {m n : ℤ} (h : m = n) (x : rationalChowGroup Y m) :
    D n (rationalChowReindex h x) =
      rationalChowReindex (congrArg (· - p) h) (D m x) := by
  subst n
  rfl

/-- Flat compatibility on the common mixed space identifies the two stage maps. -/
theorem stageRestrict_independent (Z : AffineEquivariantDMStack k s) (j p : ℤ)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
    (a b : EdidinGrahamStablePair (K := k) s j Z.toStackOver.chowDimension)
    (ha : Z.toStackOver.chowDimension - (j - p) < a.codim)
    (hb : Z.toStackOver.chowDimension - (j - p) < b.codim)
    (A : rationalChowGroup (a.mixed (qMap Z)).X (j + a.pair.dimension - s) →ₗ[ℚ]
      rationalChowGroup (a.mixed (qMap Z)).X (j + a.pair.dimension - s - p))
    (B : rationalChowGroup (b.mixed (qMap Z)).X (j + b.pair.dimension - s) →ₗ[ℚ]
      rationalChowGroup (b.mixed (qMap Z)).X (j + b.pair.dimension - s - p))
    (D : ∀ n : ℤ, rationalChowGroup (a.common b (qMap Z)).X n →ₗ[ℚ]
      rationalChowGroup (a.common b (qMap Z)).X (n - p)) :
    let H := Z.comparisons j
    let n := j + (a.pair.dimension : ℤ) - s
    let m := j + (b.pair.dimension : ℤ) - s
    let F := rationalChowFlatPullback (H.comparisonDM a b) (H.mixedDM a)
      (a.commonFst b (qMap Z)) (H.fstFlat a b) b.pair.dimension (H.fstDim a b)
    let G := rationalChowFlatPullback (H.comparisonDM a b) (H.mixedDM b)
      (a.commonSnd b (qMap Z)) (H.sndFlat a b) a.pair.dimension (H.sndDim a b)
    (∀ x, D (n + b.pair.dimension) (F n x) =
      rationalChowReindex (by omega : n - p + b.pair.dimension = n + b.pair.dimension - p)
        (F (n - p) (A x))) →
    (∀ x, D (m + a.pair.dimension) (G m x) =
      rationalChowReindex (by omega : m - p + a.pair.dimension = m + a.pair.dimension - p)
        (G (m - p) (B x))) →
    stageRestrict Z j p hZ a ha A = stageRestrict Z j p hZ b hb B := by
  intro H n m F G hA hB
  let a' : EdidinGrahamStablePair (K := k) s (j - p) Z.toStackOver.chowDimension :=
    ⟨a.codim, ha, a.pair, a.classifying, a.classifies⟩
  let b' : EdidinGrahamStablePair (K := k) s (j - p) Z.toStackOver.chowDimension :=
    ⟨b.codim, hb, b.pair, b.classifying, b.classifies⟩
  apply LinearMap.ext
  intro x
  apply (equivariantChowEval Z (j - p) hZ a').injective
  have hinj : Function.Injective ((Z.comparisons (j - p)).fstPullback a' b') :=
    ((egPairPullbacksBijective s Z.stack Z.action Z.isDM (j - p)
    (Z.comparisons (j - p)) hZ).1 a' b').1
  apply hinj
  refine Eq.trans ?_ (equivariantChowEval_common Z (j - p) hZ a' b'
    (stageRestrict Z j p hZ b hb B x)).symm
  let x₁ := equivariantChowEval Z j hZ a x
  let x₂ := equivariantChowEval Z j hZ b x
  let n' := j - p + (a.pair.dimension : ℤ) - s
  let m' := j - p + (b.pair.dimension : ℤ) - s
  have en : n - p = n' := by unfold n n'; omega
  have em : m - p = m' := by unfold m m'; omega
  have ein : m + a.pair.dimension = n + b.pair.dimension := by unfold n m; omega
  have eout : m' + a.pair.dimension = n' + b.pair.dimension := by unfold n' m'; omega
  have hx : F n x₁ = rationalChowReindex ein (G m x₂) := by
    have h := equivariantChowEval_common Z j hZ a b x
    rw [EdidinGrahamChowComparisons.fstPullback_def,
      EdidinGrahamChowComparisons.sndPullback_def, LinearMap.comp_apply] at h
    exact h
  have hd := (hA x₁).symm.trans ((congrArg (D _) hx).trans
    ((rationalChowOperation_reindex D ein (G m x₂)).trans
      (congrArg (rationalChowReindex (X := (a.common b (qMap Z)).X)
        (congrArg (· - p) ein)) (hB x₂))))
  have hc := congrArg (rationalChowReindex (X := (a.common b (qMap Z)).X)
    (show n + b.pair.dimension - p = n' + b.pair.dimension by unfold n n'; omega)) hd
  simp only [rationalChowReindex_trans_apply] at hc
  refine (congrArg ((Z.comparisons (j - p)).fstPullback a' b')
    (stageRestrict_eval Z j p hZ a ha A x)).trans ?_
  refine Eq.trans ?_ (congrArg ((Z.comparisons (j - p)).sndPullback a' b')
    (stageRestrict_eval Z j p hZ b hb B x)).symm
  rw [EdidinGrahamChowComparisons.fstPullback_def,
    EdidinGrahamChowComparisons.sndPullback_def]
  change F n' (rationalChowReindex en (A x₁)) =
    rationalChowReindex eout (G m' (rationalChowReindex em (B x₂)))
  refine (rationalChowFlatPullback_reindex _ _ _ (H.fstFlat a b) _ (H.fstDim a b)
    en (A x₁)).trans ?_
  refine hc.trans ?_
  have hg := rationalChowFlatPullback_reindex (H.comparisonDM a b) (H.mixedDM b)
    (a.commonSnd b (qMap Z)) (H.sndFlat a b) _ (H.sndDim a b) em (B x₂)
  exact (rationalChowReindex_trans_apply _ eout _).symm.trans
    (congrArg (rationalChowReindex eout) hg.symm)

end HodgeAtoms.Stack
