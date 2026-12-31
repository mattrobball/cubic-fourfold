module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.is_basis_supported
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.IsSubstitutionEquivariant
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Order.Ring.Prod
import Mathlib.Algebra.Order.Star.Prod
import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Reproducing
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Discrete.SumsProducts
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Order.LowerUpperTopology
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Closeds
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The `Ψ` part of Iritani's Corollary 11, in the abstract: let `Ψ : V ⊗ T ≃ (V_X ⊗ T) × (V_Z ⊗ T)^m`
be `T`-linear, `σ₀` an algebra map of `T`, and `G` a family of quadruples `(M, M_X, M_Z, σ)`, each
making `Ψ` equivariant (`IsSubstitutionEquivariant`), with `σ₀ ∘ σ = σ₀`, with the columns of `M`,
`M_X`, `M_Z` at `S`, `S_X`, `S_Z` unit vectors, and such that vectors fixed by all `M` are supported
on `S` and pairs fixed by all `(M_X, M_Z)` are supported on `S_X`, `S_Z`. Then after `σ₀`, `Ψ` and
`Ψ⁻¹` map vectors supported on the index sets to vectors supported on the index sets. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.psi_restriction"]
theorem psi_restriction_supported {T V VX VZ : Type} [Ring T] [Algebra ℂ T]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ]
    {J JX JZ : Type} [Fintype J] [DecidableEq J] [Fintype JX] [DecidableEq JX]
    [Fintype JZ] [DecidableEq JZ] {m : ℕ}
    (c : Module.Basis J ℂ V) (cX : Module.Basis JX ℂ VX) (cZ : Module.Basis JZ ℂ VZ)
    (S : Finset J) (SX : Finset JX) (SZ : Finset JZ)
    (τc : JX → T) (ςc : Fin m → JZ → T)
    (Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T))
    (hΨ : ∀ (f : T) (y : V ⊗[ℂ] T),
      Ψ (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
        (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Ψ y).1,
          fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Ψ y).2 j)))
    (σ₀ : T →ₐ[ℂ] T)
    (G : Set (Matrix J J ℂ × Matrix JX JX ℂ × Matrix JZ JZ ℂ × (T →ₐ[ℂ] T)))
    (hequiv : ∀ g ∈ G, IsSubstitutionEquivariant c cX cZ g.2.2.2 g.1 g.2.1 g.2.2.1 τc ςc Ψ)
    (habs : ∀ g ∈ G, σ₀.comp g.2.2.2 = σ₀)
    (hcol : ∀ g ∈ G, (∀ α ∈ S, ∀ β, g.1 β α = if β = α then 1 else 0) ∧
      (∀ i ∈ SX, ∀ k, g.2.1 k i = if k = i then 1 else 0) ∧
      ∀ l ∈ SZ, ∀ k, g.2.2.1 k l = if k = l then 1 else 0)
    (hsrc : ∀ v : J → T, (∀ g ∈ G, ∀ β, ∑ α, g.1 β α • v α = v β) → ∀ β ∉ S, v β = 0)
    (htgt : ∀ (v : JX → T) (w : Fin m → JZ → T),
      (∀ g ∈ G, (∀ i, ∑ k, g.2.1 i k • v k = v i) ∧ ∀ j l, ∑ k, g.2.2.1 l k • w j k = w j l) →
      (∀ i ∉ SX, v i = 0) ∧ ∀ j, ∀ l ∉ SZ, w j l = 0) :
    (∀ y, IsBasisSupported c S y →
      IsBasisSupported cX SX (LinearMap.lTensor VX σ₀.toLinearMap (Ψ y).1) ∧
        ∀ j, IsBasisSupported cZ SZ (LinearMap.lTensor VZ σ₀.toLinearMap ((Ψ y).2 j))) ∧
    ∀ w : (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T),
      IsBasisSupported cX SX w.1 → (∀ j, IsBasisSupported cZ SZ (w.2 j)) →
        IsBasisSupported c S (LinearMap.lTensor V σ₀.toLinearMap (Ψ.symm w)) := by
  classical
  have hmatrixCoord :
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
        {J : Type} [Fintype J] [DecidableEq J] (c : Module.Basis J ℂ W)
        (M : Matrix J J ℂ) (y : W ⊗[ℂ] T) (i : J),
        TensorProduct.lid ℂ T (LinearMap.rTensor T (c.coord i)
          (LinearMap.rTensor T (Matrix.toLin c c M) y)) =
        ∑ α, M i α • TensorProduct.lid ℂ T
          (LinearMap.rTensor T (c.coord α) y) := by
    intro W _ _ J _ _ c M y i
    induction y using TensorProduct.inductionOn with
    | tmul v t =>
        simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
          Module.Basis.coord_apply]
        rw [Matrix.repr_toLin]
        rw [Matrix.mulVec_apply_eq_sum, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro α _
        rw [mul_smul]
    | add x y hx hy =>
        simp only [map_add, hx, hy]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro α _
        rw [smul_add]
  have hcoordSigma :
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
        {J : Type} [Fintype J] [DecidableEq J] (c : Module.Basis J ℂ W)
        (σ : T →ₐ[ℂ] T) (y : W ⊗[ℂ] T) (i : J),
        TensorProduct.lid ℂ T (LinearMap.rTensor T (c.coord i)
          (LinearMap.lTensor W σ.toLinearMap y)) =
        σ (TensorProduct.lid ℂ T (LinearMap.rTensor T (c.coord i) y)) := by
    intro W _ _ J _ _ c σ y i
    induction y using TensorProduct.inductionOn with
    | tmul v t => simp [map_smul]
    | add x y hx hy => simp [hx, hy]
  have hcommute :
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
        (σ : T →ₐ[ℂ] T) (f : W →ₗ[ℂ] W) (z : W ⊗[ℂ] T),
        LinearMap.lTensor W σ.toLinearMap (LinearMap.rTensor T f z) =
          LinearMap.rTensor T f (LinearMap.lTensor W σ.toLinearMap z) := by
    intro W _ _ σ f z
    induction z using TensorProduct.inductionOn with
    | tmul w t => simp
    | add x y hx hy => simp [hx, hy]
  have habsorb :
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
        (σ : T →ₐ[ℂ] T) (hσ : σ₀.comp σ = σ₀) (z : W ⊗[ℂ] T),
        LinearMap.lTensor W σ₀.toLinearMap
            (LinearMap.lTensor W σ.toLinearMap z) =
          LinearMap.lTensor W σ₀.toLinearMap z := by
    intro W _ _ σ hσ z
    induction z using TensorProduct.inductionOn with
    | tmul w t => simp [← AlgHom.comp_apply, hσ]
    | add x y hx hy => simp [hx, hy]
  have hPsiAbsorb :
      ∀ (σ : T →ₐ[ℂ] T) (hσ : σ₀.comp σ = σ₀) (y : V ⊗[ℂ] T),
        (LinearMap.lTensor VX σ₀.toLinearMap
            (Ψ (LinearMap.lTensor V σ.toLinearMap y)).1,
          fun j => LinearMap.lTensor VZ σ₀.toLinearMap
            ((Ψ (LinearMap.lTensor V σ.toLinearMap y)).2 j)) =
        (LinearMap.lTensor VX σ₀.toLinearMap (Ψ y).1,
          fun j => LinearMap.lTensor VZ σ₀.toLinearMap ((Ψ y).2 j)) := by
    intro σ hσ y
    have hmul : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (f : T)
        (z : W ⊗[ℂ] T),
        LinearMap.lTensor W σ₀.toLinearMap
            (LinearMap.lTensor W (LinearMap.mulLeft ℂ f) z) =
          LinearMap.lTensor W (LinearMap.mulLeft ℂ (σ₀ f))
            (LinearMap.lTensor W σ₀.toLinearMap z) := by
      intro W _ _ f z
      induction z using TensorProduct.inductionOn with
      | tmul w t => simp [map_mul]
      | add x y hx hy => simp [hx, hy]
    induction y using TensorProduct.inductionOn with
    | tmul v t =>
        have hbase : v ⊗ₜ[ℂ] t =
            LinearMap.lTensor V (LinearMap.mulLeft ℂ t) (v ⊗ₜ[ℂ] (1 : T)) := by
          simp
        have hsub : LinearMap.lTensor V σ.toLinearMap (v ⊗ₜ[ℂ] t) =
            LinearMap.lTensor V (LinearMap.mulLeft ℂ (σ t))
              (v ⊗ₜ[ℂ] (1 : T)) := by
          simp
        rw [hsub, hΨ, hbase, hΨ]
        apply Prod.ext
        · simp [hmul, ← AlgHom.comp_apply, hσ]
        · funext j
          simp [hmul, ← AlgHom.comp_apply, hσ]
    | add x y hx hy =>
        simp only [map_add]
        apply Prod.ext
        · simp only [Prod.fst_add, map_add]
          exact congrArg₂ (· + ·) (congrArg Prod.fst hx) (congrArg Prod.fst hy)
        · funext j
          simp only [Prod.snd_add, Pi.add_apply, map_add]
          exact congrArg₂ (· + ·)
            (congrFun (congrArg Prod.snd hx) j) (congrFun (congrArg Prod.snd hy) j)
  have hinverseZero :
      ∀ (σ : T →ₐ[ℂ] T)
        (w : (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T)),
        LinearMap.lTensor VX σ.toLinearMap w.1 = 0 →
        (∀ j, LinearMap.lTensor VZ σ.toLinearMap (w.2 j) = 0) →
        LinearMap.lTensor V σ.toLinearMap (Ψ.symm w) = 0 := by
    intro σ w hwX hwZ
    have hmul :
        ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (f : T) (z : W ⊗[ℂ] T),
          LinearMap.lTensor W σ.toLinearMap
              (LinearMap.lTensor W (LinearMap.mulLeft ℂ f) z) =
            LinearMap.lTensor W (LinearMap.mulLeft ℂ (σ f))
              (LinearMap.lTensor W σ.toLinearMap z) := by
      intro W _ _ f z
      induction z using TensorProduct.inductionOn with
      | tmul w t => simp [map_mul]
      | add x y hx hy => simp [hx, hy]
    have hcoord :
        ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
          {J : Type} [Fintype J] [DecidableEq J] (c : Module.Basis J ℂ W)
          (i : J) (z : W ⊗[ℂ] T),
          TensorProduct.lid ℂ T (LinearMap.rTensor T (c.coord i)
            (LinearMap.lTensor W σ.toLinearMap z)) =
          σ (TensorProduct.lid ℂ T (LinearMap.rTensor T (c.coord i) z)) := by
      intro W _ _ J _ _ c i z
      induction z using TensorProduct.inductionOn with
      | tmul v t => simp [map_smul]
      | add x y hx hy => simp [hx, hy]
    have hzero :
        ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
          {J : Type} [Fintype J] [DecidableEq J] (c : Module.Basis J ℂ W)
          (z : W ⊗[ℂ] T), LinearMap.lTensor W σ.toLinearMap z = 0 →
            ∀ i, σ (TensorProduct.lid ℂ T (LinearMap.rTensor T (c.coord i) z)) = 0 := by
      intro W _ _ J _ _ c z hz i
      rw [← hcoord W c i z, hz]
      simp
    have hrepr :
        ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
          {J : Type} [Fintype J] [DecidableEq J] (c : Module.Basis J ℂ W)
          (z : W ⊗[ℂ] T),
          z = ∑ i, c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
            (LinearMap.rTensor T (c.coord i) z)) := by
      intro W _ _ J _ _ c z
      induction z using TensorProduct.inductionOn with
      | tmul v t =>
          conv_lhs => rw [← Module.Basis.sum_repr c v]
          rw [TensorProduct.sum_tmul]
          apply Finset.sum_congr rfl
          intro i _
          simp only [LinearMap.rTensor_tmul, Module.Basis.coord_apply,
            TensorProduct.lid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul]
      | add x y hx hy =>
          calc
            x + y =
                (∑ i, c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
                  (LinearMap.rTensor T (c.coord i) x))) +
                  ∑ i, c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
                    (LinearMap.rTensor T (c.coord i) y)) := by
                  exact congrArg₂ (· + ·) hx hy
            _ = ∑ i, (c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
                  (LinearMap.rTensor T (c.coord i) x)) +
                c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
                  (LinearMap.rTensor T (c.coord i) y))) := by
                  rw [Finset.sum_add_distrib]
            _ = ∑ i, c i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
                  (LinearMap.rTensor T (c.coord i) (x + y))) := by
                  apply Finset.sum_congr rfl
                  intro i _
                  simp only [map_add, TensorProduct.tmul_add]
    have hΨsymm : ∀ (f : T) (z : (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T)),
        Ψ.symm (LinearMap.lTensor VX (LinearMap.mulLeft ℂ f) z.1,
          fun j => LinearMap.lTensor VZ (LinearMap.mulLeft ℂ f) (z.2 j)) =
          LinearMap.lTensor V (LinearMap.mulLeft ℂ f) (Ψ.symm z) := by
      intro f z
      apply Ψ.injective
      rw [LinearEquiv.apply_symm_apply]
      simpa only [LinearEquiv.apply_symm_apply] using (hΨ f (Ψ.symm z)).symm
    have hsplit :
        w = (w.1, 0) + ∑ j, (0, fun k => if k = j then w.2 j else 0) := by
      apply Prod.ext
      · rw [Prod.fst_add, Prod.fst_sum]
        simp
      · funext k
        rw [Prod.snd_add, Prod.snd_sum]
        simp [Finset.sum_apply, Finset.sum_ite_eq]
    have hw := congrArg Ψ.symm hsplit
    simp only [map_add, map_sum] at hw
    rw [hw]
    rw [map_add, map_sum]
    have hXzero :
        LinearMap.lTensor V σ.toLinearMap (Ψ.symm (w.1, 0)) = 0 := by
      have hsplitX : (w.1, 0) = ∑ i,
          (cX i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
            (LinearMap.rTensor T (cX.coord i) w.1)), (0 : Fin m → VZ ⊗[ℂ] T)) := by
        apply Prod.ext
        · change w.1 = (∑ i,
            (cX i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
              (LinearMap.rTensor T (cX.coord i) w.1)), (0 : Fin m → VZ ⊗[ℂ] T))).1
          rw [Prod.fst_sum]
          exact hrepr VX cX w.1
        · change (0 : Fin m → VZ ⊗[ℂ] T) =
            (∑ i, (cX i ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
              (LinearMap.rTensor T (cX.coord i) w.1)), (0 : Fin m → VZ ⊗[ℂ] T))).2
          rw [Prod.snd_sum]
          simp
      have hx := congrArg Ψ.symm hsplitX
      simp only [map_sum] at hx
      rw [hx, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [show cX i ⊗ₜ[ℂ]
          (TensorProduct.lid ℂ T (LinearMap.rTensor T (cX.coord i) w.1)) =
          LinearMap.lTensor VX (LinearMap.mulLeft ℂ
            (TensorProduct.lid ℂ T (LinearMap.rTensor T (cX.coord i) w.1)))
            (cX i ⊗ₜ[ℂ] (1 : T)) by simp]
      rw [show Ψ.symm (LinearMap.lTensor VX (LinearMap.mulLeft ℂ
          (TensorProduct.lid ℂ T (LinearMap.rTensor T (cX.coord i) w.1)))
          (cX i ⊗ₜ[ℂ] (1 : T)), 0) =
        LinearMap.lTensor V (LinearMap.mulLeft ℂ
          (TensorProduct.lid ℂ T (LinearMap.rTensor T (cX.coord i) w.1)))
          (Ψ.symm (cX i ⊗ₜ[ℂ] (1 : T), 0)) by
        calc
          Ψ.symm (LinearMap.lTensor VX (LinearMap.mulLeft ℂ
              (TensorProduct.lid ℂ T (LinearMap.rTensor T (cX.coord i) w.1)))
              (cX i ⊗ₜ[ℂ] (1 : T)), 0) =
            Ψ.symm (LinearMap.lTensor VX (LinearMap.mulLeft ℂ
              (TensorProduct.lid ℂ T (LinearMap.rTensor T (cX.coord i) w.1)))
              (cX i ⊗ₜ[ℂ] (1 : T)), fun _ => 0) := by congr 1 <;> simp
          _ = LinearMap.lTensor V (LinearMap.mulLeft ℂ
              (TensorProduct.lid ℂ T (LinearMap.rTensor T (cX.coord i) w.1)))
              (Ψ.symm (cX i ⊗ₜ[ℂ] (1 : T), fun _ => 0)) :=
            hΨsymm
              (TensorProduct.lid ℂ T (LinearMap.rTensor T (cX.coord i) w.1))
              (cX i ⊗ₜ[ℂ] (1 : T), fun _ => 0)
          _ = LinearMap.lTensor V (LinearMap.mulLeft ℂ
              (TensorProduct.lid ℂ T (LinearMap.rTensor T (cX.coord i) w.1)))
              (Ψ.symm (cX i ⊗ₜ[ℂ] (1 : T), 0)) := by congr 2 <;> simp]
      rw [hmul, hzero VX cX w.1 hwX i]
      simp
    have hZzero :
        ∑ j, LinearMap.lTensor V σ.toLinearMap
          (Ψ.symm (0, fun k => if k = j then w.2 j else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have hsplitZ :
          ((0 : VX ⊗[ℂ] T), fun k => if k = j then w.2 j else 0) =
          ∑ l, ((0 : VX ⊗[ℂ] T), fun k => if k = j then
            cZ l ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
              (LinearMap.rTensor T (cZ.coord l) (w.2 j))) else 0) := by
        apply Prod.ext
        · change 0 = (∑ l, ((0 : VX ⊗[ℂ] T), fun k => if k = j then
            cZ l ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
              (LinearMap.rTensor T (cZ.coord l) (w.2 j))) else 0)).1
          rw [Prod.fst_sum]
          simp
        · funext k
          change (if k = j then w.2 j else 0) =
            (∑ l, ((0 : VX ⊗[ℂ] T), fun k => if k = j then
              cZ l ⊗ₜ[ℂ] (TensorProduct.lid ℂ T
                (LinearMap.rTensor T (cZ.coord l) (w.2 j))) else 0)).2 k
          rw [Prod.snd_sum, Finset.sum_apply]
          by_cases hk : k = j
          · subst k
            simp only [ite_true]
            exact hrepr VZ cZ (w.2 j)
          · simp [hk]
      have hz := congrArg Ψ.symm hsplitZ
      simp only [map_sum] at hz
      rw [hz, map_sum]
      apply Finset.sum_eq_zero
      intro l _
      rw [show cZ l ⊗ₜ[ℂ]
          (TensorProduct.lid ℂ T (LinearMap.rTensor T (cZ.coord l) (w.2 j))) =
          LinearMap.lTensor VZ (LinearMap.mulLeft ℂ
            (TensorProduct.lid ℂ T (LinearMap.rTensor T (cZ.coord l) (w.2 j))))
            (cZ l ⊗ₜ[ℂ] (1 : T)) by simp]
      have hmulZ : Ψ.symm (0, fun k => if k = j then
          LinearMap.lTensor VZ (LinearMap.mulLeft ℂ
            (TensorProduct.lid ℂ T (LinearMap.rTensor T (cZ.coord l) (w.2 j))))
            (cZ l ⊗ₜ[ℂ] (1 : T)) else 0) =
          LinearMap.lTensor V (LinearMap.mulLeft ℂ
            (TensorProduct.lid ℂ T (LinearMap.rTensor T (cZ.coord l) (w.2 j))))
            (Ψ.symm (0, fun k => if k = j then cZ l ⊗ₜ[ℂ] (1 : T) else 0)) := by
        calc
          Ψ.symm (0, fun k => if k = j then
              LinearMap.lTensor VZ (LinearMap.mulLeft ℂ
                (TensorProduct.lid ℂ T (LinearMap.rTensor T (cZ.coord l) (w.2 j))))
                (cZ l ⊗ₜ[ℂ] (1 : T)) else 0) =
            Ψ.symm
              (LinearMap.lTensor VX (LinearMap.mulLeft ℂ
                  (TensorProduct.lid ℂ T (LinearMap.rTensor T (cZ.coord l) (w.2 j)))) 0,
                fun k => LinearMap.lTensor VZ (LinearMap.mulLeft ℂ
                  (TensorProduct.lid ℂ T (LinearMap.rTensor T (cZ.coord l) (w.2 j))))
                  (if k = j then cZ l ⊗ₜ[ℂ] (1 : T) else 0)) := by
                apply congrArg Ψ.symm
                apply Prod.ext
                · simp
                · funext k
                  by_cases hk : k = j
                  · subst k
                    simp
                  · simp [hk]
          _ = LinearMap.lTensor V (LinearMap.mulLeft ℂ
              (TensorProduct.lid ℂ T (LinearMap.rTensor T (cZ.coord l) (w.2 j))))
              (Ψ.symm (0, fun k => if k = j then cZ l ⊗ₜ[ℂ] (1 : T) else 0)) :=
            hΨsymm
              (TensorProduct.lid ℂ T (LinearMap.rTensor T (cZ.coord l) (w.2 j)))
              (0, fun k => if k = j then cZ l ⊗ₜ[ℂ] (1 : T) else 0)
      rw [hmulZ]
      rw [hmul, hzero VZ cZ (w.2 j) (hwZ j) l]
      simp
    rw [hXzero, hZzero, zero_add]
  constructor
  · intro y hy
    let yX := LinearMap.lTensor VX σ₀.toLinearMap (Ψ y).1
    let yZ : Fin m → VZ ⊗[ℂ] T := fun j =>
      LinearMap.lTensor VZ σ₀.toLinearMap ((Ψ y).2 j)
    let v : JX → T := fun i =>
      TensorProduct.lid ℂ T (LinearMap.rTensor T (cX.coord i) yX)
    let w : Fin m → JZ → T := fun j l =>
      TensorProduct.lid ℂ T (LinearMap.rTensor T (cZ.coord l) (yZ j))
    have hfixed :
        ∀ g ∈ G,
          (∀ i, ∑ k, g.2.1 i k • v k = v i) ∧
            ∀ j l, ∑ k, g.2.2.1 l k • w j k = w j l := by
      intro g hg
      rcases hcol g hg with ⟨hS, hSX, hSZ⟩
      have hMy : LinearMap.rTensor T (Matrix.toLin c c g.1) y = y :=
        isBasisSupported_rTensor_matrixToLin c S g.1 hS y hy
      have he := (hequiv g hg).2.2 y
      rw [hMy] at he
      constructor
      · intro i
        have hx := congrArg (LinearMap.lTensor VX σ₀.toLinearMap) he.1
        rw [habsorb VX g.2.2.2 (habs g hg), hcommute VX σ₀
          (Matrix.toLin cX cX g.2.1)] at hx
        have hpX := congrArg Prod.fst (hPsiAbsorb g.2.2.2 (habs g hg) y)
        dsimp at hpX
        rw [hpX] at hx
        have hxc := congrArg (fun z : VX ⊗[ℂ] T =>
          TensorProduct.lid ℂ T (LinearMap.rTensor T (cX.coord i) z)) hx
        rw [hmatrixCoord VX cX g.2.1] at hxc
        simpa [v, yX] using hxc.symm
      · intro j l
        have hz := congrArg (LinearMap.lTensor VZ σ₀.toLinearMap) (he.2 j)
        rw [habsorb VZ g.2.2.2 (habs g hg), hcommute VZ σ₀
          (Matrix.toLin cZ cZ g.2.2.1)] at hz
        have hpZ := congrFun (congrArg Prod.snd
          (hPsiAbsorb g.2.2.2 (habs g hg) y)) j
        dsimp at hpZ
        rw [hpZ] at hz
        have hzc := congrArg (fun z : VZ ⊗[ℂ] T =>
          TensorProduct.lid ℂ T (LinearMap.rTensor T (cZ.coord l) z)) hz
        rw [hmatrixCoord VZ cZ g.2.2.1] at hzc
        simpa [w, yZ] using hzc.symm
    obtain ⟨hv, hw⟩ := htgt v w hfixed
    constructor
    · rw [isBasisSupported_iff]
      intro i hi
      apply (TensorProduct.lid ℂ T).injective
      simpa [yX, v] using hv i hi
    · intro j
      rw [isBasisSupported_iff]
      intro l hl
      apply (TensorProduct.lid ℂ T).injective
      simpa [yZ, w] using hw j l hl
  · intro w hwX hwZ
    let x := Ψ.symm w
    let u : J → T := fun i =>
      TensorProduct.lid ℂ T
        (LinearMap.rTensor T (c.coord i) (LinearMap.lTensor V σ₀.toLinearMap x))
    have hfixed :
        ∀ g ∈ G, ∀ i, ∑ k, g.1 i k • u k = u i := by
      intro g hg i
      rcases hcol g hg with ⟨hS, hSX, hSZ⟩
      have hMX :
          LinearMap.rTensor T (Matrix.toLin cX cX g.2.1) w.1 = w.1 :=
        isBasisSupported_rTensor_matrixToLin cX SX g.2.1 hSX w.1 hwX
      have hMZ : ∀ j,
          LinearMap.rTensor T (Matrix.toLin cZ cZ g.2.2.1) (w.2 j) = w.2 j :=
        fun j => isBasisSupported_rTensor_matrixToLin cZ SZ g.2.2.1 hSZ (w.2 j) (hwZ j)
      have he := (hequiv g hg).2.2 x
      have hx := congrArg (LinearMap.lTensor VX σ₀.toLinearMap) he.1
      have hz : ∀ j,
          LinearMap.lTensor VZ σ₀.toLinearMap
            ((Ψ (LinearMap.rTensor T (Matrix.toLin c c g.1) x)).2 j) =
            LinearMap.lTensor VZ σ₀.toLinearMap (w.2 j) := by
        intro j
        have hzj := congrArg (LinearMap.lTensor VZ σ₀.toLinearMap) (he.2 j)
        rw [habsorb VZ g.2.2.2 (habs g hg), hcommute VZ σ₀
          (Matrix.toLin cZ cZ g.2.2.1)] at hzj
        have hpZ := congrFun (congrArg Prod.snd
          (hPsiAbsorb g.2.2.2 (habs g hg) x)) j
        dsimp at hpZ
        rw [hpZ, ← hcommute VZ σ₀ (Matrix.toLin cZ cZ g.2.2.1)] at hzj
        simpa [x, hMZ j] using hzj
      rw [habsorb VX g.2.2.2 (habs g hg), hcommute VX σ₀
        (Matrix.toLin cX cX g.2.1)] at hx
      have hpX := congrArg Prod.fst (hPsiAbsorb g.2.2.2 (habs g hg) x)
      dsimp at hpX
      rw [hpX, ← hcommute VX σ₀ (Matrix.toLin cX cX g.2.1)] at hx
      have hx' :
          LinearMap.lTensor VX σ₀.toLinearMap
              ((Ψ (LinearMap.rTensor T (Matrix.toLin c c g.1) x)).1) =
            LinearMap.lTensor VX σ₀.toLinearMap w.1 := by
        simpa [x, hMX] using hx
      have hdiffX :
          LinearMap.lTensor VX σ₀.toLinearMap
            ((Ψ (LinearMap.rTensor T (Matrix.toLin c c g.1) x) - w).1) = 0 := by
        simpa [sub_eq_zero, x] using hx'
      have hdiffZ : ∀ j,
          LinearMap.lTensor VZ σ₀.toLinearMap
            ((Ψ (LinearMap.rTensor T (Matrix.toLin c c g.1) x) - w).2 j) = 0 := by
        intro j
        simpa [sub_eq_zero] using hz j
      have hzero := hinverseZero σ₀
        (Ψ (LinearMap.rTensor T (Matrix.toLin c c g.1) x) - w) hdiffX hdiffZ
      have heq :
          LinearMap.lTensor V σ₀.toLinearMap
              (LinearMap.rTensor T (Matrix.toLin c c g.1) x) =
            LinearMap.lTensor V σ₀.toLinearMap x := by
        apply sub_eq_zero.mp
        simpa [map_sub, x] using hzero
      rw [hcommute V σ₀ (Matrix.toLin c c g.1)] at heq
      have heqc := congrArg (fun z : V ⊗[ℂ] T =>
        TensorProduct.lid ℂ T (LinearMap.rTensor T (c.coord i) z)) heq
      rw [hmatrixCoord V c g.1] at heqc
      exact heqc
    have hu := hsrc u hfixed
    rw [isBasisSupported_iff]
    intro i hi
    apply (TensorProduct.lid ℂ T).injective
    simpa [u, x] using hu i hi

end HodgeAtoms
