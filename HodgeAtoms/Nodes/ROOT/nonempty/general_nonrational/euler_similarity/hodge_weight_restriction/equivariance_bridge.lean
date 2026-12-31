module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.IsSubstitutionEquivariant
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.Order.Ring.Prod
import Mathlib.Algebra.Order.Star.Prod
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Discrete.SumsProducts
import Mathlib.Computability.Primrec.List
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.SumTwoSquares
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
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Order.LowerUpperTopology
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Matrix
public import Std.Sat.CNF.Basic
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.ProperAction.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Transporting a `T`-linear isomorphism `Ψ : V ⊗[R] T ≃ (VX ⊗[R] T) × (Fin m → VZ ⊗[R] T)`
to left tensor products `T ⊗[R] V ≃ₗ[T] T ⊗[R] (VX × (Fin m → VZ))` yields a `T`-linear
equivalence that translates `IsSubstitutionEquivariant` into left-tensor equivariance
for `hodgeWeightRestrictionChild1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.equivariance_bridge"]
theorem hodgeWeightRestriction_equivarianceBridge
    {R T V VX VZ : Type*} [CommRing R] [Ring T] [Algebra R T]
    [AddCommGroup V] [Module R V] [AddCommGroup VX] [Module R VX]
    [AddCommGroup VZ] [Module R VZ]
    {J JX JZ : Type*} [Fintype J] [DecidableEq J] [Fintype JX] [DecidableEq JX]
    [Fintype JZ] [DecidableEq JZ] {m : ℕ}
    (c : Module.Basis J R V) (cX : Module.Basis JX R VX) (cZ : Module.Basis JZ R VZ)
    (Ψ : V ⊗[R] T ≃ₗ[R] (VX ⊗[R] T) × (Fin m → VZ ⊗[R] T))
    (hΨ : ∀ (f : T) (y : V ⊗[R] T),
      Ψ (LinearMap.lTensor _ (LinearMap.mulLeft R f) y) =
        (LinearMap.lTensor _ (LinearMap.mulLeft R f) (Ψ y).1,
          fun j => LinearMap.lTensor _ (LinearMap.mulLeft R f) ((Ψ y).2 j))) :
    let W := VX × (Fin m → VZ)
    let eCod : ((VX ⊗[R] T) × (Fin m → (VZ ⊗[R] T))) ≃ₗ[R] (T ⊗[R] W) :=
      ((LinearEquiv.prodCongr (TensorProduct.comm R VX T)
          (LinearEquiv.piCongrRight fun _ => TensorProduct.comm R VZ T)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl R _)
          (TensorProduct.piRight R R T (fun _ : Fin m => VZ)).symm)).trans
        (TensorProduct.prodRight R R T VX (Fin m → VZ)).symm
    let ΨC : T ⊗[R] V ≃ₗ[R] T ⊗[R] W :=
      ((TensorProduct.comm R T V).trans Ψ).trans eCod
    ∃ ΨT : T ⊗[R] V ≃ₗ[T] T ⊗[R] W,
      (∀ y : T ⊗[R] V, ΨT y = ΨC y) ∧
      ∀ (σ : T →ₐ[R] T) (M : Matrix J J R) (MX : Matrix JX JX R) (MZ : Matrix JZ JZ R)
        (τc : JX → T) (ςc : Fin m → JZ → T),
        IsSubstitutionEquivariant c cX cZ σ M MX MZ τc ςc Ψ →
        let Mlin : V →ₗ[R] V := Matrix.toLin c c M
        let Glin : W →ₗ[R] W :=
          (Matrix.toLin cX cX MX).prodMap
            (LinearMap.pi fun j => (Matrix.toLin cZ cZ MZ).comp (LinearMap.proj j))
        ∀ y : T ⊗[R] V,
          (TensorProduct.map σ.toLinearMap LinearMap.id)
              (ΨT ((TensorProduct.map LinearMap.id Mlin) y)) =
            (TensorProduct.map LinearMap.id Glin)
              (ΨT ((TensorProduct.map σ.toLinearMap LinearMap.id) y)) := by
  intro W eCod ΨC
  have hcomm_smul : ∀ (f : T) (y : T ⊗[R] V),
      TensorProduct.comm R T V (f • y) =
        LinearMap.lTensor V (LinearMap.mulLeft R f) (TensorProduct.comm R T V y) := by
    intro f y
    induction y using TensorProduct.inductionOn with
    | tmul t v =>
      simp [TensorProduct.smul_tmul']
    | add x y hx hy =>
      simp [smul_add, map_add, hx, hy]
  have heCod_symm_tmul : ∀ (t : T) (vx : VX) (vz : Fin m → VZ),
      eCod.symm (t ⊗ₜ[R] (vx, vz)) = (vx ⊗ₜ[R] t, fun j => vz j ⊗ₜ[R] t) := by
    intro t vx vz
    rfl
  have heCod_smul : ∀ (f : T) (u : (VX ⊗[R] T) × (Fin m → VZ ⊗[R] T)),
      eCod (LinearMap.lTensor VX (LinearMap.mulLeft R f) u.1,
        fun j => LinearMap.lTensor VZ (LinearMap.mulLeft R f) (u.2 j)) = f • eCod u := by
    intro f u
    apply eCod.symm.injective
    rw [eCod.symm_apply_apply]
    have hsmul_symm : ∀ (z : T ⊗[R] W),
        eCod.symm (f • z) =
          (LinearMap.lTensor VX (LinearMap.mulLeft R f) (eCod.symm z).1,
            fun j => LinearMap.lTensor VZ (LinearMap.mulLeft R f) ((eCod.symm z).2 j)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul t w =>
        rcases w with ⟨vx, vz⟩
        rw [TensorProduct.smul_tmul', heCod_symm_tmul, heCod_symm_tmul]
        refine Prod.ext (by simp) (funext fun j => by simp)
      | add x y hx hy =>
        rw [smul_add, map_add, hx, hy, map_add]
        refine Prod.ext (by simp) (funext fun j => by simp)
    simpa [eCod.symm_apply_apply] using (hsmul_symm (eCod u)).symm
  let ΨT : T ⊗[R] V ≃ₗ[T] T ⊗[R] W :=
    { toFun := ΨC
      invFun := ΨC.symm
      left_inv := ΨC.left_inv
      right_inv := ΨC.right_inv
      map_add' := ΨC.map_add
      map_smul' := fun f y => by
        change eCod (Ψ (TensorProduct.comm R T V (f • y))) = f • eCod (Ψ (TensorProduct.comm R T V y))
        rw [hcomm_smul, hΨ, heCod_smul] }
  refine ⟨ΨT, fun _ => rfl, ?_⟩
  intro σ M MX MZ τc ςc hequiv Mlin Glin y
  have hcomm_M : ∀ x : T ⊗[R] V,
      TensorProduct.comm R T V ((TensorProduct.map LinearMap.id Mlin) x) =
        LinearMap.rTensor T Mlin (TensorProduct.comm R T V x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul t v => simp
    | add a b ha hb => simp [map_add, ha, hb]
  have hcomm_σ : ∀ x : T ⊗[R] V,
      TensorProduct.comm R T V ((TensorProduct.map σ.toLinearMap LinearMap.id) x) =
        LinearMap.lTensor V σ.toLinearMap (TensorProduct.comm R T V x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul t v => simp
    | add a b ha hb => simp [map_add, ha, hb]
  have heCod_σ : ∀ u : (VX ⊗[R] T) × (Fin m → VZ ⊗[R] T),
      (TensorProduct.map σ.toLinearMap LinearMap.id) (eCod u) =
        eCod (LinearMap.lTensor VX σ.toLinearMap u.1,
          fun j => LinearMap.lTensor VZ σ.toLinearMap (u.2 j)) := by
    intro u
    apply eCod.symm.injective
    rw [eCod.symm_apply_apply]
    have hsymm : ∀ z : T ⊗[R] W,
        eCod.symm ((TensorProduct.map σ.toLinearMap LinearMap.id) z) =
          (LinearMap.lTensor VX σ.toLinearMap (eCod.symm z).1,
            fun j => LinearMap.lTensor VZ σ.toLinearMap ((eCod.symm z).2 j)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul t w =>
        rcases w with ⟨vx, vz⟩
        rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply,
          heCod_symm_tmul, heCod_symm_tmul]
        refine Prod.ext (by simp) (funext fun j => by simp)
      | add a b ha hb =>
        rw [map_add, map_add, ha, hb, map_add]
        refine Prod.ext (by simp) (funext fun j => by simp)
    simpa [eCod.symm_apply_apply] using hsymm (eCod u)
  have heCod_G : ∀ u : (VX ⊗[R] T) × (Fin m → VZ ⊗[R] T),
      (TensorProduct.map LinearMap.id Glin) (eCod u) =
        eCod (LinearMap.rTensor T (Matrix.toLin cX cX MX) u.1,
          fun j => LinearMap.rTensor T (Matrix.toLin cZ cZ MZ) (u.2 j)) := by
    intro u
    apply eCod.symm.injective
    rw [eCod.symm_apply_apply]
    have hsymm : ∀ z : T ⊗[R] W,
        eCod.symm ((TensorProduct.map LinearMap.id Glin) z) =
          (LinearMap.rTensor T (Matrix.toLin cX cX MX) (eCod.symm z).1,
            fun j => LinearMap.rTensor T (Matrix.toLin cZ cZ MZ) ((eCod.symm z).2 j)) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul t w =>
        rcases w with ⟨vx, vz⟩
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        change eCod.symm (t ⊗ₜ[R] ((Matrix.toLin cX cX MX) vx, fun j => (Matrix.toLin cZ cZ MZ) (vz j))) = _
        rw [heCod_symm_tmul, heCod_symm_tmul]
        refine Prod.ext (by simp) (funext fun j => by simp)
      | add a b ha hb =>
        rw [map_add, map_add, ha, hb, map_add]
        refine Prod.ext (by simp) (funext fun j => by simp)
    simpa [eCod.symm_apply_apply] using hsymm (eCod u)
  change (TensorProduct.map σ.toLinearMap LinearMap.id)
      (eCod (Ψ (TensorProduct.comm R T V ((TensorProduct.map LinearMap.id Mlin) y)))) =
    (TensorProduct.map LinearMap.id Glin)
      (eCod (Ψ (TensorProduct.comm R T V ((TensorProduct.map σ.toLinearMap LinearMap.id) y))))
  rw [hcomm_M, hcomm_σ, heCod_σ, heCod_G]
  congr 1
  obtain ⟨h1, h2⟩ := hequiv.2.2 (TensorProduct.comm R T V y)
  exact Prod.ext h1 (funext h2)

end HodgeAtoms
