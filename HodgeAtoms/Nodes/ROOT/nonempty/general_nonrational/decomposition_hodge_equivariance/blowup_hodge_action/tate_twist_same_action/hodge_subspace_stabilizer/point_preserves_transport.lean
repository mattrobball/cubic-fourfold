module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.StandardComodule
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

@[expose] public section

noncomputable section

open WithConv
open scoped TensorProduct

universe u

namespace HodgeAtoms.Offline

/-- If two linear maps intertwine under an injective map, then a subspace is stable under one
exactly when its image is stable under the other. -/
theorem mapEqOfIntertwine {R : Type*} [Ring R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (p : Submodule R M) (f : M →ₗ[R] N) (g : M →ₗ[R] M) (h : N →ₗ[R] N)
    (hf : Function.Injective f) (hfg : f.comp g = h.comp f) :
    p.map g = p ↔ (p.map f).map h = p.map f := by
  constructor
  · intro hgp
    calc (p.map f).map h = p.map (h.comp f) := (Submodule.map_comp f h p).symm
      _ = p.map (f.comp g) := congrArg (fun q ↦ Submodule.map q p) hfg.symm
      _ = (p.map g).map f := Submodule.map_comp g f p
      _ = p.map f := congrArg (fun q ↦ q.map f) hgp
  · intro hff
    apply le_antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      have h2 := hff ▸ Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)
      obtain ⟨x', hx', hx''⟩ := h2
      have hfg' := LinearMap.congr_fun hfg x
      simp only [LinearMap.comp_apply] at hfg'
      have h4 : f x' = f (g x) := hx''.trans hfg'.symm
      exact (hf h4) ▸ hx'
    · intro y hy
      have h1 : f y ∈ p.map f := Submodule.mem_map.mpr ⟨y, hy, rfl⟩
      rw [← hff] at h1
      obtain ⟨t, ht, htf⟩ := h1
      obtain ⟨x, hx, rfl⟩ := ht
      have h2 : h (f x) = f y := htf
      have h3 : f (g x) = f y := by
        have hfg' := LinearMap.congr_fun hfg x
        simp only [LinearMap.comp_apply] at hfg'
        exact hfg'.trans h2
      have h4 : g x = y := hf h3
      exact ⟨x, hx, h4⟩

/-- Computing the coordinates of a pure tensor in the base-changed basis agrees with
extending scalars on its original coordinates. -/
theorem basisToPiScalarPure {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {H : Type u} [AddCommMonoid H] [Module R H] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R H) (z : S) (w : H) :
    (Algebra.TensorProduct.basis S b).equivFun (z ⊗ₜ[R] w) =
      TensorProduct.piScalarRight R S S ι (z ⊗ₜ[R] b.equivFun w) := by
  funext i
  simp [Module.Basis.equivFun_apply, Algebra.TensorProduct.basis_repr_tmul,
    Finsupp.mapRange_apply, TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, mul_comm]

/-- In the common coordinate space `Fin n → K`, the image of the scalar extension of
the rational coordinate subspace equals the image of the scalar extension of `W`
under the coordinates of the extended basis. -/
theorem baseChangeBasisTransport {H : Type u} [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] (n : ℕ) (b : Module.Basis (Fin n) ℚ H)
    (W : Submodule ℚ H) (K : Type) [Field K] [Algebra ℚ K] :
    ((W.map b.equivFun.toLinearMap).baseChange K).map
        (TensorProduct.piScalarRight ℚ K K (Fin n) :
          (K ⊗[ℚ] (Fin n → ℚ)) ≃ₗ[K] (Fin n → K)).toLinearMap =
      (W.baseChange K).map
        ((Algebra.TensorProduct.basis K b).equivFun :
          (K ⊗[ℚ] H) ≃ₗ[K] (Fin n → K)).toLinearMap := by
  rw [Submodule.baseChange_eq_span, Submodule.baseChange_eq_span, Submodule.map_span,
    Submodule.map_span]
  have hset :
      Set.image (TensorProduct.piScalarRight ℚ K K (Fin n)).toLinearMap
          (↑(Submodule.map (TensorProduct.mk ℚ K (Fin n → ℚ) 1) (W.map b.equivFun.toLinearMap))) =
        Set.image (Algebra.TensorProduct.basis K b).equivFun.toLinearMap
          (↑(Submodule.map (TensorProduct.mk ℚ K H 1) W)) := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨w', hw', rfl⟩ := hu
      obtain ⟨w, hw, rfl⟩ := hw'
      exact ⟨(1 : K) ⊗ₜ[ℚ] w, ⟨w, hw, rfl⟩, basisToPiScalarPure b (1 : K) w⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hu
      exact ⟨(1 : K) ⊗ₜ[ℚ] (b.equivFun w), Submodule.mem_map.mpr ⟨b.equivFun w,
        Submodule.mem_map.mpr ⟨w, hw, rfl⟩, rfl⟩,
        (basisToPiScalarPure b (1 : K) w).symm⟩
  rw [hset]

/-- A point of the ambient general linear group, read in coordinates, preserves the transported
subspace exactly when its matrix preserves the corresponding subspace of the coordinate space;
the comodule point and the matrix give the same condition by intertwining under the coordinate
identifications. -/
theorem pointPreservesIff {H : Type u} [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] (W : Submodule ℚ H) (b : Module.Basis (Fin (Module.finrank ℚ H)) ℚ H)
    (K : Type) [Field K] [Algebra ℚ K]
    (g : WithConv (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ (Module.finrank ℚ H)
      →ₐ[ℚ] K))
    (M : Matrix.GeneralLinearGroup (Fin (Module.finrank ℚ H)) K)
    (hM : TauCeti.GeneralLinear.pointToGeneralLinear (Module.finrank ℚ H) g = M) :
    letI : TauCeti.Comodule ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ
        (Module.finrank ℚ H)) (Fin (Module.finrank ℚ H) → ℚ) :=
      TauCeti.GeneralLinear.standardComodule ℚ (Module.finrank ℚ H)
    ((W.map b.equivFun.toLinearMap).baseChange K).map
        (TauCeti.Comodule.endOfPoint (Fin (Module.finrank ℚ H) → ℚ) g.ofConv) =
      (W.map b.equivFun.toLinearMap).baseChange K ↔
    (W.baseChange K).map ((Algebra.TensorProduct.basis K b).toGL.symm M).toLinearMap =
      W.baseChange K := by
  letI : TauCeti.Comodule ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ
        (Module.finrank ℚ H)) (Fin (Module.finrank ℚ H) → ℚ) :=
      TauCeti.GeneralLinear.standardComodule ℚ (Module.finrank ℚ H)
  have h1 : (TensorProduct.piScalarRight ℚ K K (Fin (Module.finrank ℚ H))).toLinearMap.comp
        (TauCeti.Comodule.endOfPoint (Fin (Module.finrank ℚ H) → ℚ) g.ofConv) =
      (Matrix.GeneralLinearGroup.toLin M :
        (Fin (Module.finrank ℚ H) → K) →ₗ[K] (Fin (Module.finrank ℚ H) → K)).comp
        (TensorProduct.piScalarRight ℚ K K (Fin (Module.finrank ℚ H))).toLinearMap := by
    have h := TauCeti.GeneralLinear.piScalarRight_comp_endOfPoint (R := ℚ)
      (n := Module.finrank ℚ H) (A := K) g
    rwa [hM] at h
  have h2 : (Algebra.TensorProduct.basis K b).equivFun.toLinearMap.comp
        ((Algebra.TensorProduct.basis K b).toGL.symm M).toLinearMap =
      (Matrix.GeneralLinearGroup.toLin M :
        (Fin (Module.finrank ℚ H) → K) →ₗ[K] (Fin (Module.finrank ℚ H) → K)).comp
        (Algebra.TensorProduct.basis K b).equivFun.toLinearMap := by
    apply LinearMap.ext
    intro y
    let B := Algebra.TensorProduct.basis K b
    change B.equivFun (B.toGL.symm M y) = (M : Matrix _ _ K).mulVec (B.equivFun y)
    simpa only [← Module.Basis.coe_toGL, B.toGL.apply_symm_apply,
      Module.Basis.equivFun_apply, LinearEquiv.coe_toLinearMap] using
      (LinearMap.toMatrix_mulVec_repr B B (B.toGL.symm M).toLinearMap y).symm
  calc ((W.map b.equivFun.toLinearMap).baseChange K).map
        (TauCeti.Comodule.endOfPoint (Fin (Module.finrank ℚ H) → ℚ) g.ofConv) =
      (W.map b.equivFun.toLinearMap).baseChange K ↔
        (((W.map b.equivFun.toLinearMap).baseChange K).map
          (TensorProduct.piScalarRight ℚ K K (Fin (Module.finrank ℚ H))).toLinearMap).map
          (Matrix.GeneralLinearGroup.toLin M :
            (Fin (Module.finrank ℚ H) → K) →ₗ[K] (Fin (Module.finrank ℚ H) → K)) =
          ((W.map b.equivFun.toLinearMap).baseChange K).map
            (TensorProduct.piScalarRight ℚ K K (Fin (Module.finrank ℚ H))).toLinearMap :=
      mapEqOfIntertwine ((W.map b.equivFun.toLinearMap).baseChange K)
        (TensorProduct.piScalarRight ℚ K K (Fin (Module.finrank ℚ H))).toLinearMap
        (TauCeti.Comodule.endOfPoint (Fin (Module.finrank ℚ H) → ℚ) g.ofConv)
        (Matrix.GeneralLinearGroup.toLin M :
          (Fin (Module.finrank ℚ H) → K) →ₗ[K] (Fin (Module.finrank ℚ H) → K))
        (TensorProduct.piScalarRight ℚ K K (Fin (Module.finrank ℚ H))).injective h1
    _ ↔ ((W.baseChange K).map (Algebra.TensorProduct.basis K b).equivFun.toLinearMap).map
          (Matrix.GeneralLinearGroup.toLin M :
            (Fin (Module.finrank ℚ H) → K) →ₗ[K] (Fin (Module.finrank ℚ H) → K)) =
          (W.baseChange K).map (Algebra.TensorProduct.basis K b).equivFun.toLinearMap := by
        rw [baseChangeBasisTransport (Module.finrank ℚ H) b W K]
    _ ↔ (W.baseChange K).map ((Algebra.TensorProduct.basis K b).toGL.symm M).toLinearMap =
          W.baseChange K :=
      (mapEqOfIntertwine (W.baseChange K) (Algebra.TensorProduct.basis K b).equivFun.toLinearMap
        ((Algebra.TensorProduct.basis K b).toGL.symm M).toLinearMap
        (Matrix.GeneralLinearGroup.toLin M :
          (Fin (Module.finrank ℚ H) → K) →ₗ[K] (Fin (Module.finrank ℚ H) → K))
        (Algebra.TensorProduct.basis K b).equivFun.injective h2).symm

end HodgeAtoms.Offline

end
