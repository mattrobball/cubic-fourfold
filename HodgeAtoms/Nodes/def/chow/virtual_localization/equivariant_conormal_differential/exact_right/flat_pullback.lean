module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.RingTheory.Flat.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- For a map `f : Y ⟶ X` of affine schemes and a quasi-coherent `N` on `X`, the global sections of
`f^* N` are the base change of the global sections of `N`. -/
theorem exists_pullback_app_top_tensorEquiv {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : Y ⟶ X) (N : X.Modules) [N.IsQuasicoherent] :
    letI : Algebra Γ(X, ⊤) Γ(Y, ⊤) := f.appTop.hom.toAlgebra
    ∃ e : Γ(Y, ⊤) ⊗[Γ(X, ⊤)] Γ(N, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ((Scheme.Modules.pullback f).obj N, ⊤),
      ∀ (a : Γ(Y, ⊤)) (s : Γ(N, ⊤)),
        e (a ⊗ₜ[Γ(X, ⊤)] s) =
          a • (show Γ((Scheme.Modules.pullback f).obj N, ⊤) from f.pullbackSections N ⊤ s) := by
  let _ : Algebra Γ(X, ⊤) Γ(Y, ⊤) := f.appTop.hom.toAlgebra
  let _ : Module Γ(X, ⊤) Γ((Scheme.Modules.pullback f).obj N, ⊤) :=
    Module.compHom _ (algebraMap Γ(X, ⊤) Γ(Y, ⊤))
  have : IsScalarTower Γ(X, ⊤) Γ(Y, ⊤) Γ((Scheme.Modules.pullback f).obj N, ⊤) :=
    IsScalarTower.of_compHom _ _ _
  have halg : ∀ r : Γ(X, ⊤), algebraMap Γ(X, ⊤) Γ(Y, ⊤) r =
      f.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) r := fun r => by
    change f.appTop.hom r = _
    have h := congrArg (fun k : Γ(X, ⊤) ⟶ Γ(Y, ⊤) => k r)
      (Scheme.Hom.appLE_eq_app (f := f) (U := (⊤ : X.Opens)))
    simpa [Scheme.Hom.appTop, Scheme.Hom.preimage_top] using h.symm
  let pb : Γ(N, ⊤) →ₗ[Γ(X, ⊤)] Γ((Scheme.Modules.pullback f).obj N, ⊤) :=
    { toFun := f.pullbackSectionsLE N ⊤ ⊤ (by rw [Scheme.Hom.preimage_top])
      map_add' := map_add _
      map_smul' := fun r s => by
        change f.pullbackSectionsLE N ⊤ ⊤ _ (r • s) =
          algebraMap Γ(X, ⊤) Γ(Y, ⊤) r • f.pullbackSectionsLE N ⊤ ⊤ _ s
        rw [map_smulₛₗ, halg r] }
  have hBC : IsBaseChange Γ(Y, ⊤) pb :=
    f.isBaseChange_pullbackSectionsLE N (isAffineOpen_top X) (isAffineOpen_top Y)
      (by rw [Scheme.Hom.preimage_top]) halg pb (fun _ => rfl)
  refine ⟨hBC.equiv, fun a s => ?_⟩
  rw [hBC.equiv_tmul]
  congr 1
  exact Scheme.Hom.pullbackSectionsLE_self (g := f) (M := N) (U := ⊤) s

/-- Pullback along a flat map of affine schemes keeps a right exact sequence of global sections of
quasi-coherent modules right exact. -/
theorem pullback_flat_exact_app_top {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : Y ⟶ X) [Flat f] {L M N : X.Modules} [L.IsQuasicoherent] [M.IsQuasicoherent]
    [N.IsQuasicoherent] (d : L ⟶ M) (e : M ⟶ N)
    (hex : Function.Exact (Scheme.Modules.Hom.app d ⊤) (Scheme.Modules.Hom.app e ⊤))
    (hsurj : Function.Surjective (Scheme.Modules.Hom.app e ⊤)) :
    Function.Exact (Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map d) ⊤)
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map e) ⊤) ∧
      Function.Surjective (Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map e) ⊤) := by
  let _ : Algebra Γ(X, ⊤) Γ(Y, ⊤) := f.appTop.hom.toAlgebra
  have hflat : Module.Flat Γ(X, ⊤) Γ(Y, ⊤) := f.flat_appTop
  obtain ⟨eL, hL⟩ := exists_pullback_app_top_tensorEquiv f L
  obtain ⟨eM, hM⟩ := exists_pullback_app_top_tensorEquiv f M
  obtain ⟨eN, hN⟩ := exists_pullback_app_top_tensorEquiv f N
  have key {P P' : X.Modules} (φ : P ⟶ P')
      (E : Γ(Y, ⊤) ⊗[Γ(X, ⊤)] Γ(P, ⊤) ≃ₗ[Γ(Y, ⊤)] Γ((Scheme.Modules.pullback f).obj P, ⊤))
      (E' : Γ(Y, ⊤) ⊗[Γ(X, ⊤)] Γ(P', ⊤) ≃ₗ[Γ(Y, ⊤)] Γ((Scheme.Modules.pullback f).obj P', ⊤))
      (hE : ∀ a s, E (a ⊗ₜ s) = a • (show Γ((Scheme.Modules.pullback f).obj P, ⊤) from
        f.pullbackSections P ⊤ s))
      (hE' : ∀ a s, E' (a ⊗ₜ s) = a • (show Γ((Scheme.Modules.pullback f).obj P', ⊤) from
        f.pullbackSections P' ⊤ s)) (t : Γ(Y, ⊤) ⊗[Γ(X, ⊤)] Γ(P, ⊤)) :
      Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map φ) ⊤ (E t) =
        E' ((Scheme.Modules.Hom.appₗ φ ⊤).lTensor Γ(Y, ⊤) t) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a s =>
      rw [hE, LinearMap.lTensor_tmul, hE', Scheme.Modules.Hom.app_smul]
      rw [Scheme.Modules.Hom.appₗ_apply]
      exact congrArg (fun z : Γ((Scheme.Modules.pullback f).obj P', ⊤) => a • z)
        (f.pullbackSections_naturality P ⊤ φ s)
  have hT : Function.Exact ((Scheme.Modules.Hom.appₗ d ⊤).lTensor Γ(Y, ⊤))
      ((Scheme.Modules.Hom.appₗ e ⊤).lTensor Γ(Y, ⊤)) :=
    Module.Flat.lTensor_exact _ fun y => by
      simpa only [Set.mem_range, Scheme.Modules.Hom.appₗ_apply] using hex y
  have hS : Function.Surjective ((Scheme.Modules.Hom.appₗ e ⊤).lTensor Γ(Y, ⊤)) :=
    LinearMap.lTensor_surjective _ fun z => by
      simpa only [Scheme.Modules.Hom.appₗ_apply] using hsurj z
  refine ⟨fun y => ⟨fun hy => ?_, ?_⟩, fun z => ?_⟩
  · obtain ⟨t, rfl⟩ := eM.surjective y
    rw [key e eM eN hM hN, LinearEquiv.map_eq_zero_iff] at hy
    obtain ⟨r, rfl⟩ := (hT t).mp hy
    exact ⟨eL r, key d eL eM hL hM r⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨r, rfl⟩ := eL.surjective x
    rw [key d eL eM hL hM, key e eM eN hM hN, (hT _).mpr ⟨r, rfl⟩, map_zero]
  · obtain ⟨t, rfl⟩ := eN.surjective z
    obtain ⟨r, rfl⟩ := hS t
    exact ⟨eM r, key e eM eN hM hN r⟩

end HodgeAtoms
