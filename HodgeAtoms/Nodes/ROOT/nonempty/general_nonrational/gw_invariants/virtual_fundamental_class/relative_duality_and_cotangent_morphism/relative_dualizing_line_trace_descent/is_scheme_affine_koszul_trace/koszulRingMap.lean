module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.KoszulComplex.Basic
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

public section

open CategoryTheory

namespace HodgeAtoms

universe u

/-- The map from the Koszul complex of a sequence `r` over `A` to that of its image over `A'`, for a
ring map `φ : A →+* A'`: on wedges it applies `φ` to each entry. -/
theorem exists_koszulComplex_ringMap {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A') {c : ℕ}
    (r : Fin c → A) :
    ∃ ψ : TauCeti.koszulComplex (dotProductEquiv A (Fin c) r) ⟶
        ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (TauCeti.koszulComplex (dotProductEquiv A' (Fin c) (φ ∘ r))),
      ∀ (n : ℕ) (v : Fin n → Fin c → A),
        (ψ.f n).hom (exteriorPower.ιMulti A n v) =
          (exteriorPower.ιMulti A' n (fun i => φ ∘ v i) : ⋀[A']^n (Fin c → A')) := by
  let alt (n : ℕ) : (Fin c → A) [⋀^Fin n]→ₗ[A]
      ((ModuleCat.restrictScalars φ).obj (ModuleCat.of A' (⋀[A']^n (Fin c → A')))) :=
    { toFun := fun v => (exteriorPower.ιMulti A' n (fun i => φ ∘ v i) : ⋀[A']^n (Fin c → A'))
      map_update_add' := by
        intro _ v i x y
        have hu (z : Fin c → A) : (fun k => φ ∘ Function.update v i z k) =
            Function.update (fun k => φ ∘ v k) i (φ ∘ z) := by
          funext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        have ha : φ ∘ (x + y) = φ ∘ x + φ ∘ y := by funext k; simp
        have := Subsingleton.elim (‹DecidableEq (Fin n)›) (instDecidableEqFin n)
        subst this
        rw [hu, hu, hu, ha]
        exact (exteriorPower.ιMulti A' n).map_update_add _ i _ _
      map_update_smul' := by
        intro _ v i a x
        have hu (z : Fin c → A) : (fun k => φ ∘ Function.update v i z k) =
            Function.update (fun k => φ ∘ v k) i (φ ∘ z) := by
          funext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        have ha : φ ∘ (a • x) = φ a • (φ ∘ x) := by funext k; simp
        have := Subsingleton.elim (‹DecidableEq (Fin n)›) (instDecidableEqFin n)
        subst this
        rw [hu, hu, ha]
        exact (exteriorPower.ιMulti A' n).map_update_smul _ i _ _
      map_eq_zero_of_eq' := by
        intro v i j hv hij
        exact (exteriorPower.ιMulti A' n).map_eq_zero_of_eq _ (by simp [hv]) hij }
  let f (n : ℕ) : (TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).X n ⟶
      (ModuleCat.restrictScalars φ).obj
        ((TauCeti.koszulComplex (dotProductEquiv A' (Fin c) (φ ∘ r))).X n) :=
    ModuleCat.ofHom (X := ⋀[A]^n (Fin c → A))
      (Y := (ModuleCat.restrictScalars φ).obj (ModuleCat.of A' (⋀[A']^n (Fin c → A'))))
      (exteriorPower.alternatingMapLinearEquiv (alt n))
  have hf (n : ℕ) (v : Fin n → Fin c → A) : (f n).hom (exteriorPower.ιMulti A n v) =
      (exteriorPower.ιMulti A' n (fun i => φ ∘ v i) : ⋀[A']^n (Fin c → A')) :=
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (alt n) v
  refine ⟨{ f := f, comm' := ?_ }, hf⟩
  rintro _ n rfl
  have key (v : Fin (n + 1) → Fin c → A) :
      TauCeti.koszulDifferential (dotProductEquiv A' (Fin c) (φ ∘ r)) n
          (exteriorPower.ιMulti A' (n + 1) (fun i => φ ∘ v i)) =
        (f n).hom (TauCeti.koszulDifferential (dotProductEquiv A (Fin c) r) n
          (exteriorPower.ιMulti A (n + 1) v)) := by
    rw [TauCeti.koszulDifferential_ιMulti, TauCeti.koszulDifferential_ιMulti]
    refine Eq.trans ?_ (map_sum (f n).hom _ _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Eq.trans ?_ ((f n).hom.map_smul _ _).symm
    refine Eq.trans ?_ (congrArg (fun z : ⋀[A']^n (Fin c → A') =>
      φ ((-1 : A) ^ (i : ℕ) * dotProductEquiv A (Fin c) r (v i)) • z) (hf n (i.removeNth v)).symm)
    congr 1
    simp [RingHom.map_dotProduct]
  apply ModuleCat.hom_ext
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  refine (congrArg _ (hf (n + 1) v)).trans ?_
  refine (TauCeti.koszulComplex_d_apply (dotProductEquiv A' (Fin c) (φ ∘ r)) n _).trans ?_
  refine (key v).trans ?_
  exact congrArg (f n).hom
    (TauCeti.koszulComplex_d_apply (dotProductEquiv A (Fin c) r) n _).symm

end HodgeAtoms
