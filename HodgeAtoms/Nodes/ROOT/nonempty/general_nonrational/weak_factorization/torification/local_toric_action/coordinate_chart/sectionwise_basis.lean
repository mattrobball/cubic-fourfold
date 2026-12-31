module

public import Mathlib.AlgebraicGeometry.AffineScheme
import StacksFrontier.AlgebraicGeometry.Divisors.IdealSheafSections

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Let `σ, π : P ⟶ W` and `q : W ⟶ U` be morphisms of schemes with `σ ≫ q = π ≫ q` and `U`
affine. If over every principal open of `U` the functions on `U` are the functions on `W` with
equal pullbacks to `P`, then the same is true over every open of `U`. -/
theorem sectionwise_of_basicOpen {P W U : Scheme.{u}} [IsAffine U] (σ π : P ⟶ W) (q : W ⟶ U)
    (h : σ ≫ q = π ≫ q)
    (H : ∀ O : U.Opens, (∃ r : Γ(U, ⊤), O = U.basicOpen r) → Function.Injective (q.app O) ∧
      ∀ s : Γ(W, q ⁻¹ᵁ O), σ.app (q ⁻¹ᵁ O) s =
        π.appLE (q ⁻¹ᵁ O) _ (le_of_eq (congrArg (fun k : P ⟶ U => k ⁻¹ᵁ O) h)) s →
        ∃ t : Γ(U, O), q.app O t = s) (O : U.Opens) :
    Function.Injective (q.app O) ∧
      ∀ s : Γ(W, q ⁻¹ᵁ O), σ.app (q ⁻¹ᵁ O) s =
        π.appLE (q ⁻¹ᵁ O) _ (le_of_eq (congrArg (fun k : P ⟶ U => k ⁻¹ᵁ O) h)) s →
        ∃ t : Γ(U, O), q.app O t = s := by
  classical
  let ι := {r : Γ(U, ⊤) // U.basicOpen r ≤ O}
  let V : ι → U.Opens := fun r => U.basicOpen r.1
  have hcover : O ≤ iSup V := by
    intro x hx
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hxr, hr⟩ :=
      (isBasis_basicOpen U).exists_subset_of_mem_open hx O.isOpen
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨r, hr⟩, hxr⟩
  have hcover' : q ⁻¹ᵁ O ≤ ⨆ r, q ⁻¹ᵁ V r := by
    intro x hx
    obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover hx)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨r, hr⟩
  -- Restriction commutes with pullback.
  have hres : ∀ {O' O'' : U.Opens} (i : O' ≤ O'') (t : Γ(U, O'')),
      q.app O' (U.presheaf.map (homOfLE i).op t) =
        W.presheaf.map (homOfLE (show q ⁻¹ᵁ O' ≤ q ⁻¹ᵁ O'' from fun _ hx => i hx)).op
          (q.app O'' t) := by
    intro O' O'' i t
    exact ConcreteCategory.congr_hom (q.naturality (homOfLE i).op) t
  refine ⟨fun t t' ht => ?_, fun s hs => ?_⟩
  · refine Stacks.Divisors.eq_of_locally_eq V O (fun r => homOfLE r.2) hcover t t' fun r => ?_
    refine (H (V r) ⟨r.1, rfl⟩).1 ?_
    rw [hres r.2, hres r.2, ht]
  · have hloc : ∀ r : ι, ∃ t : Γ(U, V r), q.app (V r) t =
        W.presheaf.map (homOfLE (show q ⁻¹ᵁ V r ≤ q ⁻¹ᵁ O from fun _ hx => r.2 hx)).op s := by
      intro r
      refine (H (V r) ⟨r.1, rfl⟩).2 _ ?_
      have h1 := congrArg (P.presheaf.map (homOfLE
        (show σ ⁻¹ᵁ q ⁻¹ᵁ V r ≤ σ ⁻¹ᵁ q ⁻¹ᵁ O from fun _ hx => r.2 hx)).op) hs
      simp only [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
        Scheme.Hom.map_appLE] at h1 ⊢
      refine h1.trans ?_
      change (P.presheaf.map (homOfLE
        (show (σ ≫ q) ⁻¹ᵁ V r ≤ (σ ≫ q) ⁻¹ᵁ O from fun _ hx => r.2 hx)).op) _ = _
      rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    choose t ht using hloc
    obtain ⟨t₀, ht₀, -⟩ := Stacks.Divisors.existsUnique_gluing V O (fun r => homOfLE r.2) hcover t
      (by
        intro r r'
        have hle : ∀ x ∈ V r ⊓ V r', x ∈ O := fun x hx => r.2 hx.1
        obtain ⟨hinj, -⟩ := H (V r ⊓ V r') ⟨r.1 * r'.1, (U.basicOpen_mul _ _).symm⟩
        apply hinj
        change q.app _ (U.presheaf.map (homOfLE inf_le_left).op _) =
          q.app _ (U.presheaf.map (homOfLE inf_le_right).op _)
        rw [hres inf_le_left, hres inf_le_right, ht, ht]
        simp only [← CommRingCat.comp_apply, ← Functor.map_comp]
        rfl)
    refine ⟨t₀, ?_⟩
    refine Stacks.Divisors.eq_of_locally_eq (fun r => q ⁻¹ᵁ V r) (q ⁻¹ᵁ O)
      (fun r => homOfLE fun _ hx => r.2 hx) hcover' _ _ fun r => ?_
    rw [← hres r.2, ht₀ r, ht r]

end HodgeAtoms
