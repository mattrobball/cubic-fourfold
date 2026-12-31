module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- An `R`-linear isomorphism `e : R ⊗[K] V ≃ₗ[R] R ⊗[K] W` intertwining `id ⊗ M γ` and
`id ⊗ G γ` for all `γ` restricts to an `R`-linear isomorphism between the base-changed
simultaneous `χ`-eigenspaces `Vχ.baseChange R` and `Wχ.baseChange R`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.weight_two_base_change"]
theorem hodgeWeightRestriction_weightTwoBaseChange
    {K R V W Γ : Type*} [Field K] [Ring R] [Algebra K R]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (χ : Γ → K) (M : Γ → V →ₗ[K] V) (G : Γ → W →ₗ[K] W)
    (Vχ : Submodule K V) (Wχ : Submodule K W)
    (hVχ : (Vχ : Set V) = {v : V | ∀ γ : Γ, M γ v = χ γ • v})
    (hWχ : (Wχ : Set W) = {w : W | ∀ γ : Γ, G γ w = χ γ • w})
    (e : R ⊗[K] V ≃ₗ[R] R ⊗[K] W)
    (hinter : ∀ (γ : Γ) (y : R ⊗[K] V),
      e ((TensorProduct.map LinearMap.id (M γ)) y) =
        (TensorProduct.map LinearMap.id (G γ)) (e y)) :
    ∃ eV : ↥(Vχ.baseChange R) ≃ₗ[R] ↥(Wχ.baseChange R),
      ∀ x : ↥(Vχ.baseChange R), (eV x : R ⊗[K] W) = e x.1 := by
  classical
  let bR := Module.Basis.ofVectorSpace K R
  have hV_mp : ∀ x ∈ Vχ.baseChange R,
      ∀ γ : Γ, (TensorProduct.map LinearMap.id (M γ)) x = χ γ • x := by
    rintro _ ⟨y, rfl⟩ γ
    induction y using TensorProduct.inductionOn with
    | tmul r u =>
      have hu : M γ u.1 = χ γ • u.1 := by
        have : u.1 ∈ (Vχ : Set V) := u.2
        rw [hVχ] at this
        exact this γ
      simp [hu, TensorProduct.tmul_smul]
    | add a b ha hb =>
      simp [map_add, smul_add, ha, hb]
  have hW_mp : ∀ x ∈ Wχ.baseChange R,
      ∀ γ : Γ, (TensorProduct.map LinearMap.id (G γ)) x = χ γ • x := by
    rintro _ ⟨y, rfl⟩ γ
    induction y using TensorProduct.inductionOn with
    | tmul r u =>
      have hu : G γ u.1 = χ γ • u.1 := by
        have : u.1 ∈ (Wχ : Set W) := u.2
        rw [hWχ] at this
        exact this γ
      simp [hu, TensorProduct.tmul_smul]
    | add a b ha hb =>
      simp [map_add, smul_add, ha, hb]
  have hV_mpr : ∀ x : R ⊗[K] V,
      (∀ γ : Γ, (TensorProduct.map LinearMap.id (M γ)) x = χ γ • x) →
        x ∈ Vχ.baseChange R := by
    intro x heig
    let coord (i : Module.Basis.ofVectorSpaceIndex K R) : R ⊗[K] V →ₗ[K] V :=
      (TensorProduct.lid K V).toLinearMap.comp (LinearMap.rTensor V (bR.coord i))
    have hcoord_M : ∀ i γ z, coord i ((TensorProduct.map LinearMap.id (M γ)) z) = M γ (coord i z) := by
      intro i γ z
      induction z using TensorProduct.inductionOn with
      | tmul r u => simp [coord, map_smul]
      | add a b ha hb => simp [map_add, ha, hb]
    have hcoord_mem : ∀ i, coord i x ∈ Vχ := by
      intro i
      change coord i x ∈ (Vχ : Set V)
      rw [hVχ]
      intro γ
      rw [← hcoord_M i γ x, heig γ, map_smul]
    have hdecomp : ∀ z : R ⊗[K] V,
        ∃ s : Finset (Module.Basis.ofVectorSpaceIndex K R),
          z = ∑ i ∈ s, bR i ⊗ₜ[K] coord i z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul r u =>
        refine ⟨(bR.repr r).support, ?_⟩
        have hr : r = ∑ i ∈ (bR.repr r).support, bR.repr r i • bR i := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
            (bR.linearCombination_repr r).symm
        conv_lhs => rw [hr]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [coord, TensorProduct.smul_tmul]
      | add a b ha hb =>
        rcases ha with ⟨sa, hsa⟩
        rcases hb with ⟨sb, hsb⟩
        refine ⟨sa ∪ sb, ?_⟩
        have ha' : a = ∑ i ∈ sa ∪ sb, bR i ⊗ₜ[K] coord i a := by
          conv_lhs => rw [hsa]
          refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
          have h0 : coord i a = 0 := by
            rw [hsa, map_sum]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simp [coord, bR.coord_apply, bR.repr_self, hji]
          simp [h0]
        have hb' : b = ∑ i ∈ sa ∪ sb, bR i ⊗ₜ[K] coord i b := by
          conv_lhs => rw [hsb]
          refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
          have h0 : coord i b = 0 := by
            rw [hsb, map_sum]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simp [coord, bR.coord_apply, bR.repr_self, hji]
          simp [h0]
        conv_lhs => rw [ha', hb']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [map_add, TensorProduct.tmul_add]
    obtain ⟨s, hs⟩ := hdecomp x
    rw [hs]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact ⟨bR i ⊗ₜ[K] ⟨coord i x, hcoord_mem i⟩, rfl⟩
  have hW_mpr : ∀ x : R ⊗[K] W,
      (∀ γ : Γ, (TensorProduct.map LinearMap.id (G γ)) x = χ γ • x) →
        x ∈ Wχ.baseChange R := by
    intro x heig
    let coord (i : Module.Basis.ofVectorSpaceIndex K R) : R ⊗[K] W →ₗ[K] W :=
      (TensorProduct.lid K W).toLinearMap.comp (LinearMap.rTensor W (bR.coord i))
    have hcoord_G : ∀ i γ z, coord i ((TensorProduct.map LinearMap.id (G γ)) z) = G γ (coord i z) := by
      intro i γ z
      induction z using TensorProduct.inductionOn with
      | tmul r u => simp [coord, map_smul]
      | add a b ha hb => simp [map_add, ha, hb]
    have hcoord_mem : ∀ i, coord i x ∈ Wχ := by
      intro i
      change coord i x ∈ (Wχ : Set W)
      rw [hWχ]
      intro γ
      rw [← hcoord_G i γ x, heig γ, map_smul]
    have hdecomp : ∀ z : R ⊗[K] W,
        ∃ s : Finset (Module.Basis.ofVectorSpaceIndex K R),
          z = ∑ i ∈ s, bR i ⊗ₜ[K] coord i z := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul r u =>
        refine ⟨(bR.repr r).support, ?_⟩
        have hr : r = ∑ i ∈ (bR.repr r).support, bR.repr r i • bR i := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
            (bR.linearCombination_repr r).symm
        conv_lhs => rw [hr]
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [coord, TensorProduct.smul_tmul]
      | add a b ha hb =>
        rcases ha with ⟨sa, hsa⟩
        rcases hb with ⟨sb, hsb⟩
        refine ⟨sa ∪ sb, ?_⟩
        have ha' : a = ∑ i ∈ sa ∪ sb, bR i ⊗ₜ[K] coord i a := by
          conv_lhs => rw [hsa]
          refine Finset.sum_subset Finset.subset_union_left fun i _ hi => ?_
          have h0 : coord i a = 0 := by
            rw [hsa, map_sum]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simp [coord, bR.coord_apply, bR.repr_self, hji]
          simp [h0]
        have hb' : b = ∑ i ∈ sa ∪ sb, bR i ⊗ₜ[K] coord i b := by
          conv_lhs => rw [hsb]
          refine Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_
          have h0 : coord i b = 0 := by
            rw [hsb, map_sum]
            refine Finset.sum_eq_zero fun j hj => ?_
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            simp [coord, bR.coord_apply, bR.repr_self, hji]
          simp [h0]
        conv_lhs => rw [ha', hb']
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [map_add, TensorProduct.tmul_add]
    obtain ⟨s, hs⟩ := hdecomp x
    rw [hs]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact ⟨bR i ⊗ₜ[K] ⟨coord i x, hcoord_mem i⟩, rfl⟩
  have hmaps : ∀ x ∈ Vχ.baseChange R, e x ∈ Wχ.baseChange R := by
    intro x hx
    apply hW_mpr
    intro γ
    rw [← hinter γ x, hV_mp x hx γ, ← algebraMap_smul R, e.map_smul, algebraMap_smul]
  have hmaps_symm : ∀ y ∈ Wχ.baseChange R, e.symm y ∈ Vχ.baseChange R := by
    intro y hy
    apply hV_mpr
    intro γ
    apply e.injective
    rw [hinter γ (e.symm y), e.apply_symm_apply, hW_mp y hy γ,
      ← algebraMap_smul R (χ γ) (e.symm y), e.map_smul, algebraMap_smul, e.apply_symm_apply]
  refine ⟨
    { toFun := fun x => ⟨e x.1, hmaps x.1 x.2⟩
      invFun := fun y => ⟨e.symm y.1, hmaps_symm y.1 y.2⟩
      left_inv := fun x => Subtype.ext (e.left_inv x.1)
      right_inv := fun y => Subtype.ext (e.right_inv y.1)
      map_add' := fun x y => Subtype.ext (e.map_add x.1 y.1)
      map_smul' := fun r x => Subtype.ext (e.map_smul r x.1) },
    fun _ => rfl⟩

end HodgeAtoms
