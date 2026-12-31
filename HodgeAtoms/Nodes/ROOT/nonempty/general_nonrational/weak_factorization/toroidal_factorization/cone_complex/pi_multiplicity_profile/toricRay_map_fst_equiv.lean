module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import TauCeti.Geometry.Toric.Algebraic.Ray.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit

/-!
# Projection of rays of a π-independent cone

For a π-independent cone, projection to the first factor is injective on the cone and on
its span, so it sends rays to rays bijectively.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

/-- If `τ` in `E × ℝ` is not π-dependent, projection to `E` induces an equivalence
`ToricRay τ ≃ ToricRay (τ.map fst)` sending each ray to its image cone. -/
@[blueprint "toricRay_map_fst_equiv"]
theorem toricRay_map_fst_equiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : PointedCone ℝ (E × ℝ)} (hτ : ¬ IsPiDependent τ) :
    ∃ e : ToricRay τ ≃ ToricRay (τ.map (LinearMap.fst ℝ E ℝ)),
      ∀ ρ : ToricRay τ, (e ρ).toPointedCone =
        ρ.toPointedCone.map (LinearMap.fst ℝ E ℝ) := by
  have hinj : Set.InjOn Prod.fst (τ : Set (E × ℝ)) := by
    simpa [isPiDependent_iff] using hτ
  -- Projection is injective on the span of any subcone of `τ`.
  have hspaninj : ∀ {F : PointedCone ℝ (E × ℝ)}, F ≤ τ →
      ∀ v ∈ Submodule.span ℝ (F : Set (E × ℝ)),
        (LinearMap.fst ℝ E ℝ) v = 0 → v = 0 := by
    have hdisj : Disjoint (Submodule.span ℝ (τ : Set (E × ℝ)))
        (LinearMap.ker (LinearMap.fst ℝ E ℝ)) := by
      rw [Submodule.disjoint_def]
      rintro ⟨a, t⟩ hx h0
      obtain rfl : a = 0 := h0
      by_contra hne
      have ht : t ≠ 0 := fun h => hne (by rw [h]; rfl)
      refine hτ (isPiDependent_iff_mem_span.2 ?_)
      have hmem := Submodule.smul_mem _ t⁻¹ hx
      simpa [ht] using hmem
    intro F hF v hv h0
    exact (Submodule.disjoint_def.1 hdisj) v
      (Submodule.span_mono hF hv) (LinearMap.mem_ker.2 h0)
  -- Projection preserves span finrank for subcones of `τ`.
  have hfinrank : ∀ {F : PointedCone ℝ (E × ℝ)}, F ≤ τ →
      Module.finrank ℝ (Submodule.span ℝ
        ((F.map (LinearMap.fst ℝ E ℝ)) : Set E)) =
        Module.finrank ℝ (Submodule.span ℝ (F : Set (E × ℝ))) := by
    intro F hF
    have hcoe : ((F.map (LinearMap.fst ℝ E ℝ)) : Set E) =
        (LinearMap.fst ℝ E ℝ) '' (F : Set (E × ℝ)) := rfl
    rw [hcoe, ← Submodule.map_span]
    let ψ : (Submodule.span ℝ (F : Set (E × ℝ))) →ₗ[ℝ] E :=
      (LinearMap.fst ℝ E ℝ).comp (Submodule.span ℝ (F : Set (E × ℝ))).subtype
    have hψinj : Function.Injective ψ := by
      intro x y hxy
      apply Subtype.ext
      have hdiff : (x : E × ℝ) - y = 0 := by
        have h0 : (LinearMap.fst ℝ E ℝ) ((x : E × ℝ) - y) = 0 := by
          rw [map_sub]
          have hx : (LinearMap.fst ℝ E ℝ) (x : E × ℝ) = ψ x := rfl
          have hy : (LinearMap.fst ℝ E ℝ) (y : E × ℝ) = ψ y := rfl
          rw [hx, hy, hxy, sub_self]
        exact hspaninj hF _ (sub_mem x.2 y.2) h0
      exact sub_eq_zero.1 hdiff
    have hrange : LinearMap.range ψ =
        (Submodule.span ℝ (F : Set (E × ℝ))).map (LinearMap.fst ℝ E ℝ) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(x : E × ℝ), x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [← hrange, LinearMap.finrank_range_of_inj hψinj]
  -- Projection sends faces of `τ` to faces of the image cone.
  have hmapface : ∀ {F : PointedCone ℝ (E × ℝ)}, F.IsFaceOf τ →
      (F.map (LinearMap.fst ℝ E ℝ)).IsFaceOf (τ.map (LinearMap.fst ℝ E ℝ)) := by
    intro F hF
    refine ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (PointedCone.mem_map).1 hy
      exact (PointedCone.mem_map).2 ⟨x, hF.le hx, rfl⟩
    · intro x y a hx hy ha hxy
      obtain ⟨x', hx', rfl⟩ := (PointedCone.mem_map).1 hx
      obtain ⟨y', hy', rfl⟩ := (PointedCone.mem_map).1 hy
      obtain ⟨z, hzF, hz⟩ := (PointedCone.mem_map).1 hxy
      have hzτ : z ∈ τ := hF.le hzF
      have hsumτ : a • x' + y' ∈ τ := add_mem (τ.smul_mem ha.le hx') hy'
      have hzeq : z = a • x' + y' := hinj hzτ hsumτ (by simpa using hz)
      have hzF' : a • x' + y' ∈ F := hzeq.symm ▸ hzF
      exact (PointedCone.mem_map).2 ⟨x', hF.mem_of_smul_add_mem hx' hy' ha hzF', rfl⟩
  -- The preimage cone `τ ⊓ comap fst G` is a face of `τ` for a face `G` of the image.
  have hcomapface : ∀ {G : PointedCone ℝ E},
      G.IsFaceOf (τ.map (LinearMap.fst ℝ E ℝ)) →
      (τ ⊓ G.comap (LinearMap.fst ℝ E ℝ)).IsFaceOf τ := by
    intro G hG
    refine ⟨inf_le_left, ?_⟩
    intro x y a hx hy ha hxy
    rw [Submodule.mem_inf, PointedCone.mem_comap, map_add, map_smul] at hxy
    refine ⟨hx, ?_⟩
    exact hG.mem_of_smul_add_mem ((PointedCone.mem_map).2 ⟨x, hx, rfl⟩)
      ((PointedCone.mem_map).2 ⟨y, hy, rfl⟩) ha hxy.2
  -- The preimage cone maps back onto `G`.
  have hcomapmap : ∀ {G : PointedCone ℝ E}, G ≤ τ.map (LinearMap.fst ℝ E ℝ) →
      (τ ⊓ G.comap (LinearMap.fst ℝ E ℝ)).map (LinearMap.fst ℝ E ℝ) = G := by
    intro G hG
    apply le_antisymm
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := (PointedCone.mem_map).1 hy
      exact (Submodule.mem_inf.1 hx).2
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := (PointedCone.mem_map).1 (hG hy)
      refine (PointedCone.mem_map).2 ⟨x, ⟨hx, ?_⟩, hxy⟩
      exact (PointedCone.mem_comap).2 (hxy ▸ hy)
  let toFun : ToricRay τ → ToricRay (τ.map (LinearMap.fst ℝ E ℝ)) := fun ρ =>
    ⟨⟨ρ.toPointedCone.map (LinearMap.fst ℝ E ℝ), hmapface ρ.val.isFaceOf⟩, by
      rw [hfinrank ρ.val.isFaceOf.le]
      exact ρ.property⟩
  let invFun : ToricRay (τ.map (LinearMap.fst ℝ E ℝ)) → ToricRay τ := fun ν =>
    ⟨⟨τ ⊓ ν.toPointedCone.comap (LinearMap.fst ℝ E ℝ),
      hcomapface ν.val.isFaceOf⟩, by
        have h1 := hfinrank (F := τ ⊓ ν.toPointedCone.comap (LinearMap.fst ℝ E ℝ))
          inf_le_left
        rw [hcomapmap ν.val.isFaceOf.le] at h1
        rw [← h1]
        exact ν.property⟩
  have hleftcone : ∀ ρ : ToricRay τ,
      τ ⊓ (ρ.toPointedCone.map (LinearMap.fst ℝ E ℝ)).comap (LinearMap.fst ℝ E ℝ) =
        ρ.toPointedCone := by
    intro ρ
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_inf, PointedCone.mem_comap] at hx
      obtain ⟨y, hy, hxy⟩ := (PointedCone.mem_map).1 hx.2
      have hyx : y = x := hinj (ρ.val.isFaceOf.le hy) hx.1 hxy
      exact hyx.symm ▸ hy
    · intro x hx
      refine ⟨ρ.val.isFaceOf.le hx, ?_⟩
      exact (PointedCone.mem_comap).2 ((PointedCone.mem_map).2 ⟨x, hx, rfl⟩)
  have hleftinv : ∀ ρ : ToricRay τ, invFun (toFun ρ) = ρ := fun ρ =>
    SetLike.coe_injective
      (congrArg (fun C : PointedCone ℝ (E × ℝ) => (C : Set (E × ℝ))) (hleftcone ρ))
  have hrightinv : ∀ ν : ToricRay (τ.map (LinearMap.fst ℝ E ℝ)), toFun (invFun ν) = ν :=
    fun ν => SetLike.coe_injective
      (congrArg (fun C : PointedCone ℝ E => (C : Set E))
        (hcomapmap ν.val.isFaceOf.le))
  exact ⟨⟨toFun, invFun, hleftinv, hrightinv⟩, fun ρ => rfl⟩

end HodgeAtoms
