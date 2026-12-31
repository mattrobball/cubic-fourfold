module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.Fan.Scheme
import TauCeti.Geometry.Toric.Algebraic.Fan.SubfanScheme

/-!
# The part of a toric morphism over a subfan of the target, in other lattice coordinates

A morphism of fans which is an isomorphism of lattices and carries cones to cones identifies its
source with a subfan of its target. If the source of such a morphism is the preimage of a subfan
under a morphism of fans, the resulting square of toric schemes is cartesian.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

open TauCeti.Toric

/-- A morphism of fans which is an isomorphism of lattices and carries the cones of the source
onto the cones of a subfan of the target gives an isomorphism of the toric scheme of the source with
the toric scheme of the subfan. -/
private lemma exists_isIso_subfan {N N' V V' : Type} [AddCommGroup N] [AddCommGroup N']
    [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V'] {i : N →+ V} {i' : N' →+ V'}
    {Φ : TauCeti.Toric.Fan i} {Φ' : TauCeti.Toric.Fan i'} (E : FanHom Φ' Φ) (eN : N' ≃+ N)
    (eV : V' ≃ₗ[ℝ] V) (hN : ∀ n, E.latticeMap n = eN n) (hV : ∀ v, E.realMap v = eV v)
    (S : Set (PointedCone ℝ V)) (hS : S ⊆ Φ.cones)
    (hface : ∀ ⦃σ τ⦄, σ ∈ S → τ.IsFaceOf σ → τ ∈ S)
    (h1 : ∀ σ ∈ Φ'.cones, σ.map E.realMap ∈ S)
    (h2 : ∀ σ ∈ S, ∃ σ' ∈ Φ'.cones, σ'.map E.realMap = σ) :
    ∃ E' : FanHom Φ' (Φ.subfan S hS hface),
      (Φ.subfanInclusion S hS hface).comp E' = E ∧ IsIso E'.algebraicMap := by
  let E' : FanHom Φ' (Φ.subfan S hS hface) :=
    { latticeMap := E.latticeMap
      realMap := E.realMap
      map_lattice := E.map_lattice
      map_cone := fun σ hσ => ⟨_, h1 σ hσ, le_rfl⟩ }
  let G : FanHom (Φ.subfan S hS hface) Φ' :=
    { latticeMap := eN.symm.toAddMonoidHom
      realMap := eV.symm.toLinearMap
      map_lattice := fun n => by
        obtain ⟨m, rfl⟩ := eN.surjective n
        have h := E.map_lattice m
        rw [hV, hN] at h
        simp [← h]
      map_cone := fun σ hσ => by
        obtain ⟨σ', hσ', rfl⟩ := h2 σ hσ
        refine ⟨σ', hσ', ?_⟩
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have : eV.symm (E.realMap v) = v := by rw [hV, eV.symm_apply_apply]
        exact this.symm ▸ hv }
  have hGE : G.comp E' = FanHom.id _ := FanHom.ext (by
    rw [FanHom.comp_latticeMap, FanHom.id_latticeMap]
    ext n
    exact (congrArg eN.symm (hN n)).trans (eN.symm_apply_apply n))
  have hEG : E'.comp G = FanHom.id _ := FanHom.ext (by
    rw [FanHom.comp_latticeMap, FanHom.id_latticeMap]
    ext n
    exact (hN _).trans (eN.apply_symm_apply n))
  refine ⟨E', FanHom.ext ?_, G.algebraicMap, ?_, ?_⟩
  · ext n
    simp [E']
  · rw [← FanHom.algebraicMap_comp, hGE, FanHom.algebraicMap_id]
  · rw [← FanHom.algebraicMap_comp, hEG, FanHom.algebraicMap_id]

/-- Let `f : Φ ⟶ Φ₀`, `g : Φ' ⟶ Φ₀'` be morphisms of fans and `E : Φ' ⟶ Φ`, `E₀ : Φ₀' ⟶ Φ₀`
morphisms with `f ∘ E = E₀ ∘ g` which are isomorphisms of lattices and carry cones to cones.
Suppose every cone of `Φ` which `f` maps into the image of a cone of `Φ₀'` is the image of a cone
of `Φ'`. Then the square of toric schemes is cartesian. -/
theorem isPullback_fan_piece {N N' N₀ N₀' V V' V₀ V₀' : Type} [AddCommGroup N] [AddCommGroup N']
    [AddCommGroup N₀] [AddCommGroup N₀'] [AddCommGroup V] [AddCommGroup V'] [AddCommGroup V₀]
    [AddCommGroup V₀'] [Module ℝ V] [Module ℝ V'] [Module ℝ V₀] [Module ℝ V₀']
    {i : N →+ V} {i' : N' →+ V'} {i₀ : N₀ →+ V₀} {i₀' : N₀' →+ V₀'}
    {Φ : TauCeti.Toric.Fan i} {Φ' : TauCeti.Toric.Fan i'} {Φ₀ : TauCeti.Toric.Fan i₀}
    {Φ₀' : TauCeti.Toric.Fan i₀'} (f : FanHom Φ Φ₀) (g : FanHom Φ' Φ₀') (E : FanHom Φ' Φ)
    (E₀ : FanHom Φ₀' Φ₀) (hcomm : f.comp E = E₀.comp g)
    (eN : N' ≃+ N) (eV : V' ≃ₗ[ℝ] V) (hN : ∀ n, E.latticeMap n = eN n)
    (hV : ∀ v, E.realMap v = eV v)
    (eN₀ : N₀' ≃+ N₀) (eV₀ : V₀' ≃ₗ[ℝ] V₀) (hN₀ : ∀ n, E₀.latticeMap n = eN₀ n)
    (hV₀ : ∀ v, E₀.realMap v = eV₀ v)
    (hE : ∀ σ ∈ Φ'.cones, σ.map E.realMap ∈ Φ.cones)
    (hE₀ : ∀ σ ∈ Φ₀'.cones, σ.map E₀.realMap ∈ Φ₀.cones)
    (hpre : ∀ σ ∈ Φ.cones, ∀ τ ∈ Φ₀'.cones, σ.map f.realMap ≤ τ.map E₀.realMap →
      ∃ σ' ∈ Φ'.cones, σ'.map E.realMap = σ) :
    IsPullback E.algebraicMap g.algebraicMap f.algebraicMap E₀.algebraicMap := by
  let S : Set (PointedCone ℝ V₀) := {σ | ∃ τ ∈ Φ₀'.cones, τ.map E₀.realMap = σ}
  have hS : S ⊆ Φ₀.cones := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact hE₀ τ hτ
  have hinj : Function.Injective E₀.realMap := fun x y h => eV₀.injective (by
    rw [← hV₀, ← hV₀, h])
  have hface : ∀ ⦃σ τ⦄, σ ∈ S → τ.IsFaceOf σ → τ ∈ S := by
    rintro _ τ ⟨σ, hσ, rfl⟩ hτ
    have hle : ∀ v ∈ τ, ∃ w ∈ σ, E₀.realMap w = v := fun v hv => hτ.le hv
    have hmap : (τ.comap E₀.realMap).map E₀.realMap = τ := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hv
        obtain ⟨w, -, rfl⟩ := hle v hv
        exact ⟨w, hv, rfl⟩
    refine ⟨τ.comap E₀.realMap, Φ₀'.mem_of_isFaceOf hσ ?_, hmap⟩
    exact PointedCone.IsFaceOf.of_map_injective hinj (hmap.symm ▸ hτ)
  have hmono : ∀ σ ∈ Φ'.cones, σ.map E.realMap ∈ f.preimageCones S := by
    intro σ hσ
    have hσΦ := hE σ hσ
    refine (f.mem_preimageCones_iff S hσΦ).2 ?_
    obtain ⟨τ, hτ, hστ⟩ := g.map_cone hσ
    have hreal : f.realMap ∘ₗ E.realMap = E₀.realMap ∘ₗ g.realMap := by
      rw [← FanHom.comp_realMap, ← FanHom.comp_realMap, hcomm]
    have hle : (σ.map E.realMap).map f.realMap ≤ τ.map E₀.realMap := by
      rw [PointedCone.map_map, hreal, ← PointedCone.map_map]
      exact Submodule.map_mono hστ
    exact hface ⟨τ, hτ, rfl⟩ (Φ₀.isFaceOf_of_le (hE₀ τ hτ) (f.leastCone_mem hσΦ)
      (f.leastCone_le hσΦ (hE₀ τ hτ) hle))
  obtain ⟨E', hE', h1⟩ := exists_isIso_subfan E eN eV hN hV (f.preimageCones S)
    (f.preimageCones_subset S) (f.preimageCones_closedUnderFaces S hface) hmono (by
      intro σ hσS
      have hσ := f.preimageCones_subset S hσS
      obtain ⟨τ, hτ, hτσ⟩ := (f.mem_preimageCones_iff S hσ).1 hσS
      exact hpre σ hσ τ hτ (hτσ ▸ f.map_le_leastCone hσ))
  obtain ⟨E₀', hE₀', h2⟩ := exists_isIso_subfan E₀ eN₀ eV₀ hN₀ hV₀ S hS hface
    (fun σ hσ => ⟨σ, hσ, rfl⟩) (fun σ hσ => hσ)
  refine IsPullback.of_iso (f.isPullback_preimageSubfan_algebraicMap S hS hface)
    (asIso E'.algebraicMap).symm (Iso.refl _) (asIso E₀'.algebraicMap).symm (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp, Iso.refl_hom, Category.comp_id,
      ← FanHom.algebraicMap_comp, hE']
  · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.eq_inv_comp, ← Category.assoc,
      IsIso.comp_inv_eq, ← FanHom.algebraicMap_comp, ← FanHom.algebraicMap_comp]
    congr 1
    apply FanHom.ext
    have e1 : E'.latticeMap = E.latticeMap := by
      rw [← hE', FanHom.comp_latticeMap, Fan.subfanInclusion_latticeMap]; rfl
    have e2 : E₀'.latticeMap = E₀.latticeMap := by
      rw [← hE₀', FanHom.comp_latticeMap, Fan.subfanInclusion_latticeMap]; rfl
    have e3 := congrArg FanHom.latticeMap hcomm
    rw [FanHom.comp_latticeMap, FanHom.comp_latticeMap] at e3 ⊢
    rw [FanHom.restrictToPreimage_latticeMap, e1, e2, e3]
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp, Iso.refl_hom, Category.comp_id,
      ← FanHom.algebraicMap_comp, hE₀']

end HodgeAtoms
