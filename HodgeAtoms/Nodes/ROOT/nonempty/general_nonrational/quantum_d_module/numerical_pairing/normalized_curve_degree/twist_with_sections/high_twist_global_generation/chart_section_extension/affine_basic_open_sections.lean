module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Localization

/-! Sections of a quasi-coherent module over a basic open of an affine scheme. -/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe u

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_section_extension.affine_basic_open_sections"]
theorem affine_basic_open_sections (U : Scheme.{u}) [IsAffine U] (G : U.Modules)
    [G.IsQuasicoherent] (g : Γ(U, ⊤)) :
    (∀ s : Γ(G, U.basicOpen g), ∃ (n : ℕ) (u : Γ(G, ⊤)),
      G.presheaf.map (homOfLE (le_top : U.basicOpen g ≤ ⊤)).op u =
        (U.presheaf.map (homOfLE (le_top : U.basicOpen g ≤ ⊤)).op g) ^ n • s) ∧
    (∀ (g' : Γ(U, ⊤)) (w : Γ(G, U.basicOpen g')),
      G.presheaf.map (homOfLE (inf_le_right : U.basicOpen g ⊓ U.basicOpen g' ≤ _)).op w = 0 →
      ∃ p : ℕ, (U.presheaf.map (homOfLE (le_top : U.basicOpen g' ≤ ⊤)).op g) ^ p • w = 0) := by
  have hA (f : Γ(U, ⊤)) (s : Γ(G, U.basicOpen f)) : ∃ (n : ℕ) (u : Γ(G, ⊤)),
      G.presheaf.map (homOfLE (le_top : U.basicOpen f ≤ ⊤)).op u =
        (U.presheaf.map (homOfLE (le_top : U.basicOpen f ≤ ⊤)).op f) ^ n • s := by
    have := G.isLocalizedModule_basicOpenRestrict (isAffineOpen_top U) f
    obtain ⟨⟨y, _, n, rfl⟩, hy⟩ :=
      IsLocalizedModule.surj (Submonoid.powers f) (G.basicOpenRestrict f) s
    simp only [Submonoid.smul_def] at hy
    rw [← IsScalarTower.algebraMap_smul Γ(U, U.basicOpen f), map_pow,
      basicOpenRestrict_apply] at hy
    exact ⟨n, y, hy.symm⟩
  refine ⟨hA g, fun g' w hw ↦ ?_⟩
  obtain ⟨k, u, hu⟩ := hA g' w
  have hle : U.basicOpen (g * g') ≤ U.basicOpen g ⊓ U.basicOpen g' :=
    (U.basicOpen_mul g g').le
  have := G.isLocalizedModule_basicOpenRestrict (isAffineOpen_top U) (g * g')
  have hz : G.basicOpenRestrict (g * g') u = 0 := by
    rw [basicOpenRestrict_apply,
      show (homOfLE (U.basicOpen_le (g * g'))).op =
        (homOfLE (le_top : U.basicOpen g' ≤ ⊤)).op ≫ (homOfLE inf_le_right).op ≫
          (homOfLE hle).op from rfl,
      Functor.map_comp, Functor.map_comp, CategoryTheory.comp_apply, CategoryTheory.comp_apply,
      hu, map_smul, hw, smul_zero, map_zero]
  obtain ⟨⟨_, p, rfl⟩, hp⟩ :=
    (IsLocalizedModule.eq_zero_iff (Submonoid.powers (g * g')) (G.basicOpenRestrict (g * g'))).mp hz
  have hp' : (g * g') ^ p • u = 0 := hp
  refine ⟨p, ?_⟩
  have hunit : IsUnit (U.presheaf.map (homOfLE (le_top : U.basicOpen g' ≤ ⊤)).op g') :=
    RingedSpace.isUnit_res_basicOpen U.toRingedSpace g'
  have h0 := congrArg (G.presheaf.map (homOfLE (le_top : U.basicOpen g' ≤ ⊤)).op) hp'
  rw [map_smul, hu, map_zero, map_pow, map_mul, mul_pow, smul_smul, mul_assoc, ← pow_add,
    mul_comm, ← smul_smul] at h0
  exact ((hunit.pow (p + k)).smul_left_cancel).mp (h0.trans (smul_zero _).symm)
