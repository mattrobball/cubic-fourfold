module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
public import Mathlib.Geometry.Convex.Cone.Face.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.complex_weak_factorization.ordering_step_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_face_compat
import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Basic

/-!
# Combinatorial weak factorization for projective subdivisions of a regular cone complex

Morelli's theorem in the form of Abramovich-Matsuki-Rashid for conical complexes: a regular
projective subdivision of a regular cone complex is connected to the trivial subdivision by
smooth star subdivisions and their inverses through regular subdivisions.
-/

public section

namespace HodgeAtoms

universe u

/-- Combinatorial (toric / toroidal) weak factorization for a regular projective subdivision. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.complex_weak_factorization"]
theorem ConeComplex.complex_weak_factorization {K : ConeComplex.{u}}
    (Δ : K.Subdivision) (hΔ : ∀ c, (Δ.fan c).IsRegular) (hproj : Δ.IsProjective) :
    ∃ (ℓ : ℕ) (Γ : Fin (ℓ + 1) → K.Subdivision) (hΓ : ∀ j c, ((Γ j).fan c).IsRegular),
      Γ 0 = Δ ∧
      (∀ c, ((Γ (Fin.last ℓ)).fan c).cones =
        {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))}) ∧
      ∀ j : Fin ℓ,
        (Γ j.succ).IsSmoothStarSubdivision (Γ j.castSucc) (hΓ j.castSucc) ∨
        (Γ j.castSucc).IsSmoothStarSubdivision (Γ j.succ) (hΓ j.succ) := by
  classical
  -- Subdivisions with the same cones in every cell are equal.
  have hext : ∀ Δ₁ Δ₂ : K.Subdivision, (∀ c, (Δ₁.fan c).cones = (Δ₂.fan c).cones) → Δ₁ = Δ₂ := by
    intro Δ₁ Δ₂ h
    cases Δ₁
    cases Δ₂
    congr 1
    funext c
    exact TauCeti.Toric.Fan.ext_iff.mpr (h c)
  -- A fan whose cones are the faces of the positive orthant is regular.
  have htriv : ∀ (Δ₁ : K.Subdivision) (c : K.Cell),
      (Δ₁.fan c).cones = {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))} →
      (Δ₁.fan c).IsRegular := by
    intro Δ₁ c h
    have : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
    have : Fintype (K.rays c) := Fintype.ofFinite _
    have hi : TauCeti.Toric.IsIntegralLattice (K.cellLattice c) := by
      refine TauCeti.Toric.isIntegralLattice_of_basis (Pi.basisFun ℤ (K.rays c))
        (Pi.basisFun ℝ (K.rays c)) ?_
      intro r
      funext r'
      rw [Pi.basisFun_apply, Pi.basisFun_apply]
      obtain rfl | h := eq_or_ne r' r
      · simp
      · simp [h]
    have hreg := TauCeti.Toric.Fan.isRegular_affineSpace (b := Pi.basisFun ℤ (K.rays c)) hi
    rw [TauCeti.Toric.Fan.isRegular_iff] at hreg ⊢
    intro σ hσ
    apply hreg
    rw [TauCeti.Toric.Fan.mem_affineSpace_cones]
    have hh : PointedCone.hull ℝ (Set.range fun j => K.cellLattice c (Pi.basisFun ℤ (K.rays c) j)) =
        PointedCone.positive ℝ (K.rays c → ℝ) := hull_range_basisFun_eq_positive (ι := K.rays c)
    rw [hh]
    rw [h] at hσ
    exact hσ
  -- Step 1: a projective simplicial cobordism from `Δ` to the trivial subdivision.
  obtain ⟨B, hBproj, hBlow, hBup⟩ := ConeComplex.projective_cobordism_exists Δ hΔ hproj
  have hlow_reg : ∀ c, (B.lower.fan c).IsRegular := by
    rw [hBlow]
    exact hΔ
  have hup_reg : ∀ c, (B.upper.fan c).IsRegular := fun c => htriv _ c (hBup c)
  -- Step 2: π-desingularization, keeping both boundaries.
  obtain ⟨B', hpi, hproj', hbd, -, -⟩ :=
    ConeComplex.Cobordism.pi_desingularization hBproj hlow_reg hup_reg
  have hB'low : B'.lower = Δ := by
    rw [← hBlow]
    apply hext
    intro c
    rw [B'.lower_cones, B.lower_cones, (hbd c).1]
  have hB'up : ∀ c, (B'.upper.fan c).cones =
      {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))} := by
    intro c
    rw [B'.upper_cones, (hbd c).2, ← B.upper_cones]
    exact hBup c
  -- Step 3: the circuit ordering and its regular cuts.
  obtain ⟨m, σ, Γ, hcov, hdisj, h0, hlast, hcut, hlowS, hupS, hstep, hreg⟩ :=
    ConeComplex.Cobordism.cobordism_ordering B' hproj'
  have hΓ : ∀ k c, ((Γ k).fan c).IsRegular := hreg hpi
  -- Step 4: a common smooth star refinement of consecutive cuts.
  have hex : ∀ i : Fin m, ∃ Γ'' : K.Subdivision, (∀ c, (Γ''.fan c).IsRegular) ∧
      Γ''.IsSmoothStarSubdivision (Γ i.castSucc) (hΓ i.castSucc) ∧
      Γ''.IsSmoothStarSubdivision (Γ i.succ) (hΓ i.succ) := by
    intro i
    obtain ⟨Γ'', c₀, τm, τp, hm, hp, hm₀, hp₀, hmpos, hppos, hreg, h1, h2, -⟩ :=
      ConeComplex.Cobordism.ordering_step_refinement hpi hproj' σ Γ hcov hdisj
        h0 hlast hcut hlowS hupS hstep hΓ i
    exact ⟨Γ'', hreg,
      (ConeComplex.Subdivision.isSmoothStarSubdivision_iff (hΓ i.castSucc)).2
        ⟨c₀, τm, hm, hm₀, hmpos, h1⟩,
      (ConeComplex.Subdivision.isSmoothStarSubdivision_iff (hΓ i.succ)).2
        ⟨c₀, τp, hp, hp₀, hppos, h2⟩⟩
  choose Γ'' hΓ''reg hΓ''low hΓ''up using hex
  -- Step 5: interleave the cuts and the refinements.
  let G : Fin (2 * m + 1) → K.Subdivision := fun j =>
    if h : j.val % 2 = 0 then Γ ⟨j.val / 2, by omega⟩ else Γ'' ⟨j.val / 2, by omega⟩
  have hGe : ∀ (i : ℕ) (hi : i < m + 1), G ⟨2 * i, by omega⟩ = Γ ⟨i, hi⟩ := by
    intro i hi
    dsimp only [G]
    rw [dif_pos (by show 2 * i % 2 = 0; omega)]
    congr 1
    apply Fin.ext
    show 2 * i / 2 = i
    omega
  have hGo : ∀ (i : ℕ) (hi : i < m), G ⟨2 * i + 1, by omega⟩ = Γ'' ⟨i, hi⟩ := by
    intro i hi
    dsimp only [G]
    rw [dif_neg (by show ¬ (2 * i + 1) % 2 = 0; omega)]
    congr 1
    apply Fin.ext
    show (2 * i + 1) / 2 = i
    omega
  have hG : ∀ j c, ((G j).fan c).IsRegular := by
    intro j c
    dsimp only [G]
    split_ifs
    · exact hΓ _ c
    · exact hΓ''reg _ c
  have key1 : ∀ (X Y : K.Subdivision) (hY : ∀ c, (Y.fan c).IsRegular) (i : Fin m),
      X = Γ'' i → Y = Γ i.castSucc → X.IsSmoothStarSubdivision Y hY := by
    rintro X Y hY i rfl rfl
    exact hΓ''low i
  have key2 : ∀ (X Y : K.Subdivision) (hY : ∀ c, (Y.fan c).IsRegular) (i : Fin m),
      X = Γ'' i → Y = Γ i.succ → X.IsSmoothStarSubdivision Y hY := by
    rintro X Y hY i rfl rfl
    exact hΓ''up i
  refine ⟨2 * m, G, hG, ?_, ?_, ?_⟩
  · have e : (0 : Fin (2 * m + 1)) = ⟨2 * 0, by omega⟩ := Fin.ext (by simp)
    rw [e]
    exact (hGe 0 (by omega)).trans ((congrArg Γ (Fin.ext (by simp))).trans (h0.trans hB'low))
  · intro c
    have e : Fin.last (2 * m) = ⟨2 * m, by omega⟩ := Fin.ext rfl
    rw [e, hGe m (by omega)]
    have e' : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
    rw [e', hlast]
    exact hB'up c
  · intro j
    obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' j.val
    · left
      have him : i < m := by omega
      refine key1 _ _ _ ⟨i, him⟩ ?_ ?_
      · have e : j.succ = ⟨2 * i + 1, by omega⟩ :=
          Fin.ext (by show j.val + 1 = 2 * i + 1; omega)
        rw [e]
        exact hGo i him
      · have e : j.castSucc = ⟨2 * i, by omega⟩ := Fin.ext (by show j.val = 2 * i; omega)
        rw [e]
        exact (hGe i (by omega)).trans (congrArg Γ (Fin.ext rfl))
    · right
      have him : i < m := by omega
      refine key2 _ _ _ ⟨i, him⟩ ?_ ?_
      · have e : j.castSucc = ⟨2 * i + 1, by omega⟩ :=
          Fin.ext (by show j.val = 2 * i + 1; omega)
        rw [e]
        exact hGo i him
      · have e : j.succ = ⟨2 * (i + 1), by omega⟩ :=
          Fin.ext (by show j.val + 1 = 2 * (i + 1); omega)
        rw [e]
        exact (hGe (i + 1) (by omega)).trans (congrArg Γ (Fin.ext rfl))

end HodgeAtoms
