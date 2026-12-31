module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.profile_decrease_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.profile_decrease_block.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

/-!
# Pi-desingularization of a simplicial projective cobordism

A simplicial projective cobordism over a regular cone complex whose projected boundaries are
regular subdivisions can be made pi-nonsingular by a finite sequence of rational star
subdivisions at relative interior vectors, never at boundary cones (Abramovich-Matsuki-Rashid,
Theorem 5.1).
-/

public section

namespace HodgeAtoms

universe u

/-- Pi-desingularization: a simplicial projective cobordism with regular projected boundaries is
carried by a finite sequence of rational star subdivisions at relative interior vectors, never at
boundary cones, to a simplicial projective pi-nonsingular cobordism preserving all regular
independent cones and both boundaries. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization"]
theorem ConeComplex.Cobordism.pi_desingularization {K : ConeComplex.{u}} {B : K.Cobordism}
    (hproj : B.IsProjective)
    (hlow_reg : ∀ c, (B.lower.fan c).IsRegular)
    (hup_reg : ∀ c, (B.upper.fan c).IsRegular) :
    ∃ B' : K.Cobordism, B'.IsPiNonsingular ∧ B'.IsProjective ∧
      (∀ c, fanBoundaryCones (B'.fan c) (0, -1) = fanBoundaryCones (B.fan c) (0, -1) ∧
             fanBoundaryCones (B'.fan c) (0, 1) = fanBoundaryCones (B.fan c) (0, 1)) ∧
      (∀ c, ∀ σ ∈ (B.fan c).cones, K.IsPiNonsingularCone c σ → σ ∈ (B'.fan c).cones) ∧
      Relation.ReflTransGen
        (fun C D : K.Cobordism =>
          ∃ (F : ∀ c, TauCeti.Toric.Fan (K.heightLattice c)) (a : K.Cell)
            (σ : PointedCone ℝ ((K.rays a → ℝ) × ℝ)) (v : (K.rays a → ℝ) × ℝ),
            (∀ c, D.fan c = F c) ∧ C.IsRationalStarSubdivision F a σ v ∧
              v ∈ σ ∧ (∀ τ, τ.IsFaceOf σ → τ ≠ σ → v ∉ τ) ∧ v ≠ 0 ∧
              σ ∉ fanBoundaryCones (C.fan a) (0, -1) ∧
              σ ∉ fanBoundaryCones (C.fan a) (0, 1)) B B' := by
  -- One `IsOneStarStep` is a step in the relation of the conclusion, with the minimal
  -- supporting cell as the cell `a`.
  have step_lift : ∀ {X Y : K.Cobordism}, X.IsOneStarStep Y →
      ∃ (F : ∀ c, TauCeti.Toric.Fan (K.heightLattice c)) (a : K.Cell)
        (σ : PointedCone ℝ ((K.rays a → ℝ) × ℝ)) (v : (K.rays a → ℝ) × ℝ),
        (∀ c, Y.fan c = F c) ∧ X.IsRationalStarSubdivision F a σ v ∧
          v ∈ σ ∧ (∀ τ, τ.IsFaceOf σ → τ ≠ σ → v ∉ τ) ∧ v ≠ 0 ∧
          σ ∉ fanBoundaryCones (X.fan a) (0, -1) ∧
          σ ∉ fanBoundaryCones (X.fan a) (0, 1) := by
    intro X Y hstep
    obtain ⟨c₀, δ, v, hAt, _hδmem, hvmem, hvrel, hvne, hδlow, hδup⟩ :=
      ConeComplex.Cobordism.isOneStarStep_iff.1 hstep
    have hδray : ∀ r : K.rays c₀, ∃ w ∈ δ, 0 < w.1 r :=
      (ConeComplex.Cobordism.isRationalStarSubdivisionAt_iff.1 hAt).1
    have hface : K.faceLE c₀ c₀ :=
      (PreConeComplex.isRegular_iff.1 K.isRegular).2.2.1 c₀
    have hmapid : ∀ w : (K.rays c₀ → ℝ) × ℝ,
        ((Function.ExtendByZero.linearMap ℝ ℝ
          (Set.inclusion (Set.Subset.refl (K.rays c₀)))).prodMap LinearMap.id) w = w := by
      intro w
      refine Prod.ext ?_ rfl
      funext r
      show (Function.ExtendByZero.linearMap ℝ ℝ
        (Set.inclusion (Set.Subset.refl (K.rays c₀)))) w.1 r = w.1 r
      rw [Function.ExtendByZero.linearMap_apply]
      exact (Set.inclusion_injective _).extend_apply w.1 0 r
    have hsub : X.IsRationalStarSubdivision (fun c => Y.fan c) c₀ δ v := by
      rw [ConeComplex.Cobordism.isRationalStarSubdivision_iff]
      refine ⟨c₀, Set.Subset.refl _, δ, v, hface,
        fun r => ⟨fun _ => hδray r, fun _ => r.2⟩, ?_, hmapid v, hAt⟩
      ext w
      simp only [PointedCone.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [hmapid x]
      · intro hw
        exact ⟨w, hw, hmapid w⟩
    exact ⟨fun c => Y.fan c, c₀, δ, v, fun c => rfl, hsub, hvmem, hvrel, hvne, hδlow, hδup⟩
  have key : ∀ (n : (ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) ×ₗ ℕ) (B : K.Cobordism),
      B.piMultiplicityProfile = n → B.IsProjective →
      (∀ c, (B.lower.fan c).IsRegular) → (∀ c, (B.upper.fan c).IsRegular) →
      ∃ B' : K.Cobordism, B'.IsPiNonsingular ∧ B'.IsProjective ∧
        (∀ c, fanBoundaryCones (B'.fan c) (0, -1) = fanBoundaryCones (B.fan c) (0, -1) ∧
               fanBoundaryCones (B'.fan c) (0, 1) = fanBoundaryCones (B.fan c) (0, 1)) ∧
        (∀ c, ∀ σ ∈ (B.fan c).cones, K.IsPiNonsingularCone c σ → σ ∈ (B'.fan c).cones) ∧
        Relation.ReflTransGen
          (fun C D : K.Cobordism =>
            ∃ (F : ∀ c, TauCeti.Toric.Fan (K.heightLattice c)) (a : K.Cell)
              (σ : PointedCone ℝ ((K.rays a → ℝ) × ℝ)) (v : (K.rays a → ℝ) × ℝ),
              (∀ c, D.fan c = F c) ∧ C.IsRationalStarSubdivision F a σ v ∧
                v ∈ σ ∧ (∀ τ, τ.IsFaceOf σ → τ ≠ σ → v ∉ τ) ∧ v ≠ 0 ∧
                σ ∉ fanBoundaryCones (C.fan a) (0, -1) ∧
                σ ∉ fanBoundaryCones (C.fan a) (0, 1)) B B' := by
    intro n
    refine WellFounded.induction (C := fun m => ∀ (B : K.Cobordism),
      B.piMultiplicityProfile = m → B.IsProjective →
      (∀ c, (B.lower.fan c).IsRegular) → (∀ c, (B.upper.fan c).IsRegular) →
      ∃ B' : K.Cobordism, B'.IsPiNonsingular ∧ B'.IsProjective ∧
        (∀ c, fanBoundaryCones (B'.fan c) (0, -1) = fanBoundaryCones (B.fan c) (0, -1) ∧
               fanBoundaryCones (B'.fan c) (0, 1) = fanBoundaryCones (B.fan c) (0, 1)) ∧
        (∀ c, ∀ σ ∈ (B.fan c).cones, K.IsPiNonsingularCone c σ → σ ∈ (B'.fan c).cones) ∧
        Relation.ReflTransGen
          (fun C D : K.Cobordism =>
            ∃ (F : ∀ c, TauCeti.Toric.Fan (K.heightLattice c)) (a : K.Cell)
              (σ : PointedCone ℝ ((K.rays a → ℝ) × ℝ)) (v : (K.rays a → ℝ) × ℝ),
              (∀ c, D.fan c = F c) ∧ C.IsRationalStarSubdivision F a σ v ∧
                v ∈ σ ∧ (∀ τ, τ.IsFaceOf σ → τ ≠ σ → v ∉ τ) ∧ v ≠ 0 ∧
                σ ∉ fanBoundaryCones (C.fan a) (0, -1) ∧
                σ ∉ fanBoundaryCones (C.fan a) (0, 1)) B B') wellFounded_lt n ?_
    intro m ih B hn hprojB hlowB hupB
    by_cases hns : B.IsPiNonsingular
    · exact ⟨B, hns, hprojB, fun c => ⟨rfl, rfl⟩, fun c σ hσ _ => hσ,
        Relation.ReflTransGen.refl⟩
    · have hreg_low : ∀ c : K.Cell, ∀ ρ ∈ (B.lower.fan c).cones,
          TauCeti.Toric.IsRegularCone (K.cellLattice c) ρ :=
        fun c ρ hρ => TauCeti.Toric.Fan.isRegular_iff.1 (hlowB c) ρ hρ
      have hreg_up : ∀ c : K.Cell, ∀ ρ ∈ (B.upper.fan c).cones,
          TauCeti.Toric.IsRegularCone (K.cellLattice c) ρ :=
        fun c ρ hρ => TauCeti.Toric.Fan.isRegular_iff.1 (hupB c) ρ hρ
      obtain ⟨C, hpathBC, hprof_lt, hpreserveBC, hboundBC, hprojC⟩ :=
        ConeComplex.Cobordism.profile_decrease_block (B := B) hns hreg_low hreg_up
      have hClt : C.piMultiplicityProfile < m := by
        rw [← hn]; exact hprof_lt
      have hClow : ∀ c, (C.lower.fan c).IsRegular := by
        intro c
        have hcones : (C.lower.fan c).cones = (B.lower.fan c).cones := by
          rw [C.lower_cones, B.lower_cones, (hboundBC c).1]
        rw [TauCeti.Toric.Fan.isRegular_iff, hcones]
        exact TauCeti.Toric.Fan.isRegular_iff.1 (hlowB c)
      have hCup : ∀ c, (C.upper.fan c).IsRegular := by
        intro c
        have hcones : (C.upper.fan c).cones = (B.upper.fan c).cones := by
          rw [C.upper_cones, B.upper_cones, (hboundBC c).2]
        rw [TauCeti.Toric.Fan.isRegular_iff, hcones]
        exact TauCeti.Toric.Fan.isRegular_iff.1 (hupB c)
      obtain ⟨B', hns', hproj', hbound', hpreserve', hpath'⟩ :=
        ih C.piMultiplicityProfile hClt C rfl (hprojC hprojB) hClow hCup
      refine ⟨B', hns', hproj', ?_, ?_, ?_⟩
      · intro c
        exact ⟨(hbound' c).1.trans (hboundBC c).1, (hbound' c).2.trans (hboundBC c).2⟩
      · intro c σ hσB hσns
        exact hpreserve' c σ (hpreserveBC c σ hσB hσns) hσns
      · let targetRelation : K.Cobordism → K.Cobordism → Prop :=
          (fun C D : K.Cobordism =>
          ∃ (F : ∀ c, TauCeti.Toric.Fan (K.heightLattice c)) (a : K.Cell)
            (σ : PointedCone ℝ ((K.rays a → ℝ) × ℝ)) (v : (K.rays a → ℝ) × ℝ),
            (∀ c, D.fan c = F c) ∧ C.IsRationalStarSubdivision F a σ v ∧
              v ∈ σ ∧ (∀ τ, τ.IsFaceOf σ → τ ≠ σ → v ∉ τ) ∧ v ≠ 0 ∧
              σ ∉ fanBoundaryCones (C.fan a) (0, -1) ∧
              σ ∉ fanBoundaryCones (C.fan a) (0, 1))
        exact (Relation.ReflTransGen.mono (r := ConeComplex.Cobordism.IsOneStarStep)
          (p := targetRelation) (fun X Y h => step_lift h) B C hpathBC).trans hpath'
  exact key B.piMultiplicityProfile B rfl hproj hlow_reg hup_reg

end HodgeAtoms

