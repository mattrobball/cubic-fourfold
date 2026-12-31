module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsProjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api

/-!
# Projective cobordism for a regular projective subdivision

Morelli's cobordism: a regular projective subdivision of a regular cone complex is the lower
boundary of a projective simplicial cobordism whose upper boundary is the trivial subdivision
(Morelli, Section 2; AKMW, proof of thm:morelli-proj).
-/

public section

namespace HodgeAtoms

universe u

/-- A regular projective subdivision is the lower boundary of a projective simplicial
cobordism whose upper boundary is the trivial subdivision (faces of the orthant). -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists"]
theorem ConeComplex.projective_cobordism_exists {K : ConeComplex.{u}} (Δ : K.Subdivision)
    (hΔ : ∀ c, (Δ.fan c).IsRegular) (hproj : Δ.IsProjective) :
    ∃ B : K.Cobordism, B.IsProjective ∧ B.lower = Δ ∧
      ∀ c, (B.upper.fan c).cones =
        {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))} := by
  obtain ⟨ψ, hψcompat, hψpieces, hψle, Bfan, hsimp, hsupp, hface, hprism, hbndlow, hbndup,
      ⟨Ψ₀, hΨ₀compat, hΨ₀pieces⟩, U, hU⟩ :=
    ConeComplex.projectiveCobordismGraphFan Δ hΔ hproj
  obtain ⟨hlow, hup, hlowmem, hupmem⟩ :=
    ConeComplex.projectiveCobordismGraphFanBoundary Δ ψ hψpieces hψle Bfan hsupp hprism
      ⟨hbndlow, hbndup⟩
  refine ⟨{ fan := Bfan
            isSimplicial := hsimp
            image_support := ?_
            fiber_segment := ?_
            face_compat := hface
            lower_mem_of_isFaceOf := hlowmem
            upper_mem_of_isFaceOf := hupmem
            lower := Δ
            lower_cones := fun c => (hlow c).symm
            upper := U
            upper_cones := fun c => (hU c).trans (hup c).symm },
    ConeComplex.Cobordism.isProjective_iff.mpr ⟨Ψ₀, hΨ₀compat, hΨ₀pieces⟩, rfl, hU⟩
  · intro c
    rw [hsupp c]
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp.1
    · intro hv
      have hv' : 0 ≤ v := hv
      exact ⟨(v, ψ c v), ⟨hv', le_refl _, hψle c v hv'⟩, rfl⟩
  · intro c v hv
    refine ⟨ψ c v, 0, hψle c v hv, ?_⟩
    ext t
    rw [hsupp c]
    constructor
    · intro ht
      exact ⟨ht.2.1, ht.2.2⟩
    · intro ht
      exact ⟨hv, ht.1, ht.2⟩

end HodgeAtoms
