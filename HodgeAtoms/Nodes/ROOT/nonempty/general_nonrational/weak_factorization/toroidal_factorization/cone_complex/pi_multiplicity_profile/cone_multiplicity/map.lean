module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.api

/-!
# The multiplicity of a cone under a saturated inclusion of lattices
-/

public section

namespace HodgeAtoms

open TauCeti TauCeti.Toric

variable {N N' E E' : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E'] [Module ℝ E'] {i : N →+ E} {i' : N' →+ E'} {J : N →+ N'} {P : N' →+ N}
  {j : E →ₗ[ℝ] E'}

/-- The multiplicity of a cone is unchanged under an injective linear map carrying the lattice onto
a retract containing all lattice vectors in the image. -/
@[blueprint "toric_cone_multiplicity_map"]
theorem coneMultiplicity_map (hj : Function.Injective j) (hJP : ∀ n, P (J n) = n)
    (hcomm : ∀ n, i' (J n) = j (i n)) (hsat : ∀ n' x, i' n' = j x → ∃ n, J n = n')
    (σ : PointedCone ℝ E) : coneMultiplicity i' (σ.map j) = coneMultiplicity i σ := by
  have hJ : Function.Injective J := fun a b h => by rw [← hJP a, h, hJP]
  have hprim (n : N) : IsPrimitive (J n) ↔ IsPrimitive n := by
    rw [isPrimitive_def, isPrimitive_def]
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨f.comp J.toIntLinearMap, hf⟩
    · rintro ⟨f, hf⟩
      refine ⟨f.comp P.toIntLinearMap, ?_⟩
      simpa [hJP] using hf
  have hfin (F : PointedCone ℝ E) :
      Module.finrank ℝ (Submodule.span ℝ ((F.map j : PointedCone ℝ E') : Set E')) =
        Module.finrank ℝ (Submodule.span ℝ (F : Set E)) := by
    rw [PointedCone.coe_map, ← Submodule.map_span]
    exact (Submodule.equivMapOfInjective j hj _).finrank_eq.symm
  have hset : {n' : N' | ∃ ρ : ToricRay (σ.map j), IsPrimitiveGenerator i' ρ n'} =
      J '' {n : N | ∃ ρ : ToricRay σ, IsPrimitiveGenerator i ρ n} := by
    ext n'
    constructor
    · rintro ⟨ρ, hρ⟩
      have hρmem : i' n' ∈ ρ.toPointedCone := hρ.mem
      obtain ⟨x, -, hx⟩ := ρ.val.isFaceOf.le hρmem
      obtain ⟨n, rfl⟩ := hsat n' x hx.symm
      have hcm : (ρ.toPointedCone.comap j).map j = ρ.toPointedCone := by
        refine SetLike.ext fun y => ⟨?_, fun hy => ?_⟩
        · rintro ⟨z, hz, rfl⟩
          exact hz
        · obtain ⟨z, -, rfl⟩ := ρ.val.isFaceOf.le hy
          exact ⟨z, hy, rfl⟩
      have hface : (ρ.toPointedCone.comap j).IsFaceOf σ := by
        refine PointedCone.IsFaceOf.of_map_injective hj ?_
        rw [hcm]
        exact ρ.val.isFaceOf
      refine ⟨n, ⟨⟨⟨_, hface⟩, ?_⟩,
        isPrimitiveGenerator_iff.2 ⟨?_, (hprim n).1 hρ.isPrimitive⟩⟩, rfl⟩
      · have := hfin (ρ.toPointedCone.comap j)
        rw [hcm] at this
        exact this.symm.trans ρ.property
      · change j (i n) ∈ ρ.toPointedCone
        rw [← hcomm]
        exact hρmem
    · rintro ⟨n, ⟨ρ, hρ⟩, rfl⟩
      refine ⟨⟨⟨_, ρ.val.isFaceOf.map j hj⟩, (hfin _).trans ρ.property⟩,
        isPrimitiveGenerator_iff.2 ⟨?_, (hprim n).2 hρ.isPrimitive⟩⟩
      exact ⟨i n, hρ.mem, (hcomm n).symm⟩
  have hlat : (Submodule.span ℝ ((σ.map j : PointedCone ℝ E') : Set E')).toAddSubgroup.comap i' =
      ((Submodule.span ℝ (σ : Set E)).toAddSubgroup.comap i).map J := by
    have hsp : Submodule.span ℝ ((σ.map j : PointedCone ℝ E') : Set E') =
        (Submodule.span ℝ (σ : Set E)).map j := by
      rw [PointedCone.coe_map, Submodule.map_span]
    rw [hsp]
    ext n'
    constructor
    · rintro ⟨x, hx, hxn⟩
      obtain ⟨n, rfl⟩ := hsat n' x hxn.symm
      refine ⟨n, ?_, rfl⟩
      have : i n = x := hj (by rw [← hcomm]; exact hxn.symm)
      change i n ∈ Submodule.span ℝ (σ : Set E)
      rw [this]
      exact hx
    · rintro ⟨n, hn, rfl⟩
      exact ⟨i n, hn, (hcomm n).symm⟩
  rw [coneMultiplicity_def, coneMultiplicity_def, hset, hlat, ← AddMonoidHom.map_closure,
    AddSubgroup.relIndex_map_map_of_injective _ _ hJ]

end HodgeAtoms
