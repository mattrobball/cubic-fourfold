module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api

/-!
# The profile of a cone under a saturated inclusion of lattices

The multiplicity and the π-multiplicity profile of a cone do not change under an injective linear
map that carries a lattice onto a retract of another lattice which is saturated.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N N' E E' : Type*} [AddCommGroup N] [AddCommGroup N'] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E'] [Module ℝ E'] {i : N →+ E} {i' : N' →+ E'} {J : N →+ N'} {P : N' →+ N}
  {j : E →ₗ[ℝ] E'}

/-- The linear map on the product with the height line is injective. -/
theorem prodMap_id_injective (hj : Function.Injective j) :
    Function.Injective (j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
  intro x y h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (hj h1) h2

/-- Dependence is unchanged under an injective linear map of the base. -/
theorem isPiDependent_map_iff (hj : Function.Injective j) (σ : PointedCone ℝ (E × ℝ)) :
    IsPiDependent (σ.map (j.prodMap LinearMap.id)) ↔ IsPiDependent σ := by
  rw [isPiDependent_iff, isPiDependent_iff, not_iff_not]
  constructor
  · intro h x hx y hy hxy
    refine prodMap_id_injective hj (h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ?_)
    exact congrArg j hxy
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [h hx hy (hj hxy)]

/-- The π-multiplicity is unchanged under a saturated inclusion of lattices. -/
theorem piMultiplicity_map (hj : Function.Injective j) (hJP : ∀ n, P (J n) = n)
    (hcomm : ∀ n, i' (J n) = j (i n)) (hsat : ∀ n' x, i' n' = j x → ∃ n, J n = n')
    (σ : PointedCone ℝ (E × ℝ)) :
    piMultiplicity i' (σ.map (j.prodMap LinearMap.id)) = piMultiplicity i σ := by
  by_cases hd : IsPiDependent σ
  · rw [piMultiplicity_of_isPiDependent hd,
      piMultiplicity_of_isPiDependent ((isPiDependent_map_iff hj σ).2 hd)]
  · rw [piMultiplicity_of_not_isPiDependent hd,
      piMultiplicity_of_not_isPiDependent ((isPiDependent_map_iff hj σ).not.2 hd),
      ← coneMultiplicity_map hj hJP hcomm hsat, PointedCone.map_map, PointedCone.map_map]
    rfl

/-- The π-multiplicity profile of a simplicial cone is unchanged under a saturated inclusion of
lattices. -/
@[blueprint "cone_pi_profile_map"]
theorem conePiProfile_map (hj : Function.Injective j) (hJP : ∀ n, P (J n) = n)
    (hcomm : ∀ n, i' (J n) = j (i n)) (hsat : ∀ n' x, i' n' = j x → ∃ n, J n = n')
    (η : PointedCone ℝ (E × ℝ)) (hη : η.IsSimplicial)
    (hη' : (η.map (j.prodMap LinearMap.id)).IsSimplicial) :
    conePiProfile i' (η.map (j.prodMap LinearMap.id)) hη' = conePiProfile i η hη := by
  set f : E × ℝ →ₗ[ℝ] E' × ℝ := j.prodMap LinearMap.id with hf
  have hfi : Function.Injective f := prodMap_id_injective hj
  have hmapi : Function.Injective fun σ : PointedCone ℝ (E × ℝ) => σ.map f := fun σ τ h =>
    SetLike.coe_injective (hfi.image_injective (congrArg SetLike.coe h))
  have hle (σ τ : PointedCone ℝ (E × ℝ)) : σ.map f ≤ τ.map f ↔ σ ≤ τ := by
    constructor
    · intro h x hx
      obtain ⟨y, hy, hxy⟩ := h (PointedCone.mem_map.2 ⟨x, hx, rfl⟩)
      exact hfi hxy ▸ hy
    · rintro h _ ⟨x, hx, rfl⟩
      exact ⟨x, h hx, rfl⟩
  have hface (F : PointedCone ℝ (E' × ℝ)) (hF : F.IsFaceOf (η.map f)) :
      ∃ G : PointedCone ℝ (E × ℝ), G.map f = F := by
    refine ⟨F.comap f, SetLike.ext fun y => ⟨?_, fun hy => ?_⟩⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · obtain ⟨z, -, rfl⟩ := hF.le hy
      exact ⟨z, hy, rfl⟩
  have hmin (σ : PointedCone ℝ (E × ℝ)) :
      Minimal (fun τ => τ.IsFaceOf (η.map f) ∧ IsPiDependent τ) (σ.map f) ↔
        Minimal (fun τ => τ.IsFaceOf η ∧ IsPiDependent τ) σ := by
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [PointedCone.isFaceOf_map_iff hfi] at h1
      rw [isPiDependent_map_iff hj] at h2
      refine ⟨⟨h1, h2⟩, fun τ hτ hτσ => (hle _ _).1 (h3 ⟨hτ.1.map f hfi, ?_⟩ ((hle _ _).2 hτσ))⟩
      rw [isPiDependent_map_iff hj]
      exact hτ.2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1.map f hfi, by rwa [isPiDependent_map_iff hj]⟩, fun τ hτ hτσ => ?_⟩
      obtain ⟨G, rfl⟩ := hface τ hτ.1
      rw [PointedCone.isFaceOf_map_iff hfi, isPiDependent_map_iff hj] at hτ
      exact (hle _ _).2 (h3 hτ ((hle _ _).1 hτσ))
  have hmax (σ : PointedCone ℝ (E × ℝ)) :
      Maximal (fun τ => τ.IsFaceOf (η.map f) ∧ ¬ IsPiDependent τ) (σ.map f) ↔
        Maximal (fun τ => τ.IsFaceOf η ∧ ¬ IsPiDependent τ) σ := by
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rw [PointedCone.isFaceOf_map_iff hfi] at h1
      rw [isPiDependent_map_iff hj] at h2
      refine ⟨⟨h1, h2⟩, fun τ hτ hτσ => (hle _ _).1 (h3 ⟨hτ.1.map f hfi, ?_⟩ ((hle _ _).2 hτσ))⟩
      rw [isPiDependent_map_iff hj]
      exact hτ.2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1.map f hfi, by rwa [isPiDependent_map_iff hj]⟩, fun τ hτ hτσ => ?_⟩
      obtain ⟨G, rfl⟩ := hface τ hτ.1
      rw [PointedCone.isFaceOf_map_iff hfi, isPiDependent_map_iff hj] at hτ
      exact (hle _ _).2 (h3 hτ ((hle _ _).1 hτσ))
  have hmult (σ : PointedCone ℝ (E × ℝ)) : piMultiplicity i' (σ.map f) = piMultiplicity i σ :=
    piMultiplicity_map hj hJP hcomm hsat σ
  have htop : piTopMultiplicity i' (η.map f) = piTopMultiplicity i η := by
    rw [piTopMultiplicity_def, piTopMultiplicity_def]
    congr 1
    ext m
    constructor
    · rintro ⟨F, ⟨hF, hFd⟩, rfl⟩
      obtain ⟨G, rfl⟩ := hface F hF
      rw [PointedCone.isFaceOf_map_iff hfi] at hF
      rw [isPiDependent_map_iff hj] at hFd
      exact ⟨G, ⟨hF, hFd⟩, (hmult G).symm⟩
    · rintro ⟨G, ⟨hG, hGd⟩, rfl⟩
      exact ⟨G.map f, ⟨hG.map f hfi, (isPiDependent_map_iff hj G).not.2 hGd⟩, hmult G⟩
  have hcount : piTopCount i' (η.map f) = piTopCount i η := by
    rw [piTopCount_def, piTopCount_def, ← Set.ncard_image_of_injective _ hmapi]
    congr 1
    ext F
    constructor
    · rintro ⟨hF, hFm⟩
      obtain ⟨G, rfl⟩ := hface F hF.1.1
      exact ⟨G, ⟨(hmax G).1 hF, by rw [← hmult, hFm, htop]⟩, rfl⟩
    · rintro ⟨G, ⟨hG, hGm⟩, rfl⟩
      exact ⟨(hmax G).2 hG, by rw [hmult, hGm, htop]⟩
  by_cases hd : IsPiDependent η
  · have hd' : IsPiDependent (η.map f) := (isPiDependent_map_iff hj η).2 hd
    have hcirc : (piCircuit η hη hd).map f = piCircuit (η.map f) hη' hd' :=
      eq_piCircuit hη' hd' ((hmin _).2 (minimal_piCircuit hη hd))
    have hdim : Module.finrank ℝ (Submodule.span ℝ (piCircuit (η.map f) hη' hd' : Set (E' × ℝ))) =
        Module.finrank ℝ (Submodule.span ℝ (piCircuit η hη hd : Set (E × ℝ))) := by
      rw [← hcirc, PointedCone.coe_map, ← Submodule.map_span]
      exact (Submodule.equivMapOfInjective f hfi _).finrank_eq.symm
    rw [conePiProfile_of_isPiDependent hη' hd', conePiProfile_of_isPiDependent hη hd, htop, hcount,
      hdim]
  · have hd' : ¬ IsPiDependent (η.map f) := (isPiDependent_map_iff hj η).not.2 hd
    rw [conePiProfile_of_not_isPiDependent hη' hd', conePiProfile_of_not_isPiDependent hη hd, hmult]

end HodgeAtoms
