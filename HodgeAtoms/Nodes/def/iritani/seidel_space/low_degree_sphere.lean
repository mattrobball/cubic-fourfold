module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.Homotopy.HomotopyGroup.Product
public import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.AlgebraicTopology.Cohomology.ConnectedMap

public section

open CategoryTheory
open scoped Topology

namespace HodgeAtoms

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- Nonzero vectors of `ℂ^(n+1)` are homeomorphic to the complement of `0`. -/
@[blueprint "punctured_space_homeomorph"]
noncomputable def puncturedSpaceHomeomorph (n : ℕ) : 𝔼[n] ≃ₜ ({0}ᶜ : Set (Fin (n + 1) → ℂ)) :=
  Homeomorph.setCongr (by
    ext x
    rw [← SubMulAction.mem_carrier]
    simp [Units.nonZeroSubMul])

/-- The punctured space `ℂ^(n+1) ∖ {0}` has trivial homotopy groups below degree `2n+1`. -/
@[blueprint "punctured_space_subsingleton_pi"]
theorem puncturedSpace_subsingleton_pi (n k : ℕ) (hk : k < 2 * n + 1) (v : 𝔼[n]) :
    Subsingleton (HomotopyGroup (Fin k) 𝔼[n] v) := by
  have hF : Module.finrank ℝ (Fin (n + 1) → ℂ) = (2 * n + 1) + 1 := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    ring
  have := TauCeti.subsingleton_homotopyGroup_compl_singleton_of_lt hF 0 (N := Fin k)
    (by simpa using hk) (puncturedSpaceHomeomorph n v)
  exact (HomotopyGroup.homeomorphEquiv (puncturedSpaceHomeomorph n) v).subsingleton

/-- The projection from the product with the punctured space `ℂ^(n+1) ∖ {0}` is
`(2n+1)`-connected. -/
@[blueprint "punctured_proj_isNConnected"]
theorem puncturedProj_isNConnected {B : Type} [TopologicalSpace B] (n : ℕ) :
    (ContinuousMap.snd : C(𝔼[n] × B, B)).IsNConnected (2 * n + 1) where
  exists_joined b := by
    obtain ⟨e⟩ : Nonempty 𝔼[n] :=
      ⟨⟨Pi.single 0 1, fun h => by simpa using congrFun h 0⟩⟩
    exact ⟨(e, b), Joined.refl _⟩
  injective k hk x := by
    haveI := puncturedSpace_subsingleton_pi n k hk (ContinuousMap.fst x)
    intro α β hαβ
    have hfst : HomotopyGroup.map ContinuousMap.fst rfl α =
        HomotopyGroup.map ContinuousMap.fst rfl β :=
      Subsingleton.elim _ _
    have key : ∀ γ : HomotopyGroup (Fin k) (𝔼[n] × B) x,
        γ = HomotopyGroup.prod (HomotopyGroup.map ContinuousMap.fst rfl γ)
          (HomotopyGroup.map ContinuousMap.snd rfl γ) :=
      fun γ => (HomotopyGroup.prod_map_fst_map_snd γ).symm
    rw [key α, key β, hfst, hαβ]
  surjective k _hk x := by
    intro β
    exact ⟨HomotopyGroup.prod (⟦GenLoop.const⟧ : HomotopyGroup (Fin k) 𝔼[n] x.1) β,
      HomotopyGroup.map_snd_prod (⟦GenLoop.const⟧ : HomotopyGroup (Fin k) 𝔼[n] x.1) β⟩

/-- Pullback along the projection from the product with the punctured space
`ℂ^(n+1) ∖ {0}` is bijective on singular cohomology in degrees at most `2n`. -/
@[blueprint "punctured_proj_cohomology_bijective"]
theorem puncturedProj_cohomology_bijective {B : Type} [TopologicalSpace B] (n j : ℕ)
    (hj : j ≤ 2 * n) :
    Function.Bijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (ContinuousMap.snd : C(𝔼[n] × B, B))) j) := by
  haveI : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (ContinuousMap.snd : C(𝔼[n] × B, B))) j) :=
    (puncturedProj_isNConnected n (B := B)).isIso_singularCohomologyMap ℂ ℂ
      (ModuleCat.of ℂ ℂ) (m := j) (by omega)
  have hinj : Function.Injective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (ContinuousMap.snd : C(𝔼[n] × B, B))) j) :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  have hsurj : Function.Surjective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (ContinuousMap.snd : C(𝔼[n] × B, B))) j) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  exact ⟨hinj, hsurj⟩

end HodgeAtoms
