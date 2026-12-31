module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.closed_forms_of_type_pq
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api

@[expose] public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- If the de Rham class of a closed smooth form of type `(p,q)` is a nonzero complex multiple of
a class `c`, then `c` lies in the Hodge component `H^{p,q}(Y)`. -/
theorem mem_hodge_of_deRhamClass_eq_smul
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] (p q : ℕ)
    (Ω : (closedForms E Y).1 (p + q)) (η : closedFormsOfTypePQ (E := E) Y p q)
    (h : η.1.1 = Ω.1)
    (c : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + q)).obj
      (Opposite.op (TopCat.of Y)))
    (u : ℂ) (hu : u ≠ 0) (hc : (deRhamClass (E := E) Y).1 (p + q) Ω = u • c) :
    c ∈ (deRhamClass (E := E) Y).2 p q := by
  have hmem : (deRhamClass (E := E) Y).1 (p + q) Ω ∈ (deRhamClass (E := E) Y).2 p q := by
    let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y
    have hT : Ω.1 ∈ (J.typeForms (F := ℂ) p q).comap
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q)).toLinearMap := h ▸ η.1.2
    have hType : TauCeti.SmoothForm.IsOfType
        (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) Y (p + q) Ω.1) J p q :=
      (J.mem_typeForms p q _).1 hT
    rw [HodgeAtoms.deRhamClass_fst_eq_deRhamClassMap, HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece]
    rw [HodgeAtoms.deRhamClassMap_eq]
    exact ⟨_, TauCeti.complexDeRhamCohomology.mk_mem_hodgePiece J hType, rfl⟩
  rw [hc] at hmem
  exact (Submodule.smul_mem_iff _ hu).1 hmem

end HodgeAtoms
