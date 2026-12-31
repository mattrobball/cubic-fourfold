module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClassChild3
public import HodgeAtoms.Nodes.«def».«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.smooth_section_identification.concept_underlying_real_smooth_vector_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.Core.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.weight_one_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.trivial_action_chern_eq
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api

public section

open Bundle CategoryTheory

namespace HodgeAtoms

/-- The equivariant first Chern class of a line bundle over a space with trivial action on which
the torus acts fibrewise with weight `1`, placed in degree two of the Borel cohomology ring, is
`λ` plus the pullback of the ordinary first Chern class. -/
theorem of_equivariantFirstChernClass_weight_one
    {Y : Type} [TopologicalSpace Y] [PathConnectedSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y)
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
    (hρ : ∀ (t : ℂˣ) (y : Y) (v : L y), HEq (ρ t y v) ((t : ℂ) • v))
    (h₁ : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
    (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) = ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
    (hc : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))) :
    DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
        (equivariantFirstChernClass Y L ρ h₁ hₘ hc) =
      DirectSum.of (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) 2
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelProjection Y htriv 2) 2).hom
            (-(Complex.finrank_real_complex ▸
              (TauCeti.eulerClass (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℂ
                (HodgeAtoms.underlyingRealVectorBundleCore (E := ℂ) (F := ℂ)
                  (TauCeti.pointIndexedCore ℂ ℂ L)).Fiber
                (Module.finrank ℝ ℂ)).hom
                (Classical.choose
                  (complexCoeffOrientationThomClass_exists_unique
                    (TauCeti.pointIndexedCore ℂ ℂ L)).exists) :
              (TopCat.of Y).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) 2))) +
        borelLambda Y ℂ := by
  have hfib : ∀ (t : ℂˣ) (y : Y), ∃ φ : L y →L[ℂ] L (t • y), ∀ v : L y, HEq (φ v) v := by
    intro t y
    have h : ∀ z : Y, y = z → ∃ φ : L y →L[ℂ] L z, ∀ v : L y, HEq (φ v) v := by
      intro z hz
      subst hz
      exact ⟨ContinuousLinearMap.id ℂ (L y), fun v => HEq.rfl⟩
    exact h _ (htriv t y).symm
  choose ρ₀ hρ₀ using hfib
  have htot : ∀ (t : ℂˣ) (y : Y) (v : L y),
      (⟨t • y, ρ₀ t y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩ := fun t y v =>
    TotalSpace.ext (htriv t y) (hρ₀ t y v)
  have h₁₀ : ∀ (y : Y) (v : L y), (⟨(1 : ℂˣ) • y, ρ₀ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩ :=
    fun y v => htot 1 y v
  have hₘ₀ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
      (⟨(s * t) • y, ρ₀ (s * t) y v⟩ : TotalSpace ℂ L) =
        ⟨s • t • y, ρ₀ s (t • y) (ρ₀ t y v)⟩ := fun s t y v =>
    (htot (s * t) y v).trans ((htot s (t • y) (ρ₀ t y v)).trans (htot t y v)).symm
  have hc₀ : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
      (⟨p.1 • p.2.1, ρ₀ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)) := by
    have h : (fun p : ℂˣ × TotalSpace ℂ L =>
        (⟨p.1 • p.2.1, ρ₀ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L)) = fun p => p.2 :=
      funext fun p => htot p.1 p.2.1 p.2.2
    rw [h]
    exact continuous_snd
  rw [equivariantFirstChernClass_eq_add_borelLambda_of_weight_one htriv L ρ ρ₀ hρ hρ₀ h₁ hₘ hc
      h₁₀ hₘ₀ hc₀,
    map_add, of_borelLambda_two,
    trivial_action_equivariant_chern_eq htriv L ρ₀ hρ₀ h₁₀ hₘ₀ hc₀]

end HodgeAtoms
