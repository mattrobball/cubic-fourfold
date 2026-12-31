module

public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_weight
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.action_add
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api

public section


namespace HodgeAtoms

/-- Let a family of points of the completed source be a frame for the blowup projection: the blowup
image of every completed point is the sum of the images of the frame points multiplied by chamber
scalars. If the chamber scalars act on completed points compatibly with all three projections, then
the same scalars express the images of the point under the base projection and under the center
projections. -/
theorem exists_frame_coordinates {V Ft FX FZ L J K : Type} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace Ft] [TopologicalSpace FX] [TopologicalSpace FZ]
    [AddCommMonoid L] [LinearOrder J] [Fintype K]
    {G : Σ' (carrier : ℤ → Submodule ℂ V) (levels : ∀ w, ℕ → Submodule ℂ (carrier w)),
      ∀ w, Antitone (levels w)}
    {XT : ℤ → Submodule ℂ (L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))}
    {XB : ℤ → Submodule ℂ (L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FX ℂ))}
    {ZB : ℤ → Submodule ℂ (L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FZ ℂ))} {r : ℕ}
    (maps : FourierProjectionMaps G XT XB ZB r) (Ct : Set L) (wt : L → ℤ) (θ : J → ℤ)
    (la : L → L × ℤ) (deg : K → ℕ)
    (t : ∀ i : K, (TauCeti.ModuleTower.quotients (R := ℂ)
      (M := G.1 (deg i : ℤ)) (G.2.1 (deg i : ℤ)) (G.2.2 (deg i : ℤ))).lim)
    (hscalar : ∀ (u : ℤ) (c : L → (J →₀ ℕ) → Polynomial ℂ), FourierChamberScalarWeight Ct wt θ u c →
      ∃ cT cL, FourierCoefficientReindex (fun l => (l, (0 : ℤ))) c cT ∧
        FourierCoefficientReindex la c cL ∧
        ∀ (w : ℤ) (x : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w)
            (G.2.2 w)).lim),
          ∃ y : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 (u + w)) (G.2.1 (u + w))
              (G.2.2 (u + w))).lim,
            FourierChamberScalarAction (H := OrdinaryCohomologyRing Ft ℂ) θ cT
              (maps.blowup w x).val (maps.blowup (u + w) y).val ∧
            FourierChamberScalarAction (H := OrdinaryCohomologyRing FX ℂ) θ cL
              (maps.base w x).val (maps.base (u + w) y).val ∧
            ∀ a, FourierChamberScalarAction (H := OrdinaryCohomologyRing FZ ℂ) θ cL
              (maps.center a w x).val (maps.center a (u + w) y).val)
    (hframe : ∀ (w : ℤ) (x : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w)
        (G.2.2 w)).lim),
      ∃ c : K → L → (J →₀ ℕ) → Polynomial ℂ,
        (∀ i, FourierChamberScalarWeight Ct wt θ (w - deg i) (c i)) ∧
        ∃ value : K → (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ),
          (∀ i, ∃ scalar, FourierCoefficientReindex (fun l => (l, (0 : ℤ))) (c i) scalar ∧
            FourierChamberScalarAction (H := OrdinaryCohomologyRing Ft ℂ) θ scalar
              (maps.blowup (deg i) (t i)).val (value i)) ∧
          (maps.blowup w x).val = ∑ i, value i)
    (w : ℤ) (x : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim) :
    ∃ (c : K → L → (J →₀ ℕ) → Polynomial ℂ) (cT cL : K → L × ℤ → (J →₀ ℕ) → Polynomial ℂ)
      (vT : K → L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing Ft ℂ))
      (vX : K → L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FX ℂ))
      (vZ : K → Fin (r - 1) → L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FZ ℂ)),
      (∀ i, FourierChamberScalarWeight Ct wt θ (w - deg i) (c i) ∧
        FourierCoefficientReindex (fun l => (l, (0 : ℤ))) (c i) (cT i) ∧
        FourierCoefficientReindex la (c i) (cL i) ∧
        FourierChamberScalarAction (H := OrdinaryCohomologyRing Ft ℂ) θ (cT i)
          (maps.blowup (deg i) (t i)).val (vT i) ∧
        FourierChamberScalarAction (H := OrdinaryCohomologyRing FX ℂ) θ (cL i)
          (maps.base (deg i) (t i)).val (vX i) ∧
        ∀ a, FourierChamberScalarAction (H := OrdinaryCohomologyRing FZ ℂ) θ (cL i)
          (maps.center a (deg i) (t i)).val (vZ i a)) ∧
      (maps.blowup w x).val = ∑ i, vT i ∧ (maps.base w x).val = ∑ i, vX i ∧
      ∀ a, (maps.center a w x).val = ∑ i, vZ i a := by
  classical
  obtain ⟨c, hc, value, hvalue, hsum⟩ := hframe w x
  -- The product of the `i`-th scalar with the `i`-th frame point, as a point of weight `w`.
  have hpoint : ∀ i, ∃ cT cL, FourierCoefficientReindex (fun l => (l, (0 : ℤ))) (c i) cT ∧
      FourierCoefficientReindex la (c i) cL ∧
      ∃ y : (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim,
        FourierChamberScalarAction (H := OrdinaryCohomologyRing Ft ℂ) θ cT
          (maps.blowup (deg i) (t i)).val (maps.blowup w y).val ∧
        FourierChamberScalarAction (H := OrdinaryCohomologyRing FX ℂ) θ cL
          (maps.base (deg i) (t i)).val (maps.base w y).val ∧
        ∀ a, FourierChamberScalarAction (H := OrdinaryCohomologyRing FZ ℂ) θ cL
          (maps.center a (deg i) (t i)).val (maps.center a w y).val := by
    intro i
    obtain ⟨cT, cL, hcT, hcL, hact⟩ := hscalar (w - deg i) (c i) (hc i)
    refine ⟨cT, cL, hcT, hcL, ?_⟩
    have hy := hact (deg i) (t i)
    have hw : w - (deg i : ℤ) + deg i = w := sub_add_cancel w _
    revert hy
    generalize w - (deg i : ℤ) + deg i = w' at hw
    subst hw
    exact id
  choose cT cL hcT hcL y hyT hyX hyZ using hpoint
  have hval : ∀ i, value i = (maps.blowup w (y i)).val := fun i => by
    obtain ⟨scalar, hs, ha⟩ := hvalue i
    rw [fourierCoefficientReindex_unique hs (hcT i)] at ha
    exact fourierChamberScalarAction_unique ha (hyT i)
  have hx : x = ∑ i, y i := by
    apply (maps.blowup w).injective
    apply Subtype.ext
    rw [hsum, map_sum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun i _ => hval i
  refine ⟨c, cT, cL, fun i => (maps.blowup w (y i)).val, fun i => (maps.base w (y i)).val,
    fun i a => (maps.center a w (y i)).val,
    fun i => ⟨hc i, hcT i, hcL i, hyT i, hyX i, hyZ i⟩, ?_, ?_, fun a => ?_⟩
  · rw [hx, map_sum, Submodule.coe_sum]
  · rw [hx, map_sum, Submodule.coe_sum]
  · rw [hx, map_sum, Submodule.coe_sum]

end HodgeAtoms
