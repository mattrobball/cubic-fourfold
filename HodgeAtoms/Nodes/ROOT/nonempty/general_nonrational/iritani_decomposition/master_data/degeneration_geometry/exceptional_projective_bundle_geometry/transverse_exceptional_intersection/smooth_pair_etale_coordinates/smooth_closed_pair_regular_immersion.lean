module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.smooth_over_field_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.regular_immersion_conormal.regular_quotient_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion.stalk_regular_sequence_spreads_out

open CategoryTheory
open Limits
open AlgebraicGeometry
open scoped AlgebraicGeometry

public section

/-!
The local dimension `dim_z X` of a scheme at a point is the least Krull dimension
(`topologicalKrullDim`) of an open neighbourhood of the point, so `n = dim_z X` is stated
as `IsLeast` of these dimensions; this is the true local dimension at every scheme point,
closed or not (the coheight of a point is only the dimension of its local ring).  The
constant-codimension hypothesis says that the local-ring dimensions (coheights) of a point of
the smooth closed subscheme in the subscheme and in the ambient scheme differ by `r`; for smooth
schemes over `ℂ` this difference is the codimension at every point.  The ideal equalities are
equalities of ideal sheaves, so they record scheme-theoretic inverse images.
-/

@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion"]
theorem smooth_closed_pair_regular_immersion
    (X Z : Scheme) (i : Z ⟶ X) (r : ℕ)
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (gZ : Z ⟶ Spec (CommRingCat.of ℂ)) (hcomp : i ≫ f = gZ)
    [Smooth f] [QuasiCompact f] [Smooth gZ] [QuasiCompact gZ]
    [IsClosedImmersion i]
    (hcodim : ∀ z : Z, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (i z)) :
    ∀ z : Z,
      ∃ (U : X.Opens) (hU : IsAffineOpen U) (_ : i z ∈ U)
        (s : Fin r → Γ(X, U)),
        RingTheory.Sequence.IsRegular (Γ(X, U)) (List.ofFn s) ∧
        Ideal.span (Set.range s) = i.ker.ideal ⟨U, hU⟩ := by
  classical
  let _ := hcomp
  intro z
  obtain ⟨m, hmZ, hmX⟩ := hcodim z
  let R := X.presheaf.stalk (i z)
  let S := Z.presheaf.stalk z
  let φ : R →+* S := (i.stalkMap z).hom
  let J : Ideal R := RingHom.ker φ
  have hloc : IsLocallyNoetherian X := (smooth_over_field_regular ℂ X f).1
  have hRreg : IsRegularLocalRing R :=
    (smooth_over_field_regular ℂ X f).2 (i z)
  have hSreg : IsRegularLocalRing S :=
    (smooth_over_field_regular ℂ Z gZ).2 z
  have hsurj : Function.Surjective φ := i.stalkMap_surjective z
  have hJ : J ≠ ⊤ := by
    intro htop
    have hmem : (1 : R) ∈ J := by simp [htop]
    have hzero : φ 1 = 0 := RingHom.mem_ker.mp hmem
    have hcontra : (1 : S) = 0 := (map_one φ).symm.trans hzero
    exact one_ne_zero hcontra
  let e : R ⧸ J ≃+* S := φ.quotientKerEquivOfSurjective hsurj
  have hQreg : IsRegularLocalRing (R ⧸ J) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  have hdimR : ringKrullDim R = m + r := by
    rw [ringKrullDim_stalk_eq_coheight]
    exact_mod_cast hmX.symm
  have hdimS : ringKrullDim S = m := by
    rw [ringKrullDim_stalk_eq_coheight]
    exact_mod_cast hmZ.symm
  have hdimQ : ringKrullDim (R ⧸ J) = m := by
    rw [ringKrullDim_eq_of_ringEquiv e]
    exact hdimS
  have hquotdim : ringKrullDim (R ⧸ J) = (m + r) - r := by
    rw [hdimQ]
    exact_mod_cast (by omega : m = (m + r) - r)
  obtain ⟨t, htgen, _, htreg⟩ :=
    HodgeAtoms.regular_quotient_ideal R (m + r) r hdimR (by omega) J hJ hquotdim
  exact HodgeAtoms.stalk_regular_sequence_spreads_out i z r
    (fun j => (t j : R)) htreg htgen
