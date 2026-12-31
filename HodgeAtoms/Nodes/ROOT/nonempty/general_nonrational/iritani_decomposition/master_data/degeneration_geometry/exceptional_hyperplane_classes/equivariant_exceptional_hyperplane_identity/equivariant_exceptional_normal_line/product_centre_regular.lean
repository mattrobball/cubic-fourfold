module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section.dimension_drop
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import StacksFrontier.AlgebraicGeometry.Properties.Specialization
import TauCeti.RingTheory.Regular.RegularSequence
import Hironaka.Algebra.RegularSmooth.SchemeForms

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

local notation "pℂ" => ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))

/-- Let `X` be an integral scheme smooth over `ℂ`, and `Zs` an integral closed subscheme of `X`,
smooth over `ℂ`, of codimension `r` at every point. Then every closed subscheme `K` of
`X ×_ℂ ℙ¹_ℂ` identified with `Zs` over the first projection is a regular closed immersion
(it is a smooth closed pair of codimension `r + 1`). -/
@[blueprint "product_centre_regular"]
theorem product_centre_isRegularClosedImmersion
    {X : Scheme.{0}} (Zs : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ)) (fZ : Zs.subscheme ⟶ Spec (.of ℂ))
    (hcompat : Zs.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Zs.subscheme]
    [Smooth fX] [QuasiCompact fX] [Smooth fZ] (r : ℕ)
    (hcodim : ∀ z : Zs.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (Zs.subschemeι z))
    (K : (pullback fX (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))).IdealSheafData)
    (eZ : K.subscheme ≅ Zs.subscheme)
    (heZ : eZ.hom ≫ Zs.subschemeι =
      K.subschemeι ≫ pullback.fst fX (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)))) :
    IsRegularClosedImmersion K.subschemeι := by
  have hKfY : K.subschemeι ≫ (pullback.fst fX pℂ ≫ fX) = eZ.hom ≫ fZ := by
    calc K.subschemeι ≫ (pullback.fst fX pℂ ≫ fX)
        = (K.subschemeι ≫ pullback.fst fX pℂ) ≫ fX :=
          (Category.assoc _ _ _).symm
      _ = (eZ.hom ≫ Zs.subschemeι) ≫ fX := by rw [heZ]
      _ = eZ.hom ≫ fZ := by rw [Category.assoc, hcompat]
  haveI : SmoothOfRelativeDimension 1 pℂ :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  haveI : SmoothOfRelativeDimension 1 (pullback.fst fX pℂ) := inferInstance
  haveI : Smooth (pullback.fst fX pℂ) := SmoothOfRelativeDimension.smooth 1 _
  haveI : Smooth (pullback.fst fX pℂ ≫ fX) := inferInstance
  haveI : IsIso eZ.hom := ⟨eZ.inv, eZ.hom_inv_id, eZ.inv_hom_id⟩
  have : Smooth (K.subschemeι ≫ (pullback.fst fX pℂ ≫ fX)) := by
    rw [hKfY]; infer_instance
  haveI : QuasiCompact (pullback.fst fX pℂ ≫ fX) := inferInstance
  haveI : QuasiCompact fZ := by rw [← hcompat]; infer_instance
  have : QuasiCompact (K.subschemeι ≫ (pullback.fst fX pℂ ≫ fX)) := by
    rw [hKfY]; infer_instance
  obtain ⟨dX, hdX⟩ := Smooth.exists_smoothOfRelativeDimension fX
  obtain ⟨dZ, hdZ⟩ := Smooth.exists_smoothOfRelativeDimension fZ
  have hdrel : dX = dZ + r := by
    obtain ⟨z0⟩ := (inferInstance : Nonempty Zs.subscheme)
    obtain ⟨m, hm1, hm2⟩ := hcodim z0
    have : SmoothOfRelativeDimension dZ (Zs.subschemeι ≫ fX) := by
      rw [hcompat]; exact hdZ
    set x : X := Zs.subschemeι z0 with hxdef
    letI := fX.stalkAlgebra x
    letI := (Zs.subschemeι ≫ fX).stalkAlgebra z0
    have hcomp := Scheme.Hom.stalkMap_comp_algebraMap_stalkAlgebra fX Zs.subschemeι z0
    let ψ : IsLocalRing.ResidueField (X.presheaf.stalk x) →ₐ[ℂ]
        IsLocalRing.ResidueField (Zs.subscheme.presheaf.stalk z0) :=
      AlgHom.mk' (IsLocalRing.ResidueField.map (Zs.subschemeι.stalkMap z0).hom) fun c y => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        have hinner :
            (Zs.subschemeι.stalkMap z0).hom (algebraMap ℂ (X.presheaf.stalk x) c) =
              algebraMap ℂ (Zs.subscheme.presheaf.stalk z0) c := by
          simpa [x, RingHom.comp_apply] using RingHom.congr_fun hcomp c
        rw [IsScalarTower.algebraMap_apply ℂ (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x)) c,
          IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.map_residue,
          hinner,
          IsScalarTower.algebraMap_apply ℂ (Zs.subscheme.presheaf.stalk z0)
            (IsLocalRing.ResidueField (Zs.subscheme.presheaf.stalk z0)) c,
          IsLocalRing.ResidueField.algebraMap_eq]
    have hbij : Function.Bijective ψ := by
      refine ⟨RingHom.injective _, ?_⟩
      intro y
      obtain ⟨r', rfl⟩ := IsLocalRing.residue_surjective
        (R := Zs.subscheme.presheaf.stalk z0) y
      obtain ⟨s, hs⟩ := Zs.subschemeι.stalkMap_surjective z0 r'
      refine ⟨IsLocalRing.residue (X.presheaf.stalk x) s, ?_⟩
      rw [show ψ = AlgHom.mk' (IsLocalRing.ResidueField.map
          (Zs.subschemeι.stalkMap z0).hom) _ from rfl,
        AlgHom.coe_mk', IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue (Zs.subscheme.presheaf.stalk z0)) hs
    let eRes : IsLocalRing.ResidueField (X.presheaf.stalk x) ≃ₐ[ℂ]
        IsLocalRing.ResidueField (Zs.subscheme.presheaf.stalk z0) :=
      AlgEquiv.ofBijective ψ hbij
    have ht : Algebra.trdeg ℂ (IsLocalRing.ResidueField (X.presheaf.stalk x)) =
        Algebra.trdeg ℂ (IsLocalRing.ResidueField (Zs.subscheme.presheaf.stalk z0)) :=
      eRes.trdeg_eq
    have hX := Scheme.ringKrullDim_stalk_add_trdeg_residueField_of_smoothOfRelativeDimension
      fX dX x
    have hZ := Scheme.ringKrullDim_stalk_add_trdeg_residueField_of_smoothOfRelativeDimension
      (Zs.subschemeι ≫ fX) dZ z0
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, ← hm2] at hX
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, ← hm1] at hZ
    rw [ht] at hX
    have htfin : Cardinal.toENat
        (Algebra.trdeg ℂ (IsLocalRing.ResidueField (Zs.subscheme.presheaf.stalk z0))) ≠ ⊤ := by
      intro htop
      rw [htop] at hZ
      simp at hZ
      have h2 : ((⊤ : ℕ∞) : WithBot ℕ∞) = (((dZ : ℕ∞)) : WithBot ℕ∞) := hZ
      exact ENat.natCast_ne_top dZ (WithBot.coe_injective h2).symm
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htfin
    rw [← hn] at hX hZ
    rw [WithBot.coe_natCast, WithBot.coe_natCast, ← Nat.cast_add] at hZ
    have hXZ : m + n = dZ := by exact_mod_cast hZ
    rw [WithBot.coe_natCast, WithBot.coe_natCast, ← Nat.cast_add] at hX
    have hXX : m + r + n = dX := by exact_mod_cast hX
    omega
  haveI : SmoothOfRelativeDimension (1 + dX) (pullback.fst fX pℂ ≫ fX) := inferInstance
  haveI : SmoothOfRelativeDimension (1 + dX - (r + 1))
      (K.subschemeι ≫ (pullback.fst fX pℂ ≫ fX)) := by
    have h1 : 1 + dX - (r + 1) = dZ := by omega
    rw [h1, hKfY]
    haveI := hdZ
    haveI : Etale eZ.hom := inferInstance
    exact Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp dZ eZ.hom fZ
  haveI : IsLocallyNoetherian (pullback fX pℂ) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst fX pℂ ≫ fX)
  have hcodimK : ∀ w : K.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight w ∧
      ((m + (r + 1) : ℕ) : ℕ∞) = Order.coheight (K.subschemeι w) := by
    intro w
    have hdim := HodgeAtoms.ringKrullDim_stalk_add_of_smooth_closedImmersion
      (1 + dX) (r + 1) (by omega) K.subschemeι (pullback.fst fX pℂ ≫ fX) w
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight,
      AlgebraicGeometry.ringKrullDim_stalk_eq_coheight] at hdim
    have hfinY := Stacks.AlgebraicGeometry.coheight_lt_top_of_isLocallyNoetherian
      (pullback fX pℂ) (K.subschemeι w)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (fun htop : Order.coheight w = ⊤ => by
      rw [htop] at hdim
      simp at hdim
      exact hfinY.ne hdim.symm)
    rw [← hm] at hdim
    rw [WithBot.coe_natCast, ← Nat.cast_add, ← WithBot.coe_natCast] at hdim
    exact ⟨m, hm, WithBot.coe_eq_coe.mp hdim⟩
  refine ⟨inferInstance, fun w => ?_⟩
  obtain ⟨U, hU, hmem, s, hseq, hspan⟩ :=
    smooth_closed_pair_regular_immersion (pullback fX pℂ) K.subscheme
      K.subschemeι (r + 1) (pullback.fst fX pℂ ≫ fX)
      (K.subschemeι ≫ (pullback.fst fX pℂ ≫ fX)) rfl hcodimK w
  refine ⟨⟨U, hU⟩, hmem, List.ofFn s, hseq, ?_⟩
  exact (Ideal.ofList_ofFn s).trans hspan

end HodgeAtoms
