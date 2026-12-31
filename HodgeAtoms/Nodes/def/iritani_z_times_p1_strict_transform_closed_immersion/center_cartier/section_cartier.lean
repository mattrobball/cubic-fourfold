module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.BlowUp.FlatBaseChange
public import Hironaka.Scheme.Smooth.ExceptionalBaseChange
public import Hironaka.Resolution.Algebraic.Snc.SncInvertible
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

/-- For any complex scheme, the product with a closed section of the projective line
is an effective Cartier divisor in its product with the projective line. -/
@[blueprint "def.iritani_z_times_p1_strict_transform_closed_immersion.center_cartier.section_cartier"]
theorem HodgeAtoms.p1_section_product_cartier
    {Z : Scheme.{0}} (fZ : Z ⟶ Spec (.of ℂ))
    (zero : Spec (.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (.of ℂ)))
    [IsClosedImmersion zero]
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    let slice : Z ⟶ pullback fZ p := pullback.lift (𝟙 Z) (fZ ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    slice.ker.IsEffectiveCartierIdeal := by
  let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
  let slice : Z ⟶ pullback fZ p := pullback.lift (𝟙 Z) (fZ ≫ zero) (by
    rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
  have hslice_fst : slice ≫ pullback.fst fZ p = 𝟙 Z := by
    simp only [slice, pullback.lift_fst]
  have hslice_snd : slice ≫ pullback.snd fZ p = fZ ≫ zero := by
    simp only [slice, pullback.lift_snd]
  -- The projective line is smooth of relative dimension one over `Spec ℂ`.
  letI : SmoothOfRelativeDimension 1 p :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  letI : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  -- The section is a smooth divisor: its subscheme is `Spec ℂ`, of relative dimension zero.
  have hsub : SmoothOfRelativeDimension 0 (zero.ker.subschemeι ≫ p) := by
    have hz : SmoothOfRelativeDimension 0 (zero ≫ p) := by
      rw [hzero]
      infer_instance
    have h1 : inv zero.toImage ≫ (zero ≫ p) = zero.ker.subschemeι ≫ p := by
      calc inv zero.toImage ≫ (zero ≫ p)
          = inv zero.toImage ≫ ((zero.toImage ≫ zero.imageι) ≫ p) := by
            rw [zero.toImage_imageι]
        _ = zero.imageι ≫ p := by simp
    have h2 : SmoothOfRelativeDimension (0 + 0) (inv zero.toImage ≫ (zero ≫ p)) :=
      inferInstance
    rw [h1, Nat.zero_add] at h2
    exact h2
  letI : SmoothOfRelativeDimension (1 - 1) (zero.ker.subschemeι ≫ p) := hsub
  have hsd : IsSmoothDivisor zero.ker :=
    isSmoothDivisor_of_smoothOfRelativeDimension p 1 (by omega) zero.ker
  have hinv : zero.ker.IsInvertible :=
    Hironaka.Snc.isInvertible_of_isSmoothDivisor p hsd
  -- Identify the kernel of the section with the inverse image of the kernel of `zero`.
  let q : pullback (pullback.snd fZ p) zero ⟶ pullback fZ p := pullback.fst _ _
  let r : pullback (pullback.snd fZ p) zero ⟶ Spec (.of ℂ) := pullback.snd _ _
  let u : Z ⟶ pullback (pullback.snd fZ p) zero :=
    pullback.lift slice fZ (by simp only [hslice_snd])
  have hu_fst : u ≫ q = slice := by
    simp only [u, q, pullback.lift_fst]
  have hu_snd : u ≫ r = fZ := by
    simp only [u, r, pullback.lift_snd]
  have hq : q ≫ pullback.fst fZ p ≫ slice = q := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hslice_fst, Category.comp_id]
    · calc (q ≫ pullback.fst fZ p ≫ slice) ≫ pullback.snd fZ p
          = q ≫ pullback.fst fZ p ≫ (slice ≫ pullback.snd fZ p) := by
            simp only [Category.assoc]
        _ = q ≫ pullback.fst fZ p ≫ (fZ ≫ zero) := by rw [hslice_snd]
        _ = q ≫ (pullback.fst fZ p ≫ fZ) ≫ zero := by simp only [Category.assoc]
        _ = q ≫ (pullback.snd fZ p ≫ p) ≫ zero := by rw [pullback.condition]
        _ = (q ≫ pullback.snd fZ p) ≫ p ≫ zero := by simp only [Category.assoc]
        _ = (r ≫ zero) ≫ p ≫ zero := by rw [pullback.condition]
        _ = r ≫ (zero ≫ p) ≫ zero := by simp only [Category.assoc]
        _ = r ≫ zero := by rw [hzero, Category.id_comp]
        _ = q ≫ pullback.snd fZ p := by rw [pullback.condition]
  have huv : u ≫ (q ≫ pullback.fst fZ p) = 𝟙 Z := by
    rw [← Category.assoc, hu_fst, hslice_fst]
  have hvu : (q ≫ pullback.fst fZ p) ≫ u = 𝟙 (pullback (pullback.snd fZ p) zero) := by
    apply pullback.hom_ext
    · change ((q ≫ pullback.fst fZ p) ≫ u) ≫ q = 𝟙 _ ≫ q
      simp only [Category.assoc, hu_fst, hq, Category.comp_id, Category.id_comp]
    · change ((q ≫ pullback.fst fZ p) ≫ u) ≫ r = 𝟙 _ ≫ r
      rw [Category.id_comp]
      calc ((q ≫ pullback.fst fZ p) ≫ u) ≫ r
          = q ≫ pullback.fst fZ p ≫ (u ≫ r) := by simp only [Category.assoc]
        _ = q ≫ pullback.fst fZ p ≫ fZ := by rw [hu_snd]
        _ = q ≫ (pullback.fst fZ p ≫ fZ) := by simp only [Category.assoc]
        _ = q ≫ (pullback.snd fZ p ≫ p) := by rw [pullback.condition]
        _ = (q ≫ pullback.snd fZ p) ≫ p := by simp only [Category.assoc]
        _ = (r ≫ zero) ≫ p := by rw [pullback.condition]
        _ = r ≫ (zero ≫ p) := by simp only [Category.assoc]
        _ = r := by rw [hzero, Category.comp_id]
  letI : IsIso u := ⟨q ≫ pullback.fst fZ p, huv, hvu⟩
  have hker : slice.ker = zero.ker.comap (pullback.snd fZ p) := by
    calc slice.ker = (u ≫ q).ker := by rw [hu_fst]
      _ = q.ker := Scheme.Hom.ker_comp_of_isIso u q
      _ = zero.ker.comap (pullback.snd fZ p) :=
          Scheme.IdealSheafData.ker_fst_of_isClosedImmersion zero _
  haveI : Flat fZ := AlgebraicGeometry.flat_of_field fZ
  change slice.ker.IsInvertible
  rw [hker]
  exact hinv.comap_of_flat (pullback.snd fZ p)