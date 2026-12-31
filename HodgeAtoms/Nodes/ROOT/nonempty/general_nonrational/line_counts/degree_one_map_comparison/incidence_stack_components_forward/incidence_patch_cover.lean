module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.local_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_minors_top
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projectiveO1_smooth_relative_dimension
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Localization.Away.Basic

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective five-space `P^5` over `Spec ℂ` used for the incidence scheme. -/
noncomputable abbrev incidenceP5 : Scheme.{0} :=
  _root_.ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- The structure morphism `P^5 ⟶ Spec ℂ`. -/
noncomputable abbrev incidenceToBaseP5 : incidenceP5 ⟶ Spec (CommRingCat.of ℂ) :=
  ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))

/-- The open complement of the diagonal in `P^5 × P^5`. -/
noncomputable abbrev incidenceOpenP5 : (pullback incidenceToBaseP5 incidenceToBaseP5).Opens :=
  ⟨(Set.range (pullback.diagonal incidenceToBaseP5))ᶜ,
    isOpen_compl_iff.mpr (pullback.diagonal incidenceToBaseP5).isClosedEmbedding.isClosed_range⟩

/-- The scheme of pairs of distinct points of `P^5`. -/
noncomputable abbrev Inc : Scheme.{0} := incidenceOpenP5.toScheme

/-- The open immersion of the distinct-pair scheme into `P^5 × P^5`. -/
noncomputable abbrev openImmP5 : Inc ⟶ pullback incidenceToBaseP5 incidenceToBaseP5 :=
  incidenceOpenP5.ι

/-- The structure morphism of the distinct-pair scheme over `Spec ℂ`. -/
noncomputable abbrev structureInc : Inc ⟶ Spec (CommRingCat.of ℂ) :=
  openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 ≫ incidenceToBaseP5

/-- A normalized affine patch of a closed subscheme `I` of the distinct-pair scheme. -/
structure IncidencePatchData (I : Scheme.IdealSheafData Inc) where
  A : Type
  [commRing : CommRing A]
  [algebraC : Algebra ℂ A]
  cov : Spec (CommRingCat.of A) ⟶ I.subscheme
  isOpen : IsOpenImmersion cov
  overC : cov ≫ I.subschemeι ≫ structureInc =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ A))
  x : Fin 6 → A
  y : Fin 6 → A
  hx : Ideal.span (Set.range x) = ⊤
  hy : Ideal.span (Set.range y) = ⊤
  i : Fin 6
  j : Fin 6
  hxi : x i = 1
  d : Aˣ
  hd : (d : A) = y j - x j * y i
  hfst : cov ≫ I.subschemeι ≫ openImmP5 ≫
      pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
    projectiveCoordinatePoint (R := ℂ) x hx
  hsnd : cov ≫ I.subschemeι ≫ openImmP5 ≫
      pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
    projectiveCoordinatePoint (R := ℂ) y hy

/-! ## Stage 0: affine pieces of `I.subscheme` and the first projection -/

/-- The coordinate ring of an affine piece of `I.subscheme`. -/
noncomputable abbrev patchBaseRing (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) : Type :=
  (I.subscheme.affineOpenCover.X α : Type)

/-- The `ℂ`-algebra structure on an affine piece of `I.subscheme`. -/
noncomputable instance patchBaseAlgebra (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) : Algebra ℂ (patchBaseRing I α) :=
  ((Spec.preimage (I.subscheme.affineOpenCover.f α ≫ I.subschemeι ≫
    structureInc)).hom).toAlgebra

theorem patchBase_over (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) :
    I.subscheme.affineOpenCover.f α ≫ I.subschemeι ≫ structureInc =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchBaseRing I α))) := by
  have hrepr : (algebraMap ℂ (patchBaseRing I α)) =
      (Spec.preimage (I.subscheme.affineOpenCover.f α ≫ I.subschemeι ≫
        structureInc)).hom :=
    RingHom.algebraMap_toAlgebra _
  rw [hrepr]
  exact (Spec.map_preimage _).symm

/-- The first projection composed with the inclusion of an affine piece. -/
noncomputable def patchP1 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) :
    Spec (CommRingCat.of (patchBaseRing I α)) ⟶ incidenceP5 :=
  I.subscheme.affineOpenCover.f α ≫ I.subschemeι ≫ openImmP5 ≫
    pullback.fst incidenceToBaseP5 incidenceToBaseP5

theorem patchP1_toBase (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) :
    patchP1 I α ≫ incidenceToBaseP5 =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchBaseRing I α))) := by
  have h1 : patchP1 I α ≫ incidenceToBaseP5 =
      I.subscheme.affineOpenCover.f α ≫ I.subschemeι ≫ structureInc := by
    simp only [patchP1, structureInc, Category.assoc]
  rw [h1, patchBase_over I α]

/-- Zariski cover of an affine piece on which the first projection has coordinates. -/
noncomputable def patchS1 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) : Set (patchBaseRing I α) :=
  Classical.choose (HodgeAtoms.projective_local_coordinates (R := ℂ)
    (p := patchP1 I α) (patchP1_toBase I α))

theorem patchS1_prop (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) :
    Ideal.span (patchS1 I α) = ⊤ ∧
      ∀ r : patchS1 I α,
        ∃ (x : Fin 6 → Localization.Away (r : patchBaseRing I α))
          (hx : Ideal.span (Set.range x) = ⊤),
          Spec.map (CommRingCat.ofHom
              (algebraMap (patchBaseRing I α)
                (Localization.Away (r : patchBaseRing I α)))) ≫ patchP1 I α =
            projectiveCoordinatePoint (R := ℂ) x hx :=
  Classical.choose_spec (HodgeAtoms.projective_local_coordinates (R := ℂ)
    (p := patchP1 I α) (patchP1_toBase I α))

theorem patchS1_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) :
    Ideal.span (patchS1 I α) = ⊤ :=
  (patchS1_prop I α).1

noncomputable def patchX1 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    Fin 6 → Localization.Away (β : patchBaseRing I α) :=
  Classical.choose ((patchS1_prop I α).2 β)

theorem patchX1_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    Ideal.span (Set.range (patchX1 I α β)) = ⊤ :=
  Classical.choose (Classical.choose_spec ((patchS1_prop I α).2 β))

theorem patchX1_eq (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    Spec.map (CommRingCat.ofHom
        (algebraMap (patchBaseRing I α)
          (Localization.Away (β : patchBaseRing I α)))) ≫ patchP1 I α =
      projectiveCoordinatePoint (R := ℂ) (patchX1 I α β) (patchX1_span I α β) :=
  Classical.choose_spec (Classical.choose_spec ((patchS1_prop I α).2 β))

noncomputable def patchCov1 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) :
    (Spec (CommRingCat.of (patchBaseRing I α))).AffineOpenCover :=
  Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := CommRingCat.of (patchBaseRing I α))
    (fun β : patchS1 I α => (β : patchBaseRing I α))
    (by
      have hrange : Set.range (fun β : patchS1 I α => (β : patchBaseRing I α)) = patchS1 I α :=
        Subtype.range_coe
      rw [hrange]
      exact patchS1_span I α)

/-- The ring on the first normalized chart. -/
noncomputable abbrev patchA1 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) : Type :=
  Localization.Away (β : patchBaseRing I α)

noncomputable instance patchTower1 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    IsScalarTower ℂ (patchBaseRing I α) (patchA1 I α β) :=
  IsScalarTower.of_algebraMap_eq (R := ℂ) (S := patchBaseRing I α) (A := patchA1 I α β)
    (fun c => by rfl)

noncomputable def patchG1 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    Spec (CommRingCat.of (patchA1 I α β)) ⟶ Spec (CommRingCat.of (patchBaseRing I α)) :=
  (patchCov1 I α).f β

theorem patchG1_eq (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    patchG1 I α β =
      Spec.map (CommRingCat.ofHom (algebraMap (patchBaseRing I α) (patchA1 I α β))) := by
  change (Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := CommRingCat.of (patchBaseRing I α))
    (fun β : patchS1 I α => (β : patchBaseRing I α)) _).f β = _
  rw [Scheme.affineOpenCoverOfSpanRangeEqTop_f]

theorem patchG1_base (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    patchG1 I α β ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchBaseRing I α))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA1 I α β))) := by
  rw [patchG1_eq I α β, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- The second projection composed with the first chart inclusion. -/
noncomputable def patchP2 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    Spec (CommRingCat.of (patchA1 I α β)) ⟶ incidenceP5 :=
  patchG1 I α β ≫ I.subscheme.affineOpenCover.f α ≫ I.subschemeι ≫
    openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5

theorem patchP2_toBase (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    patchP2 I α β ≫ incidenceToBaseP5 =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA1 I α β))) := by
  have hstep : I.subscheme.affineOpenCover.f α ≫ I.subschemeι ≫ openImmP5 ≫
      pullback.snd incidenceToBaseP5 incidenceToBaseP5 ≫ incidenceToBaseP5 =
      I.subscheme.affineOpenCover.f α ≫ I.subschemeι ≫ structureInc := by
    have hcond : pullback.snd incidenceToBaseP5 incidenceToBaseP5 ≫ incidenceToBaseP5 =
        pullback.fst incidenceToBaseP5 incidenceToBaseP5 ≫ incidenceToBaseP5 :=
      (pullback.condition (f := incidenceToBaseP5) (g := incidenceToBaseP5)).symm
    simp only [structureInc, Category.assoc, hcond]
  calc
    patchP2 I α β ≫ incidenceToBaseP5
        = patchG1 I α β ≫ (I.subscheme.affineOpenCover.f α ≫ I.subschemeι ≫
            openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 ≫
            incidenceToBaseP5) := by simp only [patchP2, Category.assoc]
    _ = patchG1 I α β ≫ (I.subscheme.affineOpenCover.f α ≫ I.subschemeι ≫
          structureInc) := by rw [hstep]
    _ = patchG1 I α β ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchBaseRing I α))) := by
          rw [patchBase_over I α]
    _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA1 I α β))) :=
          patchG1_base I α β

noncomputable def patchS2 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) : Set (patchA1 I α β) :=
  Classical.choose (HodgeAtoms.projective_local_coordinates (R := ℂ)
    (p := patchP2 I α β) (patchP2_toBase I α β))

theorem patchS2_prop (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    Ideal.span (patchS2 I α β) = ⊤ ∧
      ∀ r : patchS2 I α β,
        ∃ (y : Fin 6 → Localization.Away (r : patchA1 I α β))
          (hy : Ideal.span (Set.range y) = ⊤),
          Spec.map (CommRingCat.ofHom
              (algebraMap (patchA1 I α β) (Localization.Away (r : patchA1 I α β)))) ≫
              patchP2 I α β =
            projectiveCoordinatePoint (R := ℂ) y hy :=
  Classical.choose_spec (HodgeAtoms.projective_local_coordinates (R := ℂ)
    (p := patchP2 I α β) (patchP2_toBase I α β))

theorem patchS2_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    Ideal.span (patchS2 I α β) = ⊤ :=
  (patchS2_prop I α β).1

noncomputable def patchY2 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    Fin 6 → Localization.Away (γ : patchA1 I α β) :=
  Classical.choose ((patchS2_prop I α β).2 γ)

theorem patchY2_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    Ideal.span (Set.range (patchY2 I α β γ)) = ⊤ :=
  Classical.choose (Classical.choose_spec ((patchS2_prop I α β).2 γ))

theorem patchY2_eq (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    Spec.map (CommRingCat.ofHom
        (algebraMap (patchA1 I α β) (Localization.Away (γ : patchA1 I α β)))) ≫
        patchP2 I α β =
      projectiveCoordinatePoint (R := ℂ) (patchY2 I α β γ) (patchY2_span I α β γ) :=
  Classical.choose_spec (Classical.choose_spec ((patchS2_prop I α β).2 γ))

noncomputable def patchCov2 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    (Spec (CommRingCat.of (patchA1 I α β))).AffineOpenCover :=
  Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := CommRingCat.of (patchA1 I α β))
    (fun γ : patchS2 I α β => (γ : patchA1 I α β))
    (by
      have hrange : Set.range (fun γ : patchS2 I α β => (γ : patchA1 I α β)) =
          patchS2 I α β := Subtype.range_coe
      rw [hrange]
      exact patchS2_span I α β)

/-- The ring on the second normalized chart. -/
noncomputable abbrev patchA2 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α)
    (γ : patchS2 I α β) : Type :=
  Localization.Away (γ : patchA1 I α β)

noncomputable instance patchTower2 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    IsScalarTower ℂ (patchA1 I α β) (patchA2 I α β γ) :=
  IsScalarTower.of_algebraMap_eq (R := ℂ) (S := patchA1 I α β) (A := patchA2 I α β γ)
    (fun c => by rfl)

noncomputable def patchG2 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    Spec (CommRingCat.of (patchA2 I α β γ)) ⟶
      Spec (CommRingCat.of (patchA1 I α β)) :=
  (patchCov2 I α β).f γ

theorem patchG2_eq (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    patchG2 I α β γ =
      Spec.map (CommRingCat.ofHom (algebraMap (patchA1 I α β) (patchA2 I α β γ))) := by
  change (Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := CommRingCat.of (patchA1 I α β))
    (fun γ : patchS2 I α β => (γ : patchA1 I α β)) _).f γ = _
  rw [Scheme.affineOpenCoverOfSpanRangeEqTop_f]

theorem patchG2_base (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    patchG2 I α β γ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA1 I α β))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA2 I α β γ))) := by
  rw [patchG2_eq I α β γ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

/-- Coordinates on the second normalized chart. -/
noncomputable def patchXC (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    Fin 6 → patchA2 I α β γ :=
  fun k => algebraMap (patchA1 I α β) (patchA2 I α β γ) (patchX1 I α β k)

theorem patchXC_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    Ideal.span (Set.range (patchXC I α β γ)) = ⊤ := by
  change Ideal.span (Set.range fun k => algebraMap (patchA1 I α β) (patchA2 I α β γ)
    (patchX1 I α β k)) = ⊤
  have h := HodgeAtoms.ideal_span_range_algHom_eq_top (R := ℂ)
    (IsScalarTower.toAlgHom ℂ (patchA1 I α β) (patchA2 I α β γ))
    (patchX1_span I α β)
  simpa [IsScalarTower.toAlgHom_apply] using h

/-- The map from the second normalized chart to the distinct-pair scheme. -/
noncomputable def patchHC (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    Spec (CommRingCat.of (patchA2 I α β γ)) ⟶ Inc :=
  patchG2 I α β γ ≫ patchG1 I α β ≫
    I.subscheme.affineOpenCover.f α ≫ I.subschemeι

theorem patchHC_fst (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    patchHC I α β γ ≫ openImmP5 ≫
        pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) (patchXC I α β γ) (patchXC_span I α β γ) := by
  have h1 : patchHC I α β γ ≫ openImmP5 ≫
      pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
      patchG2 I α β γ ≫ (patchG1 I α β ≫ patchP1 I α) := by
    simp only [patchHC, patchP1, Category.assoc]
  have hg1p1 : patchG1 I α β ≫ patchP1 I α =
      projectiveCoordinatePoint (R := ℂ) (patchX1 I α β) (patchX1_span I α β) := by
    rw [patchG1_eq I α β]
    exact patchX1_eq I α β
  have hg2x : patchG2 I α β γ ≫
      projectiveCoordinatePoint (R := ℂ) (patchX1 I α β) (patchX1_span I α β) =
      projectiveCoordinatePoint (R := ℂ) (patchXC I α β γ) (patchXC_span I α β γ) := by
    rw [patchG2_eq I α β γ]
    have h := HodgeAtoms.projectiveCoordinatePoint_map (R := ℂ)
      (f := IsScalarTower.toAlgHom ℂ (patchA1 I α β) (patchA2 I α β γ))
      (x := patchX1 I α β) (hx := patchX1_span I α β) (hfx := patchXC_span I α β γ)
    change Spec.map (CommRingCat.ofHom (algebraMap (patchA1 I α β) (patchA2 I α β γ))) ≫
      projectiveCoordinatePoint (R := ℂ) (patchX1 I α β) (patchX1_span I α β) =
      projectiveCoordinatePoint (R := ℂ)
        (fun k => algebraMap (patchA1 I α β) (patchA2 I α β γ) (patchX1 I α β k))
        (patchXC_span I α β γ)
    simpa [IsScalarTower.toAlgHom_apply] using h
  rw [h1, hg1p1, hg2x]

theorem patchHC_snd (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    patchHC I α β γ ≫ openImmP5 ≫
        pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) (patchY2 I α β γ) (patchY2_span I α β γ) := by
  have h1 : patchHC I α β γ ≫ openImmP5 ≫
      pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
      patchG2 I α β γ ≫ patchP2 I α β := by
    simp only [patchHC, patchP2, Category.assoc]
  rw [h1, patchG2_eq I α β γ]
  exact patchY2_eq I α β γ

/-- The `2×2` minor of the two coordinate families indexed by a pair of distinct coordinates. -/
noncomputable def patchMinor (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) : patchA2 I α β γ :=
  patchXC I α β γ δ.1.1 * patchY2 I α β γ δ.1.2 -
    patchXC I α β γ δ.1.2 * patchY2 I α β γ δ.1.1

theorem patchMinors_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    Ideal.span (Set.range (patchMinor I α β γ)) = ⊤ := by
  change Ideal.span (Set.range fun δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2} =>
    patchXC I α β γ δ.1.1 * patchY2 I α β γ δ.1.2 -
      patchXC I α β γ δ.1.2 * patchY2 I α β γ δ.1.1) = ⊤
  have h := HodgeAtoms.incidence_coordinate_minors_top (R := ℂ)
    (A := patchA2 I α β γ) (patchXC I α β γ) (patchY2 I α β γ)
    (patchXC_span I α β γ) (patchY2_span I α β γ)
    (patchHC I α β γ) (patchHC_fst I α β γ) (patchHC_snd I α β γ)
  exact h

noncomputable def patchCov3 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    (Spec (CommRingCat.of (patchA2 I α β γ))).AffineOpenCover :=
  Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := CommRingCat.of (patchA2 I α β γ))
    (fun δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2} => patchMinor I α β γ δ)
    (patchMinors_span I α β γ)

/-- The ring on the chart where a fixed `2×2` minor is invertible. -/
noncomputable abbrev patchA3 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) : Type :=
  Localization.Away (patchMinor I α β γ δ)

noncomputable instance patchComm3 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) : CommRing (patchA3 I α β γ δ) :=
  inferInstanceAs (CommRing (Localization.Away (patchMinor I α β γ δ)))

noncomputable instance patchAlgC3 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) : Algebra ℂ (patchA3 I α β γ δ) :=
  inferInstanceAs (Algebra ℂ (Localization.Away (patchMinor I α β γ δ)))

noncomputable instance patchAlg23 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    Algebra (patchA2 I α β γ) (patchA3 I α β γ δ) :=
  inferInstanceAs (Algebra (patchA2 I α β γ) (Localization.Away (patchMinor I α β γ δ)))

noncomputable abbrev patchMap3 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    patchA2 I α β γ →+* patchA3 I α β γ δ :=
  algebraMap (patchA2 I α β γ) (patchA3 I α β γ δ)

noncomputable instance patchTower3 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    IsScalarTower ℂ (patchA2 I α β γ) (patchA3 I α β γ δ) :=
  IsScalarTower.of_algebraMap_eq (R := ℂ) (S := patchA2 I α β γ) (A := patchA3 I α β γ δ)
    (fun c => by rfl)

noncomputable def patchG3 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    Spec (CommRingCat.of (patchA3 I α β γ δ)) ⟶
      Spec (CommRingCat.of (patchA2 I α β γ)) :=
  (patchCov3 I α β γ).f δ

theorem patchG3_eq (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    patchG3 I α β γ δ =
      Spec.map (CommRingCat.ofHom (patchMap3 I α β γ δ)) := by
  change (Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := CommRingCat.of (patchA2 I α β γ))
    (fun δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2} => patchMinor I α β γ δ) _).f δ = _
  rw [Scheme.affineOpenCoverOfSpanRangeEqTop_f]

theorem patchG3_base (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    patchG3 I α β γ δ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA2 I α β γ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA3 I α β γ δ))) := by
  rw [patchG3_eq I α β γ δ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

noncomputable def patchXD (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) : Fin 6 → patchA3 I α β γ δ :=
  fun k => patchMap3 I α β γ δ (patchXC I α β γ k)

noncomputable def patchYD (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) : Fin 6 → patchA3 I α β γ δ :=
  fun k => patchMap3 I α β γ δ (patchY2 I α β γ k)

theorem patchXD_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    Ideal.span (Set.range (patchXD I α β γ δ)) = ⊤ := by
  change Ideal.span (Set.range fun k => patchMap3 I α β γ δ
    (patchXC I α β γ k)) = ⊤
  have h := HodgeAtoms.ideal_span_range_algHom_eq_top (R := ℂ)
    (IsScalarTower.toAlgHom ℂ (patchA2 I α β γ) (patchA3 I α β γ δ))
    (patchXC_span I α β γ)
  simpa [patchMap3, IsScalarTower.toAlgHom_apply] using h

theorem patchYD_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    Ideal.span (Set.range (patchYD I α β γ δ)) = ⊤ := by
  change Ideal.span (Set.range fun k => patchMap3 I α β γ δ
    (patchY2 I α β γ k)) = ⊤
  have h := HodgeAtoms.ideal_span_range_algHom_eq_top (R := ℂ)
    (IsScalarTower.toAlgHom ℂ (patchA2 I α β γ) (patchA3 I α β γ δ))
    (patchY2_span I α β γ)
  simpa [patchMap3, IsScalarTower.toAlgHom_apply] using h

theorem patchMinor_unit (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    IsUnit (patchMap3 I α β γ δ
      (patchMinor I α β γ δ)) := by
  simpa [patchMap3] using
    (IsLocalization.Away.algebraMap_isUnit (R := patchA2 I α β γ)
      (S := patchA3 I α β γ δ) (x := patchMinor I α β γ δ))

theorem patchD_fst (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    patchG3 I α β γ δ ≫ patchHC I α β γ ≫ openImmP5 ≫
        pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) (patchXD I α β γ δ) (patchXD_span I α β γ δ) := by
  have h1 : patchG3 I α β γ δ ≫ patchHC I α β γ ≫ openImmP5 ≫
      pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
      patchG3 I α β γ δ ≫ (patchHC I α β γ ≫ openImmP5 ≫
        pullback.fst incidenceToBaseP5 incidenceToBaseP5) := by
    simp only [Category.assoc]
  rw [h1, patchHC_fst I α β γ, patchG3_eq I α β γ δ]
  have h := HodgeAtoms.projectiveCoordinatePoint_map (R := ℂ)
    (f := IsScalarTower.toAlgHom ℂ (patchA2 I α β γ) (patchA3 I α β γ δ))
    (x := patchXC I α β γ) (hx := patchXC_span I α β γ) (hfx := patchXD_span I α β γ δ)
  change Spec.map (CommRingCat.ofHom (patchMap3 I α β γ δ)) ≫
      projectiveCoordinatePoint (R := ℂ) (patchXC I α β γ) (patchXC_span I α β γ) =
    projectiveCoordinatePoint (R := ℂ)
      (fun k => patchMap3 I α β γ δ (patchXC I α β γ k))
      (patchXD_span I α β γ δ)
  simpa [patchMap3, IsScalarTower.toAlgHom_apply] using h

theorem patchD_snd (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    patchG3 I α β γ δ ≫ patchHC I α β γ ≫ openImmP5 ≫
        pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) (patchYD I α β γ δ) (patchYD_span I α β γ δ) := by
  have h1 : patchG3 I α β γ δ ≫ patchHC I α β γ ≫ openImmP5 ≫
      pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
      patchG3 I α β γ δ ≫ (patchHC I α β γ ≫ openImmP5 ≫
        pullback.snd incidenceToBaseP5 incidenceToBaseP5) := by
    simp only [Category.assoc]
  rw [h1, patchHC_snd I α β γ, patchG3_eq I α β γ δ]
  have h := HodgeAtoms.projectiveCoordinatePoint_map (R := ℂ)
    (f := IsScalarTower.toAlgHom ℂ (patchA2 I α β γ) (patchA3 I α β γ δ))
    (x := patchY2 I α β γ) (hx := patchY2_span I α β γ) (hfx := patchYD_span I α β γ δ)
  change Spec.map (CommRingCat.ofHom (patchMap3 I α β γ δ)) ≫
      projectiveCoordinatePoint (R := ℂ) (patchY2 I α β γ) (patchY2_span I α β γ) =
    projectiveCoordinatePoint (R := ℂ)
      (fun k => patchMap3 I α β γ δ (patchY2 I α β γ k))
      (patchYD_span I α β γ δ)
  simpa [patchMap3, IsScalarTower.toAlgHom_apply] using h

/-- The coordinate rescaled to be `1` at the chosen index. -/
noncomputable def patchBoolElem (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) : patchA3 I α β γ δ :=
  if η then patchMap3 I α β γ δ (patchXC I α β γ δ.1.1)
  else patchMap3 I α β γ δ (patchXC I α β γ δ.1.2)

theorem patchBoolElem_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    Ideal.span (Set.range (patchBoolElem I α β γ δ)) = ⊤ := by
  by_contra hne
  obtain ⟨M, hMmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hxp : patchMap3 I α β γ δ
      (patchXC I α β γ δ.1.1) ∈ M := by
    have hmem : patchBoolElem I α β γ δ true ∈ M :=
      hle (Ideal.subset_span ⟨true, rfl⟩)
    simpa [patchBoolElem] using hmem
  have hxq : patchMap3 I α β γ δ
      (patchXC I α β γ δ.1.2) ∈ M := by
    have hmem : patchBoolElem I α β γ δ false ∈ M :=
      hle (Ideal.subset_span ⟨false, rfl⟩)
    simpa [patchBoolElem] using hmem
  have hminor_mem : patchMap3 I α β γ δ
      (patchMinor I α β γ δ) ∈ M := by
    change patchMap3 I α β γ δ
      (patchXC I α β γ δ.1.1 * patchY2 I α β γ δ.1.2 -
        patchXC I α β γ δ.1.2 * patchY2 I α β γ δ.1.1) ∈ M
    rw [map_sub, map_mul, map_mul]
    have h1 : patchMap3 I α β γ δ (patchXC I α β γ δ.1.1) *
        patchMap3 I α β γ δ (patchY2 I α β γ δ.1.2) ∈ M := by
      simpa [mul_comm] using M.mul_mem_left
        (patchMap3 I α β γ δ (patchY2 I α β γ δ.1.2)) hxp
    have h2 : patchMap3 I α β γ δ (patchXC I α β γ δ.1.2) *
        patchMap3 I α β γ δ (patchY2 I α β γ δ.1.1) ∈ M := by
      simpa [mul_comm] using M.mul_mem_left
        (patchMap3 I α β γ δ (patchY2 I α β γ δ.1.1)) hxq
    exact M.sub_mem h1 h2
  exact hMmax.ne_top (Ideal.eq_top_of_isUnit_mem M hminor_mem (patchMinor_unit I α β γ δ))

noncomputable def patchCov4 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    (Spec (CommRingCat.of (patchA3 I α β γ δ))).AffineOpenCover :=
  Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := CommRingCat.of (patchA3 I α β γ δ))
    (patchBoolElem I α β γ δ)
    (patchBoolElem_span I α β γ δ)

/-- The ring on the chart where the chosen coordinate is invertible. -/
noncomputable abbrev patchA4 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) : Type :=
  Localization.Away (patchBoolElem I α β γ δ η)

noncomputable instance patchComm4 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) : CommRing (patchA4 I α β γ δ η) :=
  inferInstanceAs (CommRing (Localization.Away (patchBoolElem I α β γ δ η)))

noncomputable instance patchAlgC4 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) : Algebra ℂ (patchA4 I α β γ δ η) :=
  inferInstanceAs (Algebra ℂ (Localization.Away (patchBoolElem I α β γ δ η)))

noncomputable instance patchAlg34 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    Algebra (patchA3 I α β γ δ) (patchA4 I α β γ δ η) :=
  inferInstanceAs (Algebra (patchA3 I α β γ δ)
    (Localization.Away (patchBoolElem I α β γ δ η)))

noncomputable abbrev patchMap4 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    patchA3 I α β γ δ →+* patchA4 I α β γ δ η :=
  algebraMap (patchA3 I α β γ δ) (patchA4 I α β γ δ η)

noncomputable instance patchTower4 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    IsScalarTower ℂ (patchA3 I α β γ δ) (patchA4 I α β γ δ η) :=
  IsScalarTower.of_algebraMap_eq (R := ℂ) (S := patchA3 I α β γ δ) (A := patchA4 I α β γ δ η)
    (fun c => by rfl)

noncomputable def patchG4 (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    Spec (CommRingCat.of (patchA4 I α β γ δ η)) ⟶
      Spec (CommRingCat.of (patchA3 I α β γ δ)) :=
  (patchCov4 I α β γ δ).f η

theorem patchG4_eq (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    patchG4 I α β γ δ η =
      Spec.map (CommRingCat.ofHom (algebraMap (patchA3 I α β γ δ)
        (patchA4 I α β γ δ η))) := by
  change (Scheme.affineOpenCoverOfSpanRangeEqTop
    (R := CommRingCat.of (patchA3 I α β γ δ))
    (patchBoolElem I α β γ δ) _).f η = _
  rw [Scheme.affineOpenCoverOfSpanRangeEqTop_f]

theorem patchG4_base (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    patchG4 I α β γ δ η ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA3 I α β γ δ))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA4 I α β γ δ η))) := by
  rw [patchG4_eq I α β γ δ η, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

noncomputable def patchXE (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    Fin 6 → patchA4 I α β γ δ η :=
  fun k => patchMap4 I α β γ δ η
    (patchXD I α β γ δ k)

noncomputable def patchYE (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    Fin 6 → patchA4 I α β γ δ η :=
  fun k => patchMap4 I α β γ δ η
    (patchYD I α β γ δ k)

theorem patchXE_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    Ideal.span (Set.range (patchXE I α β γ δ η)) = ⊤ := by
  change Ideal.span (Set.range fun k => patchMap4 I α β γ δ η
    (patchXD I α β γ δ k)) = ⊤
  have h := HodgeAtoms.ideal_span_range_algHom_eq_top (R := ℂ)
    (IsScalarTower.toAlgHom ℂ (patchA3 I α β γ δ) (patchA4 I α β γ δ η))
    (patchXD_span I α β γ δ)
  simpa [patchMap3, patchMap4, IsScalarTower.toAlgHom_apply] using h

theorem patchYE_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    Ideal.span (Set.range (patchYE I α β γ δ η)) = ⊤ := by
  change Ideal.span (Set.range fun k => patchMap4 I α β γ δ η
    (patchYD I α β γ δ k)) = ⊤
  have h := HodgeAtoms.ideal_span_range_algHom_eq_top (R := ℂ)
    (IsScalarTower.toAlgHom ℂ (patchA3 I α β γ δ) (patchA4 I α β γ δ η))
    (patchYD_span I α β γ δ)
  simpa [patchMap3, patchMap4, IsScalarTower.toAlgHom_apply] using h

noncomputable def patchUX (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    (patchA4 I α β γ δ η)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (R := patchA3 I α β γ δ)
    (S := patchA4 I α β γ δ η) (x := patchBoolElem I α β γ δ η)).unit

theorem patchUX_val (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    (patchUX I α β γ δ η : patchA4 I α β γ δ η) =
      if η then patchXE I α β γ δ η δ.1.1 else patchXE I α β γ δ η δ.1.2 := by
  rw [patchUX, IsUnit.unit_spec]
  cases η <;> simp [patchBoolElem, patchXE, patchXD, patchMap3, patchMap4]

noncomputable def patchUMD (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) : (patchA3 I α β γ δ)ˣ :=
  (patchMinor_unit I α β γ δ).unit

noncomputable def patchUM (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    (patchA4 I α β γ δ η)ˣ :=
  (patchUMD I α β γ δ).map
    (patchMap4 I α β γ δ η).toMonoidHom

theorem patchUM_val (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    (patchUM I α β γ δ η : patchA4 I α β γ δ η) =
      patchXE I α β γ δ η δ.1.1 * patchYE I α β γ δ η δ.1.2 -
        patchXE I α β γ δ η δ.1.2 * patchYE I α β γ δ η δ.1.1 := by
  change patchMap4 I α β γ δ η
      (patchUMD I α β γ δ : patchA3 I α β γ δ) = _
  rw [show (patchUMD I α β γ δ : patchA3 I α β γ δ) =
      patchMap3 I α β γ δ (patchMinor I α β γ δ) from
    IsUnit.unit_spec (patchMinor_unit I α β γ δ)]
  change patchMap4 I α β γ δ η
      (patchMap3 I α β γ δ (patchXC I α β γ δ.1.1 * patchY2 I α β γ δ.1.2 -
        patchXC I α β γ δ.1.2 * patchY2 I α β γ δ.1.1)) =
      patchMap4 I α β γ δ η (patchMap3 I α β γ δ (patchXC I α β γ δ.1.1)) *
          patchMap4 I α β γ δ η (patchMap3 I α β γ δ (patchY2 I α β γ δ.1.2)) -
        patchMap4 I α β γ δ η (patchMap3 I α β γ δ (patchXC I α β γ δ.1.2)) *
          patchMap4 I α β γ δ η (patchMap3 I α β γ δ (patchY2 I α β γ δ.1.1))
  simp only [map_sub, map_mul]

/-- The chosen index `i` on the final chart. -/
noncomputable def patchI (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) : Fin 6 :=
  if η then δ.1.1 else δ.1.2

/-- The chosen index `j` on the final chart. -/
noncomputable def patchJ (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) : Fin 6 :=
  if η then δ.1.2 else δ.1.1

/-- The rescaled `x`-coordinates with `x i = 1`. -/
noncomputable def patchXPrime (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    Fin 6 → patchA4 I α β γ δ η :=
  fun k => (((patchUX I α β γ δ η)⁻¹ : (patchA4 I α β γ δ η)ˣ) :
    patchA4 I α β γ δ η) * patchXE I α β γ δ η k

/-- The `y`-coordinates on the final chart. -/
noncomputable def patchYPrime (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    Fin 6 → patchA4 I α β γ δ η :=
  patchYE I α β γ δ η

/-- The unit `y j - x j * y i` on the final chart. -/
noncomputable def patchD (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    (patchA4 I α β γ δ η)ˣ :=
  if η then (patchUX I α β γ δ η)⁻¹ * patchUM I α β γ δ η
  else -((patchUX I α β γ δ η)⁻¹ * patchUM I α β γ δ η)

theorem patchUX_inv_mul (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    (((patchUX I α β γ δ η)⁻¹ : (patchA4 I α β γ δ η)ˣ) :
      patchA4 I α β γ δ η) * (patchUX I α β γ δ η : patchA4 I α β γ δ η) = 1 := by
  simpa using Units.inv_mul (a := patchUX I α β γ δ η)

theorem patchUX_mul_inv (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    (patchUX I α β γ δ η : patchA4 I α β γ δ η) *
      (((patchUX I α β γ δ η)⁻¹ : (patchA4 I α β γ δ η)ˣ) :
        patchA4 I α β γ δ η) = 1 := by
  simpa using Units.mul_inv (a := patchUX I α β γ δ η)

theorem patchXPrime_chosen (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    patchXPrime I α β γ δ η (patchI I α β γ δ η) = 1 := by
  have hinv := patchUX_inv_mul I α β γ δ η
  cases η with
  | false =>
      have hux : (patchUX I α β γ δ false : patchA4 I α β γ δ false) =
          patchXE I α β γ δ false δ.1.2 := by
        simpa using patchUX_val I α β γ δ false
      dsimp only [patchI, patchXPrime]
      change (((patchUX I α β γ δ false)⁻¹ : (patchA4 I α β γ δ false)ˣ) :
        patchA4 I α β γ δ false) * patchXE I α β γ δ false δ.1.2 = 1
      rw [← hux]
      exact hinv
  | true =>
      have hux : (patchUX I α β γ δ true : patchA4 I α β γ δ true) =
          patchXE I α β γ δ true δ.1.1 := by
        simpa using patchUX_val I α β γ δ true
      dsimp only [patchI, patchXPrime]
      change (((patchUX I α β γ δ true)⁻¹ : (patchA4 I α β γ δ true)ˣ) :
        patchA4 I α β γ δ true) * patchXE I α β γ δ true δ.1.1 = 1
      rw [← hux]
      exact hinv

theorem patchXPrime_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    Ideal.span (Set.range (patchXPrime I α β γ δ η)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span ⟨patchI I α β γ δ η, rfl⟩)
    (by rw [patchXPrime_chosen I α β γ δ η]; exact isUnit_one)

theorem patchYPrime_span (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    Ideal.span (Set.range (patchYPrime I α β γ δ η)) = ⊤ :=
  patchYE_span I α β γ δ η

theorem patchD_val (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    (patchD I α β γ δ η : patchA4 I α β γ δ η) =
      patchYPrime I α β γ δ η (patchJ I α β γ δ η) -
        patchXPrime I α β γ δ η (patchJ I α β γ δ η) *
          patchYPrime I α β γ δ η (patchI I α β γ δ η) := by
  have hinv := patchUX_inv_mul I α β γ δ η
  cases η with
  | true =>
      have hux : (patchUX I α β γ δ true : patchA4 I α β γ δ true) =
          patchXE I α β γ δ true δ.1.1 := by
        simpa using patchUX_val I α β γ δ true
      have hd_eq : (patchD I α β γ δ true : patchA4 I α β γ δ true) =
          (((patchUX I α β γ δ true)⁻¹ : (patchA4 I α β γ δ true)ˣ) :
            patchA4 I α β γ δ true) *
            (patchXE I α β γ δ true δ.1.1 * patchYE I α β γ δ true δ.1.2 -
              patchXE I α β γ δ true δ.1.2 * patchYE I α β γ δ true δ.1.1) := by
        simp [patchD, patchUM_val]
      dsimp only [patchI, patchJ, patchYPrime, patchXPrime]
      simp only [reduceIte]
      rw [hd_eq, ← hux, mul_sub, ← mul_assoc, hinv, one_mul]
      ring
  | false =>
      have hux : (patchUX I α β γ δ false : patchA4 I α β γ δ false) =
          patchXE I α β γ δ false δ.1.2 := by
        simpa using patchUX_val I α β γ δ false
      have hd_eq : (patchD I α β γ δ false : patchA4 I α β γ δ false) =
          -((((patchUX I α β γ δ false)⁻¹ : (patchA4 I α β γ δ false)ˣ) :
            patchA4 I α β γ δ false) *
            (patchXE I α β γ δ false δ.1.1 * patchYE I α β γ δ false δ.1.2 -
              patchXE I α β γ δ false δ.1.2 * patchYE I α β γ δ false δ.1.1)) := by
        simp [patchD, patchUM_val]
      dsimp only [patchI, patchJ, patchYPrime, patchXPrime]
      rw [hd_eq, ← hux]
      simp only [Bool.false_eq_true, reduceIte]
      rw [mul_sub,
        ← mul_assoc (((patchUX I α β γ δ false)⁻¹ :
          (patchA4 I α β γ δ false)ˣ) : patchA4 I α β γ δ false)
          (patchUX I α β γ δ false : patchA4 I α β γ δ false),
        hinv, one_mul]
      ring

theorem patchG1_open (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) :
    IsOpenImmersion (patchG1 I α β) := by
  rw [patchG1_eq]; infer_instance

theorem patchG2_open (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β) :
    IsOpenImmersion (patchG2 I α β γ) := by
  rw [patchG2_eq]; infer_instance

theorem patchG3_open (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) :
    IsOpenImmersion (patchG3 I α β γ δ) := by
  rw [patchG3_eq]; infer_instance

theorem patchG4_open (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    IsOpenImmersion (patchG4 I α β γ δ η) := by
  rw [patchG4_eq]; infer_instance

noncomputable def patchCovAt (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    Spec (CommRingCat.of (patchA4 I α β γ δ η)) ⟶ I.subscheme :=
  patchG4 I α β γ δ η ≫ patchG3 I α β γ δ ≫ patchG2 I α β γ ≫
    patchG1 I α β ≫ I.subscheme.affineOpenCover.f α

theorem patchCovAt_open (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    IsOpenImmersion (patchCovAt I α β γ δ η) := by
  haveI := patchG1_open I α β
  haveI := patchG2_open I α β γ
  haveI := patchG3_open I α β γ δ
  haveI := patchG4_open I α β γ δ η
  change IsOpenImmersion (patchG4 I α β γ δ η ≫ patchG3 I α β γ δ ≫
    patchG2 I α β γ ≫ patchG1 I α β ≫ I.subscheme.affineOpenCover.f α)
  infer_instance

theorem patchCovAt_overC (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    patchCovAt I α β γ δ η ≫ I.subschemeι ≫ structureInc =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA4 I α β γ δ η))) := by
  calc
    patchCovAt I α β γ δ η ≫ I.subschemeι ≫ structureInc
        = patchG4 I α β γ δ η ≫ patchG3 I α β γ δ ≫ patchG2 I α β γ ≫
            patchG1 I α β ≫
            (I.subscheme.affineOpenCover.f α ≫ I.subschemeι ≫ structureInc) := by
          simp only [patchCovAt, Category.assoc]
    _ = patchG4 I α β γ δ η ≫ patchG3 I α β γ δ ≫ patchG2 I α β γ ≫
          patchG1 I α β ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchBaseRing I α))) := by
          rw [patchBase_over I α]
    _ = patchG4 I α β γ δ η ≫ patchG3 I α β γ δ ≫ patchG2 I α β γ ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA1 I α β))) := by
          rw [patchG1_base I α β]
    _ = patchG4 I α β γ δ η ≫ patchG3 I α β γ δ ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA2 I α β γ))) := by
          rw [patchG2_base I α β γ]
    _ = patchG4 I α β γ δ η ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA3 I α β γ δ))) := by
          rw [patchG3_base I α β γ δ]
    _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (patchA4 I α β γ δ η))) := by
          rw [patchG4_base I α β γ δ η]

theorem patchCovAt_fst (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    patchCovAt I α β γ δ η ≫ I.subschemeι ≫ openImmP5 ≫
        pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) (patchXPrime I α β γ δ η)
        (patchXPrime_span I α β γ δ η) := by
  have h1 : patchCovAt I α β γ δ η ≫ I.subschemeι ≫ openImmP5 ≫
      pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
      patchG4 I α β γ δ η ≫ (patchG3 I α β γ δ ≫ patchHC I α β γ ≫
        openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5) := by
    simp only [patchCovAt, patchHC, Category.assoc]
  rw [h1, patchD_fst I α β γ δ]
  have hmap : patchG4 I α β γ δ η ≫
      projectiveCoordinatePoint (R := ℂ) (patchXD I α β γ δ) (patchXD_span I α β γ δ) =
      projectiveCoordinatePoint (R := ℂ) (patchXE I α β γ δ η) (patchXE_span I α β γ δ η) := by
    rw [patchG4_eq I α β γ δ η]
    have h := HodgeAtoms.projectiveCoordinatePoint_map (R := ℂ)
      (f := IsScalarTower.toAlgHom ℂ (patchA3 I α β γ δ) (patchA4 I α β γ δ η))
      (x := patchXD I α β γ δ) (hx := patchXD_span I α β γ δ)
      (hfx := patchXE_span I α β γ δ η)
    change Spec.map (CommRingCat.ofHom (algebraMap (patchA3 I α β γ δ)
        (patchA4 I α β γ δ η))) ≫
      projectiveCoordinatePoint (R := ℂ) (patchXD I α β γ δ) (patchXD_span I α β γ δ) =
      projectiveCoordinatePoint (R := ℂ)
        (fun k => patchMap4 I α β γ δ η
          (patchXD I α β γ δ k)) (patchXE_span I α β γ δ η)
    simpa [patchMap3, patchMap4, IsScalarTower.toAlgHom_apply] using h
  rw [hmap]
  refine HodgeAtoms.projectiveCoordinatePoint_eq_of_unit_rescaling (R := ℂ)
    (patchXE I α β γ δ η) (patchXPrime I α β γ δ η)
    (patchXE_span I α β γ δ η) (patchXPrime_span I α β γ δ η)
    (patchUX I α β γ δ η) ?_
  intro k
  have hmul := patchUX_mul_inv I α β γ δ η
  calc patchXE I α β γ δ η k
      = 1 * patchXE I α β γ δ η k := by rw [one_mul]
    _ = ((patchUX I α β γ δ η : patchA4 I α β γ δ η) *
          (((patchUX I α β γ δ η)⁻¹ : (patchA4 I α β γ δ η)ˣ) :
            patchA4 I α β γ δ η)) * patchXE I α β γ δ η k := by rw [hmul]
    _ = (patchUX I α β γ δ η : patchA4 I α β γ δ η) *
          ((((patchUX I α β γ δ η)⁻¹ : (patchA4 I α β γ δ η)ˣ) :
            patchA4 I α β γ δ η) * patchXE I α β γ δ η k) := by rw [mul_assoc]
    _ = (patchUX I α β γ δ η : patchA4 I α β γ δ η) *
          patchXPrime I α β γ δ η k := rfl

theorem patchCovAt_snd (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    patchCovAt I α β γ δ η ≫ I.subschemeι ≫ openImmP5 ≫
        pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
      projectiveCoordinatePoint (R := ℂ) (patchYPrime I α β γ δ η)
        (patchYPrime_span I α β γ δ η) := by
  have h1 : patchCovAt I α β γ δ η ≫ I.subschemeι ≫ openImmP5 ≫
      pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
      patchG4 I α β γ δ η ≫ (patchG3 I α β γ δ ≫ patchHC I α β γ ≫
        openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5) := by
    simp only [patchCovAt, patchHC, Category.assoc]
  rw [h1, patchD_snd I α β γ δ]
  have hmap : patchG4 I α β γ δ η ≫
      projectiveCoordinatePoint (R := ℂ) (patchYD I α β γ δ) (patchYD_span I α β γ δ) =
      projectiveCoordinatePoint (R := ℂ) (patchYE I α β γ δ η) (patchYE_span I α β γ δ η) := by
    rw [patchG4_eq I α β γ δ η]
    have h := HodgeAtoms.projectiveCoordinatePoint_map (R := ℂ)
      (f := IsScalarTower.toAlgHom ℂ (patchA3 I α β γ δ) (patchA4 I α β γ δ η))
      (x := patchYD I α β γ δ) (hx := patchYD_span I α β γ δ)
      (hfx := patchYE_span I α β γ δ η)
    change Spec.map (CommRingCat.ofHom (algebraMap (patchA3 I α β γ δ)
        (patchA4 I α β γ δ η))) ≫
      projectiveCoordinatePoint (R := ℂ) (patchYD I α β γ δ) (patchYD_span I α β γ δ) =
      projectiveCoordinatePoint (R := ℂ)
        (fun k => patchMap4 I α β γ δ η
          (patchYD I α β γ δ k)) (patchYE_span I α β γ δ η)
    simpa [patchMap3, patchMap4, IsScalarTower.toAlgHom_apply] using h
  rw [hmap]
  rfl

noncomputable def patchDataAt (I : Scheme.IdealSheafData Inc)
    (α : I.subscheme.affineOpenCover.I₀) (β : patchS1 I α) (γ : patchS2 I α β)
    (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}) (η : Bool) :
    IncidencePatchData I :=
  { A := patchA4 I α β γ δ η
    commRing := inferInstance
    algebraC := inferInstance
    cov := patchCovAt I α β γ δ η
    isOpen := patchCovAt_open I α β γ δ η
    overC := patchCovAt_overC I α β γ δ η
    x := patchXPrime I α β γ δ η
    y := patchYPrime I α β γ δ η
    hx := patchXPrime_span I α β γ δ η
    hy := patchYPrime_span I α β γ δ η
    i := patchI I α β γ δ η
    j := patchJ I α β γ δ η
    hxi := patchXPrime_chosen I α β γ δ η
    d := patchD I α β γ δ η
    hd := patchD_val I α β γ δ η
    hfst := patchCovAt_fst I α β γ δ η
    hsnd := patchCovAt_snd I α β γ δ η }

/-- The index type for the normalized affine cover of `I.subscheme`. -/
noncomputable abbrev patchIndex (I : Scheme.IdealSheafData Inc) : Type :=
  Σ (α : I.subscheme.affineOpenCover.I₀), Σ (β : patchS1 I α),
    Σ (γ : patchS2 I α β), Σ (δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2}), Bool

noncomputable def patchDataOnIndex (I : Scheme.IdealSheafData Inc)
    (idx : patchIndex I) : IncidencePatchData I :=
  patchDataAt I idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2

theorem incidence_normalized_affine_cover (I : Scheme.IdealSheafData Inc) :
    ∃ (Λ : Type) (P : Λ → IncidencePatchData I),
      ∀ z : I.subscheme,
        ∃ (α : Λ) (w : Spec (@CommRingCat.of (P α).A (P α).commRing)),
          (P α).cov.base w = z := by
  refine ⟨patchIndex I, patchDataOnIndex I, ?_⟩
  intro z
  let α : I.subscheme.affineOpenCover.I₀ := I.subscheme.affineOpenCover.idx z
  obtain ⟨w0, hw0⟩ := I.subscheme.affineOpenCover.covers z
  let β : patchS1 I α := (patchCov1 I α).idx w0
  obtain ⟨w1, hw1⟩ := (patchCov1 I α).covers w0
  let γ : patchS2 I α β := (patchCov2 I α β).idx w1
  obtain ⟨w2, hw2⟩ := (patchCov2 I α β).covers w1
  let δ : {p : Fin 6 × Fin 6 // p.1 ≠ p.2} := (patchCov3 I α β γ).idx w2
  obtain ⟨w3, hw3⟩ := (patchCov3 I α β γ).covers w2
  let η : Bool := (patchCov4 I α β γ δ).idx w3
  obtain ⟨w4, hw4⟩ := (patchCov4 I α β γ δ).covers w3
  refine ⟨⟨α, β, γ, δ, η⟩, w4, ?_⟩
  change (patchCovAt I α β γ δ η).base w4 = z
  have h4 : (patchG4 I α β γ δ η).base w4 = w3 := hw4
  have h3 : (patchG3 I α β γ δ).base w3 = w2 := hw3
  have h2 : (patchG2 I α β γ).base w2 = w1 := hw2
  have h1 : (patchG1 I α β).base w1 = w0 := hw1
  have h0 : (I.subscheme.affineOpenCover.f α).base w0 = z := hw0
  change (I.subscheme.affineOpenCover.f α).base
    ((patchG1 I α β).base ((patchG2 I α β γ).base
      ((patchG3 I α β γ δ).base ((patchG4 I α β γ δ η).base w4)))) = z
  rw [h4, h3, h2, h1, h0]

theorem incidence_patch_locallyOfFiniteType (I : Scheme.IdealSheafData Inc)
    (P : IncidencePatchData I) :
    LocallyOfFiniteType (P.cov ≫ I.subschemeι ≫ structureInc) := by
  have htoBase : LocallyOfFiniteType incidenceToBaseP5 := by
    have hProj : LocallyOfFiniteType (standardProjectiveO1 5).1.hom := by
      refine ⟨fun {U} hU {V} hV e => ?_⟩
      haveI : SmoothOfRelativeDimension 5 (standardProjectiveO1 5).1.hom :=
        HodgeAtoms.standardProjectiveO1_smoothOfRelativeDimension 5
      have hsmooth : Smooth (standardProjectiveO1 5).1.hom :=
        SmoothOfRelativeDimension.smooth 5 (standardProjectiveO1 5).1.hom
      have hS : ((standardProjectiveO1 5).1.hom.appLE U V e).hom.Smooth :=
        hsmooth.smooth_appLE hU hV e
      exact RingHom.FiniteType.of_finitePresentation
        (RingHom.Smooth.finitePresentation hS)
    have hEq : incidenceToBaseP5 =
        (HodgeAtoms.standardProjectiveComparison 5).inv ≫
          (standardProjectiveO1 5).1.hom :=
      (HodgeAtoms.standardProjectiveComparison_inv_toBase 5).symm
    rw [hEq]
    haveI := hProj
    infer_instance
  haveI : IsOpenImmersion P.cov := P.isOpen
  haveI : LocallyOfFiniteType P.cov := inferInstance
  haveI : LocallyOfFiniteType I.subschemeι := inferInstance
  haveI : LocallyOfFiniteType structureInc := by
    change LocallyOfFiniteType (openImmP5 ≫
      pullback.fst incidenceToBaseP5 incidenceToBaseP5 ≫ incidenceToBaseP5)
    infer_instance
  change LocallyOfFiniteType ((P.cov ≫ I.subschemeι) ≫ structureInc)
  infer_instance

end HodgeAtoms
