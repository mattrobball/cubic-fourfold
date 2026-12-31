module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.affine_sheaf_basis_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.specified_differential_frame_neighborhood.kaehler_frame_restrict_affine
public import Hironaka.Algebra.RegularSmooth.SmoothAt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation
public import Mathlib.Basic.Complex.Basic

/-!
# Restriction and comparison of a prescribed differential frame

The family of sections is fixed on the original affine open throughout.  The
principal open is defined by one of those original affine sections, and every
affine subopen is quantified.  The differential modules are Mathlib's actual
relative Kähler differentials for the morphism-induced section algebras.  The
second basis is in the sections of the existing `kahler_differentials` sheaf,
using the canonical affine comparison.  The ordinary and sheaf frames agree
under that comparison, and both frames are carried to the corresponding
restricted frames by the canonical restriction maps between affine opens.

The proof obligation is the localization and affine-restriction transport of
this same finite free basis.  Its empty-family case is included.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace KaehlerDifferential

/-- A basis given by the differentials of a fixed finite family on the
principal affine open `D(s)` restricts, with those same original sections, to
a basis on every affine subopen.  The sheaf-derivation frame is identified
with the ordinary Kähler-differential frame by the canonical affine
comparison.  For every inclusion of affine subopens, both frames are the
images of the larger frame under their canonical restriction maps.
-/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.specified_differential_frame_neighborhood.prescribed_frame_affine_restriction"]
theorem prescribed_frame_affine_restriction
    (X : Scheme) (f : X ⟶ Spec (.of ℂ))
    (A : X.Opens) (hA : IsAffineOpen A) (s : Γ(X, A))
    {ι : Type} [Finite ι] (F : ι → Γ(X, A)) :
    let α := fun V : X.Opens ↦
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
        f.appLE ⊤ V (by simp)
    let P := X.basicOpen s
    let hPA : P ≤ A := X.basicOpen_le s
    (letI := f.hironaka_sectionsAlgebra P
      ∃ b : Module.Basis ι Γ(X, P) Ω[Γ(X, P)⁄ℂ],
        ∀ j, b j = D ℂ Γ(X, P)
          (X.presheaf.map (homOfLE hPA).op (F j))) →
    (∃ e : ∀ V : X.affineOpens,
        (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ).val.obj (Opposite.op (V : X.Opens)) ≅
          CommRingCat.KaehlerDifferential (α (V : X.Opens)),
      (∀ (V : X.affineOpens) (a : Γ(X, (V : X.Opens))),
        (e V).hom.hom
          ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d (X := Opposite.op (V : X.Opens)) a) =
            CommRingCat.KaehlerDifferential.d a) ∧
      (∀ (V W : X.affineOpens) (h : (W : X.Opens) ≤ (V : X.Opens))
        (m : (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ).val.obj (Opposite.op (V : X.Opens))),
        (e W).hom.hom
          (((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ).val.map (homOfLE h).op).hom m) =
          (CommRingCat.KaehlerDifferential.map
            (f := α (V : X.Opens)) (f' := α (W : X.Opens))
            (g := 𝟙 (CommRingCat.of ℂ))
            (g' := X.presheaf.map (homOfLE h).op)
            (by simp only [α, Category.id_comp, Category.assoc,
              Scheme.Hom.appLE_map])).hom ((e V).hom.hom m))) ∧
    ∀ (U : X.affineOpens) (hUP : (U : X.Opens) ≤ P),
      let := f.hironaka_sectionsAlgebra (U : X.Opens)
      ∃ (b : Module.Basis ι Γ(X, (U : X.Opens))
          Ω[Γ(X, (U : X.Opens))⁄ℂ])
        (c : Module.Basis ι Γ(X, (U : X.Opens))
          Γ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ), (U : X.Opens))),
        (∀ j, b j = D ℂ Γ(X, (U : X.Opens))
          (X.presheaf.map (homOfLE (hUP.trans hPA)).op (F j))) ∧
        (∀ j, c j = (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d
          (X := Opposite.op (U : X.Opens))
          (X.presheaf.map (homOfLE (hUP.trans hPA)).op (F j))) ∧
        ∃ e : ∀ V : X.affineOpens,
            (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ).val.obj (Opposite.op (V : X.Opens)) ≅
              CommRingCat.KaehlerDifferential (α (V : X.Opens)),
          (∀ j, (e U).hom.hom (c j) = b j) ∧
          ∀ (V : X.affineOpens) (hVU : (V : X.Opens) ≤ (U : X.Opens)),
            let := f.hironaka_sectionsAlgebra (V : X.Opens)
            ∃ (bV : Module.Basis ι Γ(X, (V : X.Opens))
                Ω[Γ(X, (V : X.Opens))⁄ℂ])
              (cV : Module.Basis ι Γ(X, (V : X.Opens))
                Γ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ), (V : X.Opens))),
              (∀ j, bV j = D ℂ Γ(X, (V : X.Opens))
                (X.presheaf.map (homOfLE (hVU.trans (hUP.trans hPA))).op (F j))) ∧
              (∀ j, cV j = (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d
                (X := Opposite.op (V : X.Opens))
                (X.presheaf.map (homOfLE (hVU.trans (hUP.trans hPA))).op (F j))) ∧
              (∀ j, (((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ).val.map (homOfLE hVU).op).hom
                (c j)) = cV j) ∧
              (∀ j, (CommRingCat.KaehlerDifferential.map
                (f := α (U : X.Opens)) (f' := α (V : X.Opens))
                (g := 𝟙 (CommRingCat.of ℂ))
                (g' := X.presheaf.map (homOfLE hVU).op)
                (by simp only [α, Category.id_comp, Category.assoc,
                  Scheme.Hom.appLE_map])).hom (b j) = bV j) ∧
              (∀ j, (e V).hom.hom (cV j) = bV j) := by
  classical
  intro α P hPA hF
  have hP : IsAffineOpen P := hA.basicOpen s
  obtain ⟨e, heD, heN⟩ := kahler_affine_comparison_natural X f
  refine ⟨⟨e, ⟨heD, heN⟩⟩, ?_⟩
  intro U hUP
  let := f.hironaka_sectionsAlgebra (U : X.Opens)
  have hcompP : ∀ (j : ι), X.presheaf.map (homOfLE hUP).op
      (X.presheaf.map (homOfLE hPA).op (F j)) =
    X.presheaf.map (homOfLE (hUP.trans hPA)).op (F j) := by
    intro j
    exact ConcreteCategory.congr_hom
      (show X.presheaf.map (homOfLE hPA).op ≫ X.presheaf.map (homOfLE hUP).op =
        X.presheaf.map (homOfLE (hUP.trans hPA)).op from by
        rw [← X.presheaf.map_comp]; congr 1) (F j)
  have hRestrictedBasis :
      ∃ b : Module.Basis ι Γ(X, (U : X.Opens))
          Ω[Γ(X, (U : X.Opens))⁄ℂ],
        ∀ j, b j = D ℂ Γ(X, (U : X.Opens))
          (X.presheaf.map (homOfLE (hUP.trans hPA)).op (F j)) := by
    -- Transport the fixed frame along the canonical affine-open restriction
    -- map on relative Kähler differentials. This is the remaining localization
    -- compatibility obligation, including the empty-index case.
    obtain ⟨bP, hbP⟩ := hF
    obtain ⟨b', hb'⟩ := kaehler_frame_restrict_affine X f hUP hP U.property
      (fun j => X.presheaf.map (homOfLE hPA).op (F j)) bP hbP
    exact ⟨b', fun j => by rw [hb' j]; exact congrArg (D ℂ Γ(X, (U : X.Opens))) (hcompP j)⟩
  obtain ⟨b, hb⟩ := hRestrictedBasis
  have hRestrictedSheafBasis :
      ∃ c : Module.Basis ι Γ(X, (U : X.Opens))
          Γ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ), (U : X.Opens)),
        ∀ j, c j = (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d
          (X := Opposite.op (U : X.Opens))
          (X.presheaf.map (homOfLE (hUP.trans hPA)).op (F j)) := by
    exact affine_sheaf_basis_transfer X f (U : X.Opens) U.property
      (fun j => X.presheaf.map (homOfLE (hUP.trans hPA)).op (F j)) b hb
  obtain ⟨c, hc⟩ := hRestrictedSheafBasis
  have hComparison : ∀ j, (e U).hom.hom (c j) = b j := by
    intro j
    rw [hc j, heD U (X.presheaf.map (homOfLE (hUP.trans hPA)).op (F j))]
    exact (hb j).symm
  have hRestriction :
      ∀ (V : X.affineOpens) (hVU : (V : X.Opens) ≤ (U : X.Opens)),
        let := f.hironaka_sectionsAlgebra (V : X.Opens)
        ∃ (bV : Module.Basis ι Γ(X, (V : X.Opens))
            Ω[Γ(X, (V : X.Opens))⁄ℂ])
          (cV : Module.Basis ι Γ(X, (V : X.Opens))
            Γ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ), (V : X.Opens))),
          (∀ j, bV j = D ℂ Γ(X, (V : X.Opens))
            (X.presheaf.map (homOfLE (hVU.trans (hUP.trans hPA))).op (F j))) ∧
          (∀ j, cV j = (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ).d
            (X := Opposite.op (V : X.Opens))
            (X.presheaf.map (homOfLE (hVU.trans (hUP.trans hPA))).op (F j))) ∧
          (∀ j, (((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ).val.map (homOfLE hVU).op).hom
            (c j)) = cV j) ∧
          (∀ j, (CommRingCat.KaehlerDifferential.map
            (f := α (U : X.Opens)) (f' := α (V : X.Opens))
            (g := 𝟙 (CommRingCat.of ℂ))
            (g' := X.presheaf.map (homOfLE hVU).op)
            (by simp only [α, Category.id_comp, Category.assoc,
              Scheme.Hom.appLE_map])).hom (b j) = bV j) ∧
          (∀ j, (e V).hom.hom (cV j) = bV j) := by
    intro V hVU
    letI := f.hironaka_sectionsAlgebra (V : X.Opens)
    have hcompV : ∀ (j : ι), X.presheaf.map (homOfLE hVU).op
        (X.presheaf.map (homOfLE (hUP.trans hPA)).op (F j)) =
      X.presheaf.map (homOfLE (hVU.trans (hUP.trans hPA))).op (F j) := by
      intro j
      exact ConcreteCategory.congr_hom
        (show X.presheaf.map (homOfLE (hUP.trans hPA)).op ≫ X.presheaf.map (homOfLE hVU).op =
          X.presheaf.map (homOfLE (hVU.trans (hUP.trans hPA))).op from by
          rw [← X.presheaf.map_comp]; congr 1) (F j)
    -- the restricted differential frame on `V`, transported from the frame on `U`
    obtain ⟨bV, hbV0⟩ := kaehler_frame_restrict_affine X f hVU U.property V.property
      (fun j => X.presheaf.map (homOfLE (hUP.trans hPA)).op (F j)) b hb
    have hbV : ∀ j, bV j = D ℂ Γ(X, (V : X.Opens))
        (X.presheaf.map (homOfLE (hVU.trans (hUP.trans hPA))).op (F j)) := by
      intro j
      rw [hbV0 j]
      exact congrArg (D ℂ Γ(X, (V : X.Opens))) (hcompV j)
    -- the corresponding basis of sections of the differential sheaf on `V`
    obtain ⟨cV, hcV⟩ := affine_sheaf_basis_transfer X f (V : X.Opens) V.property
      (fun j => X.presheaf.map (homOfLE (hVU.trans (hUP.trans hPA))).op (F j)) bV hbV
    -- the sheaf restriction carries the `U`-frame to the `V`-frame
    have h3 : ∀ j, (((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).relativeDifferentials ℂ).val.map
        (homOfLE hVU).op).hom (c j)) = cV j := by
      intro j
      rw [hc j, hcV j]
      rw [← ((letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (X).universalDerivation ℂ)).d_map
        (homOfLE hVU).op (X.presheaf.map (homOfLE (hUP.trans hPA)).op (F j))]
      exact congrArg _ (hcompV j)
    -- the comparison identifies the `V`-frames
    have h5 : ∀ j, (e V).hom.hom (cV j) = bV j := by
      intro j
      rw [hcV j, heD V (X.presheaf.map (homOfLE (hVU.trans (hUP.trans hPA))).op (F j))]
      exact (hbV j).symm
    refine ⟨bV, cV, hbV, hcV, h3, ?_, h5⟩
    · -- the affine Kähler restriction map carries the differential frame along,
      -- by naturality of the affine comparison
      intro j
      rw [← hComparison j, ← heN U V hVU (c j), h3 j]
      exact h5 j
  exact ⟨b, c, hb, hc, e, hComparison, hRestriction⟩
