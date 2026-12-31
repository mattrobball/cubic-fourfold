module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison.blowup_chart_basechange_of_associated_graded_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison.blowup_affine_chart_conormal_comparison_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison.blowup_chart_graded_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.Topology.Order.Basic
public import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- For an affine open `U = Spec A` of `X`, with `J = I(U)`, if the conormal comparison
`Sym_{A ⧸ J}(J/J²) → ⊕ₙ Jⁿ/Jⁿ⁺¹` is an isomorphism, then the base change along
`Spec (A ⧸ J) → Spec A` of Hironaka's canonical affine chart map from the affine blow-up of `J`
to the affine projective bundle of `I(U)` is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison.blowup_affine_chart_conormal_comparison"]
theorem HodgeAtoms.blowup_affine_chart_conormal_comparison
    {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens)
    (hU : HodgeAtoms.ConormalComparisonIso (I.ideal U)) :
    let A := Γ(X, U)
    let J := I.ideal U
    let q : Spec (.of (A ⧸ J)) ⟶ Spec (.of A) :=
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    IsIso (pullback.map (affineBlowUp.π J) q
      (affineProjectiveBundle.π A Γ(I.toModules, U)) q
      (I.blowUpChart U) (𝟙 _) (𝟙 _)
      (by rw [I.blowUpChart_π, Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp])) := by
  -- Abbreviations matching the two child lemmas.
  set A := Γ(X, U) with hA
  set J := I.ideal U with hJ
  set S := A ⧸ J with hS
  set σ := SymmetricAlgebra.grading A Γ(I.toModules, U) with hσ
  set ρ := reesAlgebra.grading J with hρ
  -- Structure maps equal the projective coefficient maps.
  have hπρ : affineBlowUp.π J = Proj.toSpecCoeff ρ := by
    rw [Proj.toSpecCoeff_def]
    congr 2
  have hπσ : affineProjectiveBundle.π A Γ(I.toModules, U) = Proj.toSpecCoeff σ := by
    rw [Proj.toSpecCoeff_def]
    congr 2
  have hq : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      Spec.map (CommRingCat.ofHom (algebraMap A S)) := by
    congr 1
  -- Base-change graded map exactly as in the child lemma.
  set f := HodgeAtoms.blowupChartBaseChangedGraded I U with hf
  -- Bijectivity of `f` from the conormal comparison.
  have hfbij : Function.Bijective f := by
    rw [hf, HodgeAtoms.blowupChartBaseChangedGraded_eq]
    exact HodgeAtoms.blowup_chart_graded_bijective I U hU
  -- Irrelevant-ideal condition for `Proj.map`.
  have hirr : HomogeneousIdeal.irrelevant (fun n ↦ (ρ n).baseChange S) ≤
      HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant (fun n ↦ (σ n).baseChange S)) := by
    exact HomogeneousIdeal.irrelevant_le_map_of_surjective _ hfbij.surjective
  -- Commutation from the child lemma.
  have hcomm : Proj.map f hirr ≫ Proj.baseChangeProjection σ S =
      Proj.baseChangeProjection ρ S ≫ I.blowUpChart U :=
    HodgeAtoms.blowup_chart_basechange_of_associated_graded_bijective I U
  -- `Proj.map f` is an isomorphism.
  have hProjIso : IsIso (Proj.map f hirr) := by
    let e := RingEquiv.ofBijective f.toRingHom hfbij
    let g : (fun n ↦ (ρ n).baseChange S) →+*ᵍ (fun n ↦ (σ n).baseChange S) :=
      { __ := e.symm.toRingHom,
        map_mem := fun {n b} hb =>
          (Graded.map_mem_iff_of_injective f hfbij.injective).mp
            ((e.apply_symm_apply b).symm ▸ hb) }
    have hright : Function.RightInverse g f := e.apply_symm_apply
    have hleft : Function.LeftInverse g f := e.symm_apply_apply
    let iso := Proj.mapIso f g hright hleft
    have hmapiso : Proj.map f hirr = iso.hom := by
      rw [Proj.mapIso_hom]
    rw [hmapiso]
    exact iso.isIso_hom
  -- Scalar compatibility of the base-change graded map.
  have hfR : ∀ r : S,
      f.gradedZeroRingHom (algebraMap S ((fun n ↦ (σ n).baseChange S) 0) r) =
        algebraMap S ((fun n ↦ (ρ n).baseChange S) 0) r := by
    intro r
    apply Subtype.ext
    rw [GradedRingHom.gradedZeroRingHom_apply_coe]
    simp [hf, HodgeAtoms.blowupChartBaseChangedGraded_eq]
    rw [TauCeti.GradedAlgebra.baseChangeLift_tmul]
    simp [Algebra.smul_def]
  have hsc : Proj.map f hirr ≫ Proj.toSpecCoeff (fun n ↦ (σ n).baseChange S) =
      Proj.toSpecCoeff (fun n ↦ (ρ n).baseChange S) :=
    Proj.map_toSpecCoeff _ f hirr hfR
  show IsIso (pullback.map (affineBlowUp.π J)
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
    (affineProjectiveBundle.π A Γ(I.toModules, U))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
    (I.blowUpChart U) (𝟙 _) (𝟙 _)
    (by rw [I.blowUpChart_π, Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp]))
  exact HodgeAtoms.blowup_affine_chart_conormal_comparison_transport I U f hirr hcomm hsc hProjIso

end
