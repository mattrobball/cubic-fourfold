module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Admissible
public import Mathlib.AlgebraicGeometry.Noetherian
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import Hironaka.Scheme.BlowUp.FlatBaseChange
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.Smooth.BlowUpSmoothChart
import Hironaka.Scheme.ProjectiveBundle.BlowUp
import Hironaka.Scheme.ProjectiveBundle.Proper

/-!
# Recognizing a blow-up by its charts

A proper morphism `π : B ⟶ X` from an irreducible scheme to an integral scheme is the blow-up of an
ideal sheaf `I` when `B` is covered by open immersions over `X` of spectra of affine blow-up
algebras of `I`.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Let `q : B ⟶ T` be a separated morphism from an irreducible scheme, and `j : Z ⟶ B` an open
immersion for which `j ≫ q` is an open immersion. The preimage of the image of `j ≫ q` is the image
of `j`. -/
private theorem range_eq_preimage_of_chart {B T Z : Scheme.{u}} (q : B ⟶ T) [IsSeparated q]
    [IrreducibleSpace B] (j : Z ⟶ B) [IsOpenImmersion j] [IsOpenImmersion (j ≫ q)] :
    ∃ l : Z ⟶ (q ⁻¹ᵁ (j ≫ q).opensRange).toScheme, IsIso l ∧ IsIso (l ≫ q ∣_ (j ≫ q).opensRange) := by
  let V := (j ≫ q).opensRange
  have hr : Set.range j ⊆ Set.range (q ⁻¹ᵁ V).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact ⟨z, Scheme.Hom.comp_apply _ _ _⟩
  let l : Z ⟶ (q ⁻¹ᵁ V).toScheme := IsOpenImmersion.lift (q ⁻¹ᵁ V).ι j hr
  have hl : l ≫ (q ⁻¹ᵁ V).ι = j := IsOpenImmersion.lift_fac _ _ _
  have hl1 : IsOpenImmersion (l ≫ (q ⁻¹ᵁ V).ι) := by rw [hl]; infer_instance
  have hl2 : IsOpenImmersion l := IsOpenImmersion.of_comp l (q ⁻¹ᵁ V).ι
  have hg : (l ≫ q ∣_ V) ≫ V.ι = j ≫ q := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hl]
  have hg1 : IsOpenImmersion ((l ≫ q ∣_ V) ≫ V.ι) := by rw [hg]; infer_instance
  have hg2 : IsOpenImmersion (l ≫ q ∣_ V) := IsOpenImmersion.of_comp _ V.ι
  have hgs : Function.Surjective (l ≫ q ∣_ V) := by
    rintro ⟨_, z, rfl⟩
    refine ⟨z, V.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hg]
    rfl
  have hgi : IsIso (l ≫ q ∣_ V) :=
    isIso_of_isOpenImmersion_of_opensRange_eq_top _ (TopologicalSpace.Opens.ext hgs.range_eq)
  refine ⟨l, ?_, hgi⟩
  have hc : IsClosedImmersion l := IsClosedImmersion.of_comp l (q ∣_ V)
  have hirr' : PreirreducibleSpace (q ⁻¹ᵁ V) := Subtype.preirreducibleSpace
    ((PreirreducibleSpace.isPreirreducible_univ (X := B)).open_subset (q ⁻¹ᵁ V).isOpen
      (Set.subset_univ _))
  have hirr : PreirreducibleSpace (q ⁻¹ᵁ V).toScheme := hirr'
  have hls : Function.Surjective l := by
    intro x
    obtain ⟨z, -⟩ := hgs ((q ∣_ V) x)
    have h1 : IsClopen (Set.range l) :=
      ⟨l.isClosedEmbedding.isClosed_range, l.isOpenEmbedding.isOpen_range⟩
    exact (h1.eq_univ ⟨_, z, rfl⟩).ge (Set.mem_univ x)
  exact isIso_of_isOpenImmersion_of_opensRange_eq_top _ (TopologicalSpace.Opens.ext hls.range_eq)

/-- A morphism which is isomorphic over the target to a blow-up is a blow-up. -/
theorem _root_.AlgebraicGeometry.IsBlowUp.of_isIso_comp {X B T : Scheme.{u}} {I : X.IdealSheafData}
    {p : T ⟶ X} (h : IsBlowUp I p) {π : B ⟶ X} {q : B ⟶ T} [IsIso q] (hq : q ≫ p = π) :
    IsBlowUp I π := by
  subst hq
  refine ⟨?_, fun f hf => ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact h.admissible.comap_of_isOpenImmersion q
  · obtain ⟨g, hg⟩ := h.exists_lift f hf
    refine ⟨g ≫ inv q, ?_, fun g' hg' => ?_⟩
    · show (g ≫ inv q) ≫ q ≫ p = f
      rw [Category.assoc, IsIso.inv_hom_id_assoc, hg]
    · rw [← cancel_mono q, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      exact h.hom_ext f hf _ _ (by rw [Category.assoc, hg']) hg

/-- A separated surjective morphism from an irreducible scheme is an isomorphism if its source is
covered by open immersions whose composites with it are open immersions. -/
theorem isIso_of_charts {B T : Scheme.{u}} (q : B ⟶ T) [IsSeparated q] [IrreducibleSpace B]
    (hq : Function.Surjective q) {S : Type*} {Z : S → Scheme.{u}} (j : ∀ s, Z s ⟶ B)
    [∀ s, IsOpenImmersion (j s)] [∀ s, IsOpenImmersion (j s ≫ q)]
    (hcov : ∀ b : B, ∃ s, b ∈ Set.range (j s)) : IsIso q := by
  have hsup : ⨆ s, (j s ≫ q).opensRange = ⊤ := by
    refine top_unique fun t _ => ?_
    obtain ⟨b, rfl⟩ := hq t
    obtain ⟨s, z, rfl⟩ := hcov b
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨s, z, Scheme.Hom.comp_apply _ _ _⟩
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme.{u}) _ hsup).2 fun s => ?_
  obtain ⟨l, hl, hlq⟩ := range_eq_preimage_of_chart q (j s)
  exact IsIso.of_isIso_comp_left l (q ∣_ (j s ≫ q).opensRange)

/-- Let `π : B ⟶ X` be a proper morphism from an irreducible scheme to an integral locally Noetherian
scheme and `I` an ideal sheaf on `X`. If `B` is covered by open immersions over `X` of the spectra of
affine blow-up algebras `R[J/a]`, for open immersions `Spec R ⟶ X` along which `I` pulls back to `J`
and elements `a` of `J`, then `π` is the blow-up of `X` along `I`. -/
theorem isBlowUp_of_charts {X B : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [IrreducibleSpace B] (I : X.IdealSheafData) (π : B ⟶ X) [IsProper π] {S : Type*} {R : S → Type}
    [∀ s, CommRing (R s)] (i : ∀ s, Spec (.of (R s)) ⟶ X) [∀ s, IsOpenImmersion (i s)]
    (J : ∀ s, Ideal (R s)) (hJ : ∀ s, I.comap (i s) = specIdealSheaf (J s)) (a : ∀ s, J s)
    (j : ∀ s, Spec (.of (affineBlowUpAlgebra (J s) (a s : R s))) ⟶ B) [∀ s, IsOpenImmersion (j s)]
    (hj : ∀ s, j s ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap (R s) (affineBlowUpAlgebra (J s) (a s : R s)))) ≫ i s)
    (hcov : ∀ b : B, ∃ s, b ∈ Set.range (j s)) : IsBlowUp I π := by
  have hB := Scheme.IdealSheafData.blowUp.isBlowUp I
  have hex (s : S) : ∃ k : Spec (.of (affineBlowUpAlgebra (J s) (a s : R s))) ⟶ I.blowUp,
      IsOpenImmersion k ∧ k ≫ I.blowUpπ = j s ≫ π := by
    have h1 : IsBlowUp (I.comap (i s)) (affineBlowUp.π (J s)) := by
      rw [hJ s]
      exact affineBlowUp.isBlowUp (J s)
    obtain ⟨φ, hφ⟩ := hB.exists_isPullback_of_flat (i s) h1
    have h2 : IsOpenImmersion φ := MorphismProperty.of_isPullback hφ.flip inferInstance
    refine ⟨affineBlowUp.chart (J s) (a s) ≫ φ, inferInstance, ?_⟩
    rw [Category.assoc, hφ.w, ← Category.assoc, affineBlowUp.chart_π, hj s]
  choose k hk hkπ using hex
  have hadj (s : S) : (I.comap (j s ≫ π)).IsInvertible := by
    rw [← hkπ s, Scheme.IdealSheafData.comap_comp]
    exact hB.admissible.comap_of_isOpenImmersion _
  have hadm : (I.comap π).IsInvertible :=
    Scheme.IdealSheafData.IsInvertible.of_forall_comap_isOpenImmersion _ j hcov fun s => by
      rw [← Scheme.IdealSheafData.comap_comp]
      exact hadj s
  obtain ⟨q, hq⟩ : ∃ q : B ⟶ I.blowUp, q ≫ I.blowUpπ = π := hB.exists_lift π hadm
  have hjq (s : S) : j s ≫ q = k s :=
    hB.hom_ext (j s ≫ π) (hadj s) _ _ (by rw [Category.assoc, hq]) (hkπ s)
  have : ∀ s, IsOpenImmersion (j s ≫ q) := fun s => by
    rw [hjq s]
    exact hk s
  have hproj := Scheme.IdealSheafData.isProjective_blowUpπ I
  have hprop : IsProper I.blowUpπ := IsGrothendieckProjective.isProper _
  have hqp : IsProper (q ≫ I.blowUpπ) := by rw [hq]; infer_instance
  have hq1 : IsProper q := IsProper.of_comp q I.blowUpπ
  have hsurj : Function.Surjective q := by
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    obtain ⟨s, z, -⟩ := hcov b
    have hirr : IrreducibleSpace I.blowUp :=
      (hironakaIntegralSchemeBlowUpEmptyOrIrreducible X I).resolve_left fun h => h.elim (q b)
    have hd : Dense (Set.range (j s ≫ q)) :=
      (j s ≫ q).isOpenEmbedding.isOpen_range.dense ⟨_, z, rfl⟩
    have hsub : Set.range (j s ≫ q) ⊆ Set.range q := by
      rintro _ ⟨y, rfl⟩
      exact ⟨j s y, (Scheme.Hom.comp_apply _ _ _).symm⟩
    exact Set.range_eq_univ.1
      ((q.isClosedMap.isClosed_range.closure_eq.symm.trans (hd.mono hsub).closure_eq))
  have hiso : IsIso q := isIso_of_charts q hsurj j hcov
  exact hB.of_isIso_comp hq

end HodgeAtoms
