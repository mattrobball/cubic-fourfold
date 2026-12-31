module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_parameter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import StacksFrontier.AlgebraicGeometry.AffineDifferentials.Basic
import StacksFrontier.AlgebraicGeometry.Pullback.OpenImmersionPushforwardStalk
import StacksFrontier.AlgebraicGeometry.Pushout.FlatSectionsDescent
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
namespace HodgeAtoms.Stack

/-- A single local contraction factor yields compatible frames at the section. -/
theorem newMarkingLine_special_frame {X D T : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    [IsIntegral X] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℂ))]
    (π : T ⟶ X) (σ : X ⟶ T) (hs : σ ≫ π = 𝟙 X)
    (φ : T ⟶ D) (ν : X ⟶ D) (hσ : σ ≫ φ = ν)
    (M Ω : InvertibleSheaf X)
    (e : (Scheme.Modules.pullback σ).obj (gwCotangentΩ π) ≅ M.obj)
    (f : X.relativeDifferentials ℂ ≅ Ω.obj)
    (p : X) (hp : IsClosed ({p} : Set X)) [IsDiscreteValuationRing (X.presheaf.stalk p)]
    (U : D.Opens) (x : Γ(D, U)) (V : X.Opens) (hpV : p ∈ V) (hVU : V ≤ ν ⁻¹ᵁ U)
    (L : T.Opens) (hzL : σ p ∈ L) (hLU : L ≤ φ ⁻¹ᵁ U) (hLV : L ≤ π ⁻¹ᵁ V)
    (h : Γ(T, L)) (hb : Irreducible (X.presheaf.germ V p hpV (ν.appLE U V hVU x)))
    (hfac : φ.appLE U L hLU x = π.appLE V L hLV (ν.appLE U V hVU x) * h)
    (hd : letI := (π.stalkMap (σ p)).hom.toAlgebra
          ∀ s : T.presheaf.stalk (σ p), ∃ c : T.presheaf.stalk (σ p),
            KaehlerDifferential.D (X.presheaf.stalk (π (σ p))) _ s =
            c • KaehlerDifferential.D (X.presheaf.stalk (π (σ p))) _
              (T.presheaf.germ L (σ p) hzL h)) :
    ∃ (A : X.Opens) (hpA : p ∈ A) (hAL : A ≤ σ ⁻¹ᵁ L) (hAU : A ≤ ν ⁻¹ᵁ U)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over A) PUnit ≅ M.obj.over A)
      (tΩ : SheafOfModules.free (R := X.ringCatSheaf.over A) PUnit ≅ Ω.obj.over A),
      Irreducible (X.presheaf.germ A p hpA (ν.appLE U A hAU x)) ∧
      e.hom.app A (σ.pullbackSectionsLE (gwCotangentΩ π) L A hAL
        ((gwUniversalDerivation π).d (φ.appLE U L hLU x))) =
        ν.appLE U A hAU x • trivializationGenerator M.obj t ∧
      f.hom.app A ((X.universalDerivation ℂ).d (ν.appLE U A hAU x)) =
        trivializationGenerator Ω.obj tΩ := by
  have : SheafOfModules.isInvertible X M.obj := M.2
  have : SheafOfModules.isInvertible X Ω.obj := Ω.2
  have : SheafOfModules.isInvertible X (X.relativeDifferentials ℂ) :=
    isInvertible_relativeDifferentials ℂ
  let b := ν.appLE U V hVU x
  let dh := (gwUniversalDerivation π).d h
  let m := e.hom.app _ (σ.pullbackSections (gwCotangentΩ π) L dh)
  let w := f.hom.app V ((X.universalDerivation ℂ).d b)
  have hm : p ∈ M.obj.nonvanishingLocus m :=
    newMarkingLine_pullback_generator σ (gwCotangentΩ π) p L hzL dh
      (newMarkingLine_span_dh π (σ p) L hzL h hd) M e
  have hw : p ∈ Ω.obj.nonvanishingLocus w := by
    unfold w
    rw [nonvanishingLocus_hom_app f ((X.universalDerivation ℂ).d b)]
    exact newMarkingLine_db_nonvanishing p hp V hpV b hb
  let A := M.obj.nonvanishingLocus m ⊓ Ω.obj.nonvanishingLocus w
  have hpA : p ∈ A := ⟨hm, hw⟩
  have hAL : A ≤ σ ⁻¹ᵁ L := inf_le_left.trans (nonvanishingLocus_le m)
  have hAV : A ≤ V := inf_le_right.trans (nonvanishingLocus_le w)
  let i : A ⟶ V := homOfLE hAV
  let j : A ⟶ σ ⁻¹ᵁ L := homOfLE hAL
  obtain ⟨t, ht⟩ := exists_trivialization_generator_eq M.obj
    (M.obj.presheaf.map j.op m) (by rw [nonvanishingLocus_map]; exact le_inf le_rfl inf_le_left)
  obtain ⟨tΩ, htΩ⟩ := exists_trivialization_generator_eq Ω.obj
    (Ω.obj.presheaf.map i.op w) (by rw [nonvanishingLocus_map]; exact le_inf le_rfl inf_le_right)
  have hr : X.presheaf.map i.op b = ν.appLE U A (hAV.trans hVU) x := by
    unfold b
    rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map]
  refine ⟨A, hpA, hAL, hAV.trans hVU, t, tΩ, ?_, ?_, ?_⟩
  · rw [← hr, TopCat.Presheaf.germ_res_apply]
    exact hb
  · have hzero : (gwUniversalDerivation π).d (π.appLE V L hLV b) = 0 :=
      Stacks.AlgebraicGeometry.AffineDifferentials.d_appLE_eq_zero π _ _ V L hLV b
    have hdiff : (gwUniversalDerivation π).d (φ.appLE U L hLU x) =
        π.appLE V L hLV b • dh := by
      rw [hfac, PresheafOfModulesOfCommRing.Derivation.d_mul, hzero, smul_zero, add_zero]
    have hcomp : σ.appLE L A hAL (π.appLE V L hLV b) = X.presheaf.map i.op b := by
      rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE,
        Stacks.AlgebraicGeometry.Scheme.Hom.appLE_congr_hom hs V A _ hAV]
      exact congrArg (fun q : Γ(X, V) ⟶ Γ(X, A) => q b) (Stacks.AlgebraicGeometry.appLE_id hAV hAV)
    have hmul : σ.pullbackSectionsLE (gwCotangentΩ π) L A hAL (π.appLE V L hLV b • dh) =
        σ.appLE L A hAL (π.appLE V L hLV b) • σ.pullbackSectionsLE (gwCotangentΩ π) L A hAL dh :=
      map_smulₛₗ (σ.pullbackSectionsLE (gwCotangentΩ π) L A hAL) (π.appLE V L hLV b) dh
    rw [hdiff, hmul, Hom.app_smul, ht, ← hr]
    have hn : e.hom.app A (σ.pullbackSectionsLE (gwCotangentΩ π) L A hAL dh) =
        M.obj.presheaf.map j.op m := by
      exact (congrArg (e.hom.app A) (σ.pullbackSectionsLE_apply (gwCotangentΩ π) L A hAL dh)).trans
        (PresheafOfModules.naturality_apply e.hom.val j.op (σ.pullbackSections (gwCotangentΩ π) L dh))
    rw [hn]
    exact congrArg (· • M.obj.presheaf.map j.op m) hcomp
  · rw [← hr, htΩ, (X.universalDerivation ℂ).d_map i.op b]
    exact PresheafOfModules.naturality_apply f.hom.val i.op _

end HodgeAtoms.Stack
