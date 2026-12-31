module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.blowup_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.center_chart
import Hironaka.Scheme.BlowUp.FlatBaseChange
import Hironaka.Scheme.BlowUp.Glue.Global

/-!
# Recognizing a blow-up locally on the base
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Let `π : B ⟶ X` be a morphism and `I` an ideal sheaf on `X`. If `X` is covered by open subsets
`V` with flat morphisms `b : V ⟶ T` along which `I` restricted to `V` is the pullback of an ideal
sheaf `J` and `π` is the pullback of the blow-up of `T` along `J`, then `π` is the blow-up of `X`
along `I`. -/
theorem isBlowUp_of_isPullback {X B : Scheme.{0}} (I : X.IdealSheafData) (π : B ⟶ X) {S : Type*}
    (V : S → X.Opens) (hV : ∀ x : X, ∃ s, x ∈ V s) {T Z : S → Scheme.{0}}
    (J : ∀ s, (T s).IdealSheafData) (p : ∀ s, Z s ⟶ T s) (hp : ∀ s, IsBlowUp (J s) (p s))
    (b : ∀ s, (V s).toScheme ⟶ T s) [∀ s, Flat (b s)]
    (hI : ∀ s, (J s).comap (b s) = I.comap (V s).ι) (q : ∀ s, (π ⁻¹ᵁ V s).toScheme ⟶ Z s)
    (h : ∀ s, IsPullback (π ∣_ V s) (q s) (b s) (p s)) : IsBlowUp I π := by
  have hB := Scheme.IdealSheafData.blowUp.isBlowUp I
  have hadj (s : S) : (I.comap ((π ⁻¹ᵁ V s).ι ≫ π)).IsInvertible := by
    have : Flat (q s) := MorphismProperty.of_isPullback (h s) inferInstance
    rw [← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp, ← hI s,
      ← Scheme.IdealSheafData.comap_comp, (h s).w, Scheme.IdealSheafData.comap_comp]
    exact (hp s).admissible.comap_of_flat (q s)
  have hadm : (I.comap π).IsInvertible :=
    Scheme.IdealSheafData.IsInvertible.of_forall_comap_isOpenImmersion _ (fun s => (π ⁻¹ᵁ V s).ι)
      (fun x => by
        obtain ⟨s, hs⟩ := hV (π x)
        exact ⟨s, ⟨x, hs⟩, rfl⟩) fun s => by
      rw [← Scheme.IdealSheafData.comap_comp]
      exact hadj s
  obtain ⟨g, hg⟩ : ∃ g : B ⟶ I.blowUp, g ≫ I.blowUpπ = π := hB.exists_lift π hadm
  have hsup : ⨆ s, I.blowUpπ ⁻¹ᵁ V s = ⊤ := by
    refine top_unique fun t _ => ?_
    obtain ⟨s, hs⟩ := hV (I.blowUpπ t)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨s, hs⟩
  have hiso : IsIso g := by
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
      (P := MorphismProperty.isomorphisms Scheme.{0}) _ hsup).2 fun s => ?_
    obtain ⟨q', hq'⟩ := exists_isPullback_blowUp_restrict I (V s) (b s) (hI s) (hp s)
    let e := (h s).isoIsPullback _ _ hq'
    have he : e.hom ≫ (I.blowUpπ ∣_ V s) = π ∣_ V s := (h s).isoIsPullback_hom_fst _ _ hq'
    have hle : π ⁻¹ᵁ V s ≤ g ⁻¹ᵁ (I.blowUpπ ⁻¹ᵁ V s) := fun x hx => by
      show I.blowUpπ (g x) ∈ V s
      rw [← Scheme.Hom.comp_apply, hg]
      exact hx
    have hge : g ⁻¹ᵁ (I.blowUpπ ⁻¹ᵁ V s) ≤ π ⁻¹ᵁ V s := fun x hx => by
      show π x ∈ V s
      rw [← hg, Scheme.Hom.comp_apply]
      exact hx
    have h1 : e.hom ≫ (I.blowUpπ ⁻¹ᵁ V s).ι = (π ⁻¹ᵁ V s).ι ≫ g := by
      refine hB.hom_ext _ (hadj s) _ _ ?_ ?_
      · rw [Category.assoc, ← morphismRestrict_ι, ← Category.assoc, he, morphismRestrict_ι]
      · rw [Category.assoc, hg]
    have h2 : B.homOfLE hle ≫ (g ∣_ (I.blowUpπ ⁻¹ᵁ V s)) = e.hom := by
      rw [← cancel_mono (I.blowUpπ ⁻¹ᵁ V s).ι, Category.assoc, morphismRestrict_ι,
        Scheme.homOfLE_ι_assoc, h1]
    have h3 : IsIso (B.homOfLE hle) := by
      refine ⟨B.homOfLE hge, ?_, ?_⟩
      · rw [← cancel_mono (π ⁻¹ᵁ V s).ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι,
          Category.id_comp]
      · rw [← cancel_mono (g ⁻¹ᵁ (I.blowUpπ ⁻¹ᵁ V s)).ι, Category.assoc, Scheme.homOfLE_ι,
          Scheme.homOfLE_ι, Category.id_comp]
    have h4 : IsIso (B.homOfLE hle ≫ (g ∣_ (I.blowUpπ ⁻¹ᵁ V s))) := by
      rw [h2]
      infer_instance
    exact IsIso.of_isIso_comp_left (B.homOfLE hle) (g ∣_ (I.blowUpπ ⁻¹ᵁ V s))
  exact hB.of_isIso_comp hg

end HodgeAtoms
