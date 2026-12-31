module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_transport
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Etale
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange

public section
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open Stacks.AlgebraicGeometry.Scheme.Hom (relativeDifferentials universalRelativeDerivation
  relativeDifferentialsMap isIso_relativeDifferentialsMap_of_etale
  isIso_relativeDifferentialsMap_of_isPullback)
namespace HodgeAtoms.Stack

theorem newMarkingLine_chart_comparison {K : Type} [Field K] {T D X : Scheme.{0}}
    (ρ : D ⟶ Spec (.of K)) (ν : X ⟶ D) (π : T ⟶ X) (φ : T ⟶ D) (σ : X ⟶ T)
    (hs : σ ≫ π = 𝟙 _) (hσ : σ ≫ φ = ν)
    (B : X.Opens) [IsOpenImmersion (B.ι ≫ ν)]
    (hp : IsPullback (Limits.pullback.fst π B.ι ≫ φ) (Limits.pullback.snd π B.ι)
      ρ (B.ι ≫ ν ≫ ρ)) [X.Over (Spec (.of K))] (ha : ν ≫ ρ = X ↘ Spec (.of K))
    (M Ω : X.Modules) (e : (pullback σ).obj (gwCotangentΩ π) ≅ M)
    (f : X.relativeDifferentials K ≅ Ω) :
    ∃ c : (pullback B.ι).obj M ≅ (pullback B.ι).obj Ω,
      ∀ (U : D.Opens) (x : Γ(D, U)) (L : T.Opens) (hL : L ≤ φ ⁻¹ᵁ U)
        (A : X.Opens) (hAL : A ≤ σ ⁻¹ᵁ L) (hAU : A ≤ ν ⁻¹ᵁ U),
        c.hom.app _ (B.ι.pullbackSections M A (e.hom.app A
          (σ.pullbackSectionsLE (gwCotangentΩ π) L A hAL
            ((gwUniversalDerivation π).d (φ.appLE U L hL x))))) =
          B.ι.pullbackSections Ω A (f.hom.app A ((X.universalDerivation K).d
            (ν.appLE U A hAU x))) := by
  let i := B.ι
  let j := Limits.pullback.fst π i
  let q := Limits.pullback.snd π i
  let a := ν ≫ ρ
  let τ := Limits.pullback.lift (i ≫ σ) (𝟙 _) (show (i ≫ σ) ≫ π = 𝟙 _ ≫ i by
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have hτ : τ ≫ j = i ≫ σ := Limits.pullback.lift_fst _ _ _
  let dT : relativeDifferentials π ≅ gwCotangentΩ π :=
    ⟨ofRelativeDifferentials π, gwToRelativeDifferentials π,
     ofRelativeDifferentials_comp_gwToRelativeDifferentials π,
     gwToRelativeDifferentials_comp_ofRelativeDifferentials π⟩
  obtain ⟨d, hd⟩ := newMarkingLine_change_chart π ρ φ j q i (i ≫ a)
    Limits.pullback.condition hp.w
    (isIso_relativeDifferentialsMap_of_isPullback j q π i (IsPullback.of_hasPullback _ _))
    (isIso_relativeDifferentialsMap_of_isPullback _ _ _ _ hp) _ dT
  obtain ⟨c, hc⟩ := newMarkingLine_section_iso ρ φ j i σ τ ν hτ hσ _ M e d
  obtain ⟨dX, hdX⟩ := newMarkingLine_base_differentials X a ha
  have hi : i ≫ a = (i ≫ a) ≫ 𝟙 _ := (Category.comp_id _).symm
  have hn : (i ≫ ν) ≫ ρ = (i ≫ a) ≫ 𝟙 _ :=
    (Category.assoc _ _ _).trans hi
  have : IsOpenImmersion (i ≫ ν) := inferInstanceAs (IsOpenImmersion (B.ι ≫ ν))
  obtain ⟨b, hb⟩ := newMarkingLine_change_chart a ρ ν i (i ≫ a) (𝟙 _) (𝟙 _) hi hn
    (isIso_relativeDifferentialsMap_of_etale i _ _ _ hi)
    (isIso_relativeDifferentialsMap_of_etale (i ≫ ν) _ _ _ hn) Ω (dX ≪≫ f)
  refine ⟨c.symm ≪≫ b, ?_⟩
  intro U x L hL A hAL hAU
  let s := (gwUniversalDerivation π).d (φ.appLE U L hL x)
  have hds : dT.hom.app L ((universalRelativeDerivation π).d (φ.appLE U L hL x)) = s :=
    PresheafOfModulesOfCommRing.Derivation.congr_d
      (universalRelativeDerivation_postcomp_ofRelativeDifferentials π) _
  have hcs := hc U x L hL A hAL hAU s (by
    intro V hV hU
    exact (hd U x L hL V hV hU).trans (congrArg (j.pullbackSectionsLE _ L V hV) hds))
  let W := i ⁻¹ᵁ A
  let m := (i ≫ ν).pullbackSectionsLE (relativeDifferentials ρ) U W (Set.preimage_mono hAU)
    ((universalRelativeDerivation ρ).d x)
  have hbc : (c.symm ≪≫ b).hom.app W (c.hom.app W m) = b.hom.app W m :=
    congrArg (fun z : (pullback (i ≫ ν)).obj (relativeDifferentials ρ) ⟶
      (pullback i).obj Ω => z.app W m) (c.hom_inv_id_assoc b.hom)
  refine (congrArg ((c.symm ≪≫ b).hom.app W) hcs.symm).trans (hbc.trans ?_)
  refine (hb U x A hAU W le_rfl (Set.preimage_mono hAU)).trans ?_
  rw [Scheme.Hom.pullbackSectionsLE_self]
  exact congrArg (fun y => i.pullbackSections Ω A (f.hom.app A y)) (hdX A (ν.appLE U A hAU x))

end HodgeAtoms.Stack
