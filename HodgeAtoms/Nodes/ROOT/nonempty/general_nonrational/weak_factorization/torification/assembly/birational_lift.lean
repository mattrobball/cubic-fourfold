module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.partial_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.assembly.side_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.end_ideal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_birational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_side.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_birational_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge

/-!
# The toroidal birational map between two canonical toroidal lifts
-/

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Let `i : X₁ ⇢ X₂` be a birational map of complete complex varieties which is compatible with
morphisms `s₁` and `s₂` to `Q`, let `J` be an ideal on `Q`, and let `Z₁` and `Z₂` be canonical
toroidal lifts of `X₁` and `X₂` for `J` that are toroidal over one variety `Q'`, where `Q' ⟶ Q` is
an isomorphism outside the support of `J`. Then `i` lifts to a toroidal birational map from `Z₁` to
`Z₂`. -/
theorem exists_toroidal_birational_lift {X₁ X₂ Q : Scheme} [X₁.Over 𝐒] [X₂.Over 𝐒] [IsIntegral X₁]
    [IsIntegral X₂] [IsProper (X₁ ↘ 𝐒)] [IsProper (X₂ ↘ 𝐒)] (J : Q.IdealSheafData) (Q' : Over 𝐒)
    [IsIntegral Q'.left] [IsSeparated Q'.hom] [LocallyOfFiniteType Q'.hom] [QuasiCompact Q'.hom]
    (rQ : Q'.left ⟶ Q) (UQ : Q'.left.Opens)
    (hrQ : ∀ O : Q.Opens, (∀ x ∈ O, x ∉ J.support) → IsIso (rQ ∣_ O)) (s₁ : X₁ ⟶ Q) (s₂ : X₂ ⟶ Q)
    (i : X₁.PartialIso X₂) (hi : i.IsOver (X₁ ↘ 𝐒) (X₂ ↘ 𝐒)) (his : i.IsOver s₁ s₂)
    {W₁ Y₁ Z₁ : Over 𝐒} [IsIntegral W₁.left] [IsSeparated W₁.hom] [LocallyOfFiniteType W₁.hom]
    [QuasiCompact W₁.hom] [IsIntegral Z₁.left] [IsSeparated Z₁.hom] [LocallyOfFiniteType Z₁.hom]
    [QuasiCompact Z₁.hom] {f₁ : W₁.left ⟶ X₁} {U₁ : W₁.left.Opens} {rho₁ : Y₁ ⟶ Over.mk (X₁ ↘ 𝐒)}
    {r₁ : Z₁ ⟶ Y₁} {h₁ : Z₁ ⟶ W₁}
    (H₁ : IsCanonicalToroidalLiftSide (W := Over.mk (X₁ ↘ 𝐒))
      (fun X => (Hironaka.Resolution.BRFunctor ℂ).seq X.obj.left) s₁ J f₁ U₁ rho₁ r₁ h₁)
    {g₁ : Z₁ ⟶ Q'} (ht₁ : IsToroidalMorphism (h₁.left ⁻¹ᵁ U₁) UQ g₁)
    (hg₁ : g₁.left ≫ rQ = (r₁.left ≫ rho₁.left) ≫ s₁) {x₁ : X₁} (hx₁ : x₁ ∉ (J.comap s₁).support)
    {W₂ Y₂ Z₂ : Over 𝐒} [IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom]
    [QuasiCompact W₂.hom] [IsIntegral Z₂.left] [IsSeparated Z₂.hom] [LocallyOfFiniteType Z₂.hom]
    [QuasiCompact Z₂.hom] {f₂ : W₂.left ⟶ X₂} {U₂ : W₂.left.Opens} {rho₂ : Y₂ ⟶ Over.mk (X₂ ↘ 𝐒)}
    {r₂ : Z₂ ⟶ Y₂} {h₂ : Z₂ ⟶ W₂}
    (H₂ : IsCanonicalToroidalLiftSide (W := Over.mk (X₂ ↘ 𝐒))
      (fun X => (Hironaka.Resolution.BRFunctor ℂ).seq X.obj.left) s₂ J f₂ U₂ rho₂ r₂ h₂)
    {g₂ : Z₂ ⟶ Q'} (ht₂ : IsToroidalMorphism (h₂.left ⁻¹ᵁ U₂) UQ g₂)
    (hg₂ : g₂.left ≫ rQ = (r₂.left ≫ rho₂.left) ≫ s₂) {x₂ : X₂}
    (hx₂ : x₂ ∉ (J.comap s₂).support) :
    ∃ j : Z₁.left.PartialIso Z₂.left, j.IsOver Z₁.hom Z₂.hom ∧
      IsToroidalBirationalMap (h₁.left ⁻¹ᵁ U₁) (h₂.left ⁻¹ᵁ U₂) j.toRationalMap ∧
      ∀ (t₁ : Z₁.left ⟶ X₁) (t₂ : Z₂.left ⟶ X₂), t₁ = r₁.left ≫ rho₁.left →
        t₂ = r₂.left ≫ rho₂.left → ∀ [t₁.toRationalMap.IsDominant],
          j.toRationalMap.comp t₂.toRationalMap = t₁.toRationalMap.comp i.toRationalMap := by
  obtain ⟨-, -, -, -, -, -, -, -, -, O₁, hO₁, hiso₁⟩ :=
    H₁.exists_sequence hx₁ ⊥ fun z hz => hz.elim
  obtain ⟨-, -, -, -, -, -, -, -, -, O₂, hO₂, hiso₂⟩ :=
    H₂.exists_sequence hx₂ ⊥ fun z hz => hz.elim
  obtain ⟨-, -, -, -, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, emb₁, -, prop₁, -⟩ :=
    (isCanonicalToroidalLiftSide_iff _ s₁ J f₁ U₁ rho₁ r₁ h₁).1 H₁
  obtain ⟨-, -, -, -, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, emb₂, -, prop₂, -⟩ :=
    (isCanonicalToroidalLiftSide_iff _ s₂ J f₂ U₂ rho₂ r₂ h₂).1 H₂
  have hZ₁ : (r₁.left ≫ rho₁.left) ≫ (X₁ ↘ 𝐒) = Z₁.hom :=
    (Category.assoc _ _ _).trans ((congrArg (r₁.left ≫ ·) (Over.w rho₁)).trans (Over.w r₁))
  have hZ₂ : (r₂.left ≫ rho₂.left) ≫ (X₂ ↘ 𝐒) = Z₂.hom :=
    (Category.assoc _ _ _).trans ((congrArg (r₂.left ≫ ·) (Over.w rho₂)).trans (Over.w r₂))
  let a₁ : Z₁.left ⟶ X₁ := r₁.left ≫ rho₁.left
  let a₂ : Z₂.left ⟶ X₂ := r₂.left ≫ rho₂.left
  obtain ⟨j, hj, hjr⟩ := exists_partialIso_lift a₁ a₂ O₁ hO₁ hiso₁ O₂ hO₂ hiso₂ i
  have hjS : j.IsOver Z₁.hom Z₂.hom := by
    have h := hj _ _ hi
    rwa [show a₁ ≫ (X₁ ↘ 𝐒) = Z₁.hom from hZ₁, show a₂ ≫ (X₂ ↘ 𝐒) = Z₂.hom from hZ₂] at h
  have hjQ : j.iso.hom ≫ j.target.ι ≫ a₂ ≫ s₂ = j.source.ι ≫ a₁ ≫ s₁ := hj s₁ s₂ his
  -- a point of the source of `j` whose image in `Q` lies outside the support of `J`
  obtain ⟨z, hz, hzJ⟩ : ∃ z ∈ j.source, s₁ (a₁ z) ∉ J.support := by
    let N : X₁.Opens := (J.comap s₁).support.compl
    obtain ⟨y, hyO, hyN⟩ := nonempty_preirreducible_inter O₁.isOpen N.isOpen hO₁ ⟨x₁, hx₁⟩
    let w := (inv (a₁ ∣_ O₁)) ⟨y, hyO⟩
    have hw : a₁ w.1 = y := by
      have h1 : (a₁ ∣_ O₁) w = ⟨y, hyO⟩ :=
        congrArg (fun k : O₁.toScheme ⟶ O₁.toScheme => k ⟨y, hyO⟩) (IsIso.inv_hom_id (a₁ ∣_ O₁))
      have h2 : a₁ w.1 = ((a₁ ∣_ O₁) w).1 :=
        (congrArg (fun k : (a₁ ⁻¹ᵁ O₁).toScheme ⟶ X₁ => k w) (morphismRestrict_ι a₁ O₁)).symm
      rw [h2, h1]
    obtain ⟨z, hzN, hz⟩ := j.dense_source.inter_open_nonempty _ (a₁ ⁻¹ᵁ N).isOpen
      ⟨w.1, show a₁ w.1 ∈ N from hw.symm ▸ hyN⟩
    exact ⟨z, hz, fun h => hzN ((mem_support_comap s₁ J (a₁ z)).mpr h)⟩
  have hne : Nonempty j.source.toScheme := ⟨⟨z, hz⟩⟩
  have hint : IsIntegral j.source.toScheme := isIntegral_of_isOpenImmersion j.source.ι
  have hiso : IsIso (rQ ∣_ J.support.compl) := hrQ _ fun x hx => hx
  have hsep : Q'.left.IsSeparated := by
    have h1 : IsSeparated (Q'.hom ≫ Limits.terminal.from 𝐒) := inferInstance
    exact ⟨by rwa [Subsingleton.elim (Limits.terminal.from Q'.left)
      (Q'.hom ≫ Limits.terminal.from 𝐒)]⟩
  have key : j.source.ι ≫ g₁.left = j.iso.hom ≫ j.target.ι ≫ g₂.left := by
    refine eq_of_comp_eq_of_exists_mem _ _ rQ J.support.compl ?_ ⟨⟨z, hz⟩, ?_⟩
    · rw [Category.assoc, Category.assoc, Category.assoc, hg₁, hg₂]
      exact hjQ.symm
    · have h1 : rQ (g₁.left z) = s₁ (a₁ z) := congrArg (fun k : Z₁.left ⟶ Q => k z) hg₁
      change rQ (g₁.left z) ∉ J.support
      rw [h1]
      exact hzJ
  have tight := isTightlyToroidalBirationalMap_of_target ht₁ ht₂ j hjS key.symm
  exact ⟨j, hjS, tightlyToroidalCompleteBridge _ _ emb₁ emb₂ (prop₁ ‹_›).2 (prop₂ ‹_›).2 _ tight, by
    rintro t₁ t₂ rfl rfl
    exact hjr⟩

end HodgeAtoms
