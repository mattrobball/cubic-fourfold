module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.singular_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_unramified
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
local notation "Ground" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- On any simultaneous étale chart of the smoothing ambient with affine
base, the inverse image of the given node ideal is the relative singular ideal. -/
theorem bigJFixed_smoothing_ideal {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π) {R : Type} [CommRing R] {T : Scheme.{0}}
    [T.Over (Spec (.of R))] (hn : AtWorstNodalOfRelativeDimensionOne (T ↘ Spec (.of R)))
    (g : T ⟶ A.chart.curve) (b : Spec (.of R) ⟶ A.chart.base) [Etale g] [Etale b]
    (he : g ≫ A.chart.family = (T ↘ Spec (.of R)) ≫ b) :
    letI := hn.syntomic
    A.inclusion.ker.comap g = T.singularLocus R := by
  have := hn.syntomic
  have : PrestableFamily A.chart.family := A.chart.prestable
  have : AlgebraicGeometry.IsClosedImmersion A.inclusion := A.closed
  let q := T ↘ Spec (.of R)
  have cov (x : T) : ∃ (W : A.chart.base.affineOpens) (U : (Spec (.of R)).affineOpens),
      U.val ≤ b ⁻¹ᵁ W.val ∧ q x ∈ U.val := by
    obtain ⟨_,⟨W,hW,rfl⟩,hx,_⟩ := A.chart.base.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (b (q x))) isOpen_univ
    obtain ⟨_,⟨U,hU,rfl⟩,hu,hle⟩ := (Spec (.of R)).isBasis_affineOpens.exists_subset_of_mem_open
      (show q x ∈ b ⁻¹ᵁ W from hx) (b ⁻¹ᵁ W).isOpen
    exact ⟨⟨W,hW⟩,⟨U,hU⟩,hle,hu⟩
  choose W U hle hx using cov
  refine Scheme.IdealSheafData.ext_of_comap_iSup_opensRange_eq_top
    (fun x => (q ⁻¹ᵁ (U x).val).ι) ?_ (fun x => ?_)
  · apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,⟨⟨x,hx x⟩,rfl⟩⟩
  let V := q ⁻¹ᵁ (U x).val
  let Y := A.chart.family ⁻¹ᵁ (W x).val
  let f := (A.chart.family ∣_ (W x).val) ≫ (W x).property.isoSpec.hom
  let r := (q ∣_ (U x).val) ≫ (U x).property.isoSpec.hom
  let : V.toScheme.Over (Spec (.of Γ(Spec (.of R), U x))) := OverClass.ofHom r
  let : Y.toScheme.Over (Spec (.of Γ(A.chart.base, W x))) := OverClass.ofHom f
  have hV : V ≤ g ⁻¹ᵁ Y := by
    intro z hz
    change (g ≫ A.chart.family) z ∈ (W x).val
    rw [he]
    exact hle x hz
  let u := g.resLE Y V hV
  let a := b.resLE (W x).val (U x).val (hle x)
  let v := (U x).property.isoSpec.inv ≫ a ≫ (W x).property.isoSpec.hom
  have : Etale u := by
    have : Etale (u ≫ Y.ι) := by rw [Scheme.Hom.resLE_comp_ι]; infer_instance
    exact Etale.of_comp u Y.ι
  have : Etale a := by
    have : Etale (a ≫ (W x).val.ι) := by rw [Scheme.Hom.resLE_comp_ι]; infer_instance
    exact Etale.of_comp a (W x).val.ι
  have : Etale v := by unfold v; infer_instance
  have hY : AtWorstNodalOfRelativeDimensionOne f :=
    (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
      (W x).property.isoSpec.hom).mpr
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := A.chart.family ∣_ (W x).val))
  have hr : AtWorstNodalOfRelativeDimensionOne r :=
    (MorphismProperty.cancel_right_of_respectsIso @AtWorstNodalOfRelativeDimensionOne _
      (U x).property.isoSpec.hom).mpr (MorphismProperty.of_isPullback
        (isPullback_morphismRestrict q (U x).val).flip hn)
  have eq : u ≫ f = r ≫ v := by
    simp only [f,r,v,Category.assoc,Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono (W x).val.ι).mp
    rw [Category.assoc, Category.assoc, morphismRestrict_ι, b.resLE_comp_ι,
      ← Category.assoc, g.resLE_comp_ι hV, Category.assoc, he,
      ← Category.assoc (q ∣_ (U x).val) _ b, morphismRestrict_ι]
    rfl
  have e := bigJFixed_singular_etale (X := V.toScheme) (Y := Y.toScheme) (S := Γ(Spec (.of R), U x)) (R := Γ(A.chart.base, W x)) hr hY u v eq
  have e' := bigJFixed_singular_etale (X := V.toScheme) (Y := T) (S := Γ(Spec (.of R), U x)) (R := R) hr hn V.ι ((U x).property.isoSpec.inv ≫ (U x).val.ι)
    (by change V.ι ≫ q = r ≫ _; simp [r,V])
  have hi := gwSmoothingAmbient_chart_inclusion_ker_eq_singularLocus A (W x)
  dsimp only at hi
  rw [A.inclusion.ker_eq_comap_of_isPullback_of_flat (isPullback_morphismRestrict A.inclusion (A.chart.family ⁻¹ᵁ (W x).val)).flip] at hi
  rw [← e',e,← hi,← Scheme.IdealSheafData.comap_comp,← Scheme.IdealSheafData.comap_comp]
  exact congrArg _ (g.resLE_comp_ι hV).symm

end HodgeAtoms.Stack
