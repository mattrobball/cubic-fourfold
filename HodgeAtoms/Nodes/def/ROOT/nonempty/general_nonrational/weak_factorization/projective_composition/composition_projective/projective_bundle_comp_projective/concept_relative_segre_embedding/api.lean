module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.affine_segre
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_map
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.relative_segre

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Opposite SymmetricAlgebra
open scoped TensorProduct DirectSum

namespace HodgeAtoms

private theorem comp_square {C : Type*} [Category C] {Z P Q R X Y : C} (a : Z ⟶ P) (e : P ⟶ Q)
    (i : Q ⟶ X) (f : X ⟶ Y) (q : Q ⟶ R) (c : R ⟶ Y) (p : P ⟶ R) (hi : i ≫ f = q ≫ c)
    (he : e ≫ q = p) : ((a ≫ e) ≫ i) ≫ f = (a ≫ p) ≫ c := by
  subst he
  simp only [Category.assoc, hi]

private theorem comp_iso_cancel {C : Type*} [Category C] {Z P Q X Y : C} (a : Z ⟶ P) (e : P ≅ Q)
    (i : Q ⟶ X) (s : X ⟶ Y) (r : P ⟶ Y) (h : i ≫ s = e.inv ≫ r) :
    ((a ≫ e.hom) ≫ i) ≫ s = a ≫ r := by
  simp only [Category.assoc, h, Iso.hom_inv_id_assoc]

/-- **The relative Segre embedding on an affine piece of the base.** Let `U` be an affine open of
`S`, and let `z` be a map to `P(F) ×_S P(G)` whose two coordinates factor, through `a`, over the
pieces `P(Γ(F, U))` and `P(Γ(G, U))`. Then `z` followed by the relative Segre embedding is `a`
followed by the affine Segre map, the identification `Γ(F, U) ⊗ Γ(G, U) ≃ Γ(F ⊗ G, U)` and the
inclusion of the piece `P(Γ(F ⊗ G, U))`. -/
theorem comp_relativeSegreEmbedding_eq (S : Scheme.{u}) (F G : S.Modules)
    [F.IsQuasicoherent] [G.IsQuasicoherent]
    [SheafOfModules.IsFiniteType.{u} F] [SheafOfModules.IsFiniteType.{u} G]
    (U : S.affineOpens) {Z : Scheme.{u}}
    (z : Z ⟶ pullback F.projectiveBundleπ G.projectiveBundleπ)
    (a : Z ⟶ pullback (affineProjectiveBundle.π Γ(S, U) Γ(F, U))
      (affineProjectiveBundle.π Γ(S, U) Γ(G, U)))
    (h₁ : z ≫ pullback.fst _ _ =
      (a ≫ pullback.fst _ _) ≫ (projectiveBundleGluingData F).cover.f U)
    (h₂ : z ≫ pullback.snd _ _ =
      (a ≫ pullback.snd _ _) ≫ (projectiveBundleGluingData G).cover.f U)
    (ht : Submodule.span Γ(S, U) (Set.range
      (LinearEquiv.ofBijective (RelativeSegre.sectionsTensorMap S F G U)
        (RelativeSegre.sections_tensor_bijective S F G U)).symm.toLinearMap) = ⊤) :
    z ≫ (relativeSegreEmbedding S F G).val =
      a ≫ RelativeSegre.affineSegreMorphism Γ(S, U) Γ(F, U) Γ(G, U) ≫
        affineProjectiveBundle.map (RingHom.id Γ(S, U))
          (LinearEquiv.ofBijective (RelativeSegre.sectionsTensorMap S F G U)
            (RelativeSegre.sections_tensor_bijective S F G U)).symm.toLinearMap ht ≫
          (projectiveBundleGluingData (F ⊗ G)).cover.f U := by
  let e := (IsPullback.of_isLimit (pullbackIsPullbackOfCompMono
    (affineProjectiveBundle.π Γ(S, U) Γ(F, U)) (affineProjectiveBundle.π Γ(S, U) Γ(G, U))
    (affineOpens_isAffineOpen U).isoSpec.inv)).isoPullback
  have hz : z = (a ≫ e.hom) ≫ RelativeSegre.relativeProductChartInclusion S F G U := by
    apply pullback.hom_ext
    · refine h₁.trans (comp_square a e.hom (RelativeSegre.relativeProductChartInclusion S F G U)
        (pullback.fst F.projectiveBundleπ G.projectiveBundleπ)
        (pullback.fst ((projectiveBundleNatTrans F).app U) ((projectiveBundleNatTrans G).app U))
        ((projectiveBundleGluingData F).cover.f U) _ ?_ ?_).symm
      · exact pullback.lift_fst _ _ _
      · exact IsPullback.isoPullback_hom_fst _
    · refine h₂.trans (comp_square a e.hom (RelativeSegre.relativeProductChartInclusion S F G U)
        (pullback.snd F.projectiveBundleπ G.projectiveBundleπ)
        (pullback.snd ((projectiveBundleNatTrans F).app U) ((projectiveBundleNatTrans G).app U))
        ((projectiveBundleGluingData G).cover.f U) _ ?_ ?_).symm
      · exact pullback.lift_snd _ _ _
      · exact IsPullback.isoPullback_hom_snd _
  have hglue : RelativeSegre.relativeProductChartInclusion S F G U ≫
      (relativeSegreEmbedding S F G).val = RelativeSegre.relativeChartSegre S F G U :=
    (RelativeSegre.relativeProductCover S F G).ι_glueMorphisms
      (RelativeSegre.relativeChartSegre S F G) (RelativeSegre.relative_chart_compatibility S F G) U
  have hchart : RelativeSegre.relativeChartSegre S F G U =
      e.inv ≫ RelativeSegre.affineSegreMorphism Γ(S, U) Γ(F, U) Γ(G, U) ≫
        affineProjectiveBundle.map (RingHom.id Γ(S, U))
          (LinearEquiv.ofBijective (RelativeSegre.sectionsTensorMap S F G U)
            (RelativeSegre.sections_tensor_bijective S F G U)).symm.toLinearMap ht ≫
          (projectiveBundleGluingData (F ⊗ G)).cover.f U := rfl
  exact (congrArg (fun k => k ≫ (relativeSegreEmbedding S F G).val) hz).trans
    (comp_iso_cancel a e _ _ _ (hglue.trans hchart))

end HodgeAtoms
