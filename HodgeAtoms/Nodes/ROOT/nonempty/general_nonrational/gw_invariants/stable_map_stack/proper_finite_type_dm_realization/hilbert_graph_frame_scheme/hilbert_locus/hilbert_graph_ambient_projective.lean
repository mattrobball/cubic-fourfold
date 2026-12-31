module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_segre_embedding_for_projective_bundles
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Map
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Map
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.FiniteType

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The fiber product of two Grothendieck-projective schemes over a common base is
Grothendieck-projective over that base. -/
@[blueprint "hilbert_graph_ambient_projective"]
theorem ambientProjective {B : Scheme.{0}} (P Y : Over B)
    [IsGrothendieckProjective P.hom] [IsGrothendieckProjective Y.hom] :
    IsGrothendieckProjective (pullback.fst P.hom Y.hom ≫ P.hom) := by
  obtain ⟨F, hFq, hFft, iP, hiP, hiPeq⟩ :=
    (inferInstance : IsGrothendieckProjective P.hom).exists_isClosedImmersion
  obtain ⟨G, hGq, hGft, iY, hiY, hiYeq⟩ :=
    (inferInstance : IsGrothendieckProjective Y.hom).exists_isClosedImmersion
  haveI : F.IsQuasicoherent := hFq
  haveI : SheafOfModules.IsFiniteType.{0} F := hFft
  haveI : G.IsQuasicoherent := hGq
  haveI : SheafOfModules.IsFiniteType.{0} G := hGft
  haveI : IsClosedImmersion iP := hiP
  haveI : IsClosedImmersion iY := hiY
  -- First factor: change P to P(F), keeping Y (as a morphism to B via iY).
  have ha1 : IsClosedImmersion
      (pullback.map P.hom Y.hom F.projectiveBundleπ (iY ≫ G.projectiveBundleπ)
        iP (𝟙 Y.left) (𝟙 B) (by simp [hiPeq]) (by simp [hiYeq])) := by
    have hYsq : IsPullback Y.hom (𝟙 Y.left) (𝟙 B) (iY ≫ G.projectiveBundleπ) :=
      (IsPullback.id_vert Y.hom).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp [hiYeq])
    have hsq := IsPullback.pullback_map_fst (f := 𝟙 B) (pX := F.projectiveBundleπ)
      (pY := iY ≫ G.projectiveBundleπ) (pX' := P.hom) (pY' := Y.hom)
      (iX := iP) (iY := 𝟙 Y.left) (by simp [hiPeq]) hYsq
    exact MorphismProperty.of_isPullback hsq.flip hiP
  -- Second factor: change Y to P(G), via TauCeti's mapSnd closed-immersion instance.
  have ha2 : IsClosedImmersion
      (pullback.mapSnd F.projectiveBundleπ
        G.projectiveBundleπ (iY ≫ G.projectiveBundleπ) iY rfl) :=
    inferInstance
  haveI := ha1
  haveI := ha2
  haveI : IsClosedImmersion (relativeSegreEmbedding B F G).val :=
    relativeSegreEmbedding_isClosedImmersion B F G
  have hsegreEq := (relativeSegreEmbedding B F G).property.2
  refine ⟨⟨MonoidalCategoryStruct.tensorObj F G, inferInstance, inferInstance,
    (pullback.map P.hom Y.hom F.projectiveBundleπ (iY ≫ G.projectiveBundleπ)
        iP (𝟙 Y.left) (𝟙 B) (by simp [hiPeq]) (by simp [hiYeq]) ≫
      pullback.mapSnd F.projectiveBundleπ
        G.projectiveBundleπ (iY ≫ G.projectiveBundleπ) iY rfl) ≫
      (relativeSegreEmbedding B F G).val, inferInstance, ?_⟩⟩
  simp only [Category.assoc, hsegreEq,
    pullback.mapSnd_fst_assoc, pullback.lift_fst_assoc, hiPeq]

end HodgeAtoms.HilbertGraph
