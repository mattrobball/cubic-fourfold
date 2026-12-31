module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.relativelyAmple_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.stacks_ample_conversion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.nonvanishing_bridge
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeApproximation.Induction
import Mathlib.AlgebraicGeometry.Restrict

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- A chart nonvanishing locus is affine: over the affine base open `W`, the
restricted line bundle is ample for the proper morphism `X_W → W`, and the
nonvanishing locus of a section of an ample line bundle over a universally closed
morphism is affine over the base (Stacks Tag 0EKE). -/
theorem chartOpen_isAffineOpen
    {S X Y : Scheme.{0}} (x : X ⟶ S) (y : Y ⟶ S)
    [instX : ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [instY : ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)]
    (p : Over.mk x ⟶ Over.mk y)
    (isProper_p : IsProper p.left)
    (lineBundle : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (relativelyAmple : IsSheafRelativelyAmple p.left lineBundle)
    (A : QuasiCoherentGradedAlgebra Y)
    (sectionMap : ∀ (W : Y.affineOpens) (d : ℕ),
      let pX : X ⟶ Y := p.left
      letI : Module Γ(Y, W.1) Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1) :=
        Module.compHom _ (pX.app W.1).hom
      A.obj.gradedSectionsGrading W.1 d →ₗ[Γ(Y, W.1)]
        Γ(TauCeti.tensorPow lineBundle.obj d, pX ⁻¹ᵁ W.1))
    (W : Y.affineOpens) (d : ℕ) (hd : 0 < d) (s : A.obj.gradedSectionsGrading W.1 d) :
    IsAffineOpen ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) := by
  classical
  haveI := isProper_p
  have hTau : (LineBundleClass.mk lineBundle).IsRelativelyAmple p.left :=
    isRelativelyAmple_of_isSheafRelativelyAmple p.left inferInstance lineBundle relativelyAmple
  set ιW := (p.left ⁻¹ᵁ W.1).ι with hιW
  set fW := morphismRestrict p.left W.1 with hfW
  set LW : InvertibleSheaf (p.left ⁻¹ᵁ W.1).toScheme :=
    (InvertibleSheaf.pullback ιW).obj lineBundle with hLWdef
  have hLW : (LineBundleClass.mk LW).IsAmple := by
    rw [← LineBundleClass.pullback_mk]
    exact hTau.isAmple_pullback W.1 W.2
  have hLWd : (LineBundleClass.mk (LW.objTensorPow d)).IsAmple := by
    rw [LineBundleClass.mk_objTensorPow]
    exact hLW.pow hd
  haveI : Stacks.Ample.IsInvertibleModule (p.left ⁻¹ᵁ W.1).toScheme
      (TauCeti.tensorPow LW.obj d) :=
    HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible (LW.objTensorPow d)
  have hAmpleW : Stacks.Ample.IsAmple (p.left ⁻¹ᵁ W.1).toScheme
      (TauCeti.tensorPow LW.obj d) :=
    stacksIsAmple_of_tauCetiIsAmple (LW.objTensorPow d) hLWd
  haveI : IsProper fW := by
    rw [hfW]
    exact MorphismProperty.of_isPullback (isPullback_morphismRestrict p.left W.1).flip inferInstance
  haveI := isInvertible_lineBundleTensorPow LW d
  have htop : (⊤ : (p.left ⁻¹ᵁ W.1).toScheme.Opens) ≤ ιW ⁻¹ᵁ (p.left ⁻¹ᵁ W.1) :=
    fun x _ => x.2
  let sW : Γ(TauCeti.tensorPow LW.obj d, ⊤) :=
    (asIso (pullbackTensorPowComparison ιW lineBundle.obj d)).hom.app ⊤
      (ιW.pullbackSectionsLE (TauCeti.tensorPow lineBundle.obj d) (p.left ⁻¹ᵁ W.1) ⊤ htop
        (sectionMap W d s))
  have hpre : (TauCeti.tensorPow LW.obj d).nonvanishingLocus sW =
      ιW ⁻¹ᵁ ((TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s)) := by
    have h1 : (TauCeti.tensorPow ((Scheme.Modules.pullback ιW).obj lineBundle.obj) d).nonvanishingLocus
          ((asIso (pullbackTensorPowComparison ιW lineBundle.obj d)).hom.app ⊤
            (ιW.pullbackSectionsLE (TauCeti.tensorPow lineBundle.obj d) (p.left ⁻¹ᵁ W.1) ⊤ htop
              (sectionMap W d s))) =
        ((Scheme.Modules.pullback ιW).obj (TauCeti.tensorPow lineBundle.obj d)).nonvanishingLocus
          (ιW.pullbackSectionsLE (TauCeti.tensorPow lineBundle.obj d) (p.left ⁻¹ᵁ W.1) ⊤ htop
            (sectionMap W d s)) :=
      Scheme.Modules.nonvanishingLocus_hom_app _ _
    have h2 : (TauCeti.tensorPow LW.obj d).nonvanishingLocus sW =
        ((Scheme.Modules.pullback ιW).obj (TauCeti.tensorPow lineBundle.obj d)).nonvanishingLocus
          (ιW.pullbackSectionsLE (TauCeti.tensorPow lineBundle.obj d) (p.left ⁻¹ᵁ W.1) ⊤ htop
            (sectionMap W d s)) := h1
    rw [h2, ιW.nonvanishingLocus_pullbackSectionsLE htop, top_inf_eq]
  have huc : UniversallyClosed (p.left ⁻¹ᵁ W.1).toScheme.toSpecΓ :=
    Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ fW
  have haffW : IsAffineOpen ((TauCeti.tensorPow LW.obj d).nonvanishingLocus sW) := by
    rw [← nonvanishingOpen_eq_nonvanishingLocus (TauCeti.tensorPow LW.obj d) sW]
    exact Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple
      _ hAmpleW huc sW
  have himage : (TauCeti.tensorPow lineBundle.obj d).nonvanishingLocus (sectionMap W d s) =
      ιW ''ᵁ ((TauCeti.tensorPow LW.obj d).nonvanishingLocus sW) := by
    ext x
    constructor
    · intro hx
      have hxW : x ∈ p.left ⁻¹ᵁ W.1 := Scheme.Modules.nonvanishingLocus_le _ hx
      refine ⟨⟨x, hxW⟩, ?_, rfl⟩
      rw [hpre]
      exact hx
    · intro hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hpre] at hy
      exact hy
  rw [himage]
  exact haffW.image_of_isOpenImmersion ιW

end HodgeAtoms
