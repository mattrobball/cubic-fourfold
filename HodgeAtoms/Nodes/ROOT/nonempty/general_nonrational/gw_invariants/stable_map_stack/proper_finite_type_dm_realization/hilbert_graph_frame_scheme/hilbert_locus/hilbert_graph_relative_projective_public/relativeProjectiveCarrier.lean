module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
import HodgeAtoms.Nodes.change.«637e5ab88e773c5239aff8df».projective_space_to_spec_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
import Mathlib.Order.SuccPred.Fin
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The free sheaf of rank `e + 1` on `B`, whose projective bundle is relative
projective `e`-space. -/
def relativeProjectiveCarrier (B : Scheme.{u}) (e : ℕ) : B.Modules :=
  (TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free B (ULift.{u} (Fin (e + 1)))).obj

/-- Relative projective `e`-space over an arbitrary base: the projective bundle of the
free sheaf of rank `e + 1`. -/
def relativeProjectiveE (B : Scheme.{u}) (e : ℕ) : Over B :=
  let F := relativeProjectiveCarrier B e
  haveI : F.IsQuasicoherent := (TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free B (ULift.{u} (Fin (e + 1)))).property
  Over.mk F.projectiveBundleπ

/-- The structure morphism of relative projective `e`-space is Grothendieck-projective and
locally of finite presentation, and the degree-one Serre twist exists as the invertible
sheaf which restricts to `Proj.twistingSheaf _ 1` on every affine chart of the
projective-bundle gluing. -/
@[blueprint "hilbert_graph_relative_projective_package"]
theorem relativeProjectiveE_package (B : Scheme.{u}) (e : ℕ) :
    IsGrothendieckProjective (relativeProjectiveE B e).hom ∧
    LocallyOfFinitePresentation (relativeProjectiveE B e).hom ∧
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf (relativeProjectiveE B e).left,
      let F := relativeProjectiveCarrier B e
      haveI : F.IsQuasicoherent := (TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free B (ULift.{u} (Fin (e + 1)))).property
      ∀ U : B.affineOpens,
        letI : IsOpenImmersion (colimit.ι (projectiveBundleGluingData F).functor U) :=
          (projectiveBundleGluingData F).cover.map_prop U
        Nonempty ((Scheme.Modules.restrictFunctor
            (colimit.ι (projectiveBundleGluingData F).functor U)).obj L.obj ≅
          Proj.twistingSheaf (SymmetricAlgebra.grading Γ(B, U) Γ(F, U)) 1) := by
  let F := relativeProjectiveCarrier B e
  let hQuasicoherent : F.IsQuasicoherent :=
    (TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free B (ULift.{u} (Fin (e + 1)))).property
  have hProjective : IsGrothendieckProjective (relativeProjectiveE B e).hom := by
    have hFinite : SheafOfModules.IsFiniteType.{u} F := by
      change SheafOfModules.IsFiniteType.{u}
        (SheafOfModules.free (R := B.ringCatSheaf) (ULift.{u} (Fin (e + 1))))
      infer_instance
    have idClosed (X : Scheme.{u}) : IsClosedImmersion (𝟙 X) := inferInstance
    exact ⟨⟨F, hQuasicoherent, hFinite, 𝟙 F.projectiveBundle,
      idClosed F.projectiveBundle, Category.id_comp _⟩⟩
  have hPresentation : LocallyOfFinitePresentation (relativeProjectiveE B e).hom := by
    change LocallyOfFinitePresentation F.projectiveBundleπ
    let G := projectiveBundleGluingData F
    have hLocal : IsZariskiLocalAtSource
        (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
    apply (IsZariskiLocalAtSource.iff_of_openCover
      (P := @LocallyOfFinitePresentation) G.cover).mpr
    intro U
    change ↑B.affineOpens at U
    change LocallyOfFinitePresentation (colimit.ι G.functor U ≫ G.toBase)
    rw [G.ι_toBase U]
    change LocallyOfFinitePresentation
      (affineProjectiveBundle.π Γ(B, U.1) Γ(F, U.1) ≫ U.2.fromSpec)
    have hAffine : LocallyOfFinitePresentation
        (affineProjectiveBundle.π Γ(B, U.1) Γ(F, U.1)) := by
      let R := Γ(B, U.1)
      let M := Γ(F, U.1)
      let b : Module.Basis (Fin (e + 1)) R M :=
        (TauCeti.SheafOfModules.freeBasis (R := B.sheaf)
          (ULift.{u} (Fin (e + 1))) (Opposite.op U.1)).reindex Equiv.ulift
      let hPolynomialGrading : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) :=
        MvPolynomial.gradedAlgebra
      let hSymmetricGrading : GradedAlgebra (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) :=
        SymmetricAlgebra.gradedAlgebra R M
      let c := basisProjComparison.{u, 0} R M (Fin (e + 1)) (gradedRing := hSymmetricGrading) b
      have hCoefficients :
          c.inv ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) R) =
            Proj.toSpecCoeff (SymmetricAlgebra.grading R M) := by
        dsimp only [c, basisProjComparison]
        erw [Proj.mapIso_inv]
        apply Proj.map_toSpecCoeff
        intro r
        apply Subtype.ext
        exact (SymmetricAlgebra.equivMvPolynomial b).symm.commutes r
      have hπ : Proj.toSpecCoeff (SymmetricAlgebra.grading R M) =
          affineProjectiveBundle.π R M := by
        rw [Proj.toSpecCoeff_def]
        dsimp [affineProjectiveBundle.π]
        congr 2
      have hOver : c.inv ≫ ProjectiveSpace.toSpec e R = affineProjectiveBundle.π R M := by
        rw [Proj.toSpecCoeff_def] at hCoefficients
        exact hCoefficients.trans hπ
      have hSmoothDim := projectiveSpace_toSpec_smoothOfRelativeDimension e R
      have hSmooth : Smooth (ProjectiveSpace.toSpec e R) :=
        SmoothOfRelativeDimension.smooth e _
      have hFinite : LocallyOfFinitePresentation (ProjectiveSpace.toSpec e R) := inferInstance
      rw [← hOver]
      have isoFinitePresentation {X Y : Scheme.{u}} (i : X ≅ Y) :
          LocallyOfFinitePresentation i.inv :=
        locallyOfFinitePresentation_of_isOpenImmersion i.inv
      have hIsoFinite := isoFinitePresentation c
      exact locallyOfFinitePresentation_comp c.inv _
    have hOpen : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    have hBase : LocallyOfFinitePresentation U.2.fromSpec :=
      locallyOfFinitePresentation_of_isOpenImmersion _
    exact locallyOfFinitePresentation_comp _ _
  refine ⟨hProjective, hPresentation, ?_⟩
  let D := TauCeti.AlgebraicGeometry.QuasicoherentSheaf.free B (ULift.{u} (Fin (e + 1)))
  refine ⟨Stack.schemeTautologicalO1 D, ?_⟩
  dsimp only
  intro U
  let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra B).obj D).obj
  let V : B.AffineZariskiSite := ⟨U.1, U.2⟩
  let j := colimit.ι (projectiveBundleGluingData F).functor U
  let k := A.relativeProjCover.f V
  let φ := (Stack.projectiveBundleIsoRelativeProj D).hom
  let t := Stack.projectiveBundleChartToRelProj D U
  let N := A.relativeProjTwistingSheaf 1
  have hOpen : IsOpenImmersion j := (projectiveBundleGluingData F).cover.map_prop U
  have hKOpen : IsOpenImmersion k := A.isOpenImmersion_relativeProjCover_f V
  have hChart : j ≫ φ = t ≫ k := by
    exact colimit.ι_desc _ _
  have hTwist : (Scheme.Modules.pullback t).obj
      (Proj.twistingSheaf (A.gradedSectionsGrading U.1) 1) ≅
      Proj.twistingSheaf (SymmetricAlgebra.grading Γ(B, U) Γ(F, U)) 1 := by
    let 𝒜 := A.gradedSectionsGrading U.1
    have hGen := (CommMon.isGeneratedInDegreeOne_iff.mp
      (Stack.gradedSymmetricAlgebra_isGeneratedInDegreeOne D)) U.1 U.2
    exact Proj.pullbackTwistingSheafIso
      (Stack.symmetricAlgebraSectionsGradedHomInv D U.1 U.2)
      (Stack.symmetricAlgebraSectionsGradedHomInv_irrelevant D U.1 U.2)
      (fun x : 𝒜 1 => x.val) (fun x => x.property)
      (Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top 𝒜 hGen) 1
  change Nonempty ((Scheme.Modules.restrictFunctor j).obj
    ((Scheme.Modules.pullback φ).obj N) ≅ _)
  exact ⟨(Scheme.Modules.restrictFunctorIsoPullback j).app _ ≪≫
    (Scheme.Modules.pullbackComp j φ).app N ≪≫
    (Scheme.Modules.pullbackCongr hChart).app N ≪≫
    ((Scheme.Modules.pullbackComp t k).app N).symm ≪≫
    (Scheme.Modules.pullback t).mapIso
      (((Scheme.Modules.restrictFunctorIsoPullback k).app N).symm ≪≫
        A.restrictRelativeProjTwistingSheafIso 1 V) ≪≫ hTwist⟩

/-- The degree-one Serre twist on relative projective `e`-space. -/
def relativeProjectiveO1 (B : Scheme.{u}) (e : ℕ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf (relativeProjectiveE B e).left :=
  Classical.choose (relativeProjectiveE_package B e).2.2


end HodgeAtoms.HilbertGraph
