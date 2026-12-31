module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace HodgeAtoms

universe v

/-- Along `f : X ⟶ Y`, the induced holomorphic section reads the evaluated algebraic
coefficient in each local frame. -/
@[blueprint "HodgeAtoms.readsEvaluatedSectionCoefficient"]
def readsEvaluatedSectionCoefficient
    (X Y : Over (Spec ↧ℂ)) (f : X ⟶ Y)
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (M : Y.left.Modules)
    (a : TopCat.of (ComplexPoint X) ⟶ Y.left.toTopCat)
    [hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint X))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint X))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X))))
    [(PresheafOfModules.pushforward.{v} φ.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (t : TauCeti.SheafOfModules.LocalTrivializations M)
    (Z : VectorBundleCore ℂ (ComplexPoint X) ℂ t.I)
    [ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ)]
    (iso : (SheafOfModules.pullback φ).obj M ≅
      holomorphicSectionSheaf d (ComplexPoint X) ℂ t.I Z) : Prop :=
    ∀ (i : t.I) (U : Y.left.Opens) (hU : U ≤ t.X i)
      (algebraicSection : Γ(M, U)) (z : ComplexPoint X) (hz : a z ∈ U),
      (Z.localTriv i (⟨z,
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
          (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app M ≫
            (SheafOfModules.pushforward φ).map iso.hom).val.app (op U) algebraicSection)
          ⟨z, hz⟩⟩ : Bundle.TotalSpace ℂ Z.Fiber)).2 =
        Point.evaluate U (Scheme.Modules.trivializationCoordinate M (t.iso i)
          (homOfLE hU) algebraicSection) (Point.map f z)

end HodgeAtoms
