module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.HolomorphicUnitSheafCohomologyPullbackChild1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class_induced_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_laws
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class

@[expose] public section

open Bundle CategoryTheory TopologicalSpace
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- A holomorphic equivalence from the pullback bundle identifies its transition class with
that of the source bundle. The same equality holds for the negative transition class. -/
@[blueprint "pullback_class_of_bundle_equiv"]
theorem pullback_class_of_bundle_equiv
    {d e : ℕ} {X Y : Type}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] [SecondCountableTopology X]
    [TopologicalSpace Y] [ChartedSpace (Fin e → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin e → ℂ) ω Y]
    (f : C^ω⟮𝓘(ℂ, Fin d → ℂ), X; 𝓘(ℂ, Fin e → ℂ), Y⟯)
    (E : Y → Type) [∀ y, AddCommGroup (E y)] [∀ y, Module ℂ (E y)]
    [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin e → ℂ)]
    (F : X → Type) [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)]
    [∀ x, TopologicalSpace (F x)] [TopologicalSpace (TotalSpace ℂ F)]
    [FiberBundle ℂ F] [VectorBundle ℂ ℂ F] [ContMDiffVectorBundle ω ℂ F 𝓘(ℂ, Fin d → ℂ)]
    (ψ : ∀ x : X, Bundle.Pullback (f : X → Y) E x ≃L[ℂ] F x)
    (hψ : ContMDiff (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) (𝓘(ℂ, Fin d → ℂ).prod 𝓘(ℂ, ℂ)) ω
      (fun p : TotalSpace ℂ (Bundle.Pullback (f : X → Y) E) =>
        TotalSpace.mk' ℂ p.1 (ψ p.1 p.2))) :
    holomorphicUnitSheafCohomologyPullback f (-lineBundleClass e Y E) = -lineBundleClass d X F ∧
      holomorphicUnitSheafCohomologyPullback f (lineBundleClass e Y E) = lineBundleClass d X F := by
  let _ (x : X) : AddCommGroup (Bundle.Pullback (f : X → Y) E x) :=
    inferInstanceAs (AddCommGroup (E (f x)))
  have hclass : holomorphicUnitSheafCohomologyPullback f (lineBundleClass e Y E) =
      lineBundleClass d X F := by
    calc
      _ = lineBundleClass d X (Bundle.Pullback (f : X → Y) E) :=
        line_bundle_class_induced_pullback e d Y X f E
      _ = _ := isomorphism_invariance d X _ F ψ hψ
  refine ⟨?_, hclass⟩
  rw [← hclass]
  let fTop : TopCat.of X ⟶ TopCat.of Y :=
    TopCat.ofHom ⟨f, f.contMDiff.continuous⟩
  let JX := Opens.grothendieckTopology (TopCat.of X)
  let JY := Opens.grothendieckTopology (TopCat.of Y)
  let _ : RepresentablyFlat (Opens.map fTop) := instRepresentablyFlatOpensCarrierMap fTop
  let _ : (Opens.map fTop).IsContinuous JY JX :=
    instIsContinuousOpensCarrierMapGrothendieckTopology fTop
  let P := TopCat.Sheaf.pullback AddCommGrpCat fTop
  let _ : Limits.PreservesFiniteLimits P :=
    Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
      (Opens.map fTop) AddCommGrpCat JY JX
  let _ : P.IsLeftAdjoint := TopCat.Sheaf.instIsLeftAdjointPullback fTop AddCommGrpCat
  let _ : Limits.PreservesColimits P :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat fTop).leftAdjoint_preservesColimits
  let _ : P.Additive := Functor.additive_of_preserves_binary_products P
  let ZY := (constantSheaf JY AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))
  let OY := (Sheaf.additiveUnitsFunctor JY).obj
    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) Y)
  have hP := (P.mapExtAddHom ZY OY 1).map_neg (lineBundleClass e Y E)
  simp only [Functor.mapExtAddHom_apply] at hP
  unfold holomorphicUnitSheafCohomologyPullback
  dsimp only
  simp only [Sheaf.H.map_apply]
  rw [hP, Abelian.Ext.comp_neg, Abelian.Ext.neg_comp]

end HodgeAtoms
