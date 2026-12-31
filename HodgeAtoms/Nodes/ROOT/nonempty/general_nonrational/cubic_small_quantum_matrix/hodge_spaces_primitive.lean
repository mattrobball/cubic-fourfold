module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component.api.mem_hodgeComponentULift_iff
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient.ambient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.restrictedSerreBundle_ambientTwist_isInvertible
import Mathlib.Algebra.Group.Action.Option
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.CategoryTheory.Abelian.Preradical.Basic
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Galois.FullSubcategory
import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.Data.FinEnum.Option
import Mathlib.Data.Sigma.Interval
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.Topology.Convenient.Category
import Mathlib.Topology.List
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.LinearAlgebra.Dimension.Submodule
public import TauCeti.Topology.Separation.Sigma

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped MonoidalCategory DirectSum TensorProduct Classical ContDiff Manifold

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- For a smooth cubic fourfold `X` over `ℂ`, the space `V_X` has dimension one and is the
space `H^{3,1}(X)` placed in degree four. -/
@[blueprint "hodge_spaces_primitive"]
theorem cubicSmallQuantumHodgeSpacesPrimitive
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth :
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Yoh := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let V : SmoothProjectiveComplexVariety :=
      { scheme := Yoh.left
        isIntegral := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
        structureMap := Yoh.hom
        smooth := hsmooth
        projective := cubicHypersurface_isProjective F hF hhom hsmooth }
    letI : AlgebraicGeometry.Smooth Yoh.hom := hsmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Yoh.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    letI : IsProjective Yoh.hom :=
      cubicHypersurface_isProjective F hF hhom hsmooth
    letI : AlgebraicGeometry.IsIntegral Yoh.left :=
      (cubicHypersurface_isIntegral F hF hhom hsmooth).1
    letI : QuasiSeparated Yoh.hom := inferInstance
    letI : QuasiSeparatedSpace Yoh.left := quasiSeparatedSpace_of_quasiSeparated Yoh.hom
    letI : ConnectedSpace Yoh.left := inferInstance
    letI : IsProper (Yoh.left ↘ Spec (.of ℂ)) := IsProjective.isProper (f := Yoh.hom)
    letI hSmoothOver : Smooth (Yoh.left ↘ Spec (.of ℂ)) := hsmooth
    letI : IsProjective V.over.hom := V.projective
    letI : Smooth V.over.hom := V.smooth
    letI : IsProper V.over.hom := IsProjective.isProper (f := V.structureMap)
    let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
    let i : X ⟶ (standardProjectiveO1 5).1 :=
      Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
        let h := cubicAmbientProjectiveSpaceComparison
        have hi := cubicHypersurfaceStructureMapFactorization F hF hhom
          (Classical.choose h) (Classical.choose_spec h)
        rw [Classical.choose_spec h] at hi
        letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
          MvPolynomial.gradedAlgebra
        rw [show (standardProjectiveO1 5).1.hom =
          Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
          change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
          rw [Proj.toSpecCoeff_def]]
        exact hi)
    letI : Smooth X.hom := hsmooth
    letI : IsClosedImmersion i.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let P := hyperplaneClass X i
    let power := (singularCohomologyCupPower (TopCat.of (ComplexPoint X)) P).1
    let powerU : ∀ a : ℕ,
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) (2 * a)).obj (Opposite.op (TopCat.of V.analyticPoint)) :=
      fun a => (actualComplexPointSingularCohomologyULiftIso V.over ℚ (2 * a)).inv.hom (power a)
    let OX : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme :=
      ⟨HodgeAtoms.restrictedSerreBundle F hF hhom hsmooth,
        by
          dsimp [HodgeAtoms.restrictedSerreBundle]
          let hAmbient : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
              (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
              (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) :=
            HodgeAtoms.restrictedSerreBundle_ambientTwist_isInvertible
          exact @TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback
            _ _ (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)
            (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) 1) hAmbient⟩
    (Module.finrank ℂ (hodgeClassSpaces V).1.2 = 1) ∧
      (letI : IsManifold 𝓘(ℝ, Fin (TopologicalSpace.dim V.scheme) → ℂ) ∞ V.analyticPoint :=
        IsManifold.restrictScalars ℝ
          (inferInstance :
            IsManifold 𝓘(ℂ, Fin (TopologicalSpace.dim V.scheme) → ℂ) ∞ V.analyticPoint)
       (hodgeClassSpaces V).1.2 =
        (hodgeComponentULift (E := Fin (TopologicalSpace.dim V.scheme) → ℂ)
          V.analyticPoint 3 1).map (DirectSum.lof ℂ ℕ _ (3 + 1))) := by
  intro Yoh V X i P power powerU OX
  have : AlgebraicGeometry.IsIntegral Yoh.left := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
  have : Smooth Yoh.hom := hsmooth
  have : IsProjective Yoh.hom := cubicHypersurface_isProjective F hF hhom hsmooth
  have hfour : SmoothOfRelativeDimension 4 Yoh.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  have : QuasiSeparated Yoh.hom := inferInstance
  have hdim : TopologicalSpace.dim V.scheme = 4 :=
    SmoothOfRelativeDimension.dim_eq (f := Yoh.hom) 4
  have : CompactSpace V.analyticPoint :=
    (analytic_manifold_orientation_fundamental_class 4 Yoh).1.1
  have : T2Space V.analyticPoint :=
    @IsProjective.complexPoint_t2Space V.over (inferInstanceAs (IsProjective V.structureMap))
  have hcubic := (cubic_cohomology F hF hhom hsmooth).2.2.2.2.2
  -- The charts in the two statements are indexed by the scheme dimension and by four.
  have hcomponents (d : ℕ) (hd : d = 4) :
      letI : SmoothOfRelativeDimension d V.over.hom := hd.symm ▸ hfour
      letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ V.analyticPoint :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ V.analyticPoint)
      (∀ p q : ℕ, p = q + 2 → ¬ (p = 3 ∧ q = 1) →
        hodgeComponentULift (E := Fin d → ℂ) V.analyticPoint p q = ⊥) ∧
        Module.finrank ℂ (hodgeComponentULift (E := Fin d → ℂ) V.analyticPoint 3 1) = 1 := by
    subst d
    have : SmoothOfRelativeDimension 4 V.over.hom := hfour
    have : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ V.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ∞ V.analyticPoint)
    let e (n : ℕ) := ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso ℂ (TopCat.of V.analyticPoint)).1).toLinearEquiv
    have hlift (p q : ℕ) :
        hodgeComponentULift (E := Fin 4 → ℂ) V.analyticPoint p q =
          ((deRhamClass (E := Fin 4 → ℂ) V.analyticPoint).2 p q).map (e (p + q)).symm.toLinearMap := by
      apply Submodule.ext
      intro x
      refine (mem_hodgeComponentULift_iff (E := Fin 4 → ℂ) V.analyticPoint p q x).trans ?_
      exact (Submodule.mem_map_equiv ((deRhamClass (E := Fin 4 → ℂ) V.analyticPoint).2 p q)
        (e := (e (p + q)).symm) (x := x)).symm
    constructor
    · intro p q hpq hne
      have hz : (deRhamClass (E := Fin 4 → ℂ) V.analyticPoint).2 p q = ⊥ :=
        hcubic.1 p q (by omega) hne
      rw [hlift p q, hz]
      exact Submodule.map_bot _
    · rw [hlift 3 1]
      exact ((e 4).symm.finrank_map_eq _).trans hcubic.2
  have : SmoothOfRelativeDimension (TopologicalSpace.dim V.scheme) V.over.hom := hdim.symm ▸ hfour
  have : IsManifold 𝓘(ℝ, Fin (TopologicalSpace.dim V.scheme) → ℂ) ∞ V.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance :
        IsManifold 𝓘(ℂ, Fin (TopologicalSpace.dim V.scheme) → ℂ) ∞ V.analyticPoint)
  obtain ⟨hvanish, h31⟩ := hcomponents (TopologicalSpace.dim V.scheme) hdim
  let HC : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of V.analyticPoint))
  let C : Submodule ℂ (HC 4) :=
    hodgeComponentULift (E := Fin (TopologicalSpace.dim V.scheme) → ℂ) V.analyticPoint 3 1
  let j := DirectSum.lof ℂ ℕ HC 4
  have hspace : (hodgeClassSpaces V).1.2 = C.map j := by
    rw [(hodgeClassSpaces V).property.2.2.2.2.2]
    apply le_antisymm
    · refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
      by_cases h : p = 3 ∧ q = 1
      · obtain ⟨rfl, rfl⟩ := h
        exact le_rfl
      · rw [hvanish p q hpq h]
        calc _ = ⊥ := Submodule.map_bot _
             _ ≤ _ := bot_le
    · exact le_iSup_of_le 3 (le_iSup_of_le 1 (le_iSup_of_le (rfl : 3 = 1 + 2) le_rfl))
  refine ⟨?_, hspace⟩
  rw [hspace]
  exact (Submodule.equivMapOfInjective j (DirectSum.of_injective (β := HC) 4) C).finrank_eq.symm.trans h31

end HodgeAtoms
