module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.all_classes
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.rational_chow_hom_ext
import Mathlib.LinearAlgebra.TensorProduct.Tower

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct

namespace HodgeAtoms

open Stack

/-- The cycle map used after evaluation at a finite Borel stage takes the
stack first Chern operation to cap product, on all rational classes. -/
theorem projectiveCycleClass_stack_firstChern (Z : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    [hZft : LocallyOfFiniteType Z.hom]
    (d m : ℕ) [SmoothOfRelativeDimension d Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (B : StackFiniteLocallyFreeModule (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    (hB : ∀ (x : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = 1)
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (L : InvertibleSheaf Z.left) (e : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj)
    (x : rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X ((m + 1 : ℕ) : ℤ)) :
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
    let cl := fun k : ℕ =>
      (show TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left (k : ℤ)) →ₗ[ℚ]
          Homology ℚ (TopCat.of (ComplexPoint Z)) (2 * k) from projectiveCycleClass Z (k : ℤ)).comp
        ((exists_addEquiv_chowGroup_schemeStack ℂ Z.left (k : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
    cl m (rationalChowReindex (by omega : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ))
      (firstChernChowOperation (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ (stackFiniteLocallyFree_toEtale B) _ x)) =
      rationalCapTwo _ m (algebraicLineBundleFirstChernClass Z d L) (cl (m + 1) x) := by
  letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
  letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
  letI := L.property
  let E := fun k : ℕ => (exists_addEquiv_chowGroup_schemeStack ℂ Z.left (k : ℤ)).choose
  let cl := fun k : ℕ =>
    (show TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left (k : ℤ)) →ₗ[ℚ]
        Homology ℚ (TopCat.of (ComplexPoint Z)) (2 * k) from projectiveCycleClass Z (k : ℤ)).comp
      ((E k).toIntLinearEquiv.toLinearMap.baseChange ℚ)
  let cap := (rationalChowReindex (X := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    (by omega : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ))).comp
    (firstChernChowOperation (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ (stackFiniteLocallyFree_toEtale B) ((m + 1 : ℕ) : ℤ))
  suffices (cl m).comp cap =
      (rationalCapTwo _ m (algebraicLineBundleFirstChernClass Z d L)).comp (cl (m + 1)) from
    DFunLike.congr_fun this x
  apply rationalChow_hom_ext_public
  intro a
  obtain ⟨β, hβ⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective (E (m + 1) a)
  have ha : (E (m + 1)).toIntLinearEquiv.toLinearMap.baseChange ℚ ((1 : ℚ) ⊗ₜ[ℤ] a) =
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass β := by
    exact congrArg (fun y => (1 : ℚ) ⊗ₜ[ℤ] y) hβ.symm
  have hb : (E m).toIntLinearEquiv.toLinearMap.baseChange ℚ (cap ((1 : ℚ) ⊗ₜ[ℤ] a)) =
      (1 : ℚ) ⊗ₜ[ℤ] chernCapNat Z L m (TauCeti.AlgebraicGeometry.Chow.cycleClass β) := by
    rw [chernCapNat_apply, Chow.ChowGroup.chernCap_cycleClass]
    exact firstChernChowOperation_schemeStack Z hZ B hB L.obj e (m : ℤ) β _ ha
  change (projectiveCycleClass Z (m : ℤ))
      ((E m).toIntLinearEquiv.toLinearMap.baseChange ℚ (cap ((1 : ℚ) ⊗ₜ[ℤ] a))) =
    rationalCapTwo _ m (algebraicLineBundleFirstChernClass Z d L)
      ((projectiveCycleClass Z ((m + 1 : ℕ) : ℤ))
        ((E (m + 1)).toIntLinearEquiv.toLinearMap.baseChange ℚ ((1 : ℚ) ⊗ₜ[ℤ] a)))
  rw [hb, ha]
  have hc := (chernCapCompatible_iff Z d L m _).mp
    (chernCapCompatible_all Z d m L (TauCeti.AlgebraicGeometry.Chow.cycleClass β))
  rw [integralCycleClass_apply, integralCycleClass_apply] at hc
  exact hc

end HodgeAtoms
