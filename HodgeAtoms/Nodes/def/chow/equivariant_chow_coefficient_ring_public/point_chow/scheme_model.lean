module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_chow
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.dimension
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.scheme_cap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.scheme_fundamental
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_scheme
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
import StacksFrontier.AlgebraicGeometry.Spaces.UniversalHomeomorphismRepresentable
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.Transport
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import Mathlib.LinearAlgebra.TensorProduct.Tower

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

/-- Comparison with a product of projective spaces in the direction of the
represented stack, including the identified hyperplane operators. -/
theorem productProj_schemeStack_comparison {K : Type u} [Field K]
    (Z : Over (Spec (.of K))) (n r : ℕ) (e : Z ≅ productProjOver K n r)
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))) :
    let C := Stacks.Chow.fieldChowSituation K
    let X := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))
    ∃ G : ∀ d : ℤ, (ℚ ⊗[ℤ] Stacks.Chow.chowGroup C (sX_r K n r) d) ≃ₗ[ℚ]
        rationalChowGroup X.X d,
      G _ ((1 : ℚ) ⊗ₜ[ℤ] Stacks.Chow.fundamentalChowClass C (sX_r K n r)
        ((r * n : ℕ) : ℤ)) =
          closedSubstackFundamentalChowClass X hZ (ClosedSubstack.top _) ((r * n : ℕ) : ℤ) ∧
      ∀ (j : Fin r) (B : StackFiniteLocallyFreeModule X.X)
        (_ : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (B.pullback x).rank t = 1)
        [hB : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.X.toSchPseudofunctor)
          (stackFiniteLocallyFree_toEtale B)],
        Nonempty ((B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅
          (Scheme.Modules.pullback e.hom.left).obj (productProjLine K n r j)) →
        ∀ (d : ℤ) (x : Stacks.Chow.chowGroup C (sX_r K n r) (d + 1)),
          rationalChowReindex (by omega : d + 1 - 1 = d)
            (firstChernChowOperation X hZ (stackFiniteLocallyFree_toEtale B) (d + 1)
              (G (d + 1) ((1 : ℚ) ⊗ₜ[ℤ] x))) =
          G d ((1 : ℚ) ⊗ₜ[ℤ] (Stacks.Chow.invCap C (sX_r K n r) (productProjLine K n r j)).capOnChow
            C (sX_r K n r) d x) := by
  intro C X
  let f : Z.left ⟶ X_r K n r := e.hom.left
  have : IsIso f := inferInstanceAs (IsIso ((Over.forget _).mapIso e).hom)
  have hf : f ≫ sX_r K n r = Z.hom := e.hom.w
  have hft : LocallyOfFiniteType Z.hom := by rw [← hf]; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian Z.hom
  have := productProj_isIntegral K n r
  have : AlgebraicGeometry.IsIntegral Z.left := AlgebraicGeometry.IsIntegral.of_isIso (inv f)
  have hn : topologicalKrullDim Z.left = ((r * n : ℕ) : WithBot ℕ∞) :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Stacks.AlgebraicGeometry.isHomeomorph_of_isIso f)).trans
      (productProj_topologicalKrullDim K n r)
  let : Z.left.Over (Spec (.of K)) := ⟨Z.hom⟩
  have : LocallyOfFiniteType (Z.left ↘ Spec (.of K)) := hft
  let E := fun i => (exists_addEquiv_chowGroup_schemeStack K Z.left i).choose.trans
    ((tauCeti_chowEquiv Z.hom i).trans (Stacks.Chow.chowGroupEquivOfIso C Z.hom (sX_r K n r) f hf i))
  let G (d : ℤ) : (ℚ ⊗[ℤ] Stacks.Chow.chowGroup C (sX_r K n r) d) ≃ₗ[ℚ]
      rationalChowGroup X.X d := LinearEquiv.baseChange ℤ ℚ _ _ (E d).symm.toIntLinearEquiv
  have hG (d : ℤ) (x : Stacks.Chow.chowGroup C (sX_r K n r) d) :
      G d ((1 : ℚ) ⊗ₜ[ℤ] x) = (1 : ℚ) ⊗ₜ[ℤ] (E d).symm x :=
    by unfold G; erw [LinearEquiv.baseChange_tmul]; rfl
  refine ⟨G, ?_, ?_⟩
  · rw [hG]
    exact (schemeStack_fundamentalChowClass_of_iso Z (productProjOver K n r) f hf hZ
      (r * n) hn).symm
  · intro j B hB hinv hline d x
    obtain ⟨i⟩ := hline
    let M := productProjLine K n r j
    let N := (Scheme.Modules.pullback f).obj M
    have : SheafOfModules.isInvertible (X_r K n r) M := by
      unfold M
      rw [productProjLine_eq]
      exact @SheafOfModules.isInvertible_pullback _ _ (productProjPi K n r j)
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin (n + 1))) K) 1)
        (Proj.isInvertible_twistingSheaf_polynomial (R := K) (I := ULift.{u} (Fin (n + 1))) 1)
    have : SheafOfModules.isInvertible Z.left N := SheafOfModules.isInvertible_pullback f M
    have : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
        Z.left.sheaf.obj Z.left.ringCatSheaf.property N :=
      Stacks.RelativeProj.isInvertible_pullback_obj f M (productProjLine_isInvertible K n r j)
    rw [hG, hG]
    exact firstChernChowOperation_schemeStack_invCap Z (productProjOver K n r)
      f hf hZ B hB N M i (Iso.refl _) d x

end HodgeAtoms.Stack
