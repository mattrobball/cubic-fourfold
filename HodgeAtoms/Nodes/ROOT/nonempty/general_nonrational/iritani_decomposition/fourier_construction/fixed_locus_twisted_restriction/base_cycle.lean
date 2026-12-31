module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pairing_expansion
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.base_class
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_scheme
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fundamental_cycle
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_iso
import HodgeAtoms.Nodes.«def».chow.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
open scoped TensorProduct
local notation "Alg(" U ")" => (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom U))))
/-- The flat lift of the point cycle to a smooth projective integral scheme realizes its rational fundamental class. -/
theorem bigJFixed_base_cycle (Z : Over S) [AlgebraicGeometry.IsIntegral Z.left]
    [IsLocallyNoetherian Z.left] [IsProjective Z.hom] (s : ℕ) [SmoothOfRelativeDimension s Z.hom]
    [Flat Z.hom] [PureRelativeDimension s Z.hom]
    (a : rationalChowGroup (schemeStack S) 0)
    (ha : ((exists_addEquiv_chowGroup_schemeStack ℂ S 0).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ) a =
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 S) 0))
    (hf : IsFlatMorphismDMStacks (toBaseHomL Rep(Z)).left)
    (hd : IsPureRelativeDimensionDMStacks (toBaseHomL Rep(Z)).left s) :
    letI : Z.left.Over S := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ S) := inferInstanceAs (LocallyOfFiniteType Z.hom)
    let y := rationalChowFlatPullback (schemeStackOver_dm_ft Z) (baseStackL_dm ℂ)
      (toBaseHomL Rep(Z)) hf s hd 0 a
    projectiveCycleClass Z (s : ℤ)
      (((exists_addEquiv_chowGroup_schemeStack ℂ Z.left (s : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
        (rationalChowReindex (zero_add (s : ℤ)) y)) = rationalFundamentalClass s Z := by
  intro y
  letI : Z.left.Over S := ⟨Z.hom⟩
  letI : (Spec (CommRingCat.of ℂ)).Over S := ⟨𝟙 S⟩
  letI : LocallyOfFiniteType (Z.left ↘ S) := inferInstanceAs (LocallyOfFiniteType Z.hom)
  letI : LocallyOfFiniteType (S ↘ S) := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  haveI : Z.hom.IsOver S := ⟨Category.comp_id Z.hom⟩
  have hZ : ∀ z : S, ∃ m : ℕ, Order.height z = m ∧ (m : ℤ) ≤ 0 := by
    intro z
    have h0 : Order.height z = 0 := by
      rw [Order.height_eq_zero]
      intro y
      haveI : (y : PrimeSpectrum ℂ).asIdeal.IsPrime := (y : PrimeSpectrum ℂ).isPrime
      haveI : (z : PrimeSpectrum ℂ).asIdeal.IsPrime := (z : PrimeSpectrum ℂ).isPrime
      have e1 : (y : PrimeSpectrum ℂ).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
      have e2 : (z : PrimeSpectrum ℂ).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
      have hyz : y = z := PrimeSpectrum.ext (e1.trans e2.symm)
      exact fun _ => hyz.symm.le
    exact ⟨0, by simpa using h0, by simp⟩
  have hgl : (toBaseHomL Rep(Z)).left = Stack.ofPresheafHom (yoneda.map Z.hom) :=
    (toBaseHomL_left Rep(Z)).trans (schemeStackMap_def Z.hom)
  have hmain := Stack.rationalChowFlatPullback_scheme ℂ Z.hom s 0
    (schemeStackOver_dm_ft Z) (baseStackL_dm ℂ) (toBaseHomL Rep(Z)) hgl hf hd
  have happ := LinearMap.congr_fun hmain a
  simp only [LinearMap.comp_apply] at happ
  have hcp := Chow.cyclesFlatPullback_closedSubschemeCycle ℂ Z.hom s (𝟙 S) hZ
  have hflat : Chow.ChowGroup.flatPullback ℂ Z.hom s
        (TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 S) 0)) =
      TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Z.left) (0 + (s : ℤ))) := by
    rw [Chow.ChowGroup.flatPullback_cycleClass, hcp]
    exact congrArg TauCeti.AlgebraicGeometry.Chow.cycleClass
      (Chow.closedSubschemeCycle_eq_of_iso (Limits.pullback.fst Z.hom (𝟙 S)) (𝟙 Z.left)
        { hom := Limits.pullback.fst Z.hom (𝟙 S)
          inv := Limits.pullback.lift (𝟙 Z.left) Z.hom (by simp)
          hom_inv_id := by
            apply Limits.pullback.hom_ext <;> simp [Limits.pullback.condition]
          inv_hom_id := by simp }
        (Category.comp_id _) (0 + (s : ℤ)))
  have hscheme : ((Chow.ChowGroup.flatPullback ℂ Z.hom s).toIntLinearMap.baseChange ℚ)
        (((exists_addEquiv_chowGroup_schemeStack ℂ S 0).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ) a) =
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Z.left) (0 + (s : ℤ))) := by
    rw [ha]
    simp only [LinearMap.baseChange_tmul, AddMonoidHom.coe_toIntLinearMap, hflat]
  have keym : ∀ (m : ℤ) (h : (0 : ℤ) + (s : ℤ) = m),
      (((exists_addEquiv_chowGroup_schemeStack ℂ Z.left m).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
        (rationalChowReindex h y)) =
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 Z.left) m) := by
    intro m h
    subst h
    rw [Stack.rationalChowReindex_rfl]
    exact happ.trans hscheme
  exact (congrArg (projectiveCycleClass Z (s : ℤ)) (keym (s : ℤ) (zero_add (s : ℤ)))).trans
    (projectiveCycleClass_closedSubschemeCycle_id Z s)

end HodgeAtoms
