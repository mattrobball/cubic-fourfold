module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import Mathlib.Topology.Algebra.Projectivization
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv.projective_line_coordinates.borel_cone_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import SymplecticGeometry.AlgebraicTopology.Singular.Nullhomotopic

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The projection of a finite Borel model to projective space followed by the inclusion into the
next projective space sends the class of `(e, y)` to the line spanned by `(e, 0)`. -/
private theorem homeomorph_inclusion_projection_mk (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (e : Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) (y : F)
    (w : Fin 4 → ℂ) (hw : w ≠ 0) (hwe : ∀ i : Fin 3, w i.castSucc = e.1 i)
    (hwl : w (Fin.last 3) = 0) :
    TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 3
        (TauCeti.ComplexProjectiveSpace.inclusion 2
          (finiteModelProjectiveProjection F 2 (TauCeti.BalancedProduct.mk ℂˣ e y))) =
      Projectivization.mk ℂ w hw := by
  have hp : finiteModelProjectiveProjection F 2 (TauCeti.BalancedProduct.mk ℂˣ e y) =
      TauCeti.ComplexProjectiveSpace.mk 2
        (TauCeti.normalizeToSphere
          (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × F => WithLp.toLp 2 p.1.val)
          ((PiLp.continuous_toLp 2 (fun _ : Fin (2 + 1) => ℂ)).comp
            (continuous_subtypeVal.comp continuous_fst))
          (fun p h => p.1.property (congrArg WithLp.ofLp h)) (e, y)) := rfl
  rw [hp, TauCeti.ComplexProjectiveSpace.inclusion_mk,
    TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
    ⟨((‖WithLp.toLp 2 e.1‖⁻¹ : ℝ) : ℂ), funext fun j => ?_⟩
  rw [TauCeti.ComplexProjectiveSpace.coe_sphereInclusion]
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [Pi.smul_apply, hwl, smul_zero]
    exact (EuclideanSpace.piLpExtendByZero_castLEEmb_apply_of_le (Nat.le_succ (2 + 1)) _
      (j := Fin.last 3) le_rfl).symm
  · rw [Pi.smul_apply, hwe]
    refine Eq.trans ?_ (EuclideanSpace.piLpExtendByZero_castLEEmb_apply_castLE
      (Nat.le_succ (2 + 1)) _ i).symm
    rw [TauCeti.coe_normalizeToSphere_apply]
    exact (Complex.real_smul (x := ‖WithLp.toLp 2 e.1‖⁻¹) (z := e.1 i)).symm

/-- Let `ℂˣ` act on `Y ≅ ℙ¹` by `t • [v₀ : v₁] = [v₀ : t v₁]`. Some equivariant complex class of
degree two on `Y` restricts to the equivariant parameter along every equivariant map with the
constant value `[1 : 0]`, and to zero along every equivariant map with the constant value
`[0 : 1]`. -/
@[blueprint "borel_projective_line_degree_two_class"]
theorem exists_borelLine_degree_two_class {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (h : Projectivization ℂ (Fin 2 → ℂ) ≃ₜ Y)
    (hact : ∀ (t : ℂˣ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
      (hv' : (![v 0, t * v 1] : Fin 2 → ℂ) ≠ 0),
      t • h (Projectivization.mk ℂ v hv) = h (Projectivization.mk ℂ ![v 0, t * v 1] hv'))
    (hne : ∀ i : Fin 2, (Pi.single i (1 : ℂ) : Fin 2 → ℂ) ≠ 0) :
    ∃ u : borelCohomology (ModuleCat.of ℂ ℂ) Y 2,
      (∀ (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (f : C(F, Y))
        (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y),
        (∀ y, f y = h (Projectivization.mk ℂ _ (hne 0))) →
          (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom u = borelLambda F ℂ 2) ∧
      ∀ (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (f : C(F, Y))
        (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y),
        (∀ y, f y = h (Projectivization.mk ℂ _ (hne 1))) →
          (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2).hom u = 0 := by
  obtain ⟨Φ, hΦ⟩ := exists_borelLine_to_projectiveThreeSpace h hact
  let H := TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 3
  let Ψ : borelApproximation Y 2 ⟶ TopCat.of (TauCeti.ComplexProjectiveSpace 3) :=
    TopCat.ofHom ⟨fun x => H.symm (Φ x), H.symm.continuous.comp Φ.continuous⟩
  have hmk : ∀ {v w : Fin 4 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0), v = w →
      Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw := by
    intro v w hv hw hvw
    subst hvw
    rfl
  have hsurj : ∀ (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (x : borelApproximation F 2),
      ∃ (e : Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) (y : F),
        (TauCeti.BalancedProduct.mk ℂˣ e y : borelApproximation F 2) = x := by
    intro F _ _ _ x
    let E := Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)
    obtain ⟨⟨e, y⟩, he⟩ := (isOpenQuotientMap_balancedProductMk (G := ℂˣ)
      (E := E) (A := F)).surjective x
    exact ⟨e, y, he⟩
  have hcomp : ∀ {A B C : TopCat.{0}} (f : A ⟶ B) (g : B ⟶ C)
      (c : C.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) f 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) g 2).hom c) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (f ≫ g) 2).hom c := fun f g c =>
    (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp f g 2) c).symm
  refine ⟨(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) Ψ 2).hom (weightOneChernClass 3), ?_, ?_⟩
  · intro F _ _ _ f hf hy
    have hsq : borelApproximationMap f hf 2 ≫ Ψ =
        TopCat.ofHom (finiteModelProjectiveProjection F 2) ≫
          TopCat.ofHom (TauCeti.ComplexProjectiveSpace.inclusion 2) := by
      apply TopCat.ext
      intro x
      obtain ⟨e, y, rfl⟩ := hsurj F x
      apply H.injective
      have h1 : borelApproximationMap f hf 2 (TauCeti.BalancedProduct.mk ℂˣ e y) =
          TauCeti.BalancedProduct.mk ℂˣ e (h (Projectivization.mk ℂ _ (hne 0))) :=
        (borelApproximationMap_mk f hf 2 e y).trans (congrArg _ (hy y))
      refine (H.apply_symm_apply _).trans ?_
      refine (congrArg Φ h1).trans ((hΦ e _ (hne 0)).trans ?_)
      refine (homeomorph_inclusion_projection_mk F e y _ (scaledCons_ne_zero e.2 (hne 0))
        (fun i => ?_) rfl).symm
      match i with
      | 0 => exact one_mul _
      | 1 => exact one_mul _
      | 2 => exact one_mul _
    rw [borelRestriction_eq_singularCohomologyMap]
    refine (hcomp _ _ _).trans ?_
    rw [hsq]
    refine (hcomp _ _ _).symm.trans ?_
    rw [weightOneChernClass_pullback_succ 2]
    exact (borelLambda_component_two_eq F).symm
  · intro F _ _ _ f hf hy
    have hz : (![0, 0, 0, 1] : Fin 4 → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h 3)
    have hsq : borelApproximationMap f hf 2 ≫ Ψ =
        TopCat.const (H.symm (Projectivization.mk ℂ _ hz)) := by
      apply TopCat.ext
      intro x
      obtain ⟨e, y, rfl⟩ := hsurj F x
      have h1 : borelApproximationMap f hf 2 (TauCeti.BalancedProduct.mk ℂˣ e y) =
          TauCeti.BalancedProduct.mk ℂˣ e (h (Projectivization.mk ℂ _ (hne 1))) :=
        (borelApproximationMap_mk f hf 2 e y).trans (congrArg _ (hy y))
      refine congrArg H.symm ((congrArg Φ h1).trans ((hΦ e _ (hne 1)).trans ?_))
      refine hmk _ _ (funext fun j => ?_)
      match j with
      | 0 => exact zero_mul _
      | 1 => exact zero_mul _
      | 2 => exact zero_mul _
      | 3 => rfl
    rw [borelRestriction_eq_singularCohomologyMap]
    refine (hcomp _ _ _).trans ?_
    rw [hsq, TopCat.singularCohomologyMap_const_eq_zero _ two_ne_zero]
    rfl

end HodgeAtoms
