module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.LineBundle
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.rational_comparison
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_private.helpers_0
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

universe u

/-- Let `M` and `Ω` be line bundles on a regular integral curve with a linear comparison `θ` of
their sections over a nonempty open subset. If `θ` sends local basis sections of `M` to local
basis sections of `Ω` times functions with a simple pole at the points of `B` and of order zero
elsewhere, then `M` is isomorphic to `Ω(B)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.iso_twist_of_simple_poles"]
theorem nonempty_iso_twist_of_simple_poles {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hX : ∀ y : X, Order.coheight y ≤ 1) (B : Finset (CodimensionOnePoint X))
    (M Ω : InvertibleSheaf X) (Us : X.Opens) [Nonempty Us]
    (θ : ∀ W : X.Opens, W ≤ Us → Γ(M.obj, W) → Γ(Ω.obj, W))
    (hsmul : ∀ (W : X.Opens) (hW : W ≤ Us) (r : Γ(X, W)) (s : Γ(M.obj, W)),
      θ W hW (r • s) = r • θ W hW s)
    (hmap : ∀ (W W' : X.Opens) (hW : W ≤ Us) (i : W' ⟶ W) (s : Γ(M.obj, W)),
      θ W' (i.le.trans hW) (M.obj.presheaf.map i.op s) = Ω.obj.presheaf.map i.op (θ W hW s))
    (hsurj : ∀ (W : X.Opens) (hW : W ≤ Us), Function.Surjective (θ W hW))
    (hpole : ∀ y : CodimensionOnePoint X, ∃ (V W : X.Opens) (_ : (y : X) ∈ V) (_ : Nonempty W)
      (i : W ⟶ V) (hW : W ≤ Us)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.obj.over V)
      (tΩ : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ Ω.obj.over V)
      (r : Γ(X, W)),
      θ W hW (M.obj.presheaf.map i.op (trivializationGenerator M.obj t)) =
          r • Ω.obj.presheaf.map i.op (trivializationGenerator Ω.obj tΩ) ∧
        (y ∈ B → X.ord (X.germToFunctionField W r) (y : X) = -1) ∧
        (y ∉ B → X.ord (X.germToFunctionField W r) (y : X) = 0)) :
    Nonempty (M.obj ≅ (InvertibleSheaf.tensorProduct Ω
      (SchemeWeilDivisor.toInvertibleSheaf hX (∑ x ∈ B, WeilDivisor.ofPoint x))).obj) := by
  classical
  have : SheafOfModules.isInvertible X M.obj := M.2
  have : SheafOfModules.isInvertible X Ω.obj := Ω.2
  obtain ⟨U, hU, eM, eΩ, hcomp⟩ :=
    exists_rationalFunction_eq_of_comparison M.obj Ω.obj Us θ hsmul hmap hsurj
  obtain ⟨DΩ, hDΩ⟩ := Scheme.Modules.exists_coeff_eq_neg_ord Ω.obj eΩ hU
  have hDM : ∀ (V : X.Opens) [Nonempty V]
      (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.obj.over V)
      (y : CodimensionOnePoint X), (y : X) ∈ V →
      WeilDivisor.coeff (DΩ + ∑ x ∈ B, WeilDivisor.ofPoint x) y =
        -X.ord (trivializationGeneratorRationalUnit M.obj eM hU t : X.functionField) y := by
    intro V _ t y hyV
    obtain ⟨V₀, W, hyV₀, hWne, i, hW, t₀, tΩ, r, hr, hrB, hrB'⟩ := hpole y
    have : Nonempty V₀ := ⟨⟨_, hyV₀⟩⟩
    rw [Chow.ord_trivializationGeneratorRationalUnit_eq M.obj eM hU t t₀ hyV hyV₀]
    have hM : (trivializationGeneratorRationalUnit M.obj eM hU t₀ : X.functionField) =
        X.germToFunctionField W r *
          (trivializationGeneratorRationalUnit Ω.obj eΩ hU tΩ : X.functionField) := by
      rw [coe_trivializationGeneratorRationalUnit, coe_trivializationGeneratorRationalUnit,
        hcomp V₀ W i hW, hr, rationalFunction_smul, rationalFunction_map]
    have hr0 : X.germToFunctionField W r ≠ 0 :=
      left_ne_zero_of_mul (by rw [← hM]; exact Units.ne_zero _)
    rw [hM, X.ord_mul hr0 (Units.ne_zero _), WeilDivisor.coeff_add,
      WeilDivisor.coeff_sum_ofPoint, hDΩ V₀ tΩ y hyV₀]
    by_cases hyB : y ∈ B
    · rw [if_pos hyB, hrB hyB]
      ring
    · rw [if_neg hyB, hrB' hyB]
      ring
  exact ⟨(SchemeWeilDivisor.isoSheafOfCoeffEq hX hDM) ≪≫
    (SchemeWeilDivisor.tensorProductSheafIso hX DΩ
      (∑ x ∈ B, WeilDivisor.ofPoint x)).symm ≪≫
    (TauCeti.SheafOfModules.tensorProductIso _ DΩ.sheaf
      (SchemeWeilDivisor.sheaf (∑ x ∈ B, WeilDivisor.ofPoint x))) ≪≫
    (SheafOfModules.tensorUnderlyingIso DΩ.sheaf
      (SchemeWeilDivisor.sheaf (∑ x ∈ B, WeilDivisor.ofPoint x))).symm ≪≫
    (MonoidalCategory.tensorIso
      (SchemeWeilDivisor.isoSheafOfCoeffEq hX hDΩ).symm
      (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hX
        (∑ x ∈ B, WeilDivisor.ofPoint x))).symm) ≪≫
    (InvertibleSheaf.tensorProductObjIso _ _).symm⟩

end HodgeAtoms
