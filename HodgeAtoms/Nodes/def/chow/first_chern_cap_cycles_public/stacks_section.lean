module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor

/-! # A rational trivialization as a meromorphic section -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Stacks.Divisors

universe u

/-- The basis section of a rank-one trivialization is a basis of every stalk. -/
theorem isStalkBasis_germ_trivializationGenerator {X : Scheme.{u}} (M : X.Modules) {V : X.Opens}
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ M.over V) (x : X)
    (hx : x ∈ V) : IsStalkBasis M x (M.presheaf.germ V x hx (trivializationGenerator M t)) :=
  isStalkBasis_germ_of_bijective_smul _ (fun V' hV' =>
    (Function.bijective_iff_existsUnique _).2 fun s => by
      obtain ⟨r, hr, hu⟩ :=
        existsUnique_eq_smul_map_trivializationGenerator M t (homOfLE hV') s
      exact ⟨r, hr.symm, fun r' h => hu r' h.symm⟩) x hx

/-- The divisor of a rank-one trivialization on a dense open subset is the divisor of a nonzero
element of the generic stalk. -/
theorem exists_isCoordinateAt_rationalSectionDivisor {W : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] (M : W.Modules) {U : W.Opens}
    (e : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ M.over U)
    (hU : Dense (U : Set W)) [SheafOfModules.isInvertible W M] :
    ∃ s : M.presheaf.stalk (genericPoint W), s ≠ 0 ∧ ∀ x : W, ∃ b : W.functionField,
      IsCoordinateAt M x s b ∧ rationalSectionDivisor M e hU x = W.ord b x := by
  obtain ⟨y, hy⟩ := hU.nonempty
  have hη : genericPoint W ∈ U := genericPoint_mem_of_mem hy
  have : Nonempty U := ⟨⟨y, hy⟩⟩
  let g : M.presheaf.stalk (genericPoint W) :=
    M.presheaf.germ U (genericPoint W) hη (trivializationGenerator M e)
  have hg : IsStalkBasis M (genericPoint W) g :=
    isStalkBasis_germ_trivializationGenerator M e _ hη
  let w : W.functionField := rationalFunction M e hU U (trivializationGenerator M e)
  have hw : w ≠ 0 := (isUnit_rationalFunction_trivializationGenerator M e hU e).ne_zero
  refine ⟨w⁻¹ • g, fun h0 => inv_ne_zero hw (hg.1 ?_), fun x => ?_⟩
  · exact h0.trans (zero_smul W.functionField g).symm
  obtain ⟨V, t, hxV⟩ := exists_mem_trivialization M x
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hηV : genericPoint W ∈ V := genericPoint_mem_of_mem hxV
  have hηI : genericPoint W ∈ V ⊓ U := ⟨hηV, hη⟩
  have : Nonempty (V ⊓ U : W.Opens) := ⟨⟨_, hηI⟩⟩
  let v : W.functionField := rationalFunction M e hU V (trivializationGenerator M t)
  have hv : v ≠ 0 := (isUnit_rationalFunction_trivializationGenerator M e hU t).ne_zero
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M e
    (homOfLE inf_le_right : V ⊓ U ⟶ U)
    (M.presheaf.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op (trivializationGenerator M t))
  let c' : W.functionField := W.germToFunctionField (V ⊓ U) c
  have h1 : v = c' * w := by
    have ha := rationalFunction_map M e hU (homOfLE inf_le_left : V ⊓ U ⟶ V)
      (trivializationGenerator M t)
    have hb := rationalFunction_map M e hU (homOfLE inf_le_right : V ⊓ U ⟶ U)
      (trivializationGenerator M e)
    exact ha.symm.trans ((congrArg (rationalFunction M e hU (V ⊓ U)) hc).trans
      ((rationalFunction_smul M e hU (V ⊓ U) c _).trans (congrArg (c' * ·) hb)))
  have h2 : M.presheaf.germ V (genericPoint W) hηV (trivializationGenerator M t) = c' • g := by
    have ha := M.presheaf.germ_res_apply (homOfLE inf_le_left : V ⊓ U ⟶ V) (genericPoint W) hηI
      (trivializationGenerator M t)
    have hb := M.presheaf.germ_res_apply (homOfLE inf_le_right : V ⊓ U ⟶ U) (genericPoint W) hηI
      (trivializationGenerator M e)
    exact ha.symm.trans ((congrArg (M.presheaf.germ (V ⊓ U) (genericPoint W) hηI) hc).trans
      ((Stacks.AlgebraicGeometry.Scheme.Modules.germ_smul M hηI c _).trans
        (congrArg (c' • ·) hb)))
  refine ⟨v⁻¹, ⟨_, isStalkBasis_germ_trivializationGenerator M t x hxV, ?_⟩, ?_⟩
  · rw [toGenericStalk_germ hxV hηV, h2, smul_smul]
    refine congrArg (· • g) ?_
    have hc' : c' ≠ 0 := left_ne_zero_of_mul (h1 ▸ hv)
    rw [h1]
    field_simp
  · refine (rationalSectionDivisor_apply M e hU t hxV).trans ?_
    rw [Units.val_inv_eq_inv_val, coe_trivializationGeneratorRationalUnit]

end HodgeAtoms.Chow
