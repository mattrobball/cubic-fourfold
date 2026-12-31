module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».line_bundle_section_divisor
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.whole_cap

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

namespace HodgeAtoms

/-- The order of the local scalar of a section is the coefficient of the divisor of a rational
trivialization plus the order of the section read in that trivialization. -/
private theorem ord_coordinate_eq {W : Scheme.{0}} [AlgebraicGeometry.IsIntegral W]
    [IsLocallyNoetherian W] (M : W.Modules) [SheafOfModules.isInvertible W M] {U : W.Opens}
    (e : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ M.over U)
    (hU : Dense (U : Set W)) (s : Γ(M, ⊤)) (f : W.functionFieldˣ)
    (hf : (f : W.functionField) = Scheme.Modules.rationalFunction M e hU ⊤ s)
    (V : W.Opens) [Nonempty V]
    (t : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ M.over V)
    {x : W} (hx : x ∈ V) :
    W.ord (W.germToFunctionField V (Scheme.Modules.trivializationCoordinate M t (𝟙 V)
        (M.presheaf.map (homOfLE (show V ≤ (⊤ : W.Opens) from le_top)).op s))) x =
      HodgeAtoms.Chow.rationalSectionDivisor M e hU x + W.ord (f : W.functionField) x := by
  set q : Γ(M, V) := M.presheaf.map (homOfLE (show V ≤ (⊤ : W.Opens) from le_top)).op s
  set c : Γ(W, V) := Scheme.Modules.trivializationCoordinate M t (𝟙 V) q
  set b : W.functionFieldˣ := Scheme.Modules.trivializationGeneratorRationalUnit M e hU t with hb
  have hsection : q = c • M.presheaf.map (𝟙 V).op (Scheme.Modules.trivializationGenerator M t) :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M t (𝟙 V) q
  have hgen : Scheme.Modules.rationalFunction M e hU V
      (M.presheaf.map (𝟙 V).op (Scheme.Modules.trivializationGenerator M t)) =
        (b : W.functionField) :=
    (Scheme.Modules.rationalFunction_map M e hU (𝟙 V)
      (Scheme.Modules.trivializationGenerator M t)).trans
      (Scheme.Modules.coe_trivializationGeneratorRationalUnit M e hU t).symm
  have hrat : (f : W.functionField) = W.germToFunctionField V c * (b : W.functionField) := by
    rw [hf, ← hgen, ← Scheme.Modules.rationalFunction_smul M e hU V c, ← hsection]
    exact (Scheme.Modules.rationalFunction_map M e hU
      (homOfLE (show V ≤ (⊤ : W.Opens) from le_top)) s).symm
  have hc : W.germToFunctionField V c ≠ 0 := fun h => f.ne_zero (by rw [hrat, h, zero_mul])
  rw [HodgeAtoms.Chow.rationalSectionDivisor_apply M e hU t hx, hrat,
    Scheme.ord_mul hc b.ne_zero, Units.val_inv_eq_inv_val, Scheme.ord_inv, ← hb]
  ring

/-- On a smooth connected projective complex variety, the first Chern cap of the fundamental cycle
is the class of the Weil divisor of any nonzero section, written over a finite list of prime
divisors that contains its support. -/
theorem cyclesChernCap_eq_sum_sectionDivisor (k : ℕ) (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left]
    [SmoothOfRelativeDimension (k + 1) X.hom] [IsProjective X.hom] [ConnectedSpace X.left]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (L : InvertibleSheaf X.left) (s : Γ(L.obj, ⊤)) (hs : s ≠ 0)
    (hgen : genericPoint X.left ∈ pointsOfDimension X.left ((k : ℤ) + 1))
    (m : ℕ) (E : Fin m → CodimensionOnePoint X.left) (hinj : Function.Injective E)
    (hE : ∀ E₀ : CodimensionOnePoint X.left,
      WeilDivisor.coeff (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1)
        L.obj s hs) E₀ ≠ 0 → ∃ j, E j = E₀)
    (hdim : ∀ j, (E j : X.left) ∈ pointsOfDimension X.left (k : ℤ)) :
    haveI := L.property
    HodgeAtoms.Chow.cyclesChernCap ℂ L.obj
        ⟨Function.locallyFinsuppWithin.single (genericPoint X.left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hgen⟩ =
      ∑ j, WeilDivisor.coeff (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1)
          L.obj s hs) (E j) •
        cycleClass ⟨Function.locallyFinsuppWithin.single (E j : X.left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hdim j)⟩ := by
  have := L.property
  have : AlgebraicGeometry.IsNoetherian X.left := AlgebraicGeometry.isNoetherian_of_isProjective X
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := k + 1) (f := X.hom)
  have : ∀ x : X.left, IsRegularLocalRing (X.left.presheaf.stalk x) :=
    fun x => TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.hom x
  set D := OfflineLineSectionDivisor.lineBundleSectionDivisor (d := k + 1) L.obj s hs with hD
  obtain ⟨U, -, hU, ⟨e⟩⟩ := TauCeti.SheafOfModules.exists_dense_open_trivialization L.obj
  let f : X.left.functionFieldˣ := Units.mk0 (Scheme.Modules.rationalFunction L.obj e hU ⊤ s)
    fun h => hs ((Scheme.Modules.rationalFunction_eq_zero_iff L.obj e hU ⊤ s).mp h)
  rw [cyclesChernCap_genericPoint X.left L.obj e hU hgen]
  have hsum : (∑ j, WeilDivisor.coeff D (E j) •
      cycleClass ⟨Function.locallyFinsuppWithin.single (E j : X.left) (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension (hdim j)⟩) =
      cycleClass (∑ j, WeilDivisor.coeff D (E j) •
        (⟨Function.locallyFinsuppWithin.single (E j : X.left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hdim j)⟩ :
          cyclesOfDimension X.left (k : ℤ))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_zsmul _ _ _).symm
  rw [hsum]
  refine (cycleClass_eq_cycleClass_iff.mpr (mem_ratEquiv_of_coe_eq_map_div (𝟙 X.left)
    hgen f ?_)).symm
  have hmap : AlgebraicCycle.map (𝟙 X.left) Order.height Order.height (AlgebraicCycle.div f) =
      AlgebraicCycle.div f := AlgebraicCycle.map_id _ _
  rw [hmap, AddSubgroup.coe_sub, sub_eq_iff_eq_add']
  ext x
  rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, AlgebraicCycle.div_apply]
  have hval : ((∑ j, WeilDivisor.coeff D (E j) •
        (⟨Function.locallyFinsuppWithin.single (E j : X.left) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hdim j)⟩ :
          cyclesOfDimension X.left (k : ℤ)) : cyclesOfDimension X.left (k : ℤ)) :
        AlgebraicCycle X.left ℤ) x =
      ∑ j, WeilDivisor.coeff D (E j) * (if (E j : X.left) = x then 1 else 0) := by
    refine (congrArg (fun F : AlgebraicCycle X.left ℤ => F x)
      (map_sum (cyclesOfDimension X.left (k : ℤ)).subtype _ _)).trans ?_
    have happ : ∀ (S : Finset (Fin m)) (F : Fin m → AlgebraicCycle X.left ℤ),
        (∑ j ∈ S, F j) x = ∑ j ∈ S, F j x := fun S F => by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    refine (happ _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    change WeilDivisor.coeff D (E j) •
      Function.locallyFinsuppWithin.single (E j : X.left) (1 : ℤ) x = _
    rw [Function.locallyFinsuppWithin.single_apply, smul_eq_mul]
    simp only [eq_comm]
  refine hval.trans ?_
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  by_cases hx : Order.coheight x = 1
  · have hc := (OfflineLineSectionDivisor.lineBundleSectionDivisor_coeff (k := k) L.obj s hs
      V t V t ⟨x, hx⟩ hxV hxV).1
    have h2 := ord_coordinate_eq L.obj e hU s f rfl V t hxV
    refine Eq.trans ?_ (hc.trans h2)
    by_cases hj : ∃ j, E j = ⟨x, hx⟩
    · obtain ⟨j, hj⟩ := hj
      have hxj : (E j : X.left) = x := congrArg Subtype.val hj
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left hxj, mul_one, hj]
      · intro i _ hij
        rw [ite_eq_right fun h => hij (hinj (Subtype.ext (h.trans hxj.symm))), mul_zero]
      · exact fun h => (h (Finset.mem_univ j)).elim
    · have h0 : WeilDivisor.coeff D ⟨x, hx⟩ = 0 := by
        by_contra h
        exact hj (hE _ h)
      refine (Finset.sum_eq_zero fun j _ => ?_).trans h0.symm
      rw [ite_eq_right fun h => hj ⟨j, Subtype.ext h⟩, mul_zero]
  · rw [HodgeAtoms.Chow.rationalSectionDivisor_apply L.obj e hU t hxV,
      Scheme.ord_eq_zero_of_coheight_neq_one hx, Scheme.ord_eq_zero_of_coheight_neq_one hx,
      add_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right fun h : (E j : X.left) = x => hx (h ▸ (E j).2), mul_zero]

end HodgeAtoms
