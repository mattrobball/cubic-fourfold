module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import Other.AlgebraicGeometry.Hodge.Filtration
public import Other.AlgebraicGeometry.Cycle.FundamentalClass
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveParacompact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.point_cycle_hodge_class
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import Other.AlgebraicGeometry.Cycle.Support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.Topology.Sheaves.Flasque.Basic

/-! # Poincaré duals of algebraic cycle classes have Hodge type `(p,p)` -/

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open CategoryTheory TauCeti.AlgebraicGeometry.Chow
open scoped BigOperators

namespace HodgeAtoms

open Classical in
/-- The Poincaré dual of the cycle class of every rational Chow class is a rational Hodge class,
and it vanishes when the dimension is negative or larger than that of the variety. -/
@[blueprint "cycle_class_type_pp"]
theorem cycleClass_mem_hodgeClasses
    (X : SmoothProjectiveComplexVariety) (m : ℕ) (k : ℤ)
    [SmoothOfRelativeDimension m X.over.hom] :
    letI : IsLocallyNoetherian X.over.left :=
      inferInstanceAs (IsLocallyNoetherian X.scheme)
    letI : LocallyOfFiniteType (X.over.left ↘ Spec ↧ℂ) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    letI : ∀ U : TopologicalSpace.Opens (ComplexPoint X.over), ParacompactSpace U :=
      openParacompactSpace X.over
    let p : ℤ := (m : ℤ) - k
    let A := TensorProduct ℤ ℚ (ChowGroup X.scheme k)
    let cycleClassPD := projectiveCohomologicalClass X.over m k
    (∀ hk : 0 ≤ k ∧ k ≤ (m : ℤ),
      let T := TopCat.of (ComplexPoint X.over)
      let cochainComparison := Classical.choose (betti_hc_cochain_comparison ℚ)
      let cohomologyComparison :=
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ)
          (2 * p.toNat)).mapIso (cochainComparison T)
      let degreeEq : 2 * (m : ℤ) - 2 * k = ((2 * p.toNat : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Int.toNat_of_nonneg (sub_nonneg.mpr hk.2)]
        omega
      let singularClass (a : A) :
          T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * p.toNat) :=
        Eq.mp (congrArg (fun n : ℤ => ↥(show ModuleCat ℚ from match n with
          | .ofNat d => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
          | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ))) degreeEq) (cycleClassPD a)
      let sheafClass (a : A) :=
        (rationalCohomologyLinearEquivSingularCohomology X.over (2 * p.toNat)).symm
          (cohomologyComparison.hom.hom (singularClass a))
      ∀ a : A, sheafClass a ∈ hodgeClasses ℚ X.over p.toNat) ∧
    ((k < 0 ∨ (m : ℤ) < k) →
      (∀ a : A, a = 0 ∧ cycleClassPD a = 0) ∧ hodgePiece X.over p p (2 * p) = ⊥) := by
  constructor
  · intro hk T cochainComparison cohomologyComparison degreeEq singularClass sheafClass
    let : IsLocallyNoetherian X.over.left :=
      inferInstanceAs (IsLocallyNoetherian X.scheme)
    let : LocallyOfFiniteType (X.over.left ↘ Spec ↧ℂ) :=
      inferInstanceAs (LocallyOfFiniteType X.structureMap)
    let : ∀ U : TopologicalSpace.Opens (ComplexPoint X.over), ParacompactSpace U :=
      openParacompactSpace X.over
    -- The class map is `ℚ`-linear: the degree cast is transported along an equality.
    let V : ℤ → ModuleCat ℚ := fun n => show ModuleCat ℚ from match n with
      | .ofNat d => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) d
      | .negSucc _ => ModuleCat.of ℚ ↥(⊥ : Submodule ℚ ℚ)
    have hcast : ∀ (N M : ℤ) (h : N = M)
        (f : TensorProduct ℤ ℚ (ChowGroup X.scheme k) →ₗ[ℚ] V N),
        ∃ g : TensorProduct ℤ ℚ (ChowGroup X.scheme k) →ₗ[ℚ] V M,
          ∀ a, g a = Eq.mp (congrArg (fun n : ℤ => ↥(V n)) h) (f a) := by
      rintro N _ rfl f
      exact ⟨f, fun _ => rfl⟩
    obtain ⟨g, hg⟩ := hcast _ _ degreeEq (projectiveCohomologicalClass X.over m k)
    let g' : TensorProduct ℤ ℚ (ChowGroup X.scheme k) →ₗ[ℚ]
        T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
          (2 * ((m : ℤ) - k).toNat) := g
    let L := (rationalCohomologyLinearEquivSingularCohomology X.over
        (2 * ((m : ℤ) - k).toNat)).symm.toLinearMap ∘ₗ
      cohomologyComparison.hom.hom ∘ₗ g'
    have hL : ∀ a, L a = sheafClass a := fun a =>
      congrArg (fun y => (rationalCohomologyLinearEquivSingularCohomology X.over
        (2 * ((m : ℤ) - k).toNat)).symm (cohomologyComparison.hom.hom y)) (hg a)
    have hsingle : ∀ (x : X.scheme) (hdim : x ∈ pointsOfDimension X.scheme k),
        L ((1 : ℚ) ⊗ₜ[ℤ] cycleClass ⟨Function.locallyFinsuppWithin.single x 1,
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hdim⟩) ∈
          hodgeClasses ℚ X.over ((m : ℤ) - k).toNat := by
      intro x hdim
      have h := poincareDual_single_mem_hodgeClasses X m k hk x hdim
      refine Eq.mpr (congrArg (· ∈ hodgeClasses ℚ X.over ((m : ℤ) - k).toNat) (hL _)) ?_
      set_option maxRecDepth 20000 in
      exact h
    · intro a
      rw [← hL]
      induction a using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul q z =>
        obtain ⟨c, rfl⟩ := cycleClass_surjective z
        have hsmul : q ⊗ₜ[ℤ] cycleClass c = q • ((1 : ℚ) ⊗ₜ[ℤ] cycleClass c) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hsmul, map_smul]
        refine Submodule.smul_mem _ q ?_
        -- A cycle is a finite integer combination of its components.
        let g₀ : X.scheme → cyclesOfDimension X.scheme k := fun x =>
          if hx : x ∈ pointsOfDimension X.scheme k then
            ⟨Function.locallyFinsuppWithin.single x 1,
              HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩
          else 0
        have hfin : c.val.support.Finite :=
          algebraicCycle_support_finite (X := X.over) c.val
        have hg₀ : ∀ x ∈ c.val.support, ∀ y,
            (g₀ x).val y = if y = x then 1 else 0 := by
          intro x hx y
          have hxp := mem_cyclesOfDimension_iff.mp c.property hx
          simp only [g₀, dite_eq_left hxp, Function.locallyFinsuppWithin.single_apply]
        have hc : c = ∑ x ∈ hfin.toFinset, c.val x • g₀ x := by
          let evalY (y : X.scheme) : cyclesOfDimension X.scheme k →+ ℤ :=
            { toFun := fun d => d.val y, map_zero' := rfl, map_add' := fun _ _ => rfl }
          apply Subtype.ext
          apply Function.locallyFinsuppWithin.ext
          intro y
          change evalY y c = evalY y (∑ x ∈ hfin.toFinset, c.val x • g₀ x)
          rw [map_sum]
          simp only [map_zsmul]
          by_cases hy : y ∈ hfin.toFinset
          · rw [Finset.sum_eq_single y]
            · have hys : y ∈ c.val.support := hfin.mem_toFinset.mp hy
              change c.val y = c.val y • (g₀ y).val y
              rw [hg₀ y hys y, ite_eq_left rfl, smul_eq_mul, mul_one]
            · intro b hb hby
              have hbs : b ∈ c.val.support := hfin.mem_toFinset.mp hb
              change c.val b • (g₀ b).val y = 0
              rw [hg₀ b hbs y, ite_eq_right (Ne.symm hby), smul_zero]
            · exact fun h => absurd hy h
          · have hyz : c.val y = 0 := by
              by_contra h
              exact hy (hfin.mem_toFinset.mpr h)
            rw [Finset.sum_eq_zero]
            · exact hyz
            · intro b hb
              have hbs : b ∈ c.val.support := hfin.mem_toFinset.mp hb
              have hby : y ≠ b := fun h => hy (h ▸ hb)
              change c.val b • (g₀ b).val y = 0
              rw [hg₀ b hbs y, ite_eq_right hby, smul_zero]
        rw [hc, map_sum, TensorProduct.tmul_sum, map_sum]
        refine Submodule.sum_mem _ fun x hx => ?_
        rw [map_zsmul, TensorProduct.tmul_smul, map_zsmul]
        refine zsmul_mem ?_ _
        have hxs : x ∈ c.val.support := hfin.mem_toFinset.mp hx
        have hxp := mem_cyclesOfDimension_iff.mp c.property hxs
        have hgx : g₀ x = ⟨Function.locallyFinsuppWithin.single x 1,
            HodgeAtoms.Chow.single_mem_cyclesOfDimension hxp⟩ := dite_eq_left hxp
        rw [hgx]
        exact hsingle x hxp
  · intro hk
    constructor
    · intro a
      let : Subsingleton (ChowGroup X.scheme k) := by
        rcases hk with hk | hk
        · exact ChowGroup.subsingleton_of_neg X.scheme hk
        · suffices ∀ z : ChowGroup X.scheme k, z = 0 from
            ⟨fun z w => (this z).trans (this w).symm⟩
          intro z
          obtain ⟨c, rfl⟩ := cycleClass_surjective z
          have hc : c = 0 := by
            apply Subtype.ext
            apply Function.locallyFinsuppWithin.ext
            intro x
            by_contra hx
            have hxSupport : x ∈ c.val.support := by simpa using hx
            obtain ⟨r, hr, hcast⟩ :=
              mem_pointsOfDimension.mp (mem_cyclesOfDimension_iff.mp c.property hxSupport)
            have hle := Order.height_le_krullDim x
            have hdim : Order.krullDim X.scheme = m :=
              SmoothOfRelativeDimension.orderKrullDim_eq_complex (f := X.over.hom) (d := m)
            rw [hr, hdim] at hle
            have hrm : r ≤ m := by exact_mod_cast hle
            omega
          rw [hc, map_zero]
      have ha : a = 0 := Subsingleton.elim a 0
      exact ⟨ha, by rw [ha, map_zero]⟩
    · rcases hk with hk | hk
      · apply hodgePiece_eq_bot_of_lt
        rw [SmoothOfRelativeDimension.dim_eq (f := X.over.hom) m]
        omega
      · let p : ℤ := (m : ℤ) - k
        let : HasDerivedCategory (AnalyticAdditiveSheaf X.over) :=
          HasDerivedCategory.standard _
        let L := DerivedCategory.Q.obj (constantIntegerSheafComplexInt X.over)
        let R := DerivedCategory.Q.obj (constantComplexSheafComplexInt X.over)
        let t := DerivedCategory.TStructure.t (C := AnalyticAdditiveSheaf X.over)
        have hL : t.IsLE L 0 :=
          t.isLE_of_iso
            (DerivedCategory.Q.mapIso (constantIntegerSheafComplexIntIsoSingleULift X.over)).symm 0
        have : t.IsGE R 0 := by
          change (DerivedCategory.Q.obj (constantFieldSheafComplexInt ℂ X.over)).IsGE 0
          infer_instance
        have hR := t.isGE_shift R 0 (2 * p) (-(2 * p)) (by omega)
        let e : ComplexConstantCohomology X.over (2 * p) ≃ (L ⟶ R⟦2 * p⟧) :=
          Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X.over) DerivedCategory.Q
        have constantClass_eq_zero (a : ComplexConstantCohomology X.over (2 * p)) : e a = 0 :=
          t.zero_of_isLE_of_isGE (e a) 0 (-(2 * p)) (by omega) hL hR
        refine le_antisymm (fun a _ => ?_) bot_le
        rw [Submodule.mem_bot]
        apply (complexConstantCohomologyDeRhamEquiv X.over (2 * p)).symm.injective
        exact e.injective ((constantClass_eq_zero _).trans (constantClass_eq_zero _).symm)

end HodgeAtoms
