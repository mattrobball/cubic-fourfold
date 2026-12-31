module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

/-- Step 2 of the incidence-length Bézout argument: when the incidence zero scheme is finite
    and reduced, each closed point has residue field ℂ and local length one, so the length
    equals the cardinality of the point set. -/
@[blueprint "incidence_length_bezout_reduced_card"]
theorem incidence_length_bezout_reduced_card (a b : ℕ) (hab : a + b = 4)
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (hfin : Finite (incidenceZeroIdeal a b F hhom M N).subscheme)
    (hred : IsReduced (incidenceZeroIdeal a b F hhom M N).subscheme) :
    incidenceZeroLength a b F hhom M N =
      (Nat.card (incidenceZeroIdeal a b F hhom M N).subscheme : ℤ) := by
  classical
  let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  letI : W.Over (Spec (.of ℂ)) :=
    ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
  haveI : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
  haveI : IsLocallyNoetherian W :=
    LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of ℂ))
  haveI : CompactSpace W :=
    (quasiCompact_iff_compactSpace (W ↘ Spec (.of ℂ))).mp inferInstance
  change (Chow.properDegreeOfZeroCycles ℂ W).1
    (TauCeti.AlgebraicGeometry.Chow.cycleClass (Chow.closedSubschemeCycle
      (incidenceZeroIdeal a b F hhom M N).subschemeι 0)) = _
  simp only [Chow.properDegreeOfZeroCycles, Chow.ChowGroup.degree]
  let f := TauCeti.AlgebraicGeometry.Chow.cyclesDegree ℂ W
  have hf : TauCeti.AlgebraicGeometry.Chow.RatEquiv W 0 ≤ f.ker := by
    intro α hα
    change TauCeti.AlgebraicGeometry.Chow.cyclesDegree ℂ W α = 0
    exact Chow.cyclesDegree_eq_zero_of_mem_ratEquiv ℂ α hα
  change TauCeti.AlgebraicGeometry.Chow.ChowGroup.lift f hf
    (TauCeti.AlgebraicGeometry.Chow.cycleClass (Chow.closedSubschemeCycle
      (incidenceZeroIdeal a b F hhom M N).subschemeι 0)) = _
  rw [TauCeti.AlgebraicGeometry.Chow.ChowGroup.lift_cycleClass]
  dsimp only [f]
  let Z := (incidenceZeroIdeal a b F hhom M N).subscheme
  let i := (incidenceZeroIdeal a b F hhom M N).subschemeι
  letI : Finite Z := hfin
  letI : Z.Over (Spec (.of ℂ)) := ⟨i ≫ (W ↘ Spec (.of ℂ))⟩
  haveI : LocallyOfFiniteType i := inferInstance
  haveI : LocallyOfFiniteType (W ↘ Spec (.of ℂ)) := inferInstance
  haveI : LocallyOfFiniteType (Z ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType (i ≫ (W ↘ Spec (.of ℂ)))
    infer_instance
  haveI : i.IsOver (Spec (.of ℂ)) := by
    apply (AlgebraicGeometry.Scheme.Hom.isOver_iff
      (f := i) (S := Spec (.of ℂ))).2
    rfl
  unfold Chow.closedSubschemeCycle
  rw [← TauCeti.AlgebraicGeometry.Chow.cyclesMap_eq_cyclesPushforward
    (k := ℂ) (i := i)]
  rw [TauCeti.AlgebraicGeometry.Chow.cyclesDegree_cyclesMap
    (k := ℂ) (f := i)]
  haveI : JacobsonSpace Z :=
    LocallyOfFiniteType.jacobsonSpace (Z ↘ Spec (.of ℂ))
  haveI : DiscreteTopology Z := instDiscreteTopologyOfFiniteOfJacobsonSpace
  haveI : IsReduced Z := hred
  have hclosed (x : Z) : IsClosed ({x} : Set Z) :=
    by simpa using (isClosed_compl_iff.mpr (isOpen_discrete ({x}ᶜ)))
  have hgeneric (x : Z) : x ∈ genericPoints Z := by
    rw [TauCeti.mem_genericPoints_iff]
    intro y hy
    simpa using hy
  have hcoheight (x : Z) : Order.coheight x = 0 := by
    rw [Order.coheight_eq_zero, isMax_iff_forall_not_lt]
    intro y hy
    have hsp : y ⤳ x := hy.le
    have hEq : y = x := by simpa using hsp
    exact hy.ne hEq.symm
  have hmin (x : Z) : IsMin x :=
    Order.height_eq_zero.mp (AlgebraicGeometry.Scheme.height_of_isClosed (hclosed x))
  have hlength (x : Z) : Module.length (Z.presheaf.stalk x) (Z.presheaf.stalk x) = 1 := by
    let A := Z.presheaf.stalk x
    have hdim : ringKrullDim A = 0 := by
      rw [ringKrullDim_stalk_eq_coheight, hcoheight x]
      rfl
    have : Ring.KrullDimLE 0 A := by
      rw [Ring.krullDimLE_iff, hdim]
      rfl
    haveI : _root_.IsReduced A := AlgebraicGeometry.isReduced_stalk_of_isReduced Z x
    have hfield : IsField A := Ring.KrullDimLE.isField_of_isReduced
    letI : Field A := hfield.toField
    exact Module.length_eq_one_iff.mpr (inferInstance : IsSimpleModule A A)
  have hresidueDegree (x : Z) : (Z ↘ Spec (.of ℂ)).residueDegree x = 1 := by
    let e := AlgebraicGeometry.residueFieldIsoBase (Z ↘ Spec (.of ℂ)) x (hclosed x)
    let s : Spec (.of ℂ) ⟶ Z := Spec.map e.hom ≫ Z.fromSpecResidueField x
    have hs : s ≫ (Z ↘ Spec (.of ℂ)) = 𝟙 _ := by
      calc
        s ≫ (Z ↘ Spec (.of ℂ)) =
            Spec.map e.hom ≫ (Z.fromSpecResidueField x ≫ (Z ↘ Spec (.of ℂ))) := by
              simp [s, Category.assoc]
        _ = Spec.map e.hom ≫ Spec.map e.inv := by
              rw [AlgebraicGeometry.SpecMap_residueFieldIsoBase_inv]
        _ = Spec.map (e.inv ≫ e.hom) := by rw [← Spec.map_comp]
        _ = 𝟙 _ := by simp
    have hpoint : s (IsLocalRing.closedPoint ℂ) = x := by
      change Z.fromSpecResidueField x (Spec.map e.hom (IsLocalRing.closedPoint ℂ)) = x
      exact AlgebraicGeometry.Scheme.fromSpecResidueField_apply x _
    rw [← hpoint]
    exact TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section hs _
  letI := Fintype.ofFinite Z
  rw [TauCeti.AlgebraicGeometry.Chow.cyclesDegree_apply, finsum_eq_sum_of_fintype]
  simp [Z, hresidueDegree, hmin, hgeneric, hlength,
    SchemeFundamentalCyclePreparation.genericComponentLengthCycle]

end HodgeAtoms
