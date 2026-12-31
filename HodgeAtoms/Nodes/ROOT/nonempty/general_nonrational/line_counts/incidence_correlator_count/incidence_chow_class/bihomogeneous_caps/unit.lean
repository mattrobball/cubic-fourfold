module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.unit_trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Oka.AlgebraicGeometry.ProjectiveSpace.Twist
import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.Data.Finsupp.Weight


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra

lemma proj_o1_pullback_chart_trivs
    {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W]
    (q : W ⟶ (standardProjectiveO1 5).1.left) :
    let P5_std := (standardProjectiveO1 5).1.left
    let O1 := (standardProjectiveO1 5).2.obj
    let M : W.Modules := (Scheme.Modules.pullback q).obj O1
    haveI : SheafOfModules.isInvertible W M := inferInstance
    ∃ (tW : ∀ r : Fin 6,
        _root_.SheafOfModules.free
            (R := W.ringCatSheaf.over (q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r)) PUnit ≅
          M.over (q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r))
      (uW : ∀ r : Fin 6, Γ(W, q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r)ˣ),
      ∀ (r₀ r : Fin 6) (hDense : Dense ((q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀ : W.Opens) : Set W))
        [Nonempty (q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r)],
        haveI : Nonempty (q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀) := hDense.nonempty.to_subtype
        W.germToFunctionField (q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r) (uW r : Γ(W, q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r)) *
          (Scheme.Modules.trivializationGeneratorRationalUnit M (tW r₀) hDense (tW r) :
            W.functionField) =
          W.germToFunctionField (q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀)
            (q.app (ProjectiveSpace.U 5 ℂ r₀) (ProjectiveSpace.xDiv r₀ r)) *
          W.germToFunctionField (q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀) (uW r₀ : Γ(W, q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r₀)) *
          (Scheme.Modules.trivializationGeneratorRationalUnit M (tW r₀) hDense (tW r₀) :
            W.functionField) := by
  intro P5_std O1 M
  let adjQ := Scheme.Modules.pullbackPushforwardAdjunction q
  let uQ := adjQ.unit.app O1
  have hEx : ∀ r : Fin 6,
      ∃ (t : _root_.SheafOfModules.free
            (R := W.ringCatSheaf.over (q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r)) PUnit ≅
          M.over (q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r))
        (u : Γ(W, q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r)ˣ),
        uQ.app (ProjectiveSpace.U 5 ℂ r)
            (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r)
              (MvPolynomial.isHomogeneous_X ℂ r) (ProjectiveSpace.U 5 ℂ r) le_rfl) =
          (u : Γ(W, q ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r)) • Scheme.Modules.trivializationGenerator M t := by
    intro r
    let Ur := ProjectiveSpace.U 5 ℂ r
    let gP : Γ(O1, Ur) :=
      Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r)
        (MvPolynomial.isHomogeneous_X ℂ r) Ur le_rfl
    exact hUnitToMod_triv_unit M (q ⁻¹ᵁ Ur) (uQ.app Ur gP)
      (HodgeAtoms.LineIncidence.hPullUnitIso q O1 M (Iso.refl M) Ur gP (hChartTrivP5_unitIso r))
  choose tW uW htW using hEx
  refine ⟨tW, uW, fun r₀ r hDense _ => ?_⟩
  let Ur := ProjectiveSpace.U 5 ℂ r
  let Ur₀ := ProjectiveSpace.U 5 ℂ r₀
  let Wr := q ⁻¹ᵁ Ur
  let Wr₀ := q ⁻¹ᵁ Ur₀
  let Wrr₀ : W.Opens := q ⁻¹ᵁ (Ur ⊓ Ur₀)
  have hLeL : Wrr₀ ≤ Wr := Set.preimage_mono inf_le_left
  have hLeR : Wrr₀ ≤ Wr₀ := Set.preimage_mono inf_le_right
  have : Nonempty Wr₀ := hDense.nonempty.to_subtype
  have : Nonempty Wrr₀ :=
    Opens.nonempty_coeSort.mpr (hDense.inter_open_nonempty Wr Wr.isOpen (Opens.nonempty_coeSort.mp ‹_›))
  let xDivRes : P5_std.ringCatSheaf.obj.obj (op (Ur ⊓ Ur₀)) :=
    P5_std.presheaf.map (homOfLE inf_le_right : Ur ⊓ Ur₀ ⟶ Ur₀).op (ProjectiveSpace.xDiv r₀ r)
  let gP0Res : O1.val.obj (op (Ur ⊓ Ur₀)) :=
    O1.presheaf.map (homOfLE inf_le_right : Ur ⊓ Ur₀ ⟶ Ur₀).op
      (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r₀)
        (MvPolynomial.isHomogeneous_X ℂ r₀) Ur₀ le_rfl)
  have hP_rel : O1.presheaf.map (homOfLE inf_le_left : Ur ⊓ Ur₀ ⟶ Ur).op
        (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r)
          (MvPolynomial.isHomogeneous_X ℂ r) Ur le_rfl) = xDivRes • gP0Res := by
    apply Proj.twistingSheaf.ext
    intro x
    change (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r) _ Ur le_rfl).val ⟨x.1, x.2.1⟩ =
      (((ProjectiveSpace.xDiv r₀ r).val ⟨x.1, x.2.2⟩).val) *
        (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r₀) _ Ur₀ le_rfl).val ⟨x.1, x.2.2⟩
    simp only [ProjectiveSpace.xDiv, MvPolynomial.awayXDiv]
    erw [Proj.val_awayToSection_mk_apply,
      Proj.twistingSheaf.chartGenerator_apply, Proj.twistingSheaf.chartGenerator_apply]
    rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul,
      show (-1 : ℤ).toNat = 0 from rfl, show (1 : ℤ).toNat = 1 from rfl, pow_zero, pow_one]
    ring
  have hW_rel : (W.presheaf.map (homOfLE hLeL : Wrr₀ ⟶ Wr).op (uW r : Γ(W, Wr))) •
        M.presheaf.map (homOfLE hLeL : Wrr₀ ⟶ Wr).op
          (Scheme.Modules.trivializationGenerator M (tW r)) =
      (W.presheaf.map (homOfLE hLeR : Wrr₀ ⟶ Wr₀).op
          (q.app Ur₀ (ProjectiveSpace.xDiv r₀ r)) *
        W.presheaf.map (homOfLE hLeR : Wrr₀ ⟶ Wr₀).op (uW r₀ : Γ(W, Wr₀))) •
        M.presheaf.map (homOfLE hLeR : Wrr₀ ⟶ Wr₀).op
          (Scheme.Modules.trivializationGenerator M (tW r₀)) := by
    rw [← M.map_smul, ← htW r, mul_smul, ← M.map_smul, ← htW r₀]
    have hNat1 : uQ.app (Ur ⊓ Ur₀) (O1.presheaf.map (homOfLE inf_le_left : Ur ⊓ Ur₀ ⟶ Ur).op
          (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r)
            (MvPolynomial.isHomogeneous_X ℂ r) Ur le_rfl)) =
        M.presheaf.map (homOfLE hLeL : Wrr₀ ⟶ Wr).op
          (uQ.app Ur (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r)
            (MvPolynomial.isHomogeneous_X ℂ r) Ur le_rfl)) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (uQ.val.naturality (homOfLE inf_le_left : Ur ⊓ Ur₀ ⟶ Ur).op))
        (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r)
          (MvPolynomial.isHomogeneous_X ℂ r) Ur le_rfl)
    have hNat2 : uQ.app (Ur ⊓ Ur₀) (O1.presheaf.map (homOfLE inf_le_right : Ur ⊓ Ur₀ ⟶ Ur₀).op
          (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r₀)
            (MvPolynomial.isHomogeneous_X ℂ r₀) Ur₀ le_rfl)) =
        M.presheaf.map (homOfLE hLeR : Wrr₀ ⟶ Wr₀).op
          (uQ.app Ur₀ (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r₀)
            (MvPolynomial.isHomogeneous_X ℂ r₀) Ur₀ le_rfl)) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (uQ.val.naturality (homOfLE inf_le_right : Ur ⊓ Ur₀ ⟶ Ur₀).op))
        (Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X r₀)
          (MvPolynomial.isHomogeneous_X ℂ r₀) Ur₀ le_rfl)
    have hNatQ : q.app (Ur ⊓ Ur₀) xDivRes =
        W.presheaf.map (homOfLE hLeR : Wrr₀ ⟶ Wr₀).op
          (q.app Ur₀ (ProjectiveSpace.xDiv r₀ r)) :=
      congrArg (fun f => f (ProjectiveSpace.xDiv r₀ r))
        (q.c.naturality (homOfLE inf_le_right : Ur ⊓ Ur₀ ⟶ Ur₀).op)
    let gW : M.val.obj (op Wrr₀) := uQ.app (Ur ⊓ Ur₀) gP0Res
    have hSmul : (uQ.app (Ur ⊓ Ur₀) (xDivRes • gP0Res) : M.val.obj (op Wrr₀)) =
        q.app (Ur ⊓ Ur₀) xDivRes • gW :=
      (uQ.val.app (op (Ur ⊓ Ur₀))).hom.map_smul xDivRes gP0Res
    rw [← hNat1, hP_rel, hSmul, ← hNatQ]
    exact congrArg (q.app (Ur ⊓ Ur₀) xDivRes • ·) hNat2
  have h1 := congrArg (Scheme.Modules.rationalFunction M (tW r₀) hDense Wrr₀) hW_rel
  rw [Scheme.Modules.rationalFunction_smul, Scheme.Modules.rationalFunction_smul,
    Scheme.Modules.rationalFunction_map, Scheme.Modules.rationalFunction_map,
    ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
    ← Scheme.Modules.coe_trivializationGeneratorRationalUnit, map_mul] at h1
  have hg1 : W.germToFunctionField Wrr₀
      (W.presheaf.map (homOfLE hLeL : Wrr₀ ⟶ Wr).op (uW r : Γ(W, Wr))) =
      W.germToFunctionField Wr (uW r : Γ(W, Wr)) :=
    W.presheaf.germ_res_apply (homOfLE hLeL) (genericPoint W) _ _
  have hg2 : W.germToFunctionField Wrr₀
      (W.presheaf.map (homOfLE hLeR : Wrr₀ ⟶ Wr₀).op (q.app Ur₀ (ProjectiveSpace.xDiv r₀ r))) =
      W.germToFunctionField Wr₀ (q.app Ur₀ (ProjectiveSpace.xDiv r₀ r)) :=
    W.presheaf.germ_res_apply (homOfLE hLeR) (genericPoint W) _ _
  have hg3 : W.germToFunctionField Wrr₀
      (W.presheaf.map (homOfLE hLeR : Wrr₀ ⟶ Wr₀).op (uW r₀ : Γ(W, Wr₀))) =
      W.germToFunctionField Wr₀ (uW r₀ : Γ(W, Wr₀)) :=
    W.presheaf.germ_res_apply (homOfLE hLeR) (genericPoint W) _ _
  rw [hg1, hg2, hg3] at h1
  exact h1

end HodgeAtoms.IncidenceChowClass
end
end
