module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
public import HodgeAtoms.Nodes.«def».qrr_flow.three.eval
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_class

import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective
import HodgeAtoms.Nodes.«def».qrr_flow.grr.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.freeLineEuler
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

public noncomputable section
open scoped DirectSum
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack QRR

/-- A homogeneous even factor at any insertion may be placed at the right
of the external product without a Koszul sign. -/
theorem qrrFlowGRREvenCup (X Z : TopCat.{0}) (n : ℕ) (f : Fin n → (Z ⟶ X))
    (i : Fin n) {q : ℕ} (hq : Even q)
    (D : X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)
    (a : Fin n → OrdinaryCohomologyRing X ℂ) :
    externalCupProduct ℂ n f (Function.update a i (a i * DirectSum.of _ q D)) =
      externalCupProduct ℂ n f a * ordinaryCohomologyPullback ℂ (f i).hom (DirectSum.of _ q D) := by
  rw [(ordinaryCohomologyRing_commute_of_even X hq D (a i)).eq,
    externalCupProduct_update_mul_even ℂ n f i hq D a]
  let Hz := fun d : ℕ => ↥(Z.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)
  have h : ordinaryCohomologyPullback ℂ (f i).hom (DirectSum.of _ q D) =
      DirectSum.of Hz q (TopCat.singularCohomologyMap (f i) q D) :=
    (Stack.ordinaryCohomologyPullback_lof ℂ (f i) q D).trans (DirectSum.lof_eq_of _ _ _ _ _)
  rw [h]
  exact (ordinaryCohomologyRing_commute_of_even Z hq _ _).eq.symm

/-- The Chow character pulled back from any factor acts on a product
cycle pairing by the singular character in the selected insertion. -/
theorem qrrFlowGRRChernPairing {ar : ℕ} (pos : Fin ar) (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) (k : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (a : Fin ar → CohomologyRing F) (m : ℤ) :
    let T := schemePower F.over ar
    let S : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    let p : StackInGroupoids.Hom S.X (schemeStack F.scheme) :=
      schemeStackMap (Limits.WidePullback.π (fun _ : Fin ar => F.over.hom) pos)
    letI : AlgebraicGeometry.IsIntegral T.left := (schemePower_projective_integral F ar).1
    letI : IsLocallyNoetherian T.left := (schemePower_projective_integral F ar).2.1
    letI : IsProjective T.hom := (schemePower_projective_integral F ar).2.2.1
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F ar).2.2.2.1
    let pair := fun (b : Fin ar → CohomologyRing F) (d : ℤ) (x : rationalChowGroup S.X d) =>
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T))
        (externalCupProduct ℂ ar (schemePowerProjTop F.over ar) b)
        (projectiveCycleClassTotal T d
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left d).toIntLinearMap x))
    ∀ (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S) (x : rationalChowGroup S.X m),
      pair a (m - (k : ℤ)) ((dmStackChernCharacter S hS).1
        (stackFiniteLocallyFree_pullback p E) r (stackFiniteLocallyFree_pullback_rank p E r hr) k m x) =
      pair (Function.update a pos (a pos * bundleChernCharacter F V k)) m x := by
  intro T S p pair hS x
  let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
    ⟨V, (FiniteLocallyFreeSheaf.isConstantRank_iff V r).mpr hV⟩
  let c := fun i : ℕ => DirectSum.of (cohomologyPart F) (2 * i)
    ((algebraicBundleSingularChernCharacter F.over r V' ℂ).1 i)
  have hc : c 0 = 1 := algebraicBundleSingularChernCharacter_zero_term_eq_one F.over r V'
  refine qrrFlowGRRChernGenerators pos F V k E r hr hV a m hS ?_ x
  intro i w b y
  let Q := fun (j : ℕ) (z : ℤ) (u : rationalChowGroup S.X z) =>
    pair (Function.update a pos (b * c j)) z u
  let D : ∀ z, rationalChowGroup S.X z →ₗ[ℚ] ℂ := fun z =>
    { toFun := pair (Function.update a pos (b)) z
      map_add' := by intros; simp only [pair, map_add]
      map_smul' := by intros; simp only [pair, map_rat_smul, RingHom.id_apply] }
  let E' := stackFiniteLocallyFree_pullback p E
  have hrE := stackFiniteLocallyFree_pullback_rank p E r hr
  refine qrrFlowSegrePairing S hS E' r hrE D Q ?_ ?_ (i.val + 1) i.isLt w y
  · intro z u
    dsimp only [Q]
    rw [hc, mul_one]
    rfl
  intro n hn hnr z u
  refine qrrFlowHyperplane S hS E' r hrE Q ?_ n hn hnr z u ?_
  · intro j l
    simp only [Q, pair, map_zero]
  obtain ⟨atlas⟩ := exists_topologicalVectorBundleOnPointsAtlas F.over r V'
  have hl := qrrFlowGRRSegreLift pos F V E r hr hV e atlas (by omega) hS z u
  obtain ⟨Z, hI, hN, hP, hft, d, hd, h₂, hcount, f, hf, hZ, B, hB, hi, L, he, g, t,
    hg, hξ, ht⟩ := hl
  let W := (topologicalVectorBundleOnPoints F.over r V' atlas).Fiber
  let P := SymplecticGeometry.Bundle.ProjectiveBundle ℂ (Fin r → ℂ) W
  let π : TopCat.of P ⟶ TopCat.of (ComplexPoint F.over) :=
    TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ (Fin r → ℂ) W)
  obtain ⟨A, hA⟩ := qrrFlowGRRProjectivePairing pos F Z d hZ B hB L he _ t f π.hom g _ hg hξ
    (externalCupProduct ℂ ar (schemePowerProjTop F.over ar) (Function.update a pos b))
  have hrel := qrrFlowProjectiveRelation F r V' atlas (n - 1)
  have hsum := congrArg A hrel
  rw [map_sum, map_zero] at hsum
  refine Eq.trans (Finset.sum_congr rfl ?_) hsum
  intro j hj
  have hp (v : CohomologyRing F) :
      ordinaryCohomologyPullback ℂ π.hom v =
      (DirectSum.map fun l => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) π l).hom.toAddMonoidHom) v := by
    change (ordinaryCohomologyPullback ℂ π.hom).toLinearMap v = _
    rw [ordinaryCohomologyPullback_toLinearMap]
    rfl
  have ha := hA (c j) (r - j + (n - 1))
  rw [hp] at ha
  refine Eq.trans ?_ ha
  dsimp only [Q, pair, E']
  rw [ht (r - j + (n - 1))]
  have hcup := qrrFlowGRREvenCup (TopCat.of (ComplexPoint F.over)) (TopCat.of (ComplexPoint T))
    ar (schemePowerProjTop F.over ar) pos (even_two_mul j)
    ((algebraicBundleSingularChernCharacter F.over r V' ℂ).1 j) (Function.update a pos b)
  rw [Function.update_self, Function.update_idem] at hcup
  rw [show externalCupProduct ℂ ar (schemePowerProjTop F.over ar) (Function.update a pos (b * c j)) =
      _ from hcup]

end HodgeAtoms
