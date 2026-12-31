module
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.split_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.fixed_rank_determinant_short_exact_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.system_rank
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TensorTotalComplex

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- A line splitting of the vertical term determines its rank and
splits the pulled back determinant into vertical and base factors. -/
theorem verticalDeterminantSequence {X Y B : Scheme.{0}} (x : X)
    (c : X ⟶ Y) (b : X ⟶ B) {n m d : ℕ}
    (V : FiniteLocallyFreeSheaf X) (L : Fin n → InvertibleSheaf X)
    (e : V.obj ≅ ⨁ fun j => (L j).obj)
    (T : FiniteLocallyFreeSheaf.FixedRank Y d)
    (U : FiniteLocallyFreeSheaf.FixedRank B m)
    (S : ShortComplex X.Modules) (hs : S.ShortExact)
    (i : S.X₁ ≅ V.obj) (j : S.X₂ ≅ (Scheme.Modules.pullback c).obj T.obj.obj)
    (l : S.X₃ ≅ (Scheme.Modules.pullback b).obj U.obj.obj) :
    ∃ A : FiniteLocallyFreeSheaf.FixedRank X n, A.obj = V ∧
      Nonempty ((InvertibleSheaf.pullback c).obj ((FiniteLocallyFreeSheaf.determinant Y d).obj T) ≅
        InvertibleSheaf.tensorProduct ((FiniteLocallyFreeSheaf.determinant X n).obj A)
          ((InvertibleSheaf.pullback b).obj ((FiniteLocallyFreeSheaf.determinant B m).obj U))) := by
  have h := Stacks.Chow.isFiniteLocallyFreeOfRank_biproduct n (Fintype.card_fin n)
    (fun j => (L j).obj) (fun _ => 1) (fun j => Stack.rank_one_of_invertibleSheaf (L j))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  let A : FiniteLocallyFreeSheaf.FixedRank X n := ⟨V,
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr
      (Stack.rank_eq_of_isFiniteLocallyFreeOfRank_sheaf V n
        (Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso e.symm h))⟩
  let M := (FiniteLocallyFreeSheaf.FixedRank.pullback c).obj T
  let N := (FiniteLocallyFreeSheaf.FixedRank.pullback b).obj U
  obtain ⟨f, g, hfg, hex⟩ := exists_shortExact_of_iso hs i.symm
    (show M.obj.obj ≅ S.X₂ from eqToIso
      ((congrArg ObjectProperty.FullSubcategory.obj
        (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj c T)).trans
        (FiniteLocallyFreeSheaf.pullback_obj_obj c T.obj)) ≪≫ j.symm)
    (show N.obj.obj ≅ S.X₃ from eqToIso
      ((congrArg ObjectProperty.FullSubcategory.obj
        (FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj b U)).trans
        (FiniteLocallyFreeSheaf.pullback_obj_obj b U.obj)) ≪≫ l.symm)
  have hr : d = n + m := by
    have hr := FiniteLocallyFreeSheaf.rank_apply_of_shortExact
      (E := A.obj) (F := M.obj) (G := N.obj) hex x
    rw [(FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp M.property x,
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp A.property x,
      (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp N.property x] at hr
    exact hr
  obtain ⟨φ⟩ := fixedRankDeterminantShortExactIso hr A M N f g hfg hex
  exact ⟨A, rfl, ⟨(FiniteLocallyFreeSheaf.pullbackDeterminantIso c d).app T ≪≫ φ ≪≫
    InvertibleSheaf.tensorProductCongrRight
      ((FiniteLocallyFreeSheaf.pullbackDeterminantIso b m).app U).symm⟩⟩

end HodgeAtoms
