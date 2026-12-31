module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_family
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalTails.TerminalBaseChange
import Mathlib.Analysis.Complex.Polynomial.Basic

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- An integral test meeting a mark with locally trivial torsion lifts maps
into the scheme-theoretic fixed locus. -/
theorem bigJFixed_near_fixed (Y U Q : Over S) [IsSeparated Y.hom] [ModObj (T).X Y]
    [IsIntegral Q.left] {n : ℕ} (F : MarkedMapObject Y.hom U.hom n) (a : Fin n)
    (k : Q.left ⟶ F.of.obj.curve.total) (v : Q ⟶ U) (m : Q ⟶ Y)
    (base : k ≫ F.of.obj.curve.toBase = v.left)
    (hm : k ≫ F.of.obj.map ≫ Limits.pullback.fst _ _ = m.left)
    (w : Q.left) (y : U.left) (hw : k w = F.of.obj.curve.marking a y)
    (near : ∀ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g →
      ∃ σ : F.of.obj.curve ≅ F.of.obj.curve,
        σ.hom.hom ≫ F.of.obj.map = F.of.obj.map ≫
          ((TargetPresheafAction.ofModObj T Y).act U (toUnit U ≫ g)).hom ∧
        ∀ z : U.left, ∃ V : F.of.obj.curve.total.Opens,
          F.of.obj.curve.marking a z ∈ V ∧ V.ι ≫ σ.hom.hom = V.ι) :
    m ∈ (fixedPointFunctor (T).X Y).obj (op Q) := by
  apply bigJFixed_torsion_family
  intro g hg
  obtain ⟨σ,hσ,h⟩ := near g hg
  obtain ⟨V,hy,hV⟩ := h y
  let W := k ⁻¹ᵁ V
  have : IsDominant W.ι := by
    constructor
    change Dense (Set.range W.ι)
    rw [Scheme.Opens.range_ι]
    exact W.isOpen.dense ⟨w,show k w ∈ V by rw [hw]; exact hy⟩
  have eq : W.ι ≫ k ≫ σ.hom.hom = W.ι ≫ k := by
    rw [← Category.assoc,← k.resLE_comp_ι (show W ≤ k ⁻¹ᵁ V from le_rfl),Category.assoc,hV]
  have e := schemeTargetAction_point T Y U (toUnit U ≫ g) (k ≫ F.of.obj.map) v m
    (by rw [Category.assoc,F.of.obj.w,base]) ((Category.assoc ..).trans hm)
  rw [← Category.assoc v,comp_toUnit] at e
  apply Over.OverMorphism.ext
  apply Stacks.AlgebraicGeometry.hom_ext_of_isDominant_of_isSeparated W.ι Y.hom
  rw [← e,Category.assoc k,← Category.assoc F.of.obj.map,← hσ,← hm]
  simp only [← Category.assoc] at eq ⊢
  rw [eq]
end HodgeAtoms
