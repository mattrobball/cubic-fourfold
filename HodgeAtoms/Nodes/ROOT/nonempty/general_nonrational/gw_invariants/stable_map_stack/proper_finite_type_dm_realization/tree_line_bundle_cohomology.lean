module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_h1_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_dimension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- On a genus-zero prestable curve over an algebraically closed field, an invertible sheaf of
nonnegative degree on the normalization of every irreducible component has vanishing `H¹` and
`h⁰ = deg + 1`, with degree defined by `χ(L) - χ(𝒪_X)`. The component hypothesis
uses the relative normalization of each generic point. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology"]
theorem genusZeroCurve_cohomology_of_componentDegree_nonneg
    {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))]
    (hgenus : Stack.GenusZero (X ↘ Spec (.of K))) (L : InvertibleSheaf X)
    (hnonneg : ∀ (v : Set X) (hv : v ∈ irreducibleComponents X),
      let g := X.fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (X ↘ Spec (.of K))⟩
      0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj L)) :
    Subsingleton (Scheme.Modules.Cohomology L.obj 1) ∧
      (Module.finrank K (Scheme.Modules.Cohomology L.obj 0) : ℤ) =
        InvertibleSheaf.eulerDegree K L + 1 := by
  have hL1 := genusZeroCurve_cohomology_h1_vanishing hgenus L hnonneg
  have hO0 := genusZeroCurve_structure_sheaf_h0_rank_one (K := K) (X := X)
  have hO1unit := genusZeroCurve_structure_sheaf_h1_vanishing hgenus
  have hO1 : Subsingleton (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) := by
    rw [InvertibleSheaf.trivial_obj]
    let e := TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf
    let f := CategoryTheory.Sheaf.H.map
      ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map e.hom) 1
    let g := CategoryTheory.Sheaf.H.map
      ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map e.inv) 1
    have hid : ∀ x, g (f x) = x := by
      intro x
      have hcomp : (_root_.SheafOfModules.toSheaf X.ringCatSheaf).map e.hom ≫
          (_root_.SheafOfModules.toSheaf X.ringCatSheaf).map e.inv = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      calc g (f x) = CategoryTheory.Sheaf.H.map
              ((_root_.SheafOfModules.toSheaf X.ringCatSheaf).map e.hom ≫
                (_root_.SheafOfModules.toSheaf X.ringCatSheaf).map e.inv) 1 x := by
            rw [CategoryTheory.Sheaf.H.map_comp_apply]
        _ = x := by
            rw [hcomp]
            exact CategoryTheory.Sheaf.H.map_id_apply x
    refine ⟨fun a b => ?_⟩
    have h : f a = f b := @Subsingleton.elim _ hO1unit _ _
    have h2 : g (f a) = g (f b) := by rw [h]
    rw [hid a, hid b] at h2
    exact h2
  have hdim := genusZeroCurve_cohomology_dimension_from_vanishing L hO0 hO1 hL1
  exact ⟨hL1, by
    simpa [InvertibleSheaf.eulerDegree_def] using hdim⟩

end HodgeAtoms
