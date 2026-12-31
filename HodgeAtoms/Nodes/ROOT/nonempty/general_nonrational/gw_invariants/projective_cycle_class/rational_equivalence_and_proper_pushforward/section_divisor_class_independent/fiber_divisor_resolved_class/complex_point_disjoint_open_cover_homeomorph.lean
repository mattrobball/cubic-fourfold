module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import Mathlib.Topology.Homeomorph.Lemmas

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- The sum of complex-point spaces of the opens in a disjoint cover is homeomorphic
to the whole space by the map induced by the inclusions. -/
@[blueprint "complex_point_disjoint_open_cover_homeomorph"]
theorem complexPoint_disjointOpenCover_homeomorph
    (Z : Over (Spec ↧ℂ)) {I : Type*} (U : I → Z.left.Opens)
    (hpair : Pairwise fun i j => Disjoint (U i).carrier (U j).carrier)
    (hcover : (⋃ i, (U i).carrier) = Set.univ) :
    ∃ e : (Σ i : I, ComplexPoint (ComplexPoint.openScheme Z (U i))) ≃ₜ ComplexPoint Z,
      ∀ (i : I) (z : ComplexPoint (ComplexPoint.openScheme Z (U i))),
        e ⟨i, z⟩ = Point.map (ComplexPoint.openInclusion Z (U i)) z := by
  let V : I → Set (ComplexPoint Z) := fun i => Point.overOpen (U i)
  have hVcover : (⋃ i, V i) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hz : z.underlying ∈ (⋃ i, (U i).carrier) := hcover.symm ▸ Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact ⟨i, hi⟩
  have hVpair : Pairwise fun i j => Disjoint (V i) (V j) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun z hi hj =>
      Set.disjoint_left.mp (hpair hij) (by exact hi) (by exact hj)
  let eUnion := Homeomorph.Set.iUnion (s := V) fun i =>
    ⟨V i, (Point.isOpen_overOpen (X := Z) (U i)).mem_nhdsSet.mpr subset_rfl,
      fun j hji => hVpair hji.symm⟩
  let mapPieces :
      (Σ i : I, ComplexPoint (ComplexPoint.openScheme Z (U i))) → (Σ i : I, V i) :=
    Sigma.map id fun i z => ComplexPoint.openHomeomorph Z (U i) z
  have hPieces : IsHomeomorph mapPieces :=
    IsHomeomorph.sigmaMap Function.bijective_id (fun i =>
      (ComplexPoint.openHomeomorph Z (U i)).isHomeomorph)
  refine ⟨(hPieces.homeomorph mapPieces).trans
    (eUnion.symm.trans ((Homeomorph.setCongr hVcover).trans (Homeomorph.Set.univ _))), ?_⟩
  intro i z
  change (eUnion.symm (mapPieces ⟨i, z⟩)).val = _
  rw [Homeomorph.Set.iUnion_symm_apply_coe]
  rfl

end HodgeAtoms
