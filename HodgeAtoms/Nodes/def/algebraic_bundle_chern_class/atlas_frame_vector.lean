module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition_public.determinantLineBundleFrameMatrixExistenceUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition_private.helpers_0

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- The `k`-th frame vector of the chart `j` of an atlas of frames, over an open contained in the
chart. -/
@[blueprint "atlas_frame_vector"]
noncomputable def atlasFrameVector {K : Type} [NontriviallyNormedField K] {Y : Over (Spec ↧K)}
    {r : ℕ} {M : Y.left.Modules} (a : TopologicalVectorBundleOnPointsAtlas Y r M) (j : a.I)
    {V : Y.left.Opens} (h : V ≤ a.X j) (k : Fin r) : Γ(M, V) :=
  (a.iso j).hom.val.app (.op (Over.mk (homOfLE h)))
    ((SheafOfModules.ιFree (R := Y.left.ringCatSheaf.over (a.X j)) (ULift.up k)).val.app
      (.op (Over.mk (homOfLE h)))
      (1 : (Y.left.ringCatSheaf.over (a.X j)).obj.obj (.op (Over.mk (homOfLE h)))))

/-- Restricting a frame vector gives the frame vector over the smaller open. -/
theorem atlasFrameVector_restrict {K : Type} [NontriviallyNormedField K] {Y : Over (Spec ↧K)}
    {r : ℕ} {M : Y.left.Modules} (a : TopologicalVectorBundleOnPointsAtlas Y r M) (j : a.I)
    {V W : Y.left.Opens} (h : V ≤ a.X j) (hWV : W ≤ V) (k : Fin r) :
    M.presheaf.map (homOfLE hWV).op (atlasFrameVector a j h k) =
      atlasFrameVector a j (hWV.trans h) k := by
  let m : Over.mk (homOfLE (hWV.trans h)) ⟶ Over.mk (homOfLE h) := Over.homMk (homOfLE hWV)
  have h1 := PresheafOfModules.naturality_apply (a.iso j).hom.val m.op
    ((SheafOfModules.ιFree (R := Y.left.ringCatSheaf.over (a.X j)) (ULift.up k)).val.app
      (.op (Over.mk (homOfLE h)))
      (1 : (Y.left.ringCatSheaf.over (a.X j)).obj.obj (.op (Over.mk (homOfLE h)))))
  have h2 := PresheafOfModules.naturality_apply
    (SheafOfModules.ιFree (R := Y.left.ringCatSheaf.over (a.X j)) (ULift.up k)).val m.op
    (1 : (Y.left.ringCatSheaf.over (a.X j)).obj.obj (.op (Over.mk (homOfLE h))))
  have h3 : (SheafOfModules.unit (Y.left.ringCatSheaf.over (a.X j))).val.map m.op
      (1 : (Y.left.ringCatSheaf.over (a.X j)).obj.obj (.op (Over.mk (homOfLE h)))) =
      (1 : (Y.left.ringCatSheaf.over (a.X j)).obj.obj (.op (Over.mk (homOfLE (hWV.trans h))))) :=
    map_one ((Y.left.ringCatSheaf.over (a.X j)).obj.map m.op).hom
  rw [h3] at h2
  rw [← h2] at h1
  exact h1.symm

/-- The frame vectors form a basis of the sections over every open contained in the chart. -/
theorem exists_basis_atlasFrameVector {K : Type} [NontriviallyNormedField K] {Y : Over (Spec ↧K)}
    {r : ℕ} {M : Y.left.Modules} (a : TopologicalVectorBundleOnPointsAtlas Y r M) (j : a.I)
    {V : Y.left.Opens} (h : V ≤ a.X j) :
    ∃ b : Module.Basis (Fin r) Γ(Y.left, V) Γ(M, V), ∀ k, b k = atlasFrameVector a j h k :=
  determinantLineBundleFrameVectorsFormBasis Y.left r M (a.X j) V (homOfLE h) (a.iso j)

/-- The frame vectors of two charts differ by the matrix whose values are the coordinate change of
the topological vector bundle. -/
theorem exists_atlasFrameVector_transition {K : Type} [NontriviallyNormedField K]
    (Y : Over (Spec ↧K)) (r : ℕ)
    (E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj) (i j : a.I) :
    ∃ G : Matrix (Fin r) (Fin r) Γ(Y.left, a.X i ⊓ a.X j),
      (∀ k, atlasFrameVector a i inf_le_left k =
        ∑ l, G l k • atlasFrameVector a j inf_le_right l) ∧
      ∀ z : Point K Y, (topologicalVectorBundleOnPoints Y r E₀ a).coordChange i j z =
        (Matrix.of fun x y => Point.evaluate (a.X i ⊓ a.X j) (G x y) z).mulVecCLM := by
  obtain ⟨G, ⟨hG, -⟩, -⟩ := determinantLineBundleFrameMatrixExistenceUnique Y.left r E₀.obj.obj
    a.I a.X a.iso i j (a.X i ⊓ a.X j) (infLELeft (a.X i) (a.X j)) (infLERight (a.X i) (a.X j))
  exact ⟨G, hG, fun z => topologicalVectorBundleOnPoints_coordChange_eq Y r E₀ a i j z G hG⟩

end HodgeAtoms
