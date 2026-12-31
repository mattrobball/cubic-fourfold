module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.Topology.Algebra.Module.Matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition_public.determinantLineBundleFrameMatrixExistenceUnique

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- An atlas of frames for a sheaf of modules `E` of rank `r` on a scheme `Y` over `Spec K`:
an index type, an open for each index, a chosen index for every `K`-point lying in the
corresponding open, and a frame `O_U^r ≅ E|_U` over each open. -/
structure TopologicalVectorBundleOnPointsAtlas
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (r : ℕ)
    (E : Y.left.Modules) where
  I : Type
  X : I → Y.left.Opens
  indexAt : Point K Y → I
  mem_indexAt : ∀ z : Point K Y, z.underlying ∈ X (indexAt z)
  iso : ∀ i, SheafOfModules.free (R := Y.left.ringCatSheaf.over (X i))
      (ULift.{0} (Fin r)) ≅ E.over (X i)

/-- The rank-`r` topological vector bundle on the `K`-points of a scheme `Y` over a nontrivially
normed field `K`, of a finite locally free sheaf `E` of constant rank `r` with the given atlas
of frames. The coordinate change between two frames at a point `z` is the matrix of regular
functions on the overlap expressing the first frame in the second, evaluated at `z`, as a
continuous linear map. -/
@[blueprint "topological_vector_bundle_on_points"]
noncomputable def topologicalVectorBundleOnPoints
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (r : ℕ)
    (E₀ : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj) :
    @VectorBundleCore K (Point K Y) (Fin r → K) _ _ _ Point.analyticTopology a.I := by
  classical
  let E : Y.left.Modules := E₀.obj.obj
  let ι : Type := a.I
  let U : ι → Y.left.Opens := a.X
  let e : ∀ i, SheafOfModules.free (R := Y.left.ringCatSheaf.over (U i))
      (ULift.{0} (Fin r)) ≅ E.over (U i) := a.iso
  have hex := determinantLineBundleFrameMatrixExistenceUnique Y.left r E ι U e
  have hcoc := determinantLineBundleFrameMatrixCocycle Y.left r E ι U e
  have hid := determinantLineBundleFrameIdentityTransition Y.left r E ι U e
  have hres := determinantLineBundleFrameRestrictionCompatibility Y.left r E ι U e
  let G : ∀ i j, Matrix (Fin r) (Fin r) (Y.left.presheaf.obj (.op (U i ⊓ U j))) := fun i j =>
    (hex i j (U i ⊓ U j) (infLELeft (U i) (U j)) (infLERight (U i) (U j))).choose
  have hG := fun i j =>
    (hex i j (U i ⊓ U j) (infLELeft (U i) (U j)) (infLERight (U i) (U j))).choose_spec
  have evalHom : ∀ (W : Y.left.Opens) (z : Point K Y), z.underlying ∈ W →
      ∃ φ : Γ(Y.left, W) →+* K, ∀ s, Point.evaluate W s z = φ s := fun W z hz =>
    ⟨z.stalkHom.hom.comp (Y.left.presheaf.germ W z.underlying hz).hom, fun s => by
      rw [Point.evaluate, dite_eq_left hz]; rfl⟩
  let mat : ι → ι → Point K Y → Matrix (Fin r) (Fin r) K := fun i j z a b =>
    Point.evaluate (U i ⊓ U j) (G i j a b) z
  have hself : ∀ i (z : Point K Y), z ∈ Point.overOpen (U i) → mat i i z = 1 := by
    intro i z hz
    have h1 : G i i = 1 := hid i (U i ⊓ U i) (infLELeft (U i) (U i)) (G i i) (hG i i).1.1
    have hz' : z.underlying ∈ U i ⊓ U i := ⟨hz, hz⟩
    obtain ⟨φ, hφ⟩ := evalHom _ z hz'
    ext a b
    change Point.evaluate (U i ⊓ U i) (G i i a b) z = _
    rw [hφ, h1, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hcomp : ∀ i j k (z : Point K Y),
      z ∈ Point.overOpen (U i) ∩ Point.overOpen (U j) ∩ Point.overOpen (U k) →
      mat j k z * mat i j z = mat i k z := by
    intro i j k z hz
    let W : Y.left.Opens := (U i ⊓ U j) ⊓ U k
    have hzW : z.underlying ∈ W := ⟨⟨hz.1.1, hz.1.2⟩, hz.2⟩
    obtain ⟨φ, hφ⟩ := evalHom W z hzW
    have hWij : W ≤ U i ⊓ U j := inf_le_left
    have hWjk : W ≤ U j ⊓ U k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have hWik : W ≤ U i ⊓ U k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    let fi : W ⟶ U i := homOfLE (hWij.trans inf_le_left)
    let fj : W ⟶ U j := homOfLE (hWij.trans inf_le_right)
    let fk : W ⟶ U k := homOfLE inf_le_right
    obtain ⟨Hij, ⟨hHij, -⟩, -⟩ := hex i j W fi fj
    obtain ⟨Hjk, ⟨hHjk, -⟩, -⟩ := hex j k W fj fk
    obtain ⟨Hik, ⟨hHik, -⟩, -⟩ := hex i k W fi fk
    have eij := hres i j (U i ⊓ U j) W (homOfLE hWij) (infLELeft _ _) (infLERight _ _)
      (G i j) Hij (hG i j).1.1 hHij
    have ejk := hres j k (U j ⊓ U k) W (homOfLE hWjk) (infLELeft _ _) (infLERight _ _)
      (G j k) Hjk (hG j k).1.1 hHjk
    have eik := hres i k (U i ⊓ U k) W (homOfLE hWik) (infLELeft _ _) (infLERight _ _)
      (G i k) Hik (hG i k).1.1 hHik
    have hc := (hcoc i j k W fi fj fk Hij Hjk Hik hHij hHjk hHik).1
    have vij : ∀ a b, mat i j z a b = φ (Hij a b) := fun a b => by
      change Point.evaluate _ _ z = _
      rw [Point.evaluate_res hWij _ z hzW, hφ, eij]
    have vjk : ∀ a b, mat j k z a b = φ (Hjk a b) := fun a b => by
      change Point.evaluate _ _ z = _
      rw [Point.evaluate_res hWjk _ z hzW, hφ, ejk]
    have vik : ∀ a b, mat i k z a b = φ (Hik a b) := fun a b => by
      change Point.evaluate _ _ z = _
      rw [Point.evaluate_res hWik _ z hzW, hφ, eik]
    ext a b
    rw [Matrix.mul_apply, vik, hc, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [vjk, vij, map_mul]
  refine
    { baseSet := fun i => Point.overOpen (U i)
      isOpen_baseSet := fun i => Point.isOpen_overOpen (U i)
      indexAt := a.indexAt
      mem_baseSet_at := fun z => a.mem_indexAt z
      coordChange := fun i j z => (mat i j z).mulVecCLM
      coordChange_self := ?_
      continuousOn_coordChange := ?_
      coordChange_comp := ?_ }
  · intro i z hz v
    rw [Matrix.mulVecCLM_apply, hself i z hz, Matrix.one_mulVec]
  · intro i j
    let : TopologicalSpace (Point K Y) := Point.analyticTopology
    refine Matrix.continuousOn_mulVecCLM fun x y => ?_
    have heval : ContinuousOn (fun z : Point K Y => mat i j z x y)
        (Point.overOpen (U i) ∩ Point.overOpen (U j)) := by
      rw [continuousOn_iff']
      intro V hV
      refine ⟨Point.overOpen (U i ⊓ U j) ∩
        (fun z : Point K Y => Point.evaluate (U i ⊓ U j) (G i j x y) z) ⁻¹' V,
        Point.isOpen_overOpen_inter_preimage (U i ⊓ U j) (G i j x y) V hV, ?_⟩
      ext z
      simp only [Point.overOpen, Opens.mem_inf, Set.mem_ofPred_eq, Set.mem_inter_iff,
        Set.mem_preimage, mat]
      tauto
    exact heval
  · intro i j k z hz v
    rw [Matrix.mulVecCLM_apply, Matrix.mulVecCLM_apply, Matrix.mulVecCLM_apply,
      Matrix.mulVec_mulVec, hcomp i j k z hz]

end HodgeAtoms
