module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import TauCeti.Topology.VectorBundle.Coordinates
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points.api
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.line_first_chern_of_iso.api
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.core_fiber_equiv
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.determinant_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition_public.determinantLineBundleFrameMatrixExistenceUnique

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace TauCeti.AlgebraicGeometry
open TopologicalSpace.Opens
open _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- Evaluating the determinant of a matrix of regular functions at a point is taking the
determinant of the evaluated matrix. -/
private theorem evaluate_det (Y : Over (Spec (CommRingCat.of ℂ))) (r : ℕ) (W : Y.left.Opens)
    (G : Matrix (Fin r) (Fin r) Γ(Y.left, W)) (z : ComplexPoint Y) (hz : z ∈ Point.overOpen W) :
    Point.evaluate W G.det z = (Matrix.of fun a b => Point.evaluate W (G a b) z).det := by
  rw [← Point.evaluationHom_apply W ⟨z, hz⟩]
  refine ((Point.evaluationHom W ⟨z, hz⟩).hom.map_det G).trans (congrArg Matrix.det ?_)
  ext a b
  exact Point.evaluationHom_apply W ⟨z, hz⟩ (G a b)

/-- The determinant of the continuous linear map of a matrix is the determinant of the matrix. -/
private theorem det_mulVecCLM (r : ℕ) (M : Matrix (Fin r) (Fin r) ℂ) :
    (M.mulVecCLM).det = M.det :=
  (congrArg LinearMap.det (Matrix.toLinearMap_mulVecCLM M)).trans (LinearMap.det_toLin' M)

/-- The first Chern class of the topological vector bundle on complex points of a finite locally
free sheaf is the first Chern class of the topological line bundle of its determinant sheaf. The
atlas of frames is assumed to cover the whole scheme. -/
@[blueprint "algebraic_bundle_chern_class.determinant_line"]
theorem topologicalVectorBundleOnPoints_firstChernClass
    (Y : Over (Spec (CommRingCat.of ℂ))) (r : ℕ) (E₀ : FiniteLocallyFreeSheaf.FixedRank Y.left r)
    (a : TopologicalVectorBundleOnPointsAtlas Y r E₀.obj.obj)
    (ha : ∀ x : Y.left, ∃ i, x ∈ a.X i) :
    TauCeti.firstChernClass (Fin r → ℂ) (topologicalVectorBundleOnPoints Y r E₀ a).Fiber =
      TauCeti.firstChernClass ℂ (generalAnalyticLineBundle Y
        ((FiniteLocallyFreeSheaf.determinant Y.left r).obj E₀)).Fiber := by
  classical
  obtain ⟨θ, hθ⟩ := exists_determinant_frames Y.left r E₀.obj.obj a.I a.X a.iso
  let D : Y.left.Modules := (PresheafOfModules.sheafification (R := Y.left.ringCatSheaf)
    (𝟙 Y.left.ringCatSheaf.obj)).obj ((Scheme.Modules.toPresheafOfModules Y.left ⋙
      PresheafOfModulesOfCommRing.exteriorPower (R := Y.left.presheaf) r :
        Y.left.Modules ⥤ Y.left.PresheafOfModules).obj E₀.obj.obj)
  let N := (FiniteLocallyFreeSheaf.determinant Y.left r).obj E₀
  let αiso : D ≅ N.obj := (SheafOfModules.exteriorPowerIso (R := Y.left.sheaf) r E₀.obj.obj).symm ≪≫
    eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj E₀).symm
  have hcov : (Opens.grothendieckTopology Y.left).CoversTop a.X :=
    (Opens.coversTop_iff (Y.left : Type) a.X).mpr
      (IsOpenCover.mk (eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr (ha x)))
  let t : TauCeti.SheafOfModules.LocalTrivializations D := ⟨a.I, a.X, hcov, θ⟩
  let V := topologicalVectorBundleOnPoints Y r E₀ a
  let Z := topologicalLineBundleOnPoints Y D t
  have hbV : ∀ i, V.baseSet i = Point.overOpen (a.X i) :=
    fun i => topologicalVectorBundleOnPoints_baseSet Y r E₀ a i
  have hbZ : ∀ i, Z.baseSet i = Point.overOpen (a.X i) :=
    fun i => topologicalLineBundleOnPoints_baseSet Y D t i
  have hcoord : ∀ i j, ∀ x ∈ Z.baseSet i ∩ Z.baseSet j, ∀ c : ℂ,
      (V.coordChange i j x).det * c = Z.coordChange i j x c := by
    intro i j x hx c
    rw [hbZ, hbZ] at hx
    have hW : x ∈ Point.overOpen (a.X i ⊓ a.X j) := ⟨hx.1, hx.2⟩
    obtain ⟨G, ⟨hG, -⟩, -⟩ := determinantLineBundleFrameMatrixExistenceUnique Y.left r E₀.obj.obj
      a.I a.X a.iso i j (a.X i ⊓ a.X j) (infLELeft (a.X i) (a.X j)) (infLERight (a.X i) (a.X j))
    have h1 : Scheme.Modules.trivializationCoordinate D (t.iso j) (infLERight (t.X i) (t.X j))
        (D.presheaf.map (infLELeft (t.X i) (t.X j)).op
          (Scheme.Modules.trivializationGenerator D (t.iso i))) =
        (show Γ(Y.left, a.X i ⊓ a.X j) from G.det) := by
      refine (congrArg (Scheme.Modules.trivializationCoordinate D (θ j)
        (infLERight (a.X i) (a.X j))) (hθ i j G hG)).trans ?_
      rw [LinearEquiv.map_smul,
        Scheme.Modules.trivializationCoordinate_map_trivializationGenerator, smul_eq_mul, mul_one]
    have h2 : Z.coordChange i j x c = Point.evaluate (a.X i ⊓ a.X j) G.det x * c :=
      (congrArg (fun q : ℂ →L[ℂ] ℂ => q c)
        (topologicalLineBundleOnPoints_coordChange_eq_coordinate Y D t i j x)).trans
        (congrArg (fun s => Point.evaluate (a.X i ⊓ a.X j) s x * c) h1)
    have h3 : (V.coordChange i j x).det = Point.evaluate (a.X i ⊓ a.X j) G.det x :=
      ((congrArg ContinuousLinearMap.det
        (topologicalVectorBundleOnPoints_coordChange_eq Y r E₀ a i j x G hG)).trans
          (det_mulVecCLM r _)).trans (evaluate_det Y r _ G x hW).symm
    rw [h2, h3]
  obtain ⟨φ, hφ, -⟩ := topologicalLineBundleOnPoints_iso_frames Y D N.obj t
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj) αiso
  obtain ⟨ψ, hψ⟩ := exists_fiberEquiv_of_coordChangeL_eq Z
    (TauCeti.DetBundle ℂ (Fin r → ℂ) V.Fiber)
    (fun i => TauCeti.DetBundle.trivialization (V.localTriv i))
    (fun i => (TauCeti.DetBundle.trivialization_baseSet (V.localTriv i)).trans
      ((hbV i).trans (hbZ i).symm))
    (fun i j x hx c => by
      have hi : x ∈ V.baseSet i := by rw [hbV, ← hbZ]; exact hx.1
      have hj : x ∈ V.baseSet j := by rw [hbV, ← hbZ]; exact hx.2
      refine (TauCeti.DetBundle.coordChangeL_trivialization (V.localTriv i) (V.localTriv j)
        ⟨hi, hj⟩ c).trans (Eq.trans ?_ (hcoord i j x hx c))
      exact congrArg (· * c) (V.det_coordChangeL_localTriv_eq_det_coordChange hi hj))
  have e1 : TauCeti.firstChernClass ℂ Z.Fiber = TauCeti.firstChernClass ℂ
      (topologicalLineBundleOnPoints Y N.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj)).Fiber :=
    TauCeti.firstChernClass_eq_of_fiberwise (φ := φ) hφ
  have e2 : TauCeti.firstChernClass ℂ Z.Fiber =
      TauCeti.firstChernClass ℂ (TauCeti.DetBundle ℂ (Fin r → ℂ) V.Fiber) :=
    TauCeti.firstChernClass_eq_of_fiberwise (φ := ψ) hψ
  rw [generalAnalyticLineBundle_eq]
  exact TauCeti.firstChernClass_detBundle.symm.trans (e2.symm.trans e1)

end HodgeAtoms
