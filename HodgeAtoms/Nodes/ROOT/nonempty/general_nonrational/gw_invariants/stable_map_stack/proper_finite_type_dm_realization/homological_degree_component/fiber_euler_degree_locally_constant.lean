module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant.affine_residue_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant.field_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.QuasiFinite.Basic

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- On geometric fibres of a pointed prestable family, the difference of the Euler
characteristics of the pulled-back invertible sheaf and the structure sheaf is
a locally constant function of the image point in the base. The two Euler
characteristics are locally constant and commute with base change by Stacks
Project, Tag 0B9T. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant"]
theorem fiberEulerDegree_locallyConstant {S Y : Scheme.{0}} {n : ℕ}
    (C : PointedPrestableFamily S n) (g : C.total ⟶ Y) (H : InvertibleSheaf Y) :
    ∃ δ : S → ℤ, IsLocallyConstant δ ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) (x : Spec (.of K)),
        fiberEulerDegree C.toBase g H K s = δ (s x) := by
  let δ (y : S) :=
    fiberEulerDegree C.toBase g H (S.residueField y) (S.fromSpecResidueField y)
  have hδ (K : Type) [Field K] (s : Spec (.of K) ⟶ S) (x : Spec (.of K)) :
      fiberEulerDegree C.toBase g H K s = δ (s x) := by
    have hx : x = IsLocalRing.closedPoint K := Subsingleton.elim _ _
    subst x
    let y := s (IsLocalRing.closedPoint K)
    let φ := Scheme.descResidueField (Scheme.stalkClosedPointTo s)
    have hφ : Spec.map φ ≫ S.fromSpecResidueField y = s :=
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K S s
    calc
      fiberEulerDegree C.toBase g H K s =
          fiberEulerDegree C.toBase g H K (Spec.map φ ≫ S.fromSpecResidueField y) :=
        congrArg (fiberEulerDegree C.toBase g H K) hφ.symm
      _ = δ y :=
        fiberEulerDegree_fieldExtension C.toBase g H φ (S.fromSpecResidueField y)
  refine ⟨δ, ?_, fun K _ _ s x ↦ hδ K s x⟩
  let U := S.affineOpenCover
  have hLocal (i : U.I₀) : IsLocallyConstant fun x : Spec (U.X i) ↦ δ (U.f i x) := by
    let u := U.f i
    let q := pullback.snd C.toBase u
    let g' := pullback.fst C.toBase u ≫ g
    have h (x : Spec (U.X i)) :
        fiberEulerDegree q g' H ((Spec (U.X i)).residueField x)
          ((Spec (U.X i)).fromSpecResidueField x) = δ (u x) := by
      dsimp only [q, g']
      rw [fiberEulerDegree_pullback]
      let T := Spec (U.X i)
      let a := T.fromSpecResidueField x
      let x₀ : Spec (T.residueField x) := IsLocalRing.closedPoint _
      have hAt : (a ≫ u) x₀ = u x :=
        (Scheme.Hom.comp_apply a u x₀).trans
          (congrArg (fun z : T ↦ u z) (Scheme.fromSpecResidueField_apply x x₀))
      exact (hδ (T.residueField x) (a ≫ u) x₀).trans (congrArg δ hAt)
    have : FamilyOfCurves q := inferInstanceAs (FamilyOfCurves (pullback.snd C.toBase u))
    simpa only [h] using fiberEulerDegree_affineResidue_locallyConstant q g' H
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro z
  have hCover : δ ⁻¹' {z} = ⋃ i : U.I₀, U.f i '' ((δ ∘ U.f i) ⁻¹' {z}) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, y, rfl⟩ := U.openCover.exists_eq x
      exact Set.mem_iUnion.mpr ⟨i, y, hx, rfl⟩
    · intro hx
      obtain ⟨i, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact hy
  rw [hCover]
  exact isOpen_iUnion fun i ↦
    (U.openCover.map_prop i).base_open.isOpenMap _ (IsLocallyConstant.iff_isOpen_fiber.mp
      (hLocal i) z)

end HodgeAtoms.HilbertGraph
