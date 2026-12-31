module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RiemannRochFull
import StacksFrontier.AlgebraicGeometry.Modules.DualFiniteLocallyFreeRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.finsum_cohomology_eq_euler_char_below
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.genus_zero_vector_bundle_riemann_roch_euler_characteristic.exterior_power_comparison

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- A finite locally free sheaf of constant rank `r` is, near every point, free on `r` sections. -/
private theorem fixedRank_isFiniteLocallyFreeOfRank {X : Scheme.{u}} {r : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank X r) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E.obj.obj r := by
  refine Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFreeOfRank_of_forall_exists_iso_free_over
    _ r fun x => ?_
  obtain ⟨U, hx, σ, hπ, hfin⟩ := E.obj.exists_generatingSections x
  refine ⟨U, hx, σ.I, ⟨Finite.equivFinOfCardEq ?_⟩, ⟨@asIso _ _ _ _ σ.π hπ⟩⟩
  rw [← E.obj.rank_apply_eq_natCard hx σ, FiniteLocallyFreeSheaf.FixedRank.rank_apply]

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

/-- The StacksFrontier degree of a sheaf of constant rank `r`, in terms of the degree-two
truncated Euler characteristics. -/
private theorem curveDegree_eq_eulerCharBelow_sub (hdim : topologicalKrullDim X ≤ 1)
    (M : X.Modules) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M r] :
    Stacks.AlgebraicGeometry.curveDegree k (X ↘ Spec (.of k)) hdim M r =
      Scheme.Modules.eulerCharBelow k X M 2 -
        r * Scheme.Modules.eulerCharBelow k X (SheafOfModules.unit X.ringCatSheaf) 2 := by
  exact congrArg₂ (fun a b : ℤ => a - r * b)
    (BlowupCoefficientRings.finsum_cohomologyOverField_eq_eulerCharBelow hdim M)
    (BlowupCoefficientRings.finsum_cohomologyOverField_eq_eulerCharBelow hdim (SheafOfModules.unit X.ringCatSheaf))

/-- **Riemann-Roch** on a proper scheme of dimension at most one over a field: the Euler
characteristic of a sheaf of constant rank `r` is `r` times that of the structure sheaf plus the
degree of its determinant. -/
theorem eulerCharBelow_eq_rank_mul_add_eulerDegree_determinant (hdim : topologicalKrullDim X ≤ 1)
    (r : ℕ) (E : FiniteLocallyFreeSheaf.FixedRank X r) :
    Scheme.Modules.eulerCharBelow k X E.obj.obj 2 =
      r * Scheme.Modules.eulerCharBelow k X (SheafOfModules.unit X.ringCatSheaf) 2 +
        ((FiniteLocallyFreeSheaf.determinant X r).obj E).eulerDegree k := by
  have := fixedRank_isFiniteLocallyFreeOfRank E
  have := Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self
    E.obj.obj r
  have h := Stacks.AlgebraicGeometry.curveDegree_eq_curveDegree_exteriorPower_of_isProper k
    (X ↘ Spec (.of k)) hdim r E.obj.obj
  rw [curveDegree_eq_eulerCharBelow_sub hdim, curveDegree_eq_eulerCharBelow_sub hdim] at h
  obtain ⟨e⟩ := nonempty_exteriorPower_iso (R := X.sheaf) E.obj.obj
    (Stacks.SheafOfModules.algebras _ E.obj.obj) r
  have e' : Stacks.AlgebraicGeometry.Scheme.Modules.exteriorPower E.obj.obj (r : ℤ) ≅
      ((FiniteLocallyFreeSheaf.determinant X r).obj E).obj :=
    e ≪≫ eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj E).symm
  have h1 := Scheme.Modules.eulerCharBelow_congr k e' 2
  have h2 := Scheme.Modules.eulerCharBelow_congr k
    (eqToIso (InvertibleSheaf.trivial_obj X) ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf) 2
  rw [InvertibleSheaf.eulerDegree_def, ← h1]
  have key : ∀ {a b u t : ℤ}, a - r * u = b - (1 : ℕ) * u → t = u → a = r * u + (b - t) := by
    rintro a b u t h rfl
    push_cast at h
    linarith
  exact key h h2

end HodgeAtoms
