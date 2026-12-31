module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Group.Submonoid.Membership
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.infinity_degree_nonneg
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Abstract source-chamber exclusion: in `Q ⊔ closure {g₁} ⊔ closure {g₂}` with
`g₁ = (0, ![1, 0, -1])` and `g₂ = (0, ![0, -1, 1])`, if every element of `Q` has third
coordinate `0` and nonnegative first coordinate, then any element whose first coordinate
is `0` and third coordinate is negative lies outside the chamber. -/
theorem sourceCone_not_mem {A : Type*} [AddCommGroup A]
    {Q : AddSubmonoid (A × (Fin 3 → ℤ))}
    (hQ2 : ∀ q ∈ Q, q.2 2 = 0) (hQ0 : ∀ q ∈ Q, 0 ≤ q.2 0)
    {l : A × (Fin 3 → ℤ)} (hl0 : l.2 0 = 0) (hl2 : l.2 2 < 0) :
    l ∉ Q ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, -1, 1])} := by
  intro hl
  rw [AddSubmonoid.mem_sup] at hl
  obtain ⟨y, hy, z, hz, hyz⟩ := hl
  rw [AddSubmonoid.mem_sup] at hy
  obtain ⟨d, hd, x, hx, hdx⟩ := hy
  rw [AddSubmonoid.mem_closure_singleton] at hx hz
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hz
  have hl_eq : l = d + i • (0, ![1, 0, -1]) + j • (0, ![0, -1, 1]) := by
    rw [← hyz, ← hdx]
  have h0 := congrArg (fun v : A × (Fin 3 → ℤ) => v.2 0) hl_eq
  have h2 := congrArg (fun v : A × (Fin 3 → ℤ) => v.2 2) hl_eq
  have hg10 : (![1, 0, -1] : Fin 3 → ℤ) 0 = 1 := by simp
  have hg12 : (![1, 0, -1] : Fin 3 → ℤ) 2 = -1 := by simp
  have hg20 : (![0, -1, 1] : Fin 3 → ℤ) 0 = 0 := by simp
  have hg22 : (![0, -1, 1] : Fin 3 → ℤ) 2 = 1 := by simp
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, hg10, hg12, hg20, hg22] at h0 h2
  have hd0 := hQ0 d hd
  have hd2 := hQ2 d hd
  omega

/-- Every element of the effective curve monoid `Q_W` in the equivariant curve lattice
of the degeneration blowup over `ℂ` has nonnegative first (`x`, infinity-degree)
coordinate. -/
theorem qwCoordZero_nonneg
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    ∀ d ∈ (equivariantCurveLattice ℂ X I r hr codimension _ g).2.1.1, 0 ≤ d.2 0 := by
  intro d hd
  let V : SmoothProjectiveComplexVariety :=
    { scheme := X.left
      isIntegral := inferInstance
      structureMap := X.hom
      smooth := inferInstance
      projective := inferInstance }
  obtain ⟨ω⟩ := (masterBlowup_exists_ample X I).2
  haveI : Smooth (I.subschemeι ≫ V.over.hom) :=
    inferInstanceAs (Smooth (I.subschemeι ≫ X.hom))
  exact masterQW_infinityDegree_nonneg V I r hr codimension g ω 0 d hd

end HodgeAtoms
