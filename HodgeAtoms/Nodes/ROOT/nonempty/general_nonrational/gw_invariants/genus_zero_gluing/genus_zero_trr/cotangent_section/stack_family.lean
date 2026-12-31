module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.cross_function

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}

/-- The pointed source over the actual test scheme of a stable map. -/
abbrev stableMapPointedFamily (z : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor) :
    PointedPrestableFamily z.base n where
  total := (stableMapCurve Y n β).obj z
  toBase := stableMapCurveBase z
  prestableFamily := by
    have aux {S T : Scheme.{0}} (P : PointedPrestableFamily S n) (e : S = T) :
        PrestableFamily (P.toBase ≫ eqToHom e) := by
      subst e
      simpa using P.prestableFamily
    exact aux ((stableMapFamily Y n β).obj z).fiber.of.obj.curve (stableMapFamily_base z)
  marking i := (stableMapCurveMark i z).1
  marking_comp_toBase i := (stableMapCurveMark i z).2
  pairwise_disjoint_range := by
    intro i j h
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,e⟩
    exact stableMapCurveMark_ne h z s t e.symm
  range_marking_subset_smoothLocus i := by
    have aux {S T : Scheme.{0}} (P : PointedPrestableFamily S n) (e : S = T) :
        Set.range (eqToHom e.symm ≫ P.marking i) ⊆ (P.toBase ≫ eqToHom e).smoothLocus := by
      subst e
      simpa using P.range_marking_subset_smoothLocus i
    exact aux ((stableMapFamily Y n β).obj z).fiber.of.obj.curve (stableMapFamily_base z)

/-- The pointed source has arithmetic genus zero. -/
theorem stableMapPointedFamily_genusZero (z : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor) :
    GenusZero (stableMapPointedFamily z).toBase := by
  have aux {S T : Scheme.{0}} (P : PointedPrestableFamily S n) (e : S = T) (h : GenusZero P.toBase) :
      GenusZero (P.toBase ≫ eqToHom e) := by
    subst e
    simpa using h
  exact aux ((stableMapFamily Y n β).obj z).fiber.of.obj.curve (stableMapFamily_base z)
    ((stableMapFamily Y n β).obj z).fiber.of.property

/-- Locally on the base the pole at the first mark normalized at the
second also vanishes at the third, as a section of the structure sheaf. -/
def crossVanishing {T : Scheme.{0}} {s : ℕ} (P : PointedPrestableFamily T (s + 3)) : Prop :=
  ∀ t : T, ∃ (B : T.Opens) (_ : t ∈ B) (F : NormalPole P 0 1 B), F.at (k := 2) (by
    intro h
    have hh : 2 % (s + 3) = 0 % (s + 3) := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hh
    contradiction) = 0

end HodgeAtoms
