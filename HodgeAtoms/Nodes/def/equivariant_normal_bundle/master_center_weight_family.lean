module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center_weights
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Upto
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Topology.Separation.CompletelyRegular

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The weight pieces, of weights `-1` and `1`, of the equivariant normal bundle `N_{Z/W}` on the
center `Z` as a smooth projective complex variety. -/
@[blueprint "master_center_normal_weight_family"]
def masterCenterNormalWeightFamily
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    ({-1, 1} : Finset ℤ) →
      FiniteLocallyFreeSheaf (masterCenterNormalData X I r hr hcodim).1.scheme :=
  fun α => (FiniteLocallyFreeSheaf.pullback
    (masterCenterNormalData X I r hr hcodim).2.1.hom.left).obj
      (masterCenterNormalWeightBundle X I gKir α)

/-- The normal-weight family on the chosen smooth projective centre is the pullback
of the character decomposition for the actual equivariant normal bundle: its member of weight `b`
on normal vectors is the pullback of the summand of the character `-b`. -/
theorem masterCenterNormalWeightFamily_compatible
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom)) :=
      ModObj.trivialAction (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom))
    let N := masterCenterEquivariantNormalBundle X I gKir
    let f := (masterCenterNormalData X I r hr hcodim).2.1.hom.left
    ∃ D : CharacterWeightDecomposition (I.subschemeι ≫ X.over.hom) N.1.obj N.2 rfl,
      ∀ b : ({-1, 1} : Finset ℤ),
        Nonempty ((masterCenterNormalWeightFamily X I r hr hcodim gKir b).obj ≅
          (Scheme.Modules.pullback f).obj (D.summand (-(b : ℤ))).toSheafOfModules) := by
  dsimp only
  obtain ⟨D, hD⟩ := masterCenterNormalWeightBundle_compatible X I gKir
  refine ⟨D, fun b => ?_⟩
  obtain ⟨e⟩ := hD (b : ℤ)
  rw [masterCenterNormalWeightFamily, FiniteLocallyFreeSheaf.pullback_obj_obj]
  exact ⟨(Scheme.Modules.pullback _).mapIso e⟩

end HodgeAtoms
