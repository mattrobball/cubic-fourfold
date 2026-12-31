module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.isAffineChartDerivationAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.edge
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.TStructure
import Mathlib.Algebra.Order.PUnit
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Preadditive.Comma
import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.GroupTheory.Complement
public import Mathlib.Order.Category.OmegaCompletePartialOrder
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening

/-- For every pseudo-torsor identified with the local-lift sheaf satisfying the chartwise
derivation action, the torsor action on global lifts agrees on every scheme chart with
addition in the local-lift sheaf's action induced by derivations. -/
@[blueprint "HodgeAtoms.Stack.fixedSourceGlobalLiftTorsorActionLaw"]
def fixedSourceGlobalLiftTorsorActionLaw
    {S Y T T' : Scheme.{u}} [IsAffine T] [IsAffine T']
    (i : T ⟶ T') (hi : Thickening i) (b' : T' ⟶ S)
    (q : Y ⟶ S) [Smooth q] {X X' : AlgSpace.{u}}
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (square : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (torsor : AddTorsor
      (Sheaf.H ((SheafOfModules.toSheaf (O X)).obj
        (coefficientSheaf q (i ≫ b') ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
          X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)) 0)
      {g : X' ⟶ AlgSpace.ofScheme.obj Y //
        j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'}) : Prop := by
  let Lift := {g : X' ⟶ AlgSpace.ofScheme.obj Y //
    j ≫ g = f ∧ g ≫ AlgSpace.ofScheme.map q = π' ≫ AlgSpace.ofScheme.map b'}
  let p := AlgSpace.ofScheme.map q
  let X₀ := Over.mk (π ≫ AlgSpace.ofScheme.map (i ≫ b'))
  let X₁ := Over.mk (π' ≫ AlgSpace.ofScheme.map b')
  let f₀ : X₀ ⟶ Over.mk p := Over.homMk f hf
  let j₀ : X₀ ⟶ X₁ := Over.homMk j (by
    change j ≫ π' ≫ AlgSpace.ofScheme.map b' = π ≫ AlgSpace.ofScheme.map (i ≫ b')
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, square.w])
  let hj := squareZeroBaseChange_nilpotent i hi j π π' square
  let L := algebraicSpaceLocalLiftSheaf p f₀ j₀ hj
  let restrictLifts := Equiv.ofBijective _ (HodgeAtoms.sheaf_of_local_lifts p f₀ j₀ hj).2
  let asOver (g : Lift) : {g' : X₁ ⟶ Over.mk p // j₀ ≫ g' = f₀} :=
    ⟨Over.homMk g.val g.property.2, Over.OverMorphism.ext g.property.1⟩
  let F := (SheafOfModules.toSheaf (O X)).obj
    (coefficientSheaf q (i ≫ b') ((Scheme.Modules.pullback i).obj i.ker.sheaf)
      (Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf)
      X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf)
  let toSections (D : Sheaf.H F 0) :=
    AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafΓAdj (Et X) AddCommGrpCat.{u + 1}).homEquiv _ F
        (Abelian.Ext.addEquiv₀ D))
  let G := (abelianSheafToGrpSheaf (Et X)).obj F
  let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
  letI := torsor
  exact ∀ (P : HodgeAtoms.PseudoTorsor G) (e : P.sheaf = L),
    isAffineChartDerivationAction i hi b' q j π π' square f hf P e →
    ∀ (g : Lift) (D : Sheaf.H F 0) (V : ChartsX),
    let toLocal := Equiv.cast (congrArg
      (fun Q : Sheaf (Et X) (Type (u + 1)) => Q.obj.obj (op V)) e)
    let DV := F.ΓRes (op V) (toSections D)
    let a := abelianSheafToGrpSheafObjEquiv F (op V) (.ofAdd DV)
    (restrictLifts (asOver (D +ᵥ g))).val (op V) =
      toLocal (a • toLocal.symm ((restrictLifts (asOver g)).val (op V)))

end HodgeAtoms.Stack
