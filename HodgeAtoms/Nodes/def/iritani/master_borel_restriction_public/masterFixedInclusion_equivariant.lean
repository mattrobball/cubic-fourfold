module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Action.Concrete
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Ring
import Mathlib.Order.SuccPred.Fin
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.CategoryTheory.Subfunctor.Basic
import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I


/-- A morphism through the fixed locus is equivariant for the trivial action on its source. -/
theorem masterFixedInclusion_equivariant {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {F : Over S} {iF : F ⟶ W[X,I]} (incl : F ⟶ (X ⨿ Bl[X,I]) ⨿ Z[X,I])
    (hincl : incl ≫ coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent =
      iF) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (t : ℂˣ) (x : ComplexPoint F), Point.continuousMap iF x = t • Point.continuousMap iF x := by
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
  haveI : IsClosedImmersion components.left := g.fixed_closed
  haveI : Mono components := Over.mono_of_mono_left components
  intro t x
  have hfixed := (g.fixed_universal F iF).mpr
    ⟨incl, hincl, fun f hf => (cancel_mono components).mp (hf.trans hincl.symm)⟩
  change (Grp.X T ◁ iF) ≫ ModObj.smul (M := Grp.X T) (X := W[X,I]) =
    snd (Grp.X T) F ≫ iF at hfixed
  change x ≫ iF = lift (ClosedPointAction.pointsEquiv.symm t) (x ≫ iF) ≫ g.action.smul
  simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
    (congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) x ≫ f) hfixed).symm


end HodgeAtoms
