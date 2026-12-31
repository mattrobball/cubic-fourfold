module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.linearization
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.master_center
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Order.Sigma
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The equivariant normal bundle `N_{Z/W}` of the fixed center `Z` in the master space `W`: the
dual of the conormal sheaf of the inclusion `Z ⟶ W` recorded by the degeneration geometry, with
the linearization, for the trivial action of `T` on `Z`, induced by the action of `T` on `W`. -/
@[blueprint "change.e7b8d065cb8302c70ee6a828"]
noncomputable def masterCenterEquivariantNormalBundle
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom)) :=
      ModObj.trivialAction (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom))
    Σ N : FiniteLocallyFreeSheaf I.subscheme,
      CoherentLinearizationGeneral (G := Grp.X Ttor) (I.subschemeι ≫ X.over.hom) N.obj :=
  letI : ModObj (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom)) :=
    ModObj.trivialAction (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom))
  letI : ModObj (Grp.X Ttor) (masterBlowup X.over I) := gKir.action
  letI : ModObj (Grp.X Ttor) (Over.mk (masterBlowup X.over I).hom) := gKir.action
  have h := degenerationCenter_conormal_locallyFree gKir
  let i : Over.mk (I.subschemeι ≫ X.over.hom) ⟶ Over.mk (masterBlowup X.over I).hom :=
    gKir.centerComponent
  letI : IsClosedImmersion i.left := h.1
  letI : IsModHom (Grp.X Ttor) i := h.2.1
  letI : Flat (Grp.X Ttor).hom := by
    rw [TauCeti.SplitTorus.groupScheme, TauCeti.DiagonalizableGroup.groupScheme_def]
    exact (TauCeti.moduleFlat_iff_flat_hopfSpec _ _).mp inferInstance
  letI : IsLocallyNoetherian X.over.left :=
    LocallyOfFiniteType.isLocallyNoetherian X.over.hom
  letI : IsLocallyNoetherian I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
  ⟨FiniteLocallyFreeSheaf.dual ⟨(Scheme.Hom.conormal gKir.centerComponent.left).obj, h.2.2⟩,
    equivariantNormalLinearization (G := Grp.X Ttor) i h.2.2⟩

end HodgeAtoms
