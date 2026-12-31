module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1
public import HodgeAtoms.Nodes.change.e7b8d065cb8302c70ee6a828
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.weight_summand_locally_free
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1_public.ofLinearization
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.SuccPred.TypeTags
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Limits.Weighted.HasWeightedLimit
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.Data.Sigma.Interval
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Order.Grade
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Convenient.Category
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.Topology.Algebra.ProperAction.Basic
public import TauCeti.Topology.Separation.Sigma

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- The part of the equivariant normal bundle `N_{Z/W}` of the fixed center on which the torus acts
on normal vectors with weight `b`, that is `t • v = t ^ b v`, as a vector bundle on `Z`. The
linearization `a^* N ≅ q^* N` sends a normal vector `v` to `t⁻¹ • v`, so this is the summand of the
character `-b` in its weight decomposition. With this sign the trivial line of `N_{Z/W}` has weight
`1` and `N_{Z/X}` has weight `-1`. -/
@[blueprint "master_center_normal_weight_bundle"]
noncomputable def masterCenterNormalWeightBundle
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (b : ℤ) :
    FiniteLocallyFreeSheaf I.subscheme :=
  letI : ModObj (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom)) :=
    ModObj.trivialAction (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom))
  let N := masterCenterEquivariantNormalBundle X I gKir
  ⟨((CharacterWeightDecomposition.ofLinearization (I.subschemeι ≫ X.over.hom) N.1.obj N.2
      rfl).summand (-b)).toSheafOfModules,
    characterWeightSummand_locallyFree _ _ N.1.property _ _ _ (-b)⟩

/-- The normal weight bundles are the summands of the character decomposition of the
actual equivariant normal bundle, with the same decomposition for every weight: the part of
weight `b` on normal vectors is the summand of the character `-b`. -/
theorem masterCenterNormalWeightBundle_compatible
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom)) :=
      ModObj.trivialAction (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom))
    let N := masterCenterEquivariantNormalBundle X I gKir
    ∃ D : CharacterWeightDecomposition (I.subschemeι ≫ X.over.hom) N.1.obj N.2 rfl,
      ∀ b : ℤ, Nonempty ((masterCenterNormalWeightBundle X I gKir b).obj ≅
        (D.summand (-b)).toSheafOfModules) := by
  dsimp only
  letI : ModObj (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom)) :=
    ModObj.trivialAction (Grp.X Ttor) (Over.mk (I.subschemeι ≫ X.over.hom))
  exact ⟨CharacterWeightDecomposition.ofLinearization (I.subschemeι ≫ X.over.hom)
    (masterCenterEquivariantNormalBundle X I gKir).1.obj
    (masterCenterEquivariantNormalBundle X I gKir).2 rfl, fun _ => ⟨Iso.refl _⟩⟩

end HodgeAtoms
