module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_fibre_nodal_and_normalization_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.GroupTheory.Complement
public import Mathlib.Topology.Category.TopCat.Monoidal
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- The factorization condition for maps from projective lines to the target: after identifying
the source curve of a marked map with its normalized components, each `g v` is the map to `Y`
induced by the marked map on the component `W v`, transported along an isomorphism of the
normalized component with the projective line `P¹`. The index set `V` ranges bijectively over
the irreducible components of the normalization. -/
@[blueprint "gw_stable_map_point_normalized_factorization"]
def stableMapPointNormalizedFactorization
    (K : Type u) [Field K] [IsAlgClosed K]
    (Y : Over (Spec (.of K))) (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom (𝟙 (Spec (.of K))) n)
    (V : Type)
    (g : V → (Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of K))) ⟶ Y)) : Prop :=
  let C : Over (Spec (.of K)) := Over.mk ξ.of.obj.curve.toBase
  let gN := Limits.Sigma.desc fun W : irreducibleComponents C.left =>
    C.left.fromSpecResidueField W.property.1.genericPoint
  let insts := Stack.markedMapFibreNodalAndNormalizationComponents K Y.hom n ξ
  let hqc : QuasiCompact gN := insts.2.2.2.2.1
  letI : QuasiCompact gN := hqc
  let hqs : QuasiSeparated gN := insts.2.2.2.2.2.1
  letI : QuasiSeparated gN := hqs
  let N := Scheme.Hom.normalization gN
  let ν : N ⟶ C.left := Scheme.Hom.fromNormalization gN
  let hNoeth : IsNoetherian N := insts.2.2.2.2.2.2.1 hqc hqs
  letI : IsNoetherian N := hNoeth
  ∃ (W : V → irreducibleComponents N), Function.Bijective W ∧
    ∃ (e : ∀ v, Over.mk ((N.irreducibleComponentι (W v).1 (W v).2 ≫ ν) ≫
        ξ.of.obj.curve.toBase) ≅
        Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of K)))),
      ∀ v, (g v).left = (e v).inv.left ≫ (N.irreducibleComponentι (W v).1 (W v).2 ≫ ν) ≫
        ξ.of.obj.map ≫ Limits.pullback.fst Y.hom (𝟙 (Spec (.of K)))

end HodgeAtoms
