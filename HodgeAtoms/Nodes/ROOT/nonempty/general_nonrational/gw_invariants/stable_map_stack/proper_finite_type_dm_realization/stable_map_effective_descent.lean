module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_polarization_degree_object_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_stack_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_degree_substack_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_degree_closed_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_descent_via_relative_proj
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.ContinuousMap.Ordered
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.CategoryTheory.Comma.Over

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms.HilbertGraph

/-- Effective fppf descent of the actual stable-map groupoids and reconstruction of the
descended marked curve as the relative Proj of its polarized section algebra. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent"]
theorem stableMapEffectiveDescent (Y : SmoothProjectiveComplexVariety) (N : ℕ)
    (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left]
    (n : ℕ) (d : ℤ) :
    let sectionAlgebra {C S : Scheme.{0}} (π : C ⟶ S) (L : C.Modules)
        (A : GradedQuasicoherentAlgebra S) : Prop :=
      ∃ e : ∀ m, A.obj.X m ≅ (Scheme.Modules.pushforward π).obj (TauCeti.tensorPow L m),
        A.obj.toMon.one ≫ (e 0).hom = Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) ∧
        ∀ i j, A.obj.toMon.mul i j ≫ (e (i+j)).hom =
          ((e i).hom ⊗ₘ (e j).hom) ≫ Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
          (Scheme.Modules.pushforward π).map ((TauCeti.tensorPowAddIso L i j).hom ≫
            eqToHom (congrArg (TauCeti.tensorPow L) (Nat.add_comm j i)))
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    let F := stableMapSlicePseudofunctor Y.over.hom n
    let deg := stableMapPolarizationDegreeProperty Y.over H n d
    let J := Scheme.fppfTopology.over (Spec (.of ℂ))
    F.IsStack J ∧
    (∃ hPull : deg.IsClosedUnderMapObj, letI := hPull; deg.fullsubcategory.IsStack J) ∧
    (∀ (S : Over (Spec (.of ℂ))) (ξ : F.obj ⟨op S⟩),
      ∃ V : S.left.Opens, IsClosed (V : Set S.left) ∧
        ∀ (T : Over (Spec (.of ℂ))) (a : T ⟶ S),
          deg.prop ⟨op T⟩ ((F.map a.op.toLoc).toFunctor.obj ξ) ↔ Set.range a.left ⊆ V) ∧
    ∀ (S : Over (Spec (.of ℂ))) (R : Sieve S) (_ : R ∈ J S),
      let arrows := fun (i : R.arrows.category) => i.obj.hom
      ∀ D : F.DescentData arrows, ∃ ξ : F.obj ⟨op S⟩,
        Nonempty ((F.toDescentData arrows |>.obj ξ) ≅ D) ∧
        let v := ξ.obj.of.obj
        let f := v.map ≫ pullback.fst Y.over.hom S.hom
        let L := stableMapPolarization v.curve f H
        ∃ A : GradedQuasicoherentAlgebra S.left,
          sectionAlgebra v.curve.toBase L.obj A ∧
          Nonempty (Over.mk v.curve.toBase ≅ Over.mk A.obj.relativeProjToBase) ∧
          ∀ i, let g := (arrows i).left
               let z := (D.obj i).obj.of.obj
               let f' := z.map ≫ pullback.fst Y.over.hom (i.obj.left).hom
               let L' := stableMapPolarization z.curve f' H
               sectionAlgebra z.curve.toBase L'.obj ((GradedQuasicoherentAlgebra.pullback g).obj A) ∧
               ∃ c : z.curve.total ⟶ v.curve.total,
                 IsPullback c z.curve.toBase v.curve.toBase g ∧
                 (∀ k, z.curve.marking k ≫ c = g ≫ v.curve.marking k) ∧
                 c ≫ f = f' ∧ Nonempty ((InvertibleSheaf.pullback c).obj L ≅ L') :=
  ⟨stableMapSliceIsStack Y n, stableMapDegreeSubstackIsStack Y N j n d,
   stableMapDegreeClosedLocus Y N j n d, stableMapDescentViaRelativeProj Y N j n d⟩

end HodgeAtoms.HilbertGraph
