module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import StacksFrontier.RingTheory.RelativeDimension.QuasiFinite

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

set_option linter.style.haveILetI false

/-- A separated Deligne–Mumford stack of finite type over `Spec ℂ` with a smooth scheme atlas
`W ⟶ Spec ℂ` mapping étale and surjectively to it is a smooth algebraic stack of dimension `n`
whenever smoothness of relative dimension `t` for `W ⟶ Spec ℂ` forces `n = t` (for every `t`);
the dimension at a geometric point is measured on a lift of the point to `W`, which exists even
when `n` is negative, since the lift itself supplies a point of `W`. -/
theorem qrrSmoothAtlasDimension (U : StackOver (Spec (CommRingCat.of ℂ)))
    (_hU : IsSeparatedDMFiniteType U)
    (W : Over (Spec (CommRingCat.of ℂ))) (w : StackOver.Hom (schemeOverStack W) U)
    (het : IsRepresentableWith (HoldsViaSome @Etale) w.left)
    (hsu : IsRepresentableWith (HoldsViaSome @Surjective) w.left)
    (hs : Smooth W.hom) (n : ℤ)
    (h : Nonempty W.left → ∃ t : ℕ, n = (t : ℤ) ∧ SmoothOfRelativeDimension t W.hom) :
    SmoothAlgebraicStackOfDimension U n := by
  have holdsMono : ∀ {F G : SchPseudofunctor.{0}} {m : F.StrongTrans G}
      {P Q : MorphismProperty Scheme.{0}},
      (∀ {A B : Scheme.{0}} (g : A ⟶ B), P g → Q g) →
      IsRepresentableWith (HoldsViaSome P) m → IsRepresentableWith (HoldsViaSome Q) m := by
    intro F G m P Q hPQ hm
    refine ⟨hm.1, hm.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hm.2.2 T t
    exact ⟨R, π, hPQ _ hπ⟩
  let A : SmoothAtlas U.X.toSchPseudofunctor :=
    { U := W.left
      map := w.left
      isSmooth := holdsMono (fun g hg => by haveI := hg; infer_instance) het
      isSurjective := hsu }
  have hatlas : U.atlasStr A = W.hom := by
    have hstr := w.str_app W.left
      (show ULift.{1} (Discrete (W.left ⟶ W.left)) from ⟨⟨𝟙 W.left⟩⟩)
    exact hstr
  have hU_lft : LocallyOfFiniteType W.hom := by
    haveI := hs
    infer_instance
  refine ⟨SmoothAtlas.isAlgebraicStack U.X A, ⟨A, ?_⟩, fun x => ?_⟩
  · show Smooth (U.atlasStr A)
    rw [hatlas]
    exact hs
  · obtain ⟨a, ⟨φ⟩⟩ := A.lift_geometricPoint x.K
      ((x.point.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj ⟨⟨𝟙 _⟩⟩)
    obtain ⟨t, rfl, ht⟩ := h ⟨a.base (IsLocalRing.closedPoint x.K)⟩
    refine hasDimensionAt_of_etale_atlas_lift U W w hU_lft het hsu x a φ t ?_
    have hT : TauCeti.topologicalKrullDimAt W.left (a.base (IsLocalRing.closedPoint x.K)) =
        ((t : ℕ∞) : WithBot ℕ∞) :=
      topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField W.hom ht _
    rw [← Stacks.krullDimAt_eq_topologicalKrullDimAt]
    rw [TauCeti.topologicalKrullDimAt_eq_iInf] at hT
    exact hT

end HodgeAtoms
