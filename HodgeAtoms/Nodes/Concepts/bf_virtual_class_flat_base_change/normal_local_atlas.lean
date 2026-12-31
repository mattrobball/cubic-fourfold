module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.atlas_points

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
  {pX : StackInGroupoids.Hom X (schemeStack Base)}

set_option backward.isDefEq.respectTransparency false in
/-- Let a family of embedding charts cover the points of `X` locally. Every point of the normal stack comes locally,
up to isomorphism, from a point of the total space of the dual of the conormal module of a chart in the family. -/
theorem CotangentNormalSheafCharts.exists_local_atlas (M : CotangentNormalSheafCharts p pX)
    (Good : RelativeConeEmbeddingChart p → Prop)
    (hG : ∀ x : X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c, Good c ∧ Nonempty (restrictPoint x f ⟶ c.point))
    (T : Scheme.{0}) (n : M.normal.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ R ∈ Scheme.fppfTopology T, ∀ ⦃T' : Scheme.{0}⦄ (f : T' ⟶ T), R f →
      ∃ c, Good c ∧
        letI := c.isClosedImmersion
        ∃ t : T' ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj
            (op (⟨(Scheme.Hom.conormal c.i).obj, M.conormalQC c⟩ : QuasicoherentSheaf c.U))).X.left,
          Nonempty (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.projection c.toSource).app ⟨op T'⟩).toFunctor.obj
            (((M.equivariant c).φ.app ⟨op T'⟩).toFunctor.obj
              (((M.atlas c).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk t)))) ≅
            (M.normal.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj n) := by
  let x : X.toSchPseudofunctor.CoGrothendieck := ⟨T, (M.projection.app ⟨op T⟩).toFunctor.obj n⟩
  let R : Sieve T :=
    { arrows := fun T' f => ∃ c, Good c ∧
        letI := c.isClosedImmersion
        ∃ t : T' ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj
            (op (⟨(Scheme.Hom.conormal c.i).obj, M.conormalQC c⟩ : QuasicoherentSheaf c.U))).X.left,
          Nonempty (((TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.projection c.toSource).app ⟨op T'⟩).toFunctor.obj
            (((M.equivariant c).φ.app ⟨op T'⟩).toFunctor.obj
              (((M.atlas c).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk t)))) ≅
            (M.normal.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj n)
      downward_closed := by
        rintro T' T'' f ⟨c, hc, t, ⟨i⟩⟩ g
        refine ⟨c, hc, g ≫ t, ⟨?_⟩⟩
        let Φ := M.atlas c ≫ ((M.equivariant c).φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.projection c.toSource)
        exact (Cat.Hom.toNatIso (Φ.naturality g.op.toLoc)).app (ULift.up (Discrete.mk t)) ≪≫
          (M.normal.toSchPseudofunctor.map g.op.toLoc).toFunctor.mapIso i ≪≫
            ((Cat.Hom.toNatIso (M.normal.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc)).app n).symm }
  refine ⟨R, ?_, fun T' f hf => hf⟩
  obtain ⟨R₀, hR₀, H⟩ := hG x
  refine Scheme.fppfTopology.transitive hR₀ R fun T' f hf => ?_
  obtain ⟨c, hc, ⟨φ⟩⟩ := H f hf
  let := c.isClosedImmersion
  obtain ⟨σ, -, hσ⟩ := c.exists_pointAt_iso φ
  let n' := (M.normal.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj n
  let k : (M.projection.app ⟨op T'⟩).toFunctor.obj n' ≅
      (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((M.projection.app ⟨op T⟩).toFunctor.obj n) :=
    (Cat.Hom.toNatIso (M.projection.naturality f.op.toLoc)).app n
  obtain ⟨i⟩ := nonempty_fiber_iso_of_base_eq_id σ.hom hσ
  let r : (twoFibreProductStack M.projection c.toSource).toSchPseudofunctor.obj ⟨op T'⟩ :=
    ⟨n', ULift.up (Discrete.mk (c.pointBase φ)), k ≪≫ i.symm⟩
  obtain ⟨R₁, hR₁, L⟩ := M.exists_atlas_lift c T' r
  refine Scheme.fppfTopology.superset_covering ?_ hR₁
  intro T'' g hg
  obtain ⟨t, ⟨j⟩⟩ := L g hg
  refine ⟨c, hc, t, ⟨?_⟩⟩
  exact ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} M.projection c.toSource).app ⟨op T''⟩).toFunctor.mapIso j ≪≫
    ((Cat.Hom.toNatIso (M.normal.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc)).app n).symm

end HodgeAtoms.Stack
