module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.smooth_charts_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.def.stack_layer.stack_over.str
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory CategoryTheory.Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

/-- Subtract the relative dimension of a marking chart from its local dimension. -/
theorem universalCurveChart_dimension {L : Type} [Field L] (k : ℕ) (Y : StackOver (Spec (CommRingCat.of L)))
    (N : {m : ℕ // 3 ≤ k + m} → Over (Spec (CommRingCat.of L)))
    (Q : ∀ m, StackInGroupoids.Hom (schemeStack (N m).left) Y.X)
    (hbase : ∀ m, homOfStrongTrans ((Q m).vcomp Y.toBase) = yoneda.map (N m).hom)
    (hs : ∀ m, Smooth (N m).hom)
    (hd : ∀ m, ∀ z : (N m).left, TauCeti.topologicalKrullDimAt (N m).left z =
      (((k + m.val + 1 - 3 : ℕ) : ℕ∞) : WithBot ℕ∞))
    (hSmooth : ∀ m, IsRepresentableWith (HoldsViaSome @Smooth) (Q m))
    (hRel : ∀ m, IsRepresentableWith (HoldsViaSome (@SmoothOfRelativeDimension m.val)) (Q m))
    (hSurj : ∀ (K : Type 0) [Field K] [IsAlgClosed K]
      (x' : Y.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      ∃ (m : {m : ℕ // 3 ≤ k + m}) (a : Spec (CommRingCat.of K) ⟶ (N m).left),
        Nonempty (((Q m).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (show ULift.{1} (Discrete (Spec (CommRingCat.of K) ⟶ (N m).left)) from ⟨⟨a⟩⟩) ≅ x'))
    (x : GeometricPoint Y.X) : HasDimensionAt Y x ((k : ℤ) - 2) := by
  classical
  let T' := Spec (CommRingCat.of x.K)
  let xObj := (x.point.app (.mk (op T'))).toFunctor.obj
      (show ULift.{1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩)
  obtain ⟨m0, amap, ⟨φ⟩⟩ := hSurj x.K xObj
  obtain ⟨R', hRsm'⟩ := (hRel m0).2.2 T' x.point
  let κ : Scheme.{0}ᵒᵖ := op T'
  let dp : CategoricalPullback ((Q m0).app ⟨κ⟩).toFunctor (x.point.app ⟨κ⟩).toFunctor :=
    { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (N m0).left) κ).symm amap
      snd := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') κ).symm (𝟙 T')
      iso := φ }
  let ξ : R'.space.obj κ := R'.pointOf dp
  have hξ : Nonempty ((R'.equiv κ).obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := R'.space) κ).symm ξ) ≅
      { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (N m0).left) κ).symm amap,
        snd := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') κ).symm (𝟙 T'),
        iso := φ }) :=
    R'.objOf_pointOf_iso dp
  have he := hasSpaceDimensionAt_spec_of_smoothOfRelativeDimension m0.val R' hRsm' ξ
  obtain ⟨a, ha, hdim⟩ :=
    hasDimensionAt_of_smooth_charts Y (fun m => (N m).left) Q hSmooth hSurj
      (Or.inl (fun m => by
        have := hs m
        have e := congrArg (fun ψ : yoneda.obj (N m).left ⟶ yoneda.obj (Spec (CommRingCat.of L)) =>
          ψ.app (op (N m).left) (𝟙 _)) (hbase m)
        have hchart : Y.str (((Q m).app ⟨op (N m).left⟩).toFunctor.obj
            (show ULift.{1} (Discrete ((N m).left ⟶ (N m).left)) from ⟨⟨𝟙 _⟩⟩)) =
            (N m).hom :=
          ((homOfStrongTrans_app ((Q m).vcomp Y.toBase) (op (N m).left) (𝟙 _)).symm.trans e).trans
            (Category.id_comp (N m).hom)
        rw [hchart]
        infer_instance)) x m0 amap φ R' ξ hξ m0.val he
  have ha' : a = k + m0.val + 1 - 3 :=
    ENat.natCast_inj.mp (WithBot.coe_injective (ha.symm.trans (hd m0 _)))
  have := m0.property
  rw [show (k : ℤ) - 2 = (a : ℤ) - (m0.val : ℤ) by omega]
  exact hdim

end HodgeAtoms.Stack
