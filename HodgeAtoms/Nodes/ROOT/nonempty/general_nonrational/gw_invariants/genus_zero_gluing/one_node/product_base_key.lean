module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.Topology.Dimension.Krull
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import Mathlib.AlgebraicGeometry.ResidueField

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The local Krull dimension of a smooth scheme `Y` over a field at every point is the
natural number underlying the dimension of its stack. -/
theorem schemeOverStack_topologicalKrullDimAt_eq {K : Type} [Field K]
    {Y : Over (Spec (CommRingCat.of K))} {c : ℤ}
    (hY : SmoothAlgebraicStackOfDimension (schemeOverStack Y) c) (hYsm : Smooth Y.hom)
    (y0 : ↥Y.left) :
    ∃ n : ℕ, Stacks.topologicalKrullDimAt Y.left y0 = ((n : ℕ∞) : WithBot ℕ∞) ∧
      c = (n : ℤ) := by
  have hYbase : (schemeOverStack Y).toBase = schemeStackMap Y.hom := by
    change HodgeAtoms.Stack.ofPresheafHom
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map Y.hom).hom =
      HodgeAtoms.schemeStackMap Y.hom
    rw [HodgeAtoms.schemeStackMap_def,
      TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]
  let iId : StackInGroupoids.Hom (schemeStack Y.left) (schemeStack Y.left) :=
    𝟙 (schemeStack Y.left).toSchPseudofunctor
  have hidEquiv : iId.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff iId).2 fun U =>
      inferInstanceAs ((𝟭 ((schemeStack Y.left).toSchPseudofunctor.obj ⟨op U⟩)).IsEquivalence)
  let L := AlgebraicClosure (Y.left.residueField y0)
  let ι : Spec (CommRingCat.of L) ⟶ Y.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (Y.left.residueField y0) L)) ≫
      Y.left.fromSpecResidueField y0
  have hι : ι.base (IsLocalRing.closedPoint L) = y0 := by
    show (Y.left.fromSpecResidueField y0).base
      ((Spec.map (CommRingCat.ofHom (algebraMap (Y.left.residueField y0) L))).base
        (IsLocalRing.closedPoint L)) = y0
    exact Scheme.fromSpecResidueField_apply y0 _
  let x : GeometricPoint (schemeOverStack Y).X := ⟨L, schemeStackMap ι⟩
  let pId : StackOver.Hom ⟨schemeStack Y.left, schemeStackMap Y.hom⟩ (schemeOverStack Y) :=
    StackOver.Hom.mk' iId (fun T x => by
      show pt (yoneda.obj (Spec (CommRingCat.of K)))
          (((schemeOverStack Y).toBase.app ⟨op T⟩).toFunctor.obj x) =
        pt (yoneda.obj (Spec (CommRingCat.of K)))
          (((schemeStackMap Y.hom).app ⟨op T⟩).toFunctor.obj x)
      rw [hYbase])
  have hp_et : IsRepresentableWith (HoldsViaSome @Etale) pId.left :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Etale)
      (fun W => inferInstanceAs (Etale (𝟙 W))) iId hidEquiv
  have hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) pId.left :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Surjective)
      (fun W => inferInstanceAs (Surjective (𝟙 W))) iId hidEquiv
  have hφ : (pId.left.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Y.left)
        (op (Spec (CommRingCat.of L)))).symm ι) ≅
      (x.point.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of L)))
        (op (Spec (CommRingCat.of L)))).symm (𝟙 _)) := Iso.refl _
  obtain ⟨n, hn, hcn⟩ := topologicalKrullDimAt_eq_of_hasDimensionAt_etale_atlas
    (schemeOverStack Y) hY.1 Y pId
    (by haveI : Smooth Y.hom := hYsm; infer_instance) hp_et hp_surj x (hY.2.2 x) ι hφ
  refine ⟨n, ?_, hcn⟩
  rwa [hι] at hn

end HodgeAtoms.Stack
