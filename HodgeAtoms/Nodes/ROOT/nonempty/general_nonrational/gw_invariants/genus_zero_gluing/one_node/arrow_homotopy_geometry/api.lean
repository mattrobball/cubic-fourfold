module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.toOver
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.toOver
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.space_rep_equivalence

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {K : Type} [Field K]

/-- The underlying stack of the affine line stack is the scheme stack of `A¹`. -/
theorem arrowHomotopyA1Stack_X :
    (arrowHomotopyA1Stack (K := K)).X = schemeStack (arrowHomotopyA1 K) := by
  rfl

/-- The affine line stack over `K` is `Spec K[X₀]` over `Spec K` via `algebraMap`. -/
theorem arrowHomotopyA1Stack_eq :
    arrowHomotopyA1Stack (K := K) =
      ⟨schemeStack (Spec (CommRingCat.of (MvPolynomial (Fin 1) K))),
        schemeStackMap (Spec.map (CommRingCat.ofHom
          (algebraMap K (MvPolynomial (Fin 1) K))))⟩ := by
  rfl

/-- The underlying stack of the point stack is the scheme stack of `Spec K`. -/
theorem arrowHomotopyPtStack_X :
    (arrowHomotopyPtStack (K := K)).X = schemeStack (Spec (CommRingCat.of K)) := by
  rfl

/-- The point `0` of `A¹` is `Spec.map` of evaluation at `0`. -/
theorem arrowHomotopyPt0A1_eq :
    arrowHomotopyPt0A1 (K := K) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => (0 : K)))) := by
  rfl

/-- The point `1` of `A¹` is `Spec.map` of evaluation at `1`. -/
theorem arrowHomotopyPt1A1_eq :
    arrowHomotopyPt1A1 (K := K) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ : Fin 1 => (1 : K)))) := by
  rfl

/-- The underlying stack of the over-category image of a stack over `S` is the stack itself. -/
theorem stackOverToOverLeft {S : Scheme.{u}} (𝒳 : StackOver S) :
    (StackOver.toOver 𝒳).left = 𝒳.X := by
  rfl


/-- The scheme map at a chart point of a composite with the transported point `0` stack
morphism is the chart point's scheme map followed by the point `0` scheme morphism. -/
theorem arrowHomotopyPt0A1Stack_vcomp_pt_down_as {R : StackInGroupoids}
    (h : StackInGroupoids.Hom R (schemeStack (Spec (CommRingCat.of K))))
    (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
    (j : U.unop.V.obj.Elements) :
    (((Pseudofunctor.StrongTrans.vcomp h (eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt0A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.obj
      ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as =
    (((h.app ⟨j.1⟩).toFunctor.obj ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as ≫
      arrowHomotopyPt0A1 (K := K)) :=
  Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from
    (((eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt0A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.map (𝟙 _))

/-- The scheme map at a chart point of a composite with the transported point `1` stack
morphism is the chart point's scheme map followed by the point `1` scheme morphism. -/
theorem arrowHomotopyPt1A1Stack_vcomp_pt_down_as {R : StackInGroupoids}
    (h : StackInGroupoids.Hom R (schemeStack (Spec (CommRingCat.of K))))
    (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
    (j : U.unop.V.obj.Elements) :
    (((Pseudofunctor.StrongTrans.vcomp h (eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt1A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.obj
      ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as =
    (((h.app ⟨j.1⟩).toFunctor.obj ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as ≫
      arrowHomotopyPt1A1 (K := K)) :=
  Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from
    (((eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt1A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.map (𝟙 _))

/-- The scheme map at a chart point of the transported point `0` composite equals the
transported scheme map of the original point `0` composite. -/
theorem arrowHomotopyPt0A1Stack_eqToHom_vcomp_pt_down_as {R : StackInGroupoids}
    (h : StackInGroupoids.Hom R (arrowHomotopyPtStack (K := K)).X)
    (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
    (j : U.unop.V.obj.Elements) :
    (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X)).app ⟨j.1⟩).toFunctor.obj
      (((h ≫ (arrowHomotopyPt0A1Stack (K := K)).left).app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))))).down.as =
    (((Pseudofunctor.StrongTrans.vcomp (h ≫ eqToHom arrowHomotopyPtStack_X) (eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt0A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.obj
      ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as :=
  Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from
    (((eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt0A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.map (𝟙 _))

/-- The scheme map at a chart point of the transported point `1` composite equals the
transported scheme map of the original point `1` composite. -/
theorem arrowHomotopyPt1A1Stack_eqToHom_vcomp_pt_down_as {R : StackInGroupoids}
    (h : StackInGroupoids.Hom R (arrowHomotopyPtStack (K := K)).X)
    (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
    (j : U.unop.V.obj.Elements) :
    (((eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
              arrowHomotopyA1Stack_X)).app ⟨j.1⟩).toFunctor.obj
      (((h ≫ (arrowHomotopyPt1A1Stack (K := K)).left).app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))))).down.as =
    (((Pseudofunctor.StrongTrans.vcomp (h ≫ eqToHom arrowHomotopyPtStack_X) (eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt1A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.obj
      ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as :=
  Discrete.eq_of_hom (show Discrete.mk _ ⟶ Discrete.mk _ from
    (((eqToHom (arrowHomotopyPtStack_X.symm.trans
          (stackOverToOverLeft (arrowHomotopyPtStack (K := K))).symm) ≫
        (arrowHomotopyPt1A1Stack (K := K)).left ≫
        eqToHom ((stackOverToOverLeft (arrowHomotopyA1Stack (K := K))).trans
          arrowHomotopyA1Stack_X))).app ⟨j.1⟩).toFunctor.map (𝟙 _))

/-- The structure morphism of the affine-line stack is flat. -/
theorem arrowHomotopyA1Stack_toBase_isFlatMorphismDMStacks :
    IsFlatMorphismDMStacks (arrowHomotopyA1Stack (K := K)).toBase := by
  haveI : Smooth (arrowHomotopyA1Struct K) :=
    SmoothOfRelativeDimension.smooth 1 _
  haveI : Flat (arrowHomotopyA1Struct K) := inferInstance
  show IsFlatMorphismDMStacks (schemeStackMap (arrowHomotopyA1Struct K))
  exact schemeStackMap_isFlatMorphismDMStacks

/-- The structure morphism of the affine-line stack has pure relative dimension one. -/
theorem arrowHomotopyA1Stack_toBase_isPureRelativeDimensionDMStacks :
    IsPureRelativeDimensionDMStacks (arrowHomotopyA1Stack (K := K)).toBase 1 := by
  haveI : SmoothOfRelativeDimension 1 (arrowHomotopyA1Struct K) := inferInstance
  haveI : PureRelativeDimension 1 (arrowHomotopyA1Struct K) :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp inferInstance).2
  haveI : LocallyOfFiniteType (arrowHomotopyA1Struct K) := inferInstance
  show IsPureRelativeDimensionDMStacks (schemeStackMap (arrowHomotopyA1Struct K)) 1
  exact schemeStackMap_isPureRelativeDimensionDMStacks

/-- The structure morphism of the affine-line stack is representable and flat. -/
theorem arrowHomotopyA1Stack_toBase_representableFlat :
    IsRepresentableWith (HoldsViaSome @Flat) (arrowHomotopyA1Stack (K := K)).toBase := by
  haveI : Smooth (arrowHomotopyA1Struct K) :=
    SmoothOfRelativeDimension.smooth 1 _
  haveI : Flat (arrowHomotopyA1Struct K) := inferInstance
  show IsRepresentableWith (HoldsViaSome @Flat) (schemeStackMap (arrowHomotopyA1Struct K))
  exact schemeMap_isRepresentableWith _ inferInstance

/-- The structure morphism of the point stack `Spec K` is a fibrewise equivalence. -/
theorem arrowHomotopyPtStack_toBase_isFiberwiseEquiv {K : Type} [Field K] :
    (arrowHomotopyPtStack (K := K)).toBase.IsFiberwiseEquiv := by
  unfold arrowHomotopyPtStack
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  exact schemeStackMap_isEquivalence (𝟙 (Spec (CommRingCat.of K))) ⟨Opposite.op T⟩

end HodgeAtoms.Stack
