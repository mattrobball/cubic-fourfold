module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.coarse_dense_affine_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
import Mathlib.AlgebraicGeometry.Noetherian

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- A scheme map to the selected coarse open `V` that factors the coarse
image of the atlas restriction on an open neighbourhood of `U` is locally of
finite presentation: the factorisation (`hchart`) puts `φ` over the locally
Noetherian base `B` (through the atlas restriction on `U'` and the coarse
structure on `V`), `U'` is locally of finite type over `B` (open immersion
into the atlas scheme, itself locally of finite type over `B` since the
étale atlas lands in the finite-type stack `W`), and `V` is locally
Noetherian, so `φ` is locally of finite type over `B`, hence locally of
finite presentation. This is a step of
`coarseGenericChartEtaleAt_of_generic`. -/
@[blueprint "stack_coarse_generic_chart_lfp_of_generic"]
theorem coarseGenericChartLfp_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    let w := (t.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    ∀ (U' : Scheme.{u}) (j : U' ⟶ U) (φ : U' ⟶ V),
      IsOpenImmersion j →
      c.2.2.2.1.app (op U') φ = pt c.1.left.obj
        ((c.2.1.left.app (.mk (op U'))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj w)) →
      LocallyOfFinitePresentation φ := by
  intro c V w U' j φ hj hchart
  let Z := W.W.toStackOver X
  let M := c.1
  let π : StackOver.Hom Z (StackOver.ofAlgSpace M) := c.2.1
  let sB : V ⟶ B := yoneda.preimage (c.2.2.2.1 ≫ c.1.hom.hom)
  have hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack Z :=
    c.2.2.2.2.2.2.1
  have hLFTw : LocallyOfFiniteType (Z.str w) :=
    IntegralSubstack.chart_locallyOfFiniteType Z hFT U t hEtale
  let w' := ((W.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj w)
  let z' := ((π.left.app (.mk (op U'))).toFunctor.obj w')
  have hπ : (StackOver.ofAlgSpace M).str z' = Z.str w' :=
    congrArg (fun m : StackInGroupoids.Hom Z.X (schemeStack B) =>
      pt (yoneda.obj B) ((m.app (.mk (op U'))).toFunctor.obj w')) π.w
  have hstr : Z.str w' = j ≫ Z.str w :=
    StacksBridge.str_pullback Z j w
  have heval : (StackOver.ofAlgSpace M).str z' =
      M.hom.hom.app (op U') (pt M.left.obj z') := rfl
  have hb : M.hom.hom.app (op U') (c.2.2.2.1.app (op U') φ) = φ ≫ sB := by
    have h := congrArg (fun n : yoneda.obj V ⟶ yoneda.obj B =>
      n.app (op U') φ) (yoneda.map_preimage (c.2.2.2.1 ≫ c.1.hom.hom))
    exact h.symm
  have heq : φ ≫ sB = j ≫ Z.str w :=
    hb.symm.trans ((congrArg (fun x => M.hom.hom.app (op U') x) hchart).trans
      (heval.symm.trans (hπ.trans hstr)))
  haveI : LocallyOfFiniteType (Z.str w) := hLFTw
  haveI : IsOpenImmersion j := hj
  haveI : LocallyOfFiniteType (j ≫ Z.str w) := inferInstance
  haveI : LocallyOfFiniteType (φ ≫ sB) :=
    heq.symm ▸ (inferInstance : LocallyOfFiniteType (j ≫ Z.str w))
  have hLFTφ : LocallyOfFiniteType φ := locallyOfFiniteType_of_comp φ sB
  haveI : LocallyOfFiniteType sB :=
    IntegralSubstack.coarseDenseAffine_locallyOfFiniteType X W
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian sB
  exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hLFTφ

end HodgeAtoms.Stack
