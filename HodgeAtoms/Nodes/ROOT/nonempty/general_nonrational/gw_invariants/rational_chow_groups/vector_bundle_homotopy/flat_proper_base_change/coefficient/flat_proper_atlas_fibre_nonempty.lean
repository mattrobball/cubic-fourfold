module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A point of the source scheme whose image in the target agrees with a
field-valued point gives a point of any scheme representing the fibre:
equality in the point space is witnessed over a common field, and that
witness is a point of the 2-fibre product over the common field, hence a
point of the representing scheme. Step of
`flat_proper_atlas_generic_fibre_zero_dim`. -/
@[blueprint "flat_proper_atlas_fibre_nonempty"]
theorem flatProperAtlasFibreNonempty {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (f : StackInGroupoids.Hom (schemeStack U) V.W.toStack)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (η : U)
    (halign : StackPoints.ofScheme f η =
      StackPoints.ofScheme rV (IsLocalRing.closedPoint F))
    (R : SpaceRep f rV) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space) :
    Nonempty T := by
  classical
  have hpull : ∀ {S₁ S₂ W : Scheme.{u}} (i : S₁ ⟶ S₂) (t : S₂ ⟶ W),
      ((schemeStack W).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S₂ ⟶ W)) from ⟨⟨t⟩⟩) =
        (show ULift.{u + 1} (Discrete (S₁ ⟶ W)) from ⟨⟨i ≫ t⟩⟩) := by
    intro S₁ S₂ W i t
    rfl
  have hpull_id : ∀ {W S' : Scheme.{u}} (t : S' ⟶ W),
      ((schemeStack W).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) =
        (show ULift.{u + 1} (Discrete (S' ⟶ W)) from ⟨⟨t⟩⟩) := by
    intro W S' t
    rw [hpull t (𝟙 W), Category.comp_id]
  -- The object of the target stack attached to `p` at a point, pulled back
  -- along a map to the residue-field spectrum, is the image of the composite map.
  have isoA : ∀ {W : Scheme.{u}}
      (p : StackInGroupoids.Hom (schemeStack W) V.W.toStack) (s : W)
      {L : Scheme.{u}} (k : L ⟶ Spec (W.residueField s)),
      Nonempty ((p.app (.mk (op L))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ W)) from
            ⟨⟨k ≫ W.fromSpecResidueField s⟩⟩) ≅
        (V.W.toStack.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
          ((V.W.toStack.toSchPseudofunctor.map
              (W.fromSpecResidueField s).op.toLoc).toFunctor.obj
            ((p.app (.mk (op W))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)))) := by
    intro W p s L k
    exact ⟨(p.app (.mk (op L))).toFunctor.mapIso
        (eqToIso (hpull k (W.fromSpecResidueField s))).symm ≪≫
      (Cat.Hom.toNatIso (p.naturality k.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (Spec (W.residueField s) ⟶ W)) from
          ⟨⟨W.fromSpecResidueField s⟩⟩) ≪≫
      (V.W.toStack.toSchPseudofunctor.map k.op.toLoc).toFunctor.mapIso
        ((p.app (.mk (op (Spec (W.residueField s))))).toFunctor.mapIso
            (eqToIso (hpull_id (W.fromSpecResidueField s))).symm ≪≫
          (Cat.Hom.toNatIso (p.naturality (W.fromSpecResidueField s).op.toLoc)).app
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))⟩
  rw [StackPoints.ofScheme_eq_ofObj f η,
    StackPoints.ofScheme_eq_ofObj rV (IsLocalRing.closedPoint F)] at halign
  simp only [StackPoints.ofObj_eq_quot_mk] at halign
  obtain ⟨L, hL, i, j, ⟨eV⟩⟩ := stackPoints_exact.mp halign
  obtain ⟨eα⟩ := isoA f η i
  obtain ⟨eβ⟩ := isoA rV (IsLocalRing.closedPoint F) j
  let eL : (f.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ U)) from
          ⟨⟨i ≫ U.fromSpecResidueField η⟩⟩) ≅
      (rV.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1}
            (Discrete (L ⟶ Spec (CommRingCat.of F))) from
          ⟨⟨j ≫ (Spec (CommRingCat.of F)).fromSpecResidueField
              (IsLocalRing.closedPoint F)⟩⟩) :=
    eα ≪≫ eV ≪≫ eβ.symm
  let c : CategoryTheory.Limits.CategoricalPullback (f.app ⟨op L⟩).toFunctor
      (rV.app ⟨op L⟩).toFunctor :=
    ⟨(show ULift.{u + 1} (Discrete (L ⟶ U)) from
        ⟨⟨i ≫ U.fromSpecResidueField η⟩⟩),
     (show ULift.{u + 1} (Discrete (L ⟶ Spec (CommRingCat.of F))) from
        ⟨⟨j ≫ (Spec (CommRingCat.of F)).fromSpecResidueField
            (IsLocalRing.closedPoint F)⟩⟩), eL⟩
  have y : R.space.obj (op L) := R.pointOf c
  have hneL : Nonempty L := by
    obtain ⟨K, hK, ⟨eS⟩⟩ := hL
    obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
    exact ⟨eS.inv.base ⟨I, hI.isPrime⟩⟩
  obtain ⟨l⟩ := hneL
  let φ : L ⟶ T := e.inv.app (op L) y
  exact ⟨φ l⟩

end HodgeAtoms.Stack
