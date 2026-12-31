module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field_ge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_substack_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_phi_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_phi_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.closed_substack_etale_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point_height
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_t0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sober
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimension
import StacksFrontier.AlgebraicGeometry.HigherDirectImageFibreDimension.GeneralDimensionAux
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.MovingFamilySubscheme
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.Basic
import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure
import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldEvaluation
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- A point in a pulled-back closed-substack atlas has compatible images under the
lift to `V` and the scheme map to the atlas of `V`. -/
@[blueprint "flat_inverse_image_atlas_point_compatibility"]
theorem inverseImageAtlasPointCompatibility
    {B0 : Scheme.{u}} {X Y : StackOver B0}
    (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (liftZV : StackInGroupoids.Hom Z.W.toStack V.W.toStack)
    (hlift : liftZV ≫ (V.W.inclusionOver Y).left =
      (Z.W.inclusionOver X).left ≫ f.left)
    {T U B_Z : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) V.W.toStack)
    (p : StackInGroupoids.Hom (schemeStack U)
      (twoFibreProductStack f.left (t.vcomp (V.W.inclusionOver Y).left)))
    (φ : StackInGroupoids.Hom
      (twoFibreProductStack f.left (t.vcomp (V.W.inclusionOver Y).left))
      (twoFibreProductStack f.left (V.W.inclusionOver Y).left))
    (αiso : φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        f.left (V.W.inclusionOver Y).left ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
        (t.vcomp (V.W.inclusionOver Y).left))
    (i : B_Z ⟶ U)
    (q_Z : StackInGroupoids.Hom (schemeStack B_Z) Z.W.toStack)
    (hqEq : q_Z.vcomp (Z.W.inclusionOver X).left =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp
        ((p.vcomp φ).vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          f.left (V.W.inclusionOver Y).left)))
    (g : U ⟶ T)
    (hg_eq_input : yoneda.map g = homOfStrongTrans (X := yoneda.obj U)
      (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
        (t.vcomp (V.W.inclusionOver Y).left)))) :
    ∀ bz' : B_Z,
      stackPointsMap liftZV (StackPoints.ofScheme q_Z bz') =
        StackPoints.ofScheme t (g (i bz')) := by
  let tY := t.vcomp (V.W.inclusionOver Y).left
  let q : StackInGroupoids.Hom (schemeStack U)
      (twoFibreProductStack f.left (V.W.inclusionOver Y).left) := p.vcomp φ
  let p' : StackInGroupoids.Hom (schemeStack U)
      (twoFibreProductStack f.left tY) := p
  let φ' : StackInGroupoids.Hom (twoFibreProductStack f.left tY)
      (twoFibreProductStack f.left (V.W.inclusionOver Y).left) := φ
  have hinjV : Function.Injective
      (stackPointsMap (V.W.inclusionOver Y).left) := by
    rw [ClosedSubstack.stackPointsMap_inclusionOver]
    exact ClosedSubstack.pointsMap_injective V.W
  have hstar : Pseudofunctor.ofPresheafMap (yoneda.map g) =
      p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY) := by
    obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY))
    have hαeq : α = yoneda.map g := by
      have h1 : homOfStrongTrans
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)) = α := by
        rw [hα]
        ext c x
        show (homOfStrongTrans (Pseudofunctor.ofPresheafMap α)).app c x =
          α.app c x
        rfl
      rw [← hg_eq_input] at h1
      exact h1.symm
    rw [← hαeq]
    exact hα.symm
  intro bz'
  apply hinjV
  let fstXV : StackInGroupoids.Hom
      (twoFibreProductStack f.left (V.W.inclusionOver Y).left) X.X :=
    TauCeti.Stack.twoFiberProduct.fst f.left (V.W.inclusionOver Y).left
  let fstXT : StackInGroupoids.Hom (twoFibreProductStack f.left tY) X.X :=
    TauCeti.Stack.twoFiberProduct.fst f.left tY
  let sndXT : StackInGroupoids.Hom (twoFibreProductStack f.left tY)
      (schemeStack T) :=
    TauCeti.Stack.twoFiberProduct.snd f.left tY
  let vfX : StackInGroupoids.Hom
      (twoFibreProductStack f.left (V.W.inclusionOver Y).left) Y.X :=
    CategoryTheory.Pseudofunctor.StrongTrans.vcomp fstXV f.left
  let vfT : StackInGroupoids.Hom (twoFibreProductStack f.left tY) Y.X :=
    CategoryTheory.Pseudofunctor.StrongTrans.vcomp fstXT f.left
  let vsT : StackInGroupoids.Hom (twoFibreProductStack f.left tY) Y.X :=
    CategoryTheory.Pseudofunctor.StrongTrans.vcomp sndXT tY
  have e1 : @Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (CategoryTheory.Pseudofunctor.StrongTrans.vcomp φ' vfX) vfT :=
    (α_ φ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
      (V.W.inclusionOver Y).left) f.left).symm ≪≫
      Bicategory.whiskerRightIso αiso f.left
  have hFstF : stackPointsMap f.left (stackPointsMap fstXV
        (stackPointsMap φ' (StackPoints.ofScheme p' (i bz')))) =
      stackPointsMap vfX (stackPointsMap φ' (StackPoints.ofScheme p' (i bz'))) :=
    congrFun (stackPointsMap_comp_of_iso fstXV f.left vfX (Iso.refl _))
      (stackPointsMap φ' (StackPoints.ofScheme p' (i bz')))
  have hComm : stackPointsMap f.left (stackPointsMap fstXT
        (StackPoints.ofScheme p' (i bz'))) =
      stackPointsMap vsT (StackPoints.ofScheme p' (i bz')) :=
    congrFun (stackPointsMap_comp_of_iso fstXT f.left vsT
      (twoFibreProductComm f.left tY)) (StackPoints.ofScheme p' (i bz'))
  have stepL : stackPointsMap (V.W.inclusionOver Y).left
        (stackPointsMap liftZV (StackPoints.ofScheme q_Z bz')) =
      stackPointsMap tY (stackPointsMap sndXT
        (StackPoints.ofScheme p' (i bz'))) := by
    have s1 : stackPointsMap (V.W.inclusionOver Y).left
          (stackPointsMap liftZV (StackPoints.ofScheme q_Z bz')) =
        stackPointsMap
          (CategoryTheory.Pseudofunctor.StrongTrans.vcomp
            (Z.W.inclusionOver X).left f.left)
          (StackPoints.ofScheme q_Z bz') :=
      congrFun (stackPointsMap_comp_of_iso liftZV _ _
        (eqToIso (show CategoryTheory.Pseudofunctor.StrongTrans.vcomp
            liftZV (V.W.inclusionOver Y).left =
          CategoryTheory.Pseudofunctor.StrongTrans.vcomp
            (Z.W.inclusionOver X).left f.left from hlift))) _
    have s2 : stackPointsMap
          (CategoryTheory.Pseudofunctor.StrongTrans.vcomp
            (Z.W.inclusionOver X).left f.left)
          (StackPoints.ofScheme q_Z bz') =
        stackPointsMap f.left (stackPointsMap (Z.W.inclusionOver X).left
          (StackPoints.ofScheme q_Z bz')) :=
      congrFun (stackPointsMap_comp_of_iso (Z.W.inclusionOver X).left
        f.left _ (Iso.refl _)).symm _
    have s3 : stackPointsMap f.left (stackPointsMap (Z.W.inclusionOver X).left
          (StackPoints.ofScheme q_Z bz')) =
        stackPointsMap f.left
          (StackPoints.ofScheme (q_Z.vcomp (Z.W.inclusionOver X).left) bz') :=
      congrArg (stackPointsMap f.left)
        (stackPointsMap_ofScheme_comp q_Z (Z.W.inclusionOver X).left bz')
    have s4 : stackPointsMap f.left
          (StackPoints.ofScheme (q_Z.vcomp (Z.W.inclusionOver X).left) bz') =
        stackPointsMap f.left (StackPoints.ofScheme
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp
            (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
              (V.W.inclusionOver Y).left))) bz') := by
      rw [hqEq]
    have s5 : stackPointsMap f.left (StackPoints.ofScheme
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map i)).vcomp
            (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
              (V.W.inclusionOver Y).left))) bz') =
        stackPointsMap f.left (StackPoints.ofScheme
          (q.vcomp fstXV) (i bz')) := by
      rw [StackPoints.ofScheme_precomp]
    have s6 : stackPointsMap f.left (StackPoints.ofScheme
          (q.vcomp fstXV) (i bz')) =
        stackPointsMap f.left (stackPointsMap fstXV
          (StackPoints.ofScheme q (i bz'))) :=
      congrArg (stackPointsMap f.left)
        (stackPointsMap_ofScheme_comp q fstXV (i bz')).symm
    have s7 : stackPointsMap f.left (stackPointsMap fstXV
          (StackPoints.ofScheme q (i bz'))) =
        stackPointsMap f.left (stackPointsMap fstXV
          (stackPointsMap φ' (StackPoints.ofScheme p' (i bz')))) :=
      congrArg (fun s => stackPointsMap f.left (stackPointsMap fstXV s))
        (stackPointsMap_ofScheme_comp p' φ' (i bz')).symm
    have s9 : stackPointsMap vfX
          (stackPointsMap φ' (StackPoints.ofScheme p' (i bz'))) =
        stackPointsMap vfT (StackPoints.ofScheme p' (i bz')) :=
      congrFun (stackPointsMap_comp_of_iso φ' vfX vfT e1)
        (StackPoints.ofScheme p' (i bz'))
    have s10 : stackPointsMap vfT (StackPoints.ofScheme p' (i bz')) =
        stackPointsMap f.left (stackPointsMap fstXT
          (StackPoints.ofScheme p' (i bz'))) :=
      congrFun (stackPointsMap_comp_of_iso fstXT f.left vfT
        (Iso.refl _)).symm (StackPoints.ofScheme p' (i bz'))
    have s12 : stackPointsMap vsT (StackPoints.ofScheme p' (i bz')) =
        stackPointsMap tY (stackPointsMap sndXT
          (StackPoints.ofScheme p' (i bz'))) :=
      congrFun (stackPointsMap_comp_of_iso sndXT tY vsT
        (Iso.refl _)).symm (StackPoints.ofScheme p' (i bz'))
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans
      (s7.trans (hFstF.trans (s9.trans (s10.trans (hComm.trans s12))))))))))
  have stepR : stackPointsMap (V.W.inclusionOver Y).left
        (StackPoints.ofScheme t (g (i bz'))) =
      stackPointsMap tY (stackPointsMap sndXT
        (StackPoints.ofScheme p' (i bz'))) := by
    have r1 : stackPointsMap (V.W.inclusionOver Y).left
          (StackPoints.ofScheme t (g (i bz'))) =
        StackPoints.ofScheme (t.vcomp (V.W.inclusionOver Y).left)
          (g (i bz')) :=
      stackPointsMap_ofScheme_comp t _ _
    have r2 : StackPoints.ofScheme (t.vcomp (V.W.inclusionOver Y).left)
          (g (i bz')) =
        StackPoints.ofScheme tY (g (i bz')) := rfl
    have r3 : StackPoints.ofScheme tY (g (i bz')) =
        StackPoints.ofScheme
          ((Pseudofunctor.ofPresheafMap (yoneda.map g)).vcomp tY) (i bz') :=
      (StackPoints.ofScheme_precomp tY g (i bz')).symm
    have r4 : StackPoints.ofScheme
          ((Pseudofunctor.ofPresheafMap (yoneda.map g)).vcomp tY) (i bz') =
        StackPoints.ofScheme
          ((p.vcomp sndXT).vcomp tY) (i bz') :=
      congrArg (fun s => StackPoints.ofScheme (s.vcomp tY) (i bz')) hstar
    have r5 : StackPoints.ofScheme
          ((p.vcomp sndXT).vcomp tY) (i bz') =
        stackPointsMap tY (StackPoints.ofScheme
          (p.vcomp sndXT) (i bz')) :=
      (stackPointsMap_ofScheme_comp _ tY _).symm
    have r6 : stackPointsMap tY (StackPoints.ofScheme
          (p.vcomp sndXT) (i bz')) =
        stackPointsMap tY (stackPointsMap sndXT
          (StackPoints.ofScheme p' (i bz'))) :=
      congrArg (stackPointsMap tY)
        (stackPointsMap_ofScheme_comp p' sndXT (i bz')).symm
    exact r1.trans (r2.trans (r3.trans (r4.trans (r5.trans r6))))
  exact stepL.trans stepR.symm

end HodgeAtoms.Stack
