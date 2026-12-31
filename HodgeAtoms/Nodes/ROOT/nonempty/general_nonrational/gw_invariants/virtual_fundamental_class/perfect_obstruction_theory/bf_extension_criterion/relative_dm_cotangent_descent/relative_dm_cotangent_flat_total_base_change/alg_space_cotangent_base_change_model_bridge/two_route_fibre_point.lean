module

public meta import HodgeAtoms.Blueprint.Attr
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.two_route_point_germ
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_point_germ

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.etale_object_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_inverse_image_compatibility.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.scheme_point_etale_fiber_value_ext
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement

/-!
# The two routes agree on germs at a fibre point

For a commuting square of algebraic spaces and any étale object `C` over the base, the two
routes around the square agree on the germs of sections over `C` at fibre points with the same
underlying point. The proof pulls `C` back along the square.
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe w w' u

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "classify(" X ", " U ", " P ", " s ")" =>
  ((sheafificationAdjunction J(X) (Type _)).homEquiv (yoneda.obj U) P).symm
    (yonedaEquiv.symm s)
set_option quotPrecheck false in
local notation "Ind(" g ", " h ", " h' ")" => (inducedEtaleRingedToposMorphism g h h').geometric

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)


/-- A morphism into an algebraic space has no nontrivial 2-cells. -/
private theorem spaceTwoCell_subsingleton {F : SchPseudofunctor.{u}} {X : AlgSpace.{u}}
    (a b : F ⟶ (ofAlgSpace X).toSchPseudofunctor) : Subsingleton (a ≅ b) := by
  refine ⟨fun i j => ?_⟩
  apply Iso.ext
  ext T y
  exact Subsingleton.elim _ _

attribute [local instance] spaceTwoCell_subsingleton

/-- The structure map of an étale object over an algebraic space is a map of spaces. -/
private theorem exists_spaceMap_of_etaleObject {X0 : AlgSpace.{u}} (C : Site(ofAlgSpace X0)) :
    ∃ c : C.V ⟶ X0, C.v = ofPresheafHom c.hom :=
  ⟨ObjectProperty.homMk (homOfStrongTrans C.v), strongTrans_eq_of_pt (fun T y => rfl)⟩

/-- Lift a pair of points to a pullback of presheaves. -/
private theorem exists_pt_of_isPullback {P A B X : TauCeti.AlgebraicGeometry.SchemePresheaf.{u}}
    {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ X} {g : B ⟶ X} (h : IsPullback fst snd f g)
    {T : Scheme.{u}} (a : A.obj (op T)) (b : B.obj (op T))
    (hab : f.app (op T) a = g.app (op T) b) :
    ∃ k : P.obj (op T), fst.app (op T) k = a ∧ snd.app (op T) k = b := by
  have hw : yonedaEquiv.symm a ≫ f = yonedaEquiv.symm b ≫ g := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hab
  refine ⟨yonedaEquiv (h.lift _ _ hw), ?_, ?_⟩
  · rw [← yonedaEquiv_comp, h.lift_fst, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_comp, h.lift_snd, Equiv.apply_symm_apply]

/-- The geometric fibre point read off from a section pair. -/
private theorem eqInv_eq_iotaInv {X0 X0' : AlgSpace.{u}} (g : StackInGroupoids.Hom (ofAlgSpace X0') (ofAlgSpace X0))
    (hX : IsDeligneMumford (ofAlgSpace X0)) (hX' : IsDeligneMumford (ofAlgSpace X0'))
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace X0'))
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace X0').toSchPseudofunctor))
    (q : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace X0).toSchPseudofunctor))
    (e : p.fiber ≅ geometricPointEtaleFiber x)
    (ι : q.fiber ≅ sectionPairFunctor g hX hX' ⋙ p.sheafFiber (A := Type (u + 1)))
    (eq : q.fiber ≅ geometricPointEtaleFiber (x.vcomp g))
    (h1 : ∀ (W : Site(ofAlgSpace X0)) (W' : Site(ofAlgSpace X0')) (z : p.fiber.obj W')
      (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W')),
      (cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor (x.vcomp g)))
          (eq.hom.app W (ι.inv.app W
            (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp)))).snd =
        ULift.up (Discrete.mk (sp.1.hom.app (op T)
          ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x))
            (e.hom.app W' z)).snd.down.as))))
    {W : Site(ofAlgSpace X0)} {W' : Site(ofAlgSpace X0')} (z : p.fiber.obj W')
    (sp : ((sectionPairFunctor g hX hX').obj W).obj.obj (op W'))
    (zval : geometricPointEtaleFiberValue (x.vcomp g) W)
    (hz : ULift.up (Discrete.mk (sp.1.hom.app (op T)
          ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x))
            (e.hom.app W' z)).snd.down.as))) = zval.snd) :
    eq.inv.app W (cast (congrArg (fun F => F.obj W)
        (geometricPointEtaleFiber_eq_functor (x.vcomp g))).symm zval) =
      ι.inv.app W (p.toPresheafFiber W' z ((sectionPairFunctor g hX hX').obj W).obj sp) := by
  have hv : cast (congrArg (fun F => F.obj W)
      (geometricPointEtaleFiber_eq_functor (x.vcomp g)))
      (eq.hom.app W (ι.inv.app W (p.toPresheafFiber W' z
        ((sectionPairFunctor g hX hX').obj W).obj sp))) = zval :=
    geometricPointEtaleFiberValue_ext ((h1 W W' z sp).trans hz) (Subsingleton.elim _ _)
  rw [← hv, cast_cast, cast_eq]
  exact ConcreteCategory.congr_hom (eq.hom_inv_id_app W) _

/-- For a commuting square of algebraic spaces and a point `p` of the small étale site of `Z0`,
the inverse-image isomorphism of `δ1` carries the first-route germ of a section over an étale
object `C` of `V0` to the second-route germ, at any two fibre points of `C` with the same
underlying point. -/
theorem twoRoutes_germ_atPoint
    {U0 V0 Z0 V'0 : AlgSpace.{u}}
    (d : U0 ⟶ V0) (gZ : Z0 ⟶ V'0) (pr1 : Z0 ⟶ U0) (q : V'0 ⟶ V0)
    (hw : pr1 ≫ d = gZ ≫ q)
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace Z0).toSchPseudofunctor))
    (x : GeometricPoint (ofAlgSpace Z0)) (e : p.fiber ≅ geometricPointEtaleFiber x.point) :
    let dm : (ofAlgSpace U0).toSchPseudofunctor ⟶ (ofAlgSpace V0).toSchPseudofunctor := SpaceMap d
    let gZm : (ofAlgSpace Z0).toSchPseudofunctor ⟶ (ofAlgSpace V'0).toSchPseudofunctor := SpaceMap gZ
    let pr1m : (ofAlgSpace Z0).toSchPseudofunctor ⟶ (ofAlgSpace U0).toSchPseudofunctor := SpaceMap pr1
    let qm : (ofAlgSpace V'0).toSchPseudofunctor ⟶ (ofAlgSpace V0).toSchPseudofunctor := SpaceMap q
    let rd := inducedEtaleRingedToposMorphism dm (algebraicSpace_isDeligneMumford V0)
      (algebraicSpace_isDeligneMumford U0)
    let rgZ := inducedEtaleRingedToposMorphism gZm (algebraicSpace_isDeligneMumford V'0)
      (algebraicSpace_isDeligneMumford Z0)
    let rpr1 := inducedEtaleRingedToposMorphism pr1m (algebraicSpace_isDeligneMumford U0)
      (algebraicSpace_isDeligneMumford Z0)
    let rq := inducedEtaleRingedToposMorphism qm (algebraicSpace_isDeligneMumford V0)
      (algebraicSpace_isDeligneMumford V'0)
    let f₁ : (ofAlgSpace Z0).toSchPseudofunctor ⟶ (ofAlgSpace V0).toSchPseudofunctor :=
      pr1m.vcomp dm
    let f₂ : (ofAlgSpace Z0).toSchPseudofunctor ⟶ (ofAlgSpace V0).toSchPseudofunctor :=
      gZm.vcomp qm
    let e0let : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : Z0 ⟶ V0 => k.hom) hw)
    ∀     (qU : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace U0).toSchPseudofunctor))
    (eU : qU.sheafFiber (A := Type (u + 1)) ≅
      rpr1.geometric.L ⋙ p.sheafFiber (A := Type (u + 1)))
    (ιU : qU.fiber ≅ sectionPairFunctor pr1m (algebraicSpace_isDeligneMumford U0)
      (algebraicSpace_isDeligneMumford Z0) ⋙ p.sheafFiber (A := Type (u + 1)))
    (eqU : qU.fiber ≅ geometricPointEtaleFiber (x.point.vcomp pr1m))
    (h1U : ∀ (W : Site(ofAlgSpace U0)) (W' : Site(ofAlgSpace Z0)) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor pr1m (algebraicSpace_isDeligneMumford U0)
          (algebraicSpace_isDeligneMumford Z0)).obj W).obj.obj (op W')),
        (cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor (x.point.vcomp pr1m)))
            (eqU.hom.app W (ιU.inv.app W
              (p.toPresheafFiber W' z ((sectionPairFunctor pr1m (algebraicSpace_isDeligneMumford U0)
                (algebraicSpace_isDeligneMumford Z0)).obj W).obj sp)))).snd =
          ULift.up (Discrete.mk (sp.1.hom.app (op (Spec (CommRingCat.of x.K)))
            ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point))
              (e.hom.app W' z)).snd.down.as))))
    (h3U : ∀ (F : Sheaf J(ofAlgSpace U0) (Type (u + 1))) (W : Site(ofAlgSpace U0))
        (W' : Site(ofAlgSpace Z0)) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor pr1m (algebraicSpace_isDeligneMumford U0)
          (algebraicSpace_isDeligneMumford Z0)).obj W).obj.obj (op W')) (s : F.obj.obj (op W)),
        eU.hom.app F (qU.toPresheafFiber W (ιU.inv.app W
            (p.toPresheafFiber W' z ((sectionPairFunctor pr1m (algebraicSpace_isDeligneMumford U0)
              (algebraicSpace_isDeligneMumford Z0)).obj W).obj sp)) F.obj s) =
          p.toPresheafFiber W' z (rpr1.geometric.L.obj F).obj
            ((sectionPairsToEtaleInverseImage (algebraicSpace_isDeligneMumford U0)
                (algebraicSpace_isDeligneMumford Z0) pr1m W ≫
              rpr1.geometric.L.map classify(ofAlgSpace U0, W, F, s)).hom.app (op W') sp))
    (pV' : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace V'0).toSchPseudofunctor))
    (eG : pV'.sheafFiber (A := Type (u + 1)) ≅
      rgZ.geometric.L ⋙ p.sheafFiber (A := Type (u + 1)))
    (ιG : pV'.fiber ≅ sectionPairFunctor gZm (algebraicSpace_isDeligneMumford V'0)
      (algebraicSpace_isDeligneMumford Z0) ⋙ p.sheafFiber (A := Type (u + 1)))
    (eqG : pV'.fiber ≅ geometricPointEtaleFiber (x.point.vcomp gZm))
    (h1G : ∀ (W : Site(ofAlgSpace V'0)) (W' : Site(ofAlgSpace Z0)) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor gZm (algebraicSpace_isDeligneMumford V'0)
          (algebraicSpace_isDeligneMumford Z0)).obj W).obj.obj (op W')),
        (cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor (x.point.vcomp gZm)))
            (eqG.hom.app W (ιG.inv.app W
              (p.toPresheafFiber W' z ((sectionPairFunctor gZm (algebraicSpace_isDeligneMumford V'0)
                (algebraicSpace_isDeligneMumford Z0)).obj W).obj sp)))).snd =
          ULift.up (Discrete.mk (sp.1.hom.app (op (Spec (CommRingCat.of x.K)))
            ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor x.point))
              (e.hom.app W' z)).snd.down.as))))
    (h3G : ∀ (F : Sheaf J(ofAlgSpace V'0) (Type (u + 1))) (W : Site(ofAlgSpace V'0))
        (W' : Site(ofAlgSpace Z0)) (z : p.fiber.obj W')
        (sp : ((sectionPairFunctor gZm (algebraicSpace_isDeligneMumford V'0)
          (algebraicSpace_isDeligneMumford Z0)).obj W).obj.obj (op W')) (s : F.obj.obj (op W)),
        eG.hom.app F (pV'.toPresheafFiber W (ιG.inv.app W
            (p.toPresheafFiber W' z ((sectionPairFunctor gZm (algebraicSpace_isDeligneMumford V'0)
              (algebraicSpace_isDeligneMumford Z0)).obj W).obj sp)) F.obj s) =
          p.toPresheafFiber W' z (rgZ.geometric.L.obj F).obj
            ((sectionPairsToEtaleInverseImage (algebraicSpace_isDeligneMumford V'0)
                (algebraicSpace_isDeligneMumford Z0) gZm W ≫
              rgZ.geometric.L.map classify(ofAlgSpace V'0, W, F, s)).hom.app (op W') sp))
    (pV : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace V0).toSchPseudofunctor))
    (eD : pV.sheafFiber (A := Type (u + 1)) ≅
      rd.geometric.L ⋙ qU.sheafFiber (A := Type (u + 1)))
    (ιD : pV.fiber ≅ sectionPairFunctor dm (algebraicSpace_isDeligneMumford V0)
      (algebraicSpace_isDeligneMumford U0) ⋙ qU.sheafFiber (A := Type (u + 1)))
    (eqD : pV.fiber ≅ geometricPointEtaleFiber ((x.point.vcomp pr1m).vcomp dm))
    (h1D : ∀ (W : Site(ofAlgSpace V0)) (W' : Site(ofAlgSpace U0)) (z : qU.fiber.obj W')
        (sp : ((sectionPairFunctor dm (algebraicSpace_isDeligneMumford V0)
          (algebraicSpace_isDeligneMumford U0)).obj W).obj.obj (op W')),
        (cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor ((x.point.vcomp pr1m).vcomp dm)))
            (eqD.hom.app W (ιD.inv.app W
              (qU.toPresheafFiber W' z ((sectionPairFunctor dm (algebraicSpace_isDeligneMumford V0)
                (algebraicSpace_isDeligneMumford U0)).obj W).obj sp)))).snd =
          ULift.up (Discrete.mk (sp.1.hom.app (op (Spec (CommRingCat.of x.K)))
            ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor (x.point.vcomp pr1m)))
              (eqU.hom.app W' z)).snd.down.as))))
    (h3D : ∀ (F : Sheaf J(ofAlgSpace V0) (Type (u + 1))) (W : Site(ofAlgSpace V0))
        (W' : Site(ofAlgSpace U0)) (z : qU.fiber.obj W')
        (sp : ((sectionPairFunctor dm (algebraicSpace_isDeligneMumford V0)
          (algebraicSpace_isDeligneMumford U0)).obj W).obj.obj (op W')) (s : F.obj.obj (op W)),
        eD.hom.app F (pV.toPresheafFiber W (ιD.inv.app W
            (qU.toPresheafFiber W' z ((sectionPairFunctor dm (algebraicSpace_isDeligneMumford V0)
              (algebraicSpace_isDeligneMumford U0)).obj W).obj sp)) F.obj s) =
          qU.toPresheafFiber W' z (rd.geometric.L.obj F).obj
            ((sectionPairsToEtaleInverseImage (algebraicSpace_isDeligneMumford V0)
                (algebraicSpace_isDeligneMumford U0) dm W ≫
              rd.geometric.L.map classify(ofAlgSpace V0, W, F, s)).hom.app (op W') sp))
    (pVq : GrothendieckTopology.Point.{u + 1} (etaleTopology (ofAlgSpace V0).toSchPseudofunctor))
    (eQ : pVq.sheafFiber (A := Type (u + 1)) ≅
      rq.geometric.L ⋙ pV'.sheafFiber (A := Type (u + 1)))
    (ιQ : pVq.fiber ≅ sectionPairFunctor qm (algebraicSpace_isDeligneMumford V0)
      (algebraicSpace_isDeligneMumford V'0) ⋙ pV'.sheafFiber (A := Type (u + 1)))
    (eqQ : pVq.fiber ≅ geometricPointEtaleFiber ((x.point.vcomp gZm).vcomp qm))
    (h1Q : ∀ (W : Site(ofAlgSpace V0)) (W' : Site(ofAlgSpace V'0)) (z : pV'.fiber.obj W')
        (sp : ((sectionPairFunctor qm (algebraicSpace_isDeligneMumford V0)
          (algebraicSpace_isDeligneMumford V'0)).obj W).obj.obj (op W')),
        (cast (congrArg (fun F => F.obj W) (geometricPointEtaleFiber_eq_functor ((x.point.vcomp gZm).vcomp qm)))
            (eqQ.hom.app W (ιQ.inv.app W
              (pV'.toPresheafFiber W' z ((sectionPairFunctor qm (algebraicSpace_isDeligneMumford V0)
                (algebraicSpace_isDeligneMumford V'0)).obj W).obj sp)))).snd =
          ULift.up (Discrete.mk (sp.1.hom.app (op (Spec (CommRingCat.of x.K)))
            ((cast (congrArg (fun F => F.obj W') (geometricPointEtaleFiber_eq_functor (x.point.vcomp gZm)))
              (eqG.hom.app W' z)).snd.down.as))))
    (h3Q : ∀ (F : Sheaf J(ofAlgSpace V0) (Type (u + 1))) (W : Site(ofAlgSpace V0))
        (W' : Site(ofAlgSpace V'0)) (z : pV'.fiber.obj W')
        (sp : ((sectionPairFunctor qm (algebraicSpace_isDeligneMumford V0)
          (algebraicSpace_isDeligneMumford V'0)).obj W).obj.obj (op W')) (s : F.obj.obj (op W)),
        eQ.hom.app F (pVq.toPresheafFiber W (ιQ.inv.app W
            (pV'.toPresheafFiber W' z ((sectionPairFunctor qm (algebraicSpace_isDeligneMumford V0)
              (algebraicSpace_isDeligneMumford V'0)).obj W).obj sp)) F.obj s) =
          pV'.toPresheafFiber W' z (rq.geometric.L.obj F).obj
            ((sectionPairsToEtaleInverseImage (algebraicSpace_isDeligneMumford V0)
                (algebraicSpace_isDeligneMumford V'0) qm W ≫
              rq.geometric.L.map classify(ofAlgSpace V0, W, F, s)).hom.app (op W') sp))
    (δ1 : Sheaf.RingedToposMorphism.Iso (rd.comp rpr1) (rq.comp rgZ))
    (hδ1 : ∀ A : Sheaf J(ofAlgSpace V0) (Type (u + 1)),
      δ1.toGeometricIso.alpha.hom.app A =
        (etaleRingedToposCompositionIso dm pr1m (algebraicSpace_isDeligneMumford V0)
            (algebraicSpace_isDeligneMumford U0) (algebraicSpace_isDeligneMumford Z0)).toGeometricIso.alpha.inv.app A ≫
          (etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford V0)
            (algebraicSpace_isDeligneMumford Z0) e0let).toGeometricIso.alpha.hom.app A ≫
            (etaleRingedToposCompositionIso qm gZm (algebraicSpace_isDeligneMumford V0)
              (algebraicSpace_isDeligneMumford V'0)
              (algebraicSpace_isDeligneMumford Z0)).toGeometricIso.alpha.hom.app A)
    (C : Site(ofAlgSpace V0))
    (zd : geometricPointEtaleFiberValue ((x.point.vcomp pr1m).vcomp dm) C)
    (zq : geometricPointEtaleFiberValue ((x.point.vcomp gZm).vcomp qm) C)
    (hz : zd.snd = zq.snd)
    (F : Sheaf J(ofAlgSpace V0) (Type (u + 1))) (s : F.obj.obj (op C)),
    (p.sheafFiber (A := Type (u + 1))).map (δ1.toGeometricIso.alpha.hom.app F)
        (eU.hom.app (rd.geometric.L.obj F) (eD.hom.app F (pV.toPresheafFiber C
          (eqD.inv.app C (cast (congrArg (fun F => F.obj C)
            (geometricPointEtaleFiber_eq_functor ((x.point.vcomp pr1m).vcomp dm))).symm zd))
          F.obj s))) =
      eG.hom.app (rq.geometric.L.obj F) (eQ.hom.app F (pVq.toPresheafFiber C
          (eqQ.inv.app C (cast (congrArg (fun F => F.obj C)
            (geometricPointEtaleFiber_eq_functor ((x.point.vcomp gZm).vcomp qm))).symm zq))
          F.obj s)) := by
  intro dm gZm pr1m qm rd rgZ rpr1 rq f₁ f₂ e0let qU eU ιU eqU h1U h3U pV' eG ιG eqG
    h1G h3G pV eD ιD eqD h1D h3D pVq eQ ιQ eqQ h1Q h3Q δ1 hδ1 C zd zq hz F s
  obtain ⟨CU, CV, CZ, s1, t1, s2, t2, zZ, hcomp, hD, hQ⟩ :
      ∃ (CU : Site(ofAlgSpace U0)) (CV : Site(ofAlgSpace V'0)) (CZ : Site(ofAlgSpace Z0))
        (s1 : ((sectionPairFunctor dm (algebraicSpace_isDeligneMumford V0)
          (algebraicSpace_isDeligneMumford U0)).obj C).obj.obj (op CU))
        (t1 : ((sectionPairFunctor pr1m (algebraicSpace_isDeligneMumford U0)
          (algebraicSpace_isDeligneMumford Z0)).obj CU).obj.obj (op CZ))
        (s2 : ((sectionPairFunctor qm (algebraicSpace_isDeligneMumford V0)
          (algebraicSpace_isDeligneMumford V'0)).obj C).obj.obj (op CV))
        (t2 : ((sectionPairFunctor gZm (algebraicSpace_isDeligneMumford V'0)
          (algebraicSpace_isDeligneMumford Z0)).obj CV).obj.obj (op CZ))
        (zZ : p.fiber.obj CZ),
        t1.1 ≫ s1.1 = t2.1 ≫ s2.1 ∧
        eqD.inv.app C (cast (congrArg (fun F => F.obj C)
            (geometricPointEtaleFiber_eq_functor ((x.point.vcomp pr1m).vcomp dm))).symm zd) =
          ιD.inv.app C (qU.toPresheafFiber CU (ιU.inv.app CU
            (p.toPresheafFiber CZ zZ ((sectionPairFunctor pr1m (algebraicSpace_isDeligneMumford U0)
              (algebraicSpace_isDeligneMumford Z0)).obj CU).obj t1))
            ((sectionPairFunctor dm (algebraicSpace_isDeligneMumford V0)
              (algebraicSpace_isDeligneMumford U0)).obj C).obj s1) ∧
        eqQ.inv.app C (cast (congrArg (fun F => F.obj C)
            (geometricPointEtaleFiber_eq_functor ((x.point.vcomp gZm).vcomp qm))).symm zq) =
          ιQ.inv.app C (pV'.toPresheafFiber CV (ιG.inv.app CV
            (p.toPresheafFiber CZ zZ ((sectionPairFunctor gZm (algebraicSpace_isDeligneMumford V'0)
              (algebraicSpace_isDeligneMumford Z0)).obj CV).obj t2))
            ((sectionPairFunctor qm (algebraicSpace_isDeligneMumford V0)
              (algebraicSpace_isDeligneMumford V'0)).obj C).obj s2) := by
    obtain ⟨c, hc⟩ := exists_spaceMap_of_etaleObject C
    obtain ⟨CU, cU, φU, hCU, hU⟩ := exists_etaleObject_pullback d C c hc
    obtain ⟨CV, cV, φV, hCV, hV⟩ := exists_etaleObject_pullback q C c hc
    obtain ⟨CZ, cZ, φZ, hCZ, hZ⟩ := exists_etaleObject_pullback (pr1 ≫ d) C c hc
    have hw' : pr1.hom ≫ d.hom = gZ.hom ≫ q.hom := congrArg (fun k : Z0 ⟶ V0 => k.hom) hw
    have hZw : φZ.hom ≫ c.hom = cZ.hom ≫ pr1.hom ≫ d.hom := hZ.w
    let tU : CZ.V ⟶ CU.V := ObjectProperty.homMk (hU.lift φZ.hom (cZ.hom ≫ pr1.hom)
      (hZw.trans (Category.assoc _ _ _).symm))
    let tV : CZ.V ⟶ CV.V := ObjectProperty.homMk (hV.lift φZ.hom (cZ.hom ≫ gZ.hom)
      ((hZw.trans (congrArg (cZ.hom ≫ ·) hw')).trans (Category.assoc _ _ _).symm))
    have htU : tU.hom ≫ φU.hom = φZ.hom := hU.lift_fst _ _ _
    have htV : tV.hom ≫ φV.hom = φZ.hom := hV.lift_fst _ _ _
    obtain ⟨s1, hs1⟩ := exists_spaceSectionPair d (algebraicSpace_isDeligneMumford V0)
      (algebraicSpace_isDeligneMumford U0) C c hc CU cU hCU φU hU.w
    obtain ⟨t1, ht1⟩ := exists_spaceSectionPair pr1 (algebraicSpace_isDeligneMumford U0)
      (algebraicSpace_isDeligneMumford Z0) CU cU hCU CZ cZ hCZ tU (hU.lift_snd _ _ _)
    obtain ⟨s2, hs2⟩ := exists_spaceSectionPair q (algebraicSpace_isDeligneMumford V0)
      (algebraicSpace_isDeligneMumford V'0) C c hc CV cV hCV φV hV.w
    obtain ⟨t2, ht2⟩ := exists_spaceSectionPair gZ (algebraicSpace_isDeligneMumford V'0)
      (algebraicSpace_isDeligneMumford Z0) CV cV hCV CZ cZ hCZ tV (hV.lift_snd _ _ _)
    let T := Spec (CommRingCat.of x.K)
    let xval : Z0.obj.obj (op T) := CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op T)
      ((x.point.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))
    have hpt : c.hom.app (op T) zd.snd.down.as = (pr1 ≫ d).hom.app (op T) xval := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (X := op T) zd.iso.hom
      have hcv : ∀ y, (C.v.app ⟨op T⟩).toFunctor.obj y =
          ((ofPresheafHom c.hom).app ⟨op T⟩).toFunctor.obj y := by intro y; rw [hc]
      exact ((congrArg (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op T)) (hcv zd.snd)).symm.trans
        h.symm)
    obtain ⟨k, hk1, hk2⟩ := exists_pt_of_isPullback hZ zd.snd.down.as xval hpt
    obtain ⟨zZval, hzZ⟩ : ∃ zZval : geometricPointEtaleFiberValue x.point CZ,
        zZval.snd = ULift.up (Discrete.mk k) := by
      have hcv : (CZ.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk k)) =
          ((ofPresheafHom cZ.hom).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk k)) := by rw [hCZ]
      refine ⟨{ fst := Discrete.mk ()
                snd := ULift.up (Discrete.mk k)
                iso := eqToIso ?_ }, rfl⟩
      refine Eq.trans ?_ hcv.symm
      apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op T)).injective
      exact hk2.symm
    let zZ : p.fiber.obj CZ := e.inv.app CZ (cast (congrArg (fun F => F.obj CZ)
      (geometricPointEtaleFiber_eq_functor x.point)).symm zZval)
    have hzZ' : (cast (congrArg (fun F => F.obj CZ) (geometricPointEtaleFiber_eq_functor x.point))
        (e.hom.app CZ zZ)) = zZval := by
      have h0 := ConcreteCategory.congr_hom (e.inv_hom_id_app CZ)
        (cast (congrArg (fun F => F.obj CZ) (geometricPointEtaleFiber_eq_functor x.point)).symm zZval)
      refine (congrArg (cast (congrArg (fun F => F.obj CZ)
        (geometricPointEtaleFiber_eq_functor x.point))) h0).trans ?_
      exact (cast_cast _ _ _).trans (cast_eq _ _)
    have hφ1 : φU.hom.app (op T) (tU.hom.app (op T) k) = zd.snd.down.as :=
      (congrArg (fun m => m.app (op T) k) htU).trans hk1
    have hφ2 : φV.hom.app (op T) (tV.hom.app (op T) k) = zd.snd.down.as :=
      (congrArg (fun m => m.app (op T) k) htV).trans hk1
    refine ⟨CU, CV, CZ, s1, t1, s2, t2, zZ, ?_, ?_, ?_⟩
    · rw [hs1, ht1, hs2, ht2]
      apply InducedCategory.hom_ext
      exact htU.trans htV.symm
    · refine eqInv_eq_iotaInv dm _ _ (x.point.vcomp pr1m) qU pV eqU ιD eqD h1D _ s1 zd ?_
      rw [h1U, hzZ', hzZ, hs1, ht1]
      exact congrArg (fun k => ULift.up (Discrete.mk k)) hφ1
    · refine eqInv_eq_iotaInv qm _ _ (x.point.vcomp gZm) pV' pVq eqG ιQ eqQ h1Q _ s2 zq ?_
      rw [h1G, hzZ', hzZ, hs2, ht2]
      exact (congrArg (fun k => ULift.up (Discrete.mk k)) hφ2).trans hz
  rw [hD, hQ]
  refine inducedEtalePoint_twoRoutes_germ dm pr1m qm gZm
    (algebraicSpace_isDeligneMumford V0) (algebraicSpace_isDeligneMumford U0)
    (algebraicSpace_isDeligneMumford V'0) (algebraicSpace_isDeligneMumford Z0)
    f₁ f₂ rfl rfl e0let δ1 (by
      rw [Subsingleton.elim (transportIso1Cell rfl rfl e0let) e0let]; exact hδ1) p qU pV pV' pVq eU ιU h3U eD ιD h3D eG ιG h3G eQ ιQ h3Q
    C CU CV CZ zZ s1 t1 s2 t2 ?_ F s
  have h1' := etaleCompositeSectionPair_fst dm pr1m (algebraicSpace_isDeligneMumford V0)
    (algebraicSpace_isDeligneMumford U0) (algebraicSpace_isDeligneMumford Z0) C CU CZ s1 t1
  have h2' := etaleCompositeSectionPair_fst qm gZm (algebraicSpace_isDeligneMumford V0)
    (algebraicSpace_isDeligneMumford V'0) (algebraicSpace_isDeligneMumford Z0) C CV CZ s2 t2
  have hS : ∀ (a b : ((sectionPairPresheaf (gZm.vcomp qm) C (algebraicSpace_isDeligneMumford V0)
      (algebraicSpace_isDeligneMumford Z0)).obj (op CZ))), a.1 = b.1 → a = b := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    dsimp only at h
    subst h
    exact congrArg (Sigma.mk a1) (Subsingleton.elim _ _)
  exact hS _ _ (h1'.trans (hcomp.trans h2'.symm))

end HodgeAtoms.Stack
