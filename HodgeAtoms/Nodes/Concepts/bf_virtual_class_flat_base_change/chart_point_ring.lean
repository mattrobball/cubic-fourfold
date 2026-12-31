module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartModulePullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.zariski_lifted_module_direct_image_ring_map_app
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_ring_square
public import Mathlib.CategoryTheory.Subterminal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
theorem isSubterminal_chartOpen (P : Scheme.{u}) (W : P.Opens) :
    IsSubterminal (OpenAt P W) := by
  intro Z a b
  change EtaleSiteHom Z (OpenAt P W) at a b
  have he : a.φ = b.φ := by
    apply ObjectProperty.hom_ext
    ext T x
    have e := (a.α T x).symm ≪≫ b.α T x
    have h : (a.φ.hom.app T x ≫ W.ι) ≫ 𝟙 P = (b.φ.hom.app T x ≫ W.ι) ≫ 𝟙 P :=
      Discrete.eq_of_hom e.hom
    exact (cancel_mono W.ι).mp ((cancel_mono (𝟙 P)).mp h)
  cases a
  cases b
  dsimp at he
  subst he
  refine EtaleSiteHom.ext_α ?_ (fun T x => ?_)
  · rfl
  have hs : ∀ {a b : (schemeStack P).toSchPseudofunctor.obj ⟨T⟩} (p q : a ⟶ b), p = q := by
    intro a b p q
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    exact congrArg _ (Subsingleton.elim p q)
  exact heq_of_eq (hs _ _)

set_option backward.isDefEq.respectTransparency false in
theorem chartPullbackPoint_ring {U P : Scheme.{u}} (i : U ⟶ P) (W : P.Opens) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let V := (TopologicalSpace.Opens.map i.base).obj W
    let W₀ := OpenAt P W
    let V₀ := OpenAt U V
    let eP : P.Opens ≌ AsSmall.{u+1} P.Opens := AsSmall.equiv
    let eU : U.Opens ≌ AsSmall.{u+1} U.Opens := AsSmall.equiv
    let W' := op (eP.functor.obj W)
    let V' := op (eU.functor.obj V)
    let I := etaleTopology (schemeStack P).toSchPseudofunctor
    let J := etaleTopology (schemeStack U).toSchPseudofunctor
    let sq := (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta
    let εP := etaleZariskiRingedToposMorphism P
    let εU := etaleZariskiRingedToposMorphism U
    ∀ p : (g.geometric.L.obj ((presheafToSheaf I (Type (u+1))).obj (yoneda.obj W₀))).obj.obj (op V₀),
      (∀ (F : Sheaf J (Type (u+1))) (x : (g.geometric.R.obj F).obj.obj (op W₀)),
        (sq.inv.app F).hom.app W' x = evaluateDirectImageSection g.geometric p x) →
      ∀ x : P.presheaf.obj (op W),
        cotangentPulledBackRingSections g.geometric g.structureMap p
          (((moduleDirectImageRingMap εP).hom.app W').hom (ULift.up x)) =
          ((moduleDirectImageRingMap εU).hom.app V').hom (ULift.up (i.app W x)) := by
  intro hP hU g V W₀ V₀ eP eU W' V' I J sq εP εU p hp x
  let r := zariskiLiftedRingedToposMorphism.{u,u+1} i
  let F := (sheafCompose J (forget CommRingCat.{u+1})).obj (EtaleRing U)
  have he := chartSquare_ring_transpose r g εP εU (schemeEtaleZariskiRingedSquare i).choose
  have hx := congrArg (fun a => a.hom.app W' (ULift.up.{u+1} x)) he
  have hz := zariskiLiftedModuleDirectImageRingMap_app i W' (ULift.up x)
  rw [moduleDirectImageRingMap_def, moduleDirectImageRingMap_def]
  refine (evaluateDirectImageSection_ring g.geometric g.structureMap p _).symm.trans ?_
  refine (hp F _).symm.trans (hx.trans ?_)
  exact congrArg (fun z =>
    (((RingedToposMorphism.ringedInverseDirectAdjunction εU.geometric).homEquiv _ _
      εU.structureMap).hom.app V') z) hz

end HodgeAtoms.Stack
