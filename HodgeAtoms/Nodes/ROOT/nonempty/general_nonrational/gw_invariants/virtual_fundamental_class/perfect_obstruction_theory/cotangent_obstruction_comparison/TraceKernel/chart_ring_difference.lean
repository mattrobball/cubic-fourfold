module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
public noncomputable section
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
set_option autoImplicit false

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction


open HodgeAtoms.SchemeEtaleZariski
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- A chart lying over an open admits an étale point computing the
restriction of functions on the open to the whole chart. -/
theorem traceKernel_chart_ring_top {P Y : Scheme.{u}} (g : P ⟶ Y)
    (W : Y.Opens) (h : ⊤ ≤ g ⁻¹ᵁ W) :
    let G := inducedEtaleRingedToposMorphism (schemeStackMap g) (SDM Y) (SDM P)
    let a := (Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism Y)).hom.app
      (op (AsSmall.equiv.functor.obj W))
    let b := (Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
      (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))
    ∃ p : (G.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj (OpenAt Y W)))).obj.obj (op (OpenAt P ⊤)),
    ∀ x : Γ(Y,W), cotangentPulledBackRingSections G.geometric G.structureMap p
      (a.hom (ULift.up x)) = b.hom (ULift.up (g.appLE W ⊤ h x)) := by
  intro G a
  generalize he : (⊤ : P.Opens) = V at h ⊢
  have hv : V = g ⁻¹ᵁ W := le_antisymm h (he ▸ le_top)
  clear he
  subst V
  intro b
  obtain ⟨p,hp⟩ := exists_chartPullbackPoint g W
  refine ⟨p, fun x => ?_⟩
  rw [Scheme.Hom.appLE_eq_app]
  exact chartPullbackPoint_ring g W p hp x

/-- The Zariski structure map respects addition in the étale chart ring. -/
theorem traceKernel_chart_ring_add (P : Scheme.{u}) (W : P.Opens) (x y : Γ(P,W)) :
    let a := (Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
      (op (AsSmall.equiv.functor.obj W))
    a.hom (ULift.up (x + y)) =
      (show (EtaleRing P).obj.obj (op (OpenAt P W)) from a.hom (ULift.up x)) +
      (show (EtaleRing P).obj.obj (op (OpenAt P W)) from a.hom (ULift.up y)) := by
  rw [Sheaf.moduleDirectImageRingMap_def]
  let φ : Γ(P,W) →+* (EtaleRing P).obj.obj (op (OpenAt P W)) :=
    ((toSheafify (etaleTopology (schemeStack P).toSchPseudofunctor)
      (structurePresheaf (schemeStack P).toSchPseudofunctor)).app (op (OpenAt P W))).hom.comp
        ((representedGlobalSectionsEvaluation W.toScheme).symm.toRingHom.comp
          (P.restrictFunctorΓ.inv.app (op W)).hom)
  exact (etaleZariskiStructureMapOnOpens P W (x+y)).trans
    ((map_add φ x y).trans (congrArg₂ (· + ·)
      (etaleZariskiStructureMapOnOpens P W x).symm (etaleZariskiStructureMapOnOpens P W y).symm))

/-- A difference of lifted functions on a chart is also their difference
after transport to the étale site. -/
theorem traceKernel_chart_ring_difference {P Y : Scheme.{u}} (g k : P ⟶ Y)
    (W : Y.Opens) (hg : ⊤ ≤ g ⁻¹ᵁ W) (hk : ⊤ ≤ k ⁻¹ᵁ W)
    (x : Γ(Y,W)) (s : Γ(P,⊤))
    (hs : k.appLE W ⊤ hk x = g.appLE W ⊤ hg x + s) :
    let G := inducedEtaleRingedToposMorphism (schemeStackMap g) (SDM Y) (SDM P)
    let K := inducedEtaleRingedToposMorphism (schemeStackMap k) (SDM Y) (SDM P)
    let b := ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism Y)).hom.app
      (op (AsSmall.equiv.functor.obj W))).hom (ULift.up x)
    let a := (Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
      (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))
    ∃ (p : (G.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj (OpenAt Y W)))).obj.obj (op (OpenAt P ⊤)))
      (r : (K.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj (OpenAt Y W)))).obj.obj (op (OpenAt P ⊤))),
      cotangentPulledBackRingSections K.geometric K.structureMap r b -
        cotangentPulledBackRingSections G.geometric G.structureMap p b = a.hom (ULift.up s) := by
  intro G K b a
  obtain ⟨p,hp⟩ := traceKernel_chart_ring_top g W hg
  obtain ⟨r,hr⟩ := traceKernel_chart_ring_top k W hk
  refine ⟨p,r,?_⟩
  erw [hr x, hp x, hs]
  apply sub_eq_iff_eq_add'.mpr
  exact traceKernel_chart_ring_add P ⊤ (g.appLE W ⊤ hg x) s

end HodgeAtoms.Stack
