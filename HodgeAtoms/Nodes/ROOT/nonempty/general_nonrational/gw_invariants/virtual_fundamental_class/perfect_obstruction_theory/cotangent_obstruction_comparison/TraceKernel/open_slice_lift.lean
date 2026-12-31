module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_slice_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.open_lift_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.lift_subchart_map
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SubterminalSheaves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u


set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

open HodgeAtoms.SchemeEtaleZariski
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The local ring lift sends the pullback of a regular function on
an open of the target to its pullback along the lifted scheme map. -/
theorem traceKernel_open_slice_lift
    {S Y : Scheme.{u}} {X₀ X₁ : Over (AlgSpace.ofScheme.obj S)}
    (p : Y ⟶ S) (f : X₀ ⟶ Over.mk (AlgSpace.ofScheme.map p)) (j : X₀ ⟶ X₁)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) j.left.hom)
    (F : StackInGroupoids.Hom (ofAlgSpace X₀.left) (schemeStack Y))
    (h : StackInGroupoids.Hom (ofAlgSpace X₁.left) (schemeStack S))
    (ef : @Iso ((ofAlgSpace X₀.left).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor) _
      F (algebraicSpaceStackMap f.left))
    (eh : @Iso ((ofAlgSpace X₁.left).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) _
      h (algebraicSpaceStackMap X₁.hom))
    (E : @Iso ((ofAlgSpace X₀.left).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) _
      (F.vcomp (schemeStackMap p)) ((algebraicSpaceStackMap j.left).vcomp h)) :
    let D := exists_algebraic_space_etale_nilpotent_thickening_lift j.left hj
    let P := algebraicSpaceLocalLiftSheaf (AlgSpace.ofScheme.map p) f j hj
    ∀ U (lift : P.obj.obj (op U)),
    let c := D.choose_spec.choose_spec.choose_spec.choose
    let i := algebraicSpaceStackMap j.left
    let hX := algebraicSpace_isDeligneMumford X₀.left
    let hX' := algebraicSpace_isDeligneMumford X₁.left
    let hS := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let J := inducedEtaleRingedToposMorphism i hX' hX
    let G := inducedEtaleRingedToposMorphism F hY hX
    let π := inducedEtaleRingedToposMorphism (schemeStackMap p) hS hY
    let Q := inducedEtaleRingedToposMorphism h hS hX'
    let e := etaleRingedToposSquareIso hY hS hX hX' (schemeStackMap p) h F i E
    let H := (etaleTopology (ofAlgSpace X₀.left).toSchPseudofunctor).overPullback CommRingCat.{u+1} U.object
    ∃ t, t ≫ H.map J.structureMap = H.map G.structureMap ∧
      H.map ((ringedInverseImage G.geometric).map π.structureMap) ≫ t =
        H.map (RingedToposMorphism.squareBaseRingMap π J Q G e).val ∧
    ∀ A (m : A ⟶ U),
      let R := D.choose.functor.obj A
      let g := AlgSpace.ofScheme.preimage (R.chart.inv ≫ (P.obj.map m.op lift).val.left)
      ∀ (V : Y.Opens) (hv : ⊤ ≤ g ⁻¹ᵁ V)
        (u₀ : (G.geometric.L.obj ((presheafToSheaf
          (etaleTopology (schemeStack Y).toSchPseudofunctor) (Type (u+1))).obj
          (yoneda.obj (OpenAt Y V)))).obj.obj (op A.object))
        (q : (sectionPairPresheaf i R.object hX' hX).obj (op A.object)),
        q.1 = c.app A → ∀ x : Γ(Y,V),
        let εY := etaleZariskiRingedToposMorphism Y
        let ρ := (RingedToposMorphism.ringedInverseDirectAdjunction εY.geometric).homEquiv _ _
          εY.structureMap
        t.hom.app (op (Over.mk m.hom))
          (cotangentPulledBackRingSections G.geometric (𝟙 _) u₀
            (ρ.hom.app (op (AsSmall.equiv.functor.obj V)) (ULift.up x))) =
        cotangentPulledBackRingSections J.geometric (𝟙 _)
          ((sectionPairsToEtaleInverseImage hX' hX i R.object).hom.app (op A.object) q)
          ((toSheafify _ (structurePresheaf (ofAlgSpace X₁.left).toSchPseudofunctor)).app (op R.object)
            (globalFunctionsMap R.chart.hom.hom
              ((representedGlobalSectionsEvaluation R.U).symm (g.appLE V ⊤ hv x)))) := by
  intro D P U lift c i hX hX' hS hY J G π Q e H
  obtain ⟨t,ht,hb,he⟩ := traceKernel_local_slice_lift p f j hj F h ef eh E U lift
  refine ⟨t,ht,hb,?_⟩
  intro A m R g V hv u₀ q hq x εY ρ
  let Z := OpenAt Y V
  obtain ⟨k,hk,hg⟩ := traceKernel_open_lift_map R.chart (P.obj.map m.op lift).val.left V hv
  obtain ⟨p₀,p',hp,hp'⟩ := traceKernel_lift_subchart_map p f j hj F ef U lift A m Z k hk
  have hv' := he A m Z p₀ p' q (hp.trans (congrArg (c.app A ≫ ·) hp'.symm)) hq
    ((representedGlobalSectionsEvaluation V.toScheme).symm (Y.restrictFunctorΓ.inv.app (op V) x))
  let w := (sectionPairsToEtaleInverseImage hY hX F Z).hom.app (op A.object) p₀
  have hw : u₀ = w := by
    have hy : IsSubterminal (yoneda.obj Z) := by
      intro T a b
      ext L y
      exact isSubterminal_chartOpen Y V (a.app L y) (b.app L y)
    let := G.geometric.preservesFiniteLimits
    let K := etaleTopology (schemeStack Y).toSchPseudofunctor
    let L := etaleTopology (ofAlgSpace X₀.left).toSchPseudofunctor
    let T := presheafToSheaf K (Type (u+1)) ⋙ G.geometric.L
    apply yonedaEquiv.symm.injective
    apply ((sheafificationAdjunction L (Type (u+1))).homEquiv _ (T.obj (yoneda.obj Z))).symm.injective
    exact (Stacks.CategoryTheory.IsSubterminal.map_of_preservesFiniteLimits T hy) _ _
  rw [hp'] at hv'
  erw [hg x hv] at hv'
  have hx := etaleZariskiStructureMapOnOpens Y V x
  dsimp only at hx
  rw [hw]
  unfold ρ εY
  rw [hx]
  exact hv'

end HodgeAtoms.Stack
