module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.local_lift_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_slice_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.thickening_pairs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_ring_sections
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u


set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The ring lift associated to a section of the lifting sheaf preserves
the base, reduces to the given map and pulls back functions by the lift
on each thickened subchart. -/
theorem traceKernel_local_slice_lift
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
    let W := (D.choose.functor.obj U).object
    let c := D.choose_spec.choose_spec.choose_spec.choose
    let l := algebraicSpaceStackMap lift.val.left
    let i := algebraicSpaceStackMap j.left
    let hX := algebraicSpace_isDeligneMumford X₀.left
    let hX' := algebraicSpace_isDeligneMumford X₁.left
    let hS := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
    let hW := algebraicSpace_isDeligneMumford W.V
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
      let R := (D.choose.functor.obj A).object
      let B := (sliceForgetFunctor hX' W).obj (Over.mk (D.choose.functor.map m).hom)
      ∀ (Z : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
        (p₀ : (sectionPairPresheaf F Z hY hX).obj (op A.object))
        (p' : (sectionPairPresheaf l Z hY hW).obj (op B))
        (q : (sectionPairPresheaf i R hX' hX).obj (op A.object)),
        p₀.1 = c.app A ≫ p'.1 → q.1 = c.app A →
        ∀ z : globalFunctions Z.V.obj,
        t.hom.app (op (Over.mk m.hom))
          (cotangentPulledBackRingSections G.geometric (𝟙 _)
            ((sectionPairsToEtaleInverseImage hY hX F Z).hom.app (op A.object) p₀)
            ((toSheafify _ (structurePresheaf (schemeStack Y).toSchPseudofunctor)).app (op Z) z)) =
        cotangentPulledBackRingSections J.geometric (𝟙 _)
          ((sectionPairsToEtaleInverseImage hX' hX i R).hom.app (op A.object) q)
          ((toSheafify _ (structurePresheaf (ofAlgSpace X₁.left).toSchPseudofunctor)).app (op R)
            (globalFunctionsMap p'.1.hom z)) := by
  intro D P U lift W c l i hX hX' hS hY hW J G π Q e H
  obtain ⟨⟨γ⟩,⟨τ⟩,⟨θ⟩⟩ := traceKernel_local_lift_cells p f j hj F h ef eh U lift
  obtain ⟨t,ht,hb,hv⟩ := traceKernel_chart_slice_lift (Y₀ := AlgSpace.ofScheme.obj Y)
    (X₁ := X₁.left) hS hX (schemeStackMap p) F i h U.object W (c.app U) l E γ τ θ
  refine ⟨t,ht,hb,?_⟩
  intro A m R B Z p₀ p' q hp hq z
  obtain ⟨u,_,q',hu,_,hq'⟩ := traceKernel_thickening_pairs j.left hj m
  refine hv A.object m.hom B Z R u p₀ p' q q' ?_ ?_ _ _ ?_
  · rw [hu]; exact hp
  · rw [hu,hq']; exact hq.trans (Category.comp_id _).symm
  · refine (pulledBackRingSections_structureMap (X' := ofAlgSpace W.V) (X := schemeStack Y) l hY hW Z B p' z).trans ?_
    refine Eq.trans ?_ (pulledBackRingSections_structureMap W.v hX' hW R B q'
      (globalFunctionsMap p'.1.hom z)).symm
    have eq : globalFunctionsMap q'.1.hom (globalFunctionsMap p'.1.hom z) =
        globalFunctionsMap p'.1.hom z := by
      rw [hq']
      exact globalFunctionsMap_id_apply _
    rw [eq]

end HodgeAtoms.Stack
