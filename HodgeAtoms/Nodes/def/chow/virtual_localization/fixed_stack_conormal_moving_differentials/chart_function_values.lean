module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_mem_range
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_ring_sections

/-!
# Values of functions on charts

A function on the scheme of a chart gives a section of the structure sheaf. These sections are
pulled back along section pairs as functions, the function of a chart which comes from the base has
zero relative differential, and the monomials of a split torus act on a product with the torus by
multiplication with the monomial function.
-/

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The global function on a representable functor given by a function on the scheme takes a point
to the pullback of the function to it. -/
theorem representedGlobalSectionsEvaluation_symm_val (U : Scheme.{u}) (s : Γ(U, ⊤))
    (j : (yoneda.obj U).Elements) :
    ((representedGlobalSectionsEvaluation U).symm s).1 j =
      (show j.1.unop ⟶ U from j.2).appTop s := by
  let V : Scheme.{u} := j.1.unop
  let x : V ⟶ U := j.2
  have h := congrArg (representedGlobalSectionsEvaluation V)
    (representedGlobalSectionsEvaluation_transport U V x s)
  rw [RingEquiv.apply_symm_apply, representedGlobalSectionsEvaluation_apply,
    globalFunctionsMap_apply_val] at h
  have key : ∀ y : V ⟶ U, y = x →
      (show Γ(V, ⊤) from ((representedGlobalSectionsEvaluation U).symm s).1
        ((yoneda.obj U).elementsMk (op V) y)) = x.appTop s →
      (show Γ(V, ⊤) from ((representedGlobalSectionsEvaluation U).symm s).1
        ((yoneda.obj U).elementsMk (op V) x)) = x.appTop s := by
    rintro y rfl h'
    exact h'
  exact key (𝟙 V ≫ x) (Category.id_comp x) h

/-- The pullback of the function `b` of a chart along a section pair lying over the map `h` of chart
schemes is the function `h^# b`. -/
theorem cotangentPulledBackRingSections_of_chart_hom {Z Z' : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Z' Z) (hZ : IsDeligneMumford Z) (hZ' : IsDeligneMumford Z')
    (W : SchemeChartEtaleObjectData Z.toSchPseudofunctor)
    (W' : SchemeChartEtaleObjectData Z'.toSchPseudofunctor) (h : W'.U ⟶ W.U)
    (σ : (sectionPairPresheaf f W.object hZ hZ').obj (op W'.object))
    (hσ : σ.1 = W'.chart.hom ≫ AlgSpace.ofScheme.map h ≫ W.chart.inv) (b : Γ(W.U, ⊤)) :
    cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism f hZ hZ').geometric
        (inducedEtaleRingedToposMorphism f hZ hZ').structureMap
        ((sectionPairsToEtaleInverseImage hZ hZ' f W.object).hom.app (op W'.object) σ)
        (dmChartFunction W b) =
      dmChartFunction W' (h.appTop b) := by
  have hc : σ.1.hom ≫ W.chart.hom.hom = W'.chart.hom.hom ≫ yoneda.map h := by
    have h' : σ.1 ≫ W.chart.hom = W'.chart.hom ≫ AlgSpace.ofScheme.map h := by
      rw [hσ, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg (fun k => k.hom) h'
  rw [dmChartFunction_def, dmChartFunction_def]
  refine (pulledBackRingSections_structureMap f hZ hZ' W.object W'.object σ _).trans ?_
  refine congrArg _ ?_
  refine (globalFunctionsMap_comp_apply _ _ _).trans ?_
  refine (congrArg (fun k => globalFunctionsMap k
    ((representedGlobalSectionsEvaluation W.U).symm b)) hc).trans ?_
  refine (globalFunctionsMap_comp_apply W'.chart.hom.hom (yoneda.map h) _).symm.trans ?_
  exact congrArg _ (representedGlobalSectionsEvaluation_transport W.U W'.U h b)

/-- A function on a chart of `Z` which is pulled back from the base scheme `T` has zero differential
relative to `T`. -/
theorem relativeDifferential_chartFunction_eq_zero {Z : StackInGroupoids.{u}} {T : Scheme.{u}}
    (q : StackInGroupoids.Hom Z (schemeStack T)) (hZ : IsDeligneMumford Z)
    (W : SchemeChartEtaleObjectData Z.toSchPseudofunctor) (h : W.U ⟶ T)
    (cell : Cell(ofAlgSpace W.object.V, schemeStack T; W.object.v.vcomp q,
      ofPresheafHom (W.chart.hom.hom ≫ yoneda.map h))) (z : Γ(T, ⊤)) :
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism q (schemeStack_isDeligneMumford T)
      hZ).structureMap).2.d (X := op W.object) (dmChartFunction W (h.appTop z)) = 0 := by
  let hT := schemeStack_isDeligneMumford T
  let R : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj T, HodgeAtoms.schemeStackMap (𝟙 T), schemeStackMap_representableEtale _⟩
  let φ : W.object.V ⟶ R.V := W.chart.hom ≫ AlgSpace.ofScheme.map h
  have hφ : (ofPresheafHom φ.hom).vcomp R.v = ofPresheafHom (W.chart.hom.hom ≫ yoneda.map h) := by
    rw [show R.v = ofPresheafHom (yoneda.map (𝟙 T)) from HodgeAtoms.schemeStackMap_def (𝟙 T)]
    apply strongTrans_eq_of_pt
    intro V x
    exact Category.comp_id ((show V ⟶ W.U from W.chart.hom.hom.app (op V) x.down.as) ≫ h)
  let sp : ((sectionPairFunctor q hT hZ).obj R).obj.obj (op W.object) :=
    ⟨φ, @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hφ ≪≫ cell.symm⟩
  let s : globalFunctions R.V.obj := (representedGlobalSectionsEvaluation T).symm z
  have hs : dmChartFunction W (h.appTop z) =
      ((toSheafify (etaleTopology Z.toSchPseudofunctor)
        (structurePresheaf Z.toSchPseudofunctor)).app (op W.object)).hom
          (globalFunctionsMap sp.1.hom s) := by
    rw [dmChartFunction_def]
    refine congrArg _ ?_
    refine (congrArg (globalFunctionsMap W.chart.hom.hom)
      (representedGlobalSectionsEvaluation_transport T W.U h z).symm).trans ?_
    exact globalFunctionsMap_comp_apply W.chart.hom.hom (yoneda.map h) _
  obtain ⟨r, hr⟩ := structureSheafRingMap_mem_range_structureMap q hT hZ R W.object
    (((toSheafify (etaleTopology (schemeStack T).toSchPseudofunctor)
      (structurePresheaf (schemeStack T).toSchPseudofunctor)).app (op R)).hom s) sp
  have h₁ := congrArg (fun m => m.hom.app (op W.object) sp)
    (structureSheafRingMap_toSheafify_app q hT hZ R s)
  have h₂ := sectionwiseValue_hom_app_apply q hT hZ R s (op W.object) sp
  rw [hs]
  erw [← hr.trans (h₁.trans h₂)]
  exact (sheafDifferentialPair (inducedEtaleRingedToposMorphism q hT hZ).structureMap).2.d_app r

/-- Multiplication by the monomial of `χ` on a product with the split torus takes `1` over a chart
to the monomial, pulled back along the coordinate map of the chart to the torus. -/
theorem splitTorusMonomialMultiplication_app_one {S : Scheme.{u}} {r : ℕ} (Y : StackOver S)
    (χ : Fin r → ℤ)
    (W : SchemeChartEtaleObjectData (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor)
    (h : W.U ⟶ (splitTorusOver S (ULift.{u} (Fin r))).X.left)
    (cell : Cell(ofAlgSpace W.object.V, schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left;
      W.object.v.vcomp (actFst (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X) Y.toBase),
      ofPresheafHom (W.chart.hom.hom ≫ yoneda.map h))) :
    (splitTorusMonomialMultiplication Y χ).val.app (op W.object)
        (show (ringCatSheaf (structureSheafCommRing (groupSchemeActionProduct
          (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor)).obj.obj
            (op W.object) from 1) =
      dmChartFunction W (h.appTop (splitTorusMonomial S χ)) := by
  obtain ⟨b, hb, hm⟩ := splitTorusMonomialMultiplication_spec Y χ
  have h1 := hm (op W.object)
  rw [SheafOfModules.unitHomEquiv_apply_coe] at h1
  refine h1.trans ?_
  rw [dmChartFunction_def]
  refine congrArg _ ?_
  refine Eq.trans ?_ (congrArg (globalFunctionsMap W.chart.hom.hom)
    (representedGlobalSectionsEvaluation_transport _ W.U h (splitTorusMonomial S χ)))
  refine Eq.trans ?_ (globalFunctionsMap_comp_apply W.chart.hom.hom (yoneda.map h) _).symm
  apply Subtype.ext
  funext j
  refine (hb W.object j).trans ?_
  refine Eq.trans ?_ (globalFunctionsMap_apply_val (W.chart.hom.hom ≫ yoneda.map h) _ j).symm
  refine Eq.trans ?_ (representedGlobalSectionsEvaluation_symm_val
    (splitTorusOver S (ULift.{u} (Fin r))).X.left (splitTorusMonomial S χ)
    ((NatTrans.mapElements (W.chart.hom.hom ≫ yoneda.map h)).obj j)).symm
  have ht := hom_eq (yoneda.obj (splitTorusOver S (ULift.{u} (Fin r))).X.left)
    ((cell.hom.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)))
  exact congrArg (fun t : j.1.unop ⟶ (splitTorusOver S (ULift.{u} (Fin r))).X.left =>
    t.appTop (splitTorusMonomial S χ)) ht

end HodgeAtoms
