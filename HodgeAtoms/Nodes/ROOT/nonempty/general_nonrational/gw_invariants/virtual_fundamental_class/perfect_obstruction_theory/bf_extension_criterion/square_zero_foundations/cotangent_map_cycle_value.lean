module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.cycle_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cotangent_map_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.polynomial_stage_faces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.singlePullbackComparison_homology_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison

/-!
# The cotangent map on conormal cycles

The degree `-1` part of the cotangent complex of a map of ring sheaves `φ : A ⟶ B` contains, for
every section `y` of `A`, the element `X (C y) - X (C 0)`; it is a cycle when `φ y = 0`. The
cotangent map of a square of ringed topoi sends the class of this cycle to the class of the
corresponding cycle of the image of `y`. No flatness is assumed.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
  (a : (ringedInverseImage g.geometric).obj A ⟶ A')
  (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')

/-- The value of the simplicial cotangent map on the difference `X (C y) - X (C 0)` at a
generalized point. -/
theorem simplicialMap_conormal_value {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (y : A.obj.obj (op V)) :
    evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj
          ((cotangentSimplicialModuleOfSheafMap.{u + 1} φ').obj (op (SimplexCategory.mk 1))))
      g.geometric p
      (((ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 1))).val.app (op V)
          (cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C y)) -
            cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C 0)))) =
      cotangentSheafGenerator φ' 1 U
          (MvPolynomial.X (MvPolynomial.C (cotangentPulledBackRingSections g.geometric a p y))) -
        cotangentSheafGenerator φ' 1 U (MvPolynomial.X (MvPolynomial.C 0)) := by
  let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
  let Q := (cotangentSimplicialModuleOfSheafMap.{u + 1} φ').obj (op (SimplexCategory.mk 1))
  let ev : ((moduleDirectImage g).obj Q).val.obj (op V) → Q.val.obj (op U) :=
    evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) g.geometric p
  have hev : ∀ x y, ev (x - y) = ev x - ev y := fun x y => eq_sub_of_add_eq
    (((evaluateDirectImageSection_linear g Q p).1 (x - y) y).symm.trans
      (congrArg ev (sub_add_cancel x y)))
  have hg : ∀ t : A.obj.obj (op V),
      ev ((k.app (op (SimplexCategory.mk 1))).val.app (op V)
        (cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C t)))) =
      cotangentSheafGenerator φ' 1 U (MvPolynomial.X (MvPolynomial.C
        (cotangentPulledBackRingSections g.geometric a p t))) := fun t =>
    ((ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose_spec.1 1 V U p
      (MvPolynomial.X (MvPolynomial.C t))).trans
      (congrArg (cotangentSheafGenerator φ' 1 U)
        ((PolynomialStageFaces.stage_map_succ_X φ.hom φ'.hom
          (cotangentPulledBackRingSections g.geometric a p)
          (cotangentPulledBackRingSections g.geometric g.structureMap p) (MvPolynomial.C t)).trans
          (congrArg MvPolynomial.X (PolynomialStageFaces.stage_map_C φ.hom φ'.hom _ _ t))))
  have h0 := (hg 0).trans (congrArg (fun z => cotangentSheafGenerator φ' 1 U
    (MvPolynomial.X (MvPolynomial.C z))) (map_zero _))
  refine (congrArg ev (map_sub ((k.app (op (SimplexCategory.mk 1))).val.app (op V)).hom
    _ _)).trans ?_
  exact (hev _ _).trans (congrArg₂ (· - ·) (hg y) h0)

/-- The value on a pulled back section of the transpose of a map `k`, composed with isomorphisms on
both sides. -/
theorem transpose_conjugate_value {N N' : SheafOfModules.{u + 1} (ringCatSheaf B)}
    {Q Q' : SheafOfModules.{u + 1} (ringCatSheaf B')} (e₁ : N' ≅ N) (e₂ : Q' ≅ Q)
    (k : N ⟶ (moduleDirectImage g).obj Q) {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (x : N'.val.obj (op V)) (w : N.val.obj (op V)) (hw : x = (e₁.inv.val.app (op V)).hom w) :
    (((((modulePullback B B' g).map e₁.hom ≫
        ((modulePullbackDirectImageAdjunction B B' g).homEquiv _ _).symm k ≫ e₂.inv)).val.app
          (op U)).hom (modulePullbackPointValue g _ p x)) =
      (e₂.inv.val.app (op U)).hom (evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
          sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) g.geometric p
        ((k.val.app (op V)).hom w)) := by
  have hx : (e₁.hom.val.app (op V)).hom x = w :=
    (congrArg (e₁.hom.val.app (op V)).hom hw).trans
      (congrArg (fun m => (m.val.app (op V)).hom w) e₁.inv_hom_id)
  have h2 := evaluateDirectImageSection_homEquiv g N Q
    (((modulePullbackDirectImageAdjunction B B' g).homEquiv _ _).symm k) p w
  rw [Equiv.apply_symm_apply] at h2
  refine Eq.trans ?_ (congrArg (e₂.inv.val.app (op U)).hom h2.symm)
  refine congrArg (fun z => (e₂.inv.val.app (op U)).hom
    ((((modulePullbackDirectImageAdjunction B B' g).homEquiv _ _).symm k).val.app (op U) z)) ?_
  exact (modulePullbackPointValue_naturality g e₁.hom p x).trans
    (congrArg (modulePullbackPointValue g N p) hx)

/-- The degree `-1` component of the cochain map underlying the cotangent map, on a pulled back
conormal cycle. -/
theorem cotangentMap_component_cycleValue
    (f : (modulePullback B B' g).obj ((cotangentCochainComplexOfSheafMap φ).X (-1)) ⟶
      (cotangentCochainComplexOfSheafMap φ').X (-1))
    (h₁ : ComplexShape.embeddingDownNat.f 1 = -1)
    (hf : f = (modulePullback B B' g).map
        (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap.{u + 1} φ)).extendXIso
            ComplexShape.embeddingDownNat h₁).hom ≫
      ((modulePullbackDirectImageAdjunction B B' g).homEquiv _ _).symm
        ((ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
          (op (SimplexCategory.mk 1))) ≫
      (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap.{u + 1} φ')).extendXIso
          ComplexShape.embeddingDownNat h₁).inv)
    {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (y : A.obj.obj (op V)) :
    (f.val.app (op U)).hom (modulePullbackPointValue g _ p (cotangentConormalCycleValue φ V y)) =
      cotangentConormalCycleValue φ' U (cotangentPulledBackRingSections g.geometric a p y) := by
  subst hf
  refine (transpose_conjugate_value g
    (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap.{u + 1} φ)).extendXIso
        ComplexShape.embeddingDownNat h₁)
    (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap.{u + 1} φ')).extendXIso
        ComplexShape.embeddingDownNat h₁) _ p _ _ (cotangentConormalCycleValue_eq φ V y)).trans ?_
  refine Eq.trans ?_ (cotangentConormalCycleValue_eq φ' U _).symm
  exact congrArg _ (simplicialMap_conormal_value φ φ' g a comm p y)

/-- **The cotangent map on conormal cycles.** Let `z` be the cycle `X (C y) - X (C 0)` of a section
`y`, and `z'` the cycle of the image of `y`. On cohomology in degree `-1` the cotangent map of the
square sends the pullback of the class of `z` to the class of `z'`. -/
@[blueprint "ringed_topos_cotangent_map_value_on_conormal_cycles"]
theorem ringedToposCotangentMap_value_on_cycle
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    (hK : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE (-1))
    {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (y : A.obj.obj (op V))
    (z : ((cotangentCochainComplexOfSheafMap.{u + 1} φ).cycles (-1)).val.obj (op V))
    (hz : (((cotangentCochainComplexOfSheafMap.{u + 1} φ).iCycles (-1)).val.app (op V)).hom z =
      cotangentConormalCycleValue φ V y)
    (z' : ((cotangentCochainComplexOfSheafMap.{u + 1} φ').cycles (-1)).val.obj (op U))
    (hz' : (((cotangentCochainComplexOfSheafMap.{u + 1} φ').iCycles (-1)).val.app (op U)).hom z' =
      cotangentConormalCycleValue φ' U (cotangentPulledBackRingSections g.geometric a p y)) :
    (((derivedPullbackTopHomologyIso g
            (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)) (-1) hK).inv ≫
          (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap φ φ' g a comm) ≫
          (DerivedCategory.homologyFunctorFactors _ (-1)).hom.app
            (cotangentCochainComplexOfSheafMap.{u + 1} φ')).val.app (op U)).hom
        (modulePullbackPointValue g _ p
          ((((cotangentCochainComplexOfSheafMap.{u + 1} φ).homologyπ (-1) ≫
            (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app
              (cotangentCochainComplexOfSheafMap.{u + 1} φ)).val.app (op V)).hom z)) =
      (((cotangentCochainComplexOfSheafMap.{u + 1} φ').homologyπ (-1)).val.app (op U)).hom z' := by
  let F := modulePullback B B' g
  have hF : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose
  let K₁ := cotangentCochainComplexOfSheafMap.{u + 1} φ
  let K₂ := cotangentCochainComplexOfSheafMap.{u + 1} φ'
  let α := ringedToposPullbackCochainComparison B B' g
  obtain ⟨n, hn, hnf⟩ := exists_cotangentMap_cochain_components φ φ' g a comm
  have h₁ : ComplexShape.embeddingDownNat.f 1 = -1 := by rfl
  have : Epi ((DerivedCategory.homologyFunctor _ (-1)).map
      (derivedSingleCochainComparison F (ringedToposTotalLeftPullback B B' g) α (-1)
        (K₁.cycles (-1)))) := by
    have := singlePullbackComparison_homology_isIso g (-1) (K₁.cycles (-1))
    exact (inferInstance : Epi ((DerivedCategory.homologyFunctor _ (-1)).map
      (ringedToposSinglePullbackComparison g (-1) (K₁.cycles (-1)))))
  have key := derivedFunctor_map_value_on_cycles F (ringedToposTotalLeftPullback B B' g) α (-1)
    (K₁ := K₁) (K₂ := K₂) n
    ((homologyToSingleAddEquiv (DerivedCategory.Q.obj K₁) (-1) hK _).symm (𝟙 _))
    ((homologyToSingleAddEquiv (DerivedCategory.Q.obj K₁) (-1) hK _).apply_symm_apply (𝟙 _))
    (derivedPullbackTopHomologyIso g (DerivedCategory.Q.obj K₁) (-1) hK)
    ((derivedPullbackTopHomologyIso_def g _ (-1) hK).trans
      (derivedPullbackTopHomologyMap_def g _ (-1) hK _))
  let c : F.obj (K₁.cycles (-1)) ⟶ K₂.cycles (-1) :=
    K₂.liftCycles (F.map (K₁.iCycles (-1)) ≫ n.f (-1)) (-1 + 1) (by simp)
      (map_iCycles_comp_d F (-1) n (-1 + 1))
  have hc : c ≫ K₂.iCycles (-1) = F.map (K₁.iCycles (-1)) ≫ n.f (-1) := liftCycles_i _ _ _ _ _
  have hcz : (c.val.app (op U)).hom (modulePullbackPointValue g _ p z) = z' := by
    have hinj : Function.Injective ((K₂.iCycles (-1)).val.app (op U)).hom := by
      let G := SheafOfModules.evaluation (ringCatSheaf B') (op U)
      have hmono : Mono (G.map (K₂.iCycles (-1))) := G.map_mono _
      exact (ModuleCat.mono_iff_injective _).mp hmono
    refine hinj (Eq.trans ?_ hz'.symm)
    refine (congrArg (fun m => (m.val.app (op U)).hom
      (modulePullbackPointValue g _ p z)) hc).trans ?_
    refine (congrArg ((n.f (-1)).val.app (op U)).hom
      ((modulePullbackPointValue_naturality g (K₁.iCycles (-1)) p z).trans
        (congrArg (modulePullbackPointValue g _ p) hz))).trans ?_
    exact cotangentMap_component_cycleValue φ φ' g a comm (n.f (-1)) h₁ (hnf 1 (-1) h₁) p y
  rw [hn]
  refine (congrArg _ (modulePullbackPointValue_naturality g
    (K₁.homologyπ (-1) ≫ (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app K₁)
    p z).symm).trans ?_
  refine (congrArg (fun m => (m.val.app (op U)).hom (modulePullbackPointValue g _ p z)) key).trans ?_
  exact congrArg ((K₂.homologyπ (-1)).val.app (op U)).hom hcz

end HodgeAtoms.Stack
