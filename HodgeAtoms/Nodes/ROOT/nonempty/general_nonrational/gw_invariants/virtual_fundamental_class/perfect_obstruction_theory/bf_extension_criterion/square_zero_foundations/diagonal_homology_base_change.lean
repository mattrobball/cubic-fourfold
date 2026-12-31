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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_cycle_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_homology_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology

/-!
# Base change of the comparison of differentials with the conormal sheaf of the diagonal

For a map of rings `φ : A ⟶ B` with a surjection `μ : P ⟶ B` and two sections `l`, `r`, the class of
the generator of `b` in cohomology of degree zero of the cotangent complex of `φ` corresponds to the
class of `r b - l b` in degree `-1` for `μ`. This correspondence is compatible with the cotangent
maps of squares of ringed topoi.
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
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
  (a : (ringedInverseImage g.geometric).obj A ⟶ A')
  (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')

/-- The value of the simplicial cotangent map on a generator of degree zero at a generalized
point. -/
theorem simplicialMap_generator_value {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (b : B.obj.obj (op V)) :
    evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj
          ((cotangentSimplicialModuleOfSheafMap.{u + 1} φ').obj (op (SimplexCategory.mk 0))))
      g.geometric p
      (((ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
        (op (SimplexCategory.mk 0))).val.app (op V)
          (cotangentSheafGenerator φ 0 V (MvPolynomial.X b))) =
      cotangentSheafGenerator φ' 0 U
        (MvPolynomial.X (cotangentPulledBackRingSections g.geometric g.structureMap p b)) :=
  ((ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose_spec.1 0 V U p
    (MvPolynomial.X b)).trans
    (congrArg (cotangentSheafGenerator φ' 0 U)
      (PolynomialStageFaces.stage_map_X φ.hom φ'.hom
        (cotangentPulledBackRingSections g.geometric a p)
        (cotangentPulledBackRingSections g.geometric g.structureMap p) b))

set_option hygiene false in
set_option quotPrecheck false in
/-- The degree zero cycle of the generator of a section. -/
local notation "GeneratorCycle" φ:max V:max b:max =>
  (((AlgebraicTopology.alternatingFaceMapComplex _).obj
    (cotangentSimplicialModuleOfSheafMap.{u + 1} φ)).extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv.val.app (op V)
        (cotangentSheafGenerator φ 0 V (MvPolynomial.X b))

/-- The degree zero component of the cochain map underlying the cotangent map, on a pulled back
generator. -/
private theorem cotangentMap_component_generatorValue
    (f : (modulePullback B B' g).obj ((cotangentCochainComplexOfSheafMap φ).X 0) ⟶
      (cotangentCochainComplexOfSheafMap φ').X 0)
    (h₁ : ComplexShape.embeddingDownNat.f 0 = 0)
    (hf : f = (modulePullback B B' g).map
        (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap.{u + 1} φ)).extendXIso
            ComplexShape.embeddingDownNat h₁).hom ≫
      ((modulePullbackDirectImageAdjunction B B' g).homEquiv _ _).symm
        ((ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose.app
          (op (SimplexCategory.mk 0))) ≫
      (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap.{u + 1} φ')).extendXIso
          ComplexShape.embeddingDownNat h₁).inv)
    {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (b : B.obj.obj (op V)) :
    (f.val.app (op U)).hom (modulePullbackPointValue g _ p (GeneratorCycle φ V b)) =
      GeneratorCycle φ' U (cotangentPulledBackRingSections g.geometric g.structureMap p b) := by
  subst hf
  refine (transpose_conjugate_value g
    (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap.{u + 1} φ)).extendXIso
        ComplexShape.embeddingDownNat h₁)
    (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap.{u + 1} φ')).extendXIso
        ComplexShape.embeddingDownNat h₁) _ p _
          (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)) rfl).trans ?_
  exact congrArg _ (simplicialMap_generator_value φ φ' g a comm p b)

/-- **The cotangent map on generators of degree zero.** On cohomology in degree zero the cotangent map
of a square sends the pullback of the class of the generator of `b` to the class of the generator of
the image of `b`. -/
theorem ringedToposCotangentMap_value_on_generator
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
    (hK : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE 0)
    {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (b : B.obj.obj (op V))
    (z : ((cotangentCochainComplexOfSheafMap.{u + 1} φ).cycles 0).val.obj (op V))
    (hz : (((cotangentCochainComplexOfSheafMap.{u + 1} φ).iCycles 0).val.app (op V)).hom z =
      GeneratorCycle φ V b)
    (z' : ((cotangentCochainComplexOfSheafMap.{u + 1} φ').cycles 0).val.obj (op U))
    (hz' : (((cotangentCochainComplexOfSheafMap.{u + 1} φ').iCycles 0).val.app (op U)).hom z' =
      GeneratorCycle φ' U (cotangentPulledBackRingSections g.geometric g.structureMap p b)) :
    (((derivedPullbackTopHomologyIso g
            (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)) 0 hK).inv ≫
          (DerivedCategory.homologyFunctor _ 0).map (ringedToposCotangentMap φ φ' g a comm) ≫
          (DerivedCategory.homologyFunctorFactors _ 0).hom.app
            (cotangentCochainComplexOfSheafMap.{u + 1} φ')).val.app (op U)).hom
        (modulePullbackPointValue g _ p
          ((((cotangentCochainComplexOfSheafMap.{u + 1} φ).homologyπ 0 ≫
            (DerivedCategory.homologyFunctorFactors _ 0).inv.app
              (cotangentCochainComplexOfSheafMap.{u + 1} φ)).val.app (op V)).hom z)) =
      (((cotangentCochainComplexOfSheafMap.{u + 1} φ').homologyπ 0).val.app (op U)).hom z' := by
  let F := modulePullback B B' g
  have hF : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose
  let K₁ := cotangentCochainComplexOfSheafMap.{u + 1} φ
  let K₂ := cotangentCochainComplexOfSheafMap.{u + 1} φ'
  let α := ringedToposPullbackCochainComparison B B' g
  obtain ⟨n, hn, hnf⟩ := exists_cotangentMap_cochain_components φ φ' g a comm
  have h₁ : ComplexShape.embeddingDownNat.f 0 = 0 := by rfl
  have : Epi ((DerivedCategory.homologyFunctor _ 0).map
      (derivedSingleCochainComparison F (ringedToposTotalLeftPullback B B' g) α 0
        (K₁.cycles 0))) := by
    have := singlePullbackComparison_homology_isIso g 0 (K₁.cycles 0)
    exact (inferInstance : Epi ((DerivedCategory.homologyFunctor _ 0).map
      (ringedToposSinglePullbackComparison g 0 (K₁.cycles 0))))
  have key := derivedFunctor_map_value_on_cycles F (ringedToposTotalLeftPullback B B' g) α 0
    (K₁ := K₁) (K₂ := K₂) n
    ((homologyToSingleAddEquiv (DerivedCategory.Q.obj K₁) 0 hK _).symm (𝟙 _))
    ((homologyToSingleAddEquiv (DerivedCategory.Q.obj K₁) 0 hK _).apply_symm_apply (𝟙 _))
    (derivedPullbackTopHomologyIso g (DerivedCategory.Q.obj K₁) 0 hK)
    ((derivedPullbackTopHomologyIso_def g _ 0 hK).trans
      (derivedPullbackTopHomologyMap_def g _ 0 hK _))
  let c : F.obj (K₁.cycles 0) ⟶ K₂.cycles 0 :=
    K₂.liftCycles (F.map (K₁.iCycles 0) ≫ n.f 0) (0 + 1) (by simp)
      (map_iCycles_comp_d F 0 n (0 + 1))
  have hc : c ≫ K₂.iCycles 0 = F.map (K₁.iCycles 0) ≫ n.f 0 := liftCycles_i _ _ _ _ _
  have hcz : (c.val.app (op U)).hom (modulePullbackPointValue g _ p z) = z' := by
    have hinj : Function.Injective ((K₂.iCycles 0).val.app (op U)).hom := by
      let G := SheafOfModules.evaluation (ringCatSheaf B') (op U)
      have hmono : Mono (G.map (K₂.iCycles 0)) := G.map_mono _
      exact (ModuleCat.mono_iff_injective _).mp hmono
    refine hinj (Eq.trans ?_ hz'.symm)
    refine (congrArg (fun m => (m.val.app (op U)).hom
      (modulePullbackPointValue g _ p z)) hc).trans ?_
    refine (congrArg ((n.f 0).val.app (op U)).hom
      ((modulePullbackPointValue_naturality g (K₁.iCycles 0) p z).trans
        (congrArg (modulePullbackPointValue g _ p) hz))).trans ?_
    exact cotangentMap_component_generatorValue φ φ' g a comm (n.f 0) h₁ (hnf 0 0 h₁) p b
  rw [hn]
  refine (congrArg _ (modulePullbackPointValue_naturality g
    (K₁.homologyπ 0 ≫ (DerivedCategory.homologyFunctorFactors _ 0).inv.app K₁)
    p z).symm).trans ?_
  refine (congrArg (fun m => (m.val.app (op U)).hom (modulePullbackPointValue g _ p z)) key).trans ?_
  exact congrArg ((K₂.homologyπ 0).val.app (op U)).hom hcz

section Diagonal

variable {P : Sheaf J CommRingCat.{u + 1}} {P' : Sheaf K CommRingCat.{u + 1}}
  (l r : B ⟶ P) (μ : P ⟶ B) (l' r' : B' ⟶ P') (μ' : P' ⟶ B')
  (aP : (ringedInverseImage g.geometric).obj P ⟶ P')
  (commP : (ringedInverseImage g.geometric).map μ ≫ g.structureMap = aP ≫ μ')

omit [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}] in
/-- Two cycles with the same underlying cochain are equal. -/
private theorem cycles_ext {R : Sheaf J CommRingCat.{u + 1}}
    (Q : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R)) ℤ) (n : ℤ) {V : C}
    (x y : (Q.cycles n).val.obj (op V))
    (h : ((Q.iCycles n).val.app (op V)).hom x = ((Q.iCycles n).val.app (op V)).hom y) : x = y := by
  let G := SheafOfModules.evaluation (ringCatSheaf R) (op V)
  have hmono : Mono (G.map (Q.iCycles n)) := G.map_mono _
  exact (ModuleCat.mono_iff_injective _).mp hmono h

/-- A value of a composite with an isomorphism determines the value without it. -/
private theorem value_of_comp_iso {R : Sheaf K CommRingCat.{u + 1}}
    {M N N' : SheafOfModules.{u + 1} (ringCatSheaf R)} (f : M ⟶ N) (e : N ≅ N') {U : D}
    (x : M.val.obj (op U)) (y : N'.val.obj (op U))
    (h : ((f ≫ e.hom).val.app (op U)).hom x = y) :
    (f.val.app (op U)).hom x = (e.inv.val.app (op U)).hom y := by
  rw [← h]
  exact (congrArg (fun m => (m.val.app (op U)).hom x)
    (show (f ≫ e.hom) ≫ e.inv = f by simp)).symm

/-- The formal part of the base change of the diagonal comparison: it is enough to compare values
on one class for every section `b`. -/
private theorem comparison_baseChange_of_values [Sheaf.IsLocallySurjective μ]
    (hl : l ≫ μ = 𝟙 B) (hr : r ≫ μ = 𝟙 B)
    (hdet : ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf B))
        (D₁ D₂ : PresheafOfModulesOfCommRing.Derivation'
          (M := ((SheafOfModules.restrictScalars
            ((sheafCompose J (forget₂ CommRingCat RingCat)).map μ)).obj N).val) r.hom),
        (∀ (X : Cᵒᵖ) (b : B.obj.obj X), D₁.d (l.hom.app X b) = D₂.d (l.hom.app X b)) →
          ∀ (X : Cᵒᵖ) (x : P.obj.obj X), D₁.d x = D₂.d x)
    {G₀ G₁ H₀ H₁ : SheafOfModules.{u + 1} (ringCatSheaf B)}
    {G₀' G₁' H₀' H₁' : SheafOfModules.{u + 1} (ringCatSheaf B')}
    (f₀ : G₀ ≅ H₀) (d : H₀ ≅ H₁) (f₁ : G₁ ≅ H₁)
    (c₀ : H₁ ≅ Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} J P B μ)
    (f₀' : G₀' ≅ H₀') (d' : H₀' ≅ H₁') (f₁' : G₁' ≅ H₁')
    (Φ : (modulePullback B B' g).obj G₀ ⟶ G₀') (Ψ : (modulePullback B B' g).obj G₁ ⟶ G₁')
    (h : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V))
      (hb : r.hom.app (op V) b - l.hom.app (op V) b ∈
        Stacks.Sites.Conormal.kernelIdeal μ.hom (op V)),
      ∃ (z : H₀.val.obj (op V)) (w : H₀'.val.obj (op U)),
        (c₀.hom.val.app (op V)).hom ((d.hom.val.app (op V)).hom z) =
          Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J P P B (𝟙 P) μ (op V)
            ⟨r.hom.app (op V) b - l.hom.app (op V) b, hb⟩ ∧
        ((Φ ≫ f₀'.hom).val.app (op U)).hom
          (modulePullbackPointValue g _ p ((f₀.inv.val.app (op V)).hom z)) = w ∧
        ((Ψ ≫ f₁'.hom).val.app (op U)).hom
          (modulePullbackPointValue g _ p ((f₁.inv.val.app (op V)).hom
            ((d.hom.val.app (op V)).hom z))) = (d'.hom.val.app (op U)).hom w) :
    Φ ≫ (f₀' ≪≫ d' ≪≫ f₁'.symm).hom =
      (modulePullback B B' g).map (f₀ ≪≫ d ≪≫ f₁.symm).hom ≫ Ψ := by
  let E := f₀ ≪≫ d ≪≫ f₁.symm
  rw [← cancel_epi ((modulePullback B B' g).mapIso E).inv]
  refine Eq.trans ?_ (((modulePullback B B' g).mapIso E).inv_hom_id_assoc Ψ).symm
  refine modulePullback_hom_ext_of_conormal_iso μ g l r hl hr hdet _ _ (f₁ ≪≫ c₀) _ _
    fun V U p b hb => ?_
  obtain ⟨z, w, hz, hΦ, hΨ⟩ := h V U p b hb
  have hcls : ((f₁ ≪≫ c₀).inv.val.app (op V)).hom
      (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J P P B (𝟙 P) μ (op V)
        ⟨r.hom.app (op V) b - l.hom.app (op V) b, hb⟩) =
      (f₁.inv.val.app (op V)).hom ((d.hom.val.app (op V)).hom z) := by
    refine (congrArg ((f₁ ≪≫ c₀).inv.val.app (op V)).hom hz.symm).trans ?_
    exact congrArg (fun m => (m.val.app (op V)).hom ((d.hom.val.app (op V)).hom z))
      (show c₀.hom ≫ (f₁ ≪≫ c₀).inv = f₁.inv from c₀.hom_inv_id_assoc f₁.inv)
  have hE : (E.inv.val.app (op V)).hom ((f₁.inv.val.app (op V)).hom
      ((d.hom.val.app (op V)).hom z)) = (f₀.inv.val.app (op V)).hom z :=
    congrArg (fun m => (m.val.app (op V)).hom z)
      (show d.hom ≫ f₁.inv ≫ E.inv = f₀.inv by simp [E])
  have hpull := (modulePullbackPointValue_naturality g E.inv p
    ((f₁.inv.val.app (op V)).hom ((d.hom.val.app (op V)).hom z))).trans
      (congrArg (modulePullbackPointValue g _ p) hE)
  refine (congrArg _ (congrArg (modulePullbackPointValue g _ p) hcls)).trans ?_
  refine Eq.trans ?_ (congrArg _ (congrArg (modulePullbackPointValue g _ p) hcls)).symm
  refine Eq.trans ?_ (value_of_comp_iso Ψ f₁' _ _ hΨ).symm
  refine (congrArg ((Φ ≫ (f₀' ≪≫ d' ≪≫ f₁'.symm).hom).val.app (op U)).hom hpull).trans ?_
  refine (congrArg (fun m => (m.val.app (op U)).hom (modulePullbackPointValue g _ p
    ((f₀.inv.val.app (op V)).hom z)))
    (show Φ ≫ (f₀' ≪≫ d' ≪≫ f₁'.symm).hom = (Φ ≫ f₀'.hom) ≫ d'.hom ≫ f₁'.inv by simp)).trans ?_
  exact congrArg ((d'.hom ≫ f₁'.inv).val.app (op U)).hom hΦ

/-- The formal part of the base change, with values given on cycles. -/
private theorem comparison_baseChange_of_cycles [Sheaf.IsLocallySurjective μ]
    (hl : l ≫ μ = 𝟙 B) (hr : r ≫ μ = 𝟙 B)
    (hdet : ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf B))
        (D₁ D₂ : PresheafOfModulesOfCommRing.Derivation'
          (M := ((SheafOfModules.restrictScalars
            ((sheafCompose J (forget₂ CommRingCat RingCat)).map μ)).obj N).val) r.hom),
        (∀ (X : Cᵒᵖ) (b : B.obj.obj X), D₁.d (l.hom.app X b) = D₂.d (l.hom.app X b)) →
          ∀ (X : Cᵒᵖ) (x : P.obj.obj X), D₁.d x = D₂.d x)
    {G₀ G₁ H₀ H₁ : SheafOfModules.{u + 1} (ringCatSheaf B)}
    {G₀' G₁' H₀' H₁' : SheafOfModules.{u + 1} (ringCatSheaf B')}
    {Z₀ Z₁ : SheafOfModules.{u + 1} (ringCatSheaf B)} {Z₀' Z₁' : SheafOfModules.{u + 1} (ringCatSheaf B')}
    (π₀ : Z₀ ⟶ H₀) (π₁ : Z₁ ⟶ H₁) (π₀' : Z₀' ⟶ H₀') (π₁' : Z₁' ⟶ H₁')
    (f₀ : G₀ ≅ H₀) (d : H₀ ≅ H₁) (f₁ : G₁ ≅ H₁)
    (c₀ : H₁ ≅ Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, u + 1} J P B μ)
    (f₀' : G₀' ≅ H₀') (d' : H₀' ≅ H₁') (f₁' : G₁' ≅ H₁')
    {M₀ M₁ : SheafOfModules.{u + 1} (ringCatSheaf B')}
    (Φ₁ : (modulePullback B B' g).obj G₀ ⟶ M₀) (Φ₂ : M₀ ⟶ G₀')
    (Ψ₁ : (modulePullback B B' g).obj G₁ ⟶ M₁) (Ψ₂ : M₁ ⟶ G₁')
    (h : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (b : B.obj.obj (op V))
      (hb : r.hom.app (op V) b - l.hom.app (op V) b ∈
        Stacks.Sites.Conormal.kernelIdeal μ.hom (op V)),
      ∃ (z : Z₀.val.obj (op V)) (t : Z₁.val.obj (op V)) (z' : Z₀'.val.obj (op U))
        (t' : Z₁'.val.obj (op U)),
        ((π₀ ≫ d.hom).val.app (op V)).hom z = (π₁.val.app (op V)).hom t ∧
        ((π₁ ≫ c₀.hom).val.app (op V)).hom t =
          Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, u + 1} J P P B (𝟙 P) μ (op V)
            ⟨r.hom.app (op V) b - l.hom.app (op V) b, hb⟩ ∧
        ((π₀' ≫ d'.hom).val.app (op U)).hom z' = (π₁'.val.app (op U)).hom t' ∧
        ((Φ₁ ≫ Φ₂ ≫ f₀'.hom).val.app (op U)).hom
          (modulePullbackPointValue g _ p (((π₀ ≫ f₀.inv).val.app (op V)).hom z)) =
            (π₀'.val.app (op U)).hom z' ∧
        ((Ψ₁ ≫ Ψ₂ ≫ f₁'.hom).val.app (op U)).hom
          (modulePullbackPointValue g _ p (((π₁ ≫ f₁.inv).val.app (op V)).hom t)) =
            (π₁'.val.app (op U)).hom t') :
    Φ₁ ≫ Φ₂ ≫ (f₀' ≪≫ d' ≪≫ f₁'.symm).hom =
      (modulePullback B B' g).map (f₀ ≪≫ d ≪≫ f₁.symm).hom ≫ Ψ₁ ≫ Ψ₂ := by
  refine (Category.assoc Φ₁ Φ₂ _).symm.trans ?_
  refine comparison_baseChange_of_values g l r μ hl hr hdet f₀ d f₁ c₀ f₀' d' f₁'
    (Φ₁ ≫ Φ₂) (Ψ₁ ≫ Ψ₂) fun V U p b hb => ?_
  obtain ⟨z, t, z', t', hzt, hclass, hzt', hleft, hright⟩ := h V U p b hb
  refine ⟨(π₀.val.app (op V)).hom z, (π₀'.val.app (op U)).hom z',
    (congrArg (c₀.hom.val.app (op V)).hom hzt).trans hclass, ?_, ?_⟩
  · rw [Category.assoc]
    exact hleft
  · rw [Category.assoc]
    refine (congrArg (((Ψ₁ ≫ Ψ₂ ≫ f₁'.hom)).val.app (op U)).hom
      (congrArg (modulePullbackPointValue g G₁ p)
        (congrArg (f₁.inv.val.app (op V)).hom hzt))).trans ?_
    exact hright.trans hzt'.symm

variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]
  (e : (cotangentCochainComplexOfSheafMap φ).homology 0 ≅
    (cotangentCochainComplexOfSheafMap μ).homology (-1))
  (e' : (cotangentCochainComplexOfSheafMap φ').homology 0 ≅
    (cotangentCochainComplexOfSheafMap μ').homology (-1))

set_option hygiene false in
set_option quotPrecheck false in
/-- The comparison on the cohomology of the images in the derived category. -/
local notation "DerivedComparison" φ:max μ:max e:max =>
  ((DerivedCategory.homologyFunctorFactors _ 0).app (cotangentCochainComplexOfSheafMap.{u + 1} φ) ≪≫
    e ≪≫ ((DerivedCategory.homologyFunctorFactors _ (-1)).app
      (cotangentCochainComplexOfSheafMap.{u + 1} μ)).symm)

/-- **Base change of the diagonal comparison.** Let `(a, g)` be a square from `φ'` to `φ` and
`(aP, g)` a square from `μ'` to `μ` which carries the sections `l`, `r` to `l'`, `r'`. Then the
comparisons of degree zero for `φ`, `φ'` with degree `-1` for `μ`, `μ'` commute with the cotangent
maps of the two squares. -/
theorem ringedToposDiagonalHomology_baseChange [Sheaf.IsLocallySurjective μ]
    (hl : l ≫ μ = 𝟙 B) (hr : r ≫ μ = 𝟙 B)
    (hdet : ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf B))
        (D₁ D₂ : PresheafOfModulesOfCommRing.Derivation'
          (M := ((SheafOfModules.restrictScalars
            ((sheafCompose J (forget₂ CommRingCat RingCat)).map μ)).obj N).val) r.hom),
        (∀ (X : Cᵒᵖ) (b : B.obj.obj X), D₁.d (l.hom.app X b) = D₂.d (l.hom.app X b)) →
          ∀ (X : Cᵒᵖ) (x : P.obj.obj X), D₁.d x = D₂.d x)
    (hφ : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE 0)
    (hμ : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} μ)).IsLE (-1))
    (he : IsCotangentDiagonalHomologyComparison φ l r μ e)
    (he' : IsCotangentDiagonalHomologyComparison φ' l' r' μ' e')
    (hal : ∀ {V : C} {U : D} (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U)) (b : B.obj.obj (op V)),
      cotangentPulledBackRingSections g.geometric aP p (l.hom.app (op V) b) =
        l'.hom.app (op U) (cotangentPulledBackRingSections g.geometric g.structureMap p b))
    (har : ∀ {V : C} {U : D} (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U)) (b : B.obj.obj (op V)),
      cotangentPulledBackRingSections g.geometric aP p (r.hom.app (op V) b) =
        r'.hom.app (op U) (cotangentPulledBackRingSections g.geometric g.structureMap p b)) :
    (derivedPullbackTopHomologyIso g
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)) 0 hφ).inv ≫
        (DerivedCategory.homologyFunctor _ 0).map (ringedToposCotangentMap φ φ' g a comm) ≫
        (DerivedComparison φ' μ' e').hom =
      (modulePullback B B' g).map (DerivedComparison φ μ e).hom ≫
        (derivedPullbackTopHomologyIso g
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} μ)) (-1) hμ).inv ≫
        (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap μ μ' g aP commP) := by
  obtain ⟨c₀, hc₀⟩ := cotangentConormalHomology_exists (φ := μ) inferInstance
  refine comparison_baseChange_of_cycles g l r μ hl hr hdet
    ((cotangentCochainComplexOfSheafMap.{u + 1} φ).homologyπ 0)
    ((cotangentCochainComplexOfSheafMap.{u + 1} μ).homologyπ (-1))
    ((cotangentCochainComplexOfSheafMap.{u + 1} φ').homologyπ 0)
    ((cotangentCochainComplexOfSheafMap.{u + 1} μ').homologyπ (-1))
    ((DerivedCategory.homologyFunctorFactors _ 0).app _) e
    ((DerivedCategory.homologyFunctorFactors _ (-1)).app _) c₀
    ((DerivedCategory.homologyFunctorFactors _ 0).app _) e'
    ((DerivedCategory.homologyFunctorFactors _ (-1)).app _) _ _ _ _ fun V U p b hb => ?_
  obtain ⟨z, t, hz, ht, hzt⟩ := (isCotangentDiagonalHomologyComparison_iff φ l r μ e).mp he V b
  obtain ⟨z', t', hz', ht', hzt'⟩ := (isCotangentDiagonalHomologyComparison_iff φ' l' r' μ' e').mp he' U
    (cotangentPulledBackRingSections g.geometric g.structureMap p b)
  obtain ⟨t₁, ht₁, hclass⟩ := hc₀ V (r.hom.app (op V) b - l.hom.app (op V) b) (RingHom.mem_ker.mp hb)
  obtain rfl : t₁ = t := cycles_ext _ (-1) _ _ (ht₁.trans ht.symm)
  have ht'' : (((cotangentCochainComplexOfSheafMap.{u + 1} μ').iCycles (-1)).val.app (op U)).hom t' =
      cotangentConormalCycleValue μ' U (cotangentPulledBackRingSections g.geometric aP p
        (r.hom.app (op V) b - l.hom.app (op V) b)) := by
    rw [ht', map_sub, hal, har]
  exact ⟨z, t₁, z', t', hzt, hclass, hzt',
    ringedToposCotangentMap_value_on_generator φ φ' g a comm hφ p b z hz z' hz',
    ringedToposCotangentMap_value_on_cycle μ μ' g aP commP hμ p _ t₁ ht₁ t' ht''⟩

end Diagonal

end HodgeAtoms.Stack
