module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.conormal_hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_cycle_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Base change of the conormal truncation

For a map of ring sheaves `φ : A ⟶ B` the cotangent complex, cut off below degree `-1`, is the module
`I/I²` of the kernel, placed in degree `-1`. This identification is compatible with the cotangent maps
of squares of ringed topoi: only the classes of sections of the kernel have to be compared.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

section General

universe v w

variable {E : Type v} [Category.{w} E] [Abelian E] [HasDerivedCategory.{w} E]
  {L : DerivedCategory E} {M : E}

/-- The map from an object to a module in degree `-1` given by an identification of its truncation
in degrees at least `-1`. -/
def conormalTruncationMap
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧) :
    L ⟶ (DerivedCategory.singleFunctor E (-1)).obj M :=
  (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ e.hom ≫
    (((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).app M).hom

/-- An object whose truncation in degrees at least `-1` is a module in degree `-1` has no cohomology
in degrees above `-1`. -/
theorem isLE_of_conormalTruncation
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧) : L.IsLE (-1) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  have h₁ := DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app L (show (-1 : ℤ) ≤ i by omega)
  have h₂ : ((DerivedCategory.singleFunctor E (-1)).obj M).IsLE (-1) := inferInstance
  exact ((DerivedCategory.isLE_iff _ _).mp h₂ i hi).of_iso
    (asIso ((DerivedCategory.homologyFunctor E i).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) ≪≫
      (DerivedCategory.homologyFunctor E i).mapIso
        (e ≪≫ ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).app M))

/-- Transport of the identification of the truncation along isomorphisms. -/
theorem conormalTruncationMap_of_iso {L' : DerivedCategory E} {M' : E}
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧)
    (e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj L' ≅
      ((DerivedCategory.singleFunctor E 0).obj M')⟦(1 : ℤ)⟧) (l : L' ⟶ L) (c : M ⟶ M')
    (h : e'.hom = (DerivedCategory.TStructure.t.truncGE (-1)).map l ≫ e.hom ≫
      ((DerivedCategory.singleFunctor E 0).map c)⟦(1 : ℤ)⟧') :
    conormalTruncationMap e' =
      l ≫ conormalTruncationMap e ≫ (DerivedCategory.singleFunctor E (-1)).map c := by
  have h₁ := (DerivedCategory.TStructure.t.truncGEπ (-1)).naturality l
  have h₂ := ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).hom.naturality c
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_map] at h₁ h₂
  simp only [conormalTruncationMap, h, Category.assoc, Iso.app_hom]
  rw [reassoc_of% h₁]
  erw [h₂]

end General

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')

set_option hygiene false in
set_option quotPrecheck false in
/-- The ring map `φ` as a map to the direct image along the identity. -/
local notation "RingMap" J:max φ:max B:max =>
  ((sheafCompose J (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} J).inv.app (ringCatSheaf B))

set_option backward.isDefEq.respectTransparency false in
omit [HasSheafify J AddCommGrpCat.{u + 1}] in
/-- Extension of scalars along `φ` exists. -/
private theorem isRightAdjoint_pushforward [HasWeakSheafify J AddCommGrpCat.{u + 1}] :
    (SheafOfModules.pushforward.{u + 1} (F := 𝟭 C) (RingMap J φ B)).IsRightAdjoint := by
  have : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 C) (RingMap J φ B).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  exact SheafOfModules.instIsRightAdjointPushforward _

attribute [local instance] isRightAdjoint_pushforward

/-- A section of the kernel of `φ`, as a section of `A`. -/
def cotangentKernelSectionValue {V : C} (s : (cotangentKernelInSourceRing φ).val.obj (op V)) :
    A.obj.obj (op V) :=
  (kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 C) (RingMap J φ B))).val.app
    (op V) s

/-- The class in `I/I²` of a section of the kernel. -/
def cotangentKernelSectionClass {V : C} (s : (cotangentKernelInSourceRing φ).val.obj (op V)) :
    (cotangentKernelInQuotientRing φ).val.obj (op V) :=
  ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 C) (RingMap J φ B)).unit.app
    (cotangentKernelInSourceRing φ)).val.app (op V) s

/-- Two maps out of `I/I²` agree when they agree on the classes of the sections of the kernel. -/
private theorem kernelInQuotient_hom_ext {N : SheafOfModules.{u + 1} (ringCatSheaf B)}
    (k k' : cotangentKernelInQuotientRing φ ⟶ N)
    (h : ∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
      (k.val.app (op V)).hom (cotangentKernelSectionClass φ s) =
        (k'.val.app (op V)).hom (cotangentKernelSectionClass φ s)) : k = k' := by
  apply ((SheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 C)
    (RingMap J φ B)).homEquiv _ _).injective
  refine (Adjunction.homEquiv_unit _ _ _ _).trans
    (Eq.trans ?_ (Adjunction.homEquiv_unit _ _ _ _).symm)
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro X
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact h X.unop s

/-- Two maps out of the pullback of `I/I²` agree when they agree on the values at all points of the
classes of the sections of the kernel. -/
private theorem pullback_kernelInQuotient_hom_ext {Q : SheafOfModules.{u + 1} (ringCatSheaf B')}
    (f f' : (modulePullback B B' g).obj (cotangentKernelInQuotientRing φ) ⟶ Q)
    (h : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
      (f.val.app (op U)).hom (modulePullbackPointValue g _ p (cotangentKernelSectionClass φ s)) =
        (f'.val.app (op U)).hom
          (modulePullbackPointValue g _ p (cotangentKernelSectionClass φ s))) : f = f' := by
  apply ((modulePullbackDirectImageAdjunction B B' g).homEquiv _ _).injective
  refine kernelInQuotient_hom_ext φ _ _ fun V s => ?_
  refine evaluateDirectImageSection_ext
    (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj Q) g.geometric fun U p => ?_
  exact (evaluateDirectImageSection_homEquiv g _ Q f p _).trans ((h V U p s).trans
    (evaluateDirectImageSection_homEquiv g _ Q f' p _).symm)

/-- A section of the kernel goes to zero. -/
theorem map_cotangentKernelSectionValue {V : C}
    (s : (cotangentKernelInSourceRing φ).val.obj (op V)) :
    φ.hom.app (op V) (cotangentKernelSectionValue φ s) = 0 := by
  have h := congrArg (fun m => (m.val.app (op V)).hom s)
    (kernel.condition (SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 C) (RingMap J φ B)))
  exact h

/-- A section of `A` which goes to zero is the value of a section of the kernel. -/
theorem exists_kernelSection_of_eq_zero {V : C} (x : A.obj.obj (op V))
    (hx : φ.hom.app (op V) x = 0) :
    ∃ s : (cotangentKernelInSourceRing φ).val.obj (op V), cotangentKernelSectionValue φ s = x := by
  let f := SheafOfModules.unitToPushforwardObjUnit.{u + 1} (F := 𝟭 C) (RingMap J φ B)
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel f)
  have hE := hS.map_of_mono_of_preservesKernel
    (SheafOfModules.evaluation.{u + 1} (ringCatSheaf A) (op V))
    (inferInstanceAs (Mono (kernel.ι f))) inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).mp hE x hx

/-- The image of a section of the kernel under the base ring map of a square is a section of the
kernel. -/
private theorem exists_kernelSection (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ') {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (s : (cotangentKernelInSourceRing φ).val.obj (op V)) :
    ∃ s' : (cotangentKernelInSourceRing φ').val.obj (op U),
      cotangentKernelSectionValue φ' s' =
        cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) := by
  refine exists_kernelSection_of_eq_zero φ' _ ?_
  have h := congrArg (fun r => r (cotangentKernelSectionValue φ s))
    (cotangentPulledBackRingSections_square g.geometric φ φ' a g.structureMap comm p)
  exact h.trans ((congrArg (cotangentPulledBackRingSections g.geometric g.structureMap p)
    (map_cotangentKernelSectionValue φ s)).trans (map_zero _))

/-- Test a comparison with the base change of a conormal map on just those
ideal sections pulled from the original site. The kernel isomorphism need
only be normalized on the same sections. -/
theorem conormalKernelIso_ext
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    (c : (modulePullback B B' g).obj (cotangentKernelInQuotientRing φ) ≅
      cotangentKernelInQuotientRing φ')
    (hc : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (s : (cotangentKernelInSourceRing φ).val.obj (op V))
      (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
      cotangentKernelSectionValue φ' s' =
          cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) →
        (c.hom.val.app (op U)).hom (modulePullbackPointValue g _ p (cotangentKernelSectionClass φ s)) =
          cotangentKernelSectionClass φ' s')
    {N : SheafOfModules.{u + 1} (ringCatSheaf B)}
    (d : cotangentKernelInQuotientRing φ ⟶ N)
    (f : cotangentKernelInQuotientRing φ' ⟶ (modulePullback B B' g).obj N)
    (hf : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
        ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (s : (cotangentKernelInSourceRing φ).val.obj (op V))
      (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
      cotangentKernelSectionValue φ' s' =
          cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) →
        (f.val.app (op U)).hom (cotangentKernelSectionClass φ' s') =
          modulePullbackPointValue g N p ((d.val.app (op V)).hom (cotangentKernelSectionClass φ s))) :
    f = c.inv ≫ (modulePullback B B' g).map d := by
  rw [← cancel_epi c.hom, c.hom_inv_id_assoc]
  apply pullback_kernelInQuotient_hom_ext φ g
  intro V U p s
  obtain ⟨s', hs⟩ := exists_kernelSection φ φ' g a comm p s
  exact (congrArg (f.val.app (op U)).hom (hc V U p s s' hs)).trans
    ((hf V U p s s' hs).trans
      (modulePullbackPointValue_naturality g d p (cotangentKernelSectionClass φ s)).symm)

variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]

/-- The map in cohomology given by the conormal truncation, spelled out. -/
private theorem homology_conormalTruncationMap
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧)
    (hK : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE (-1)) :
    homologyToSingleAddEquiv _ (-1) hK _ (conormalTruncationMap e) =
      (DerivedCategory.homologyFunctor _ (-1)).map (conormalTruncationMap e) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).hom.app
          (cotangentKernelInQuotientRing φ) :=
  homologyToSingleAddEquiv_apply _ _ _ _ _

/-- The conormal truncation sends the class of the cycle of a section of the kernel to the class of
the section. -/
theorem isCotangentConormalTruncation.exists_cycle
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e)
    (hK : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE (-1))
    {V : C} (s : (cotangentKernelInSourceRing φ).val.obj (op V)) :
    ∃ z : ((cotangentCochainComplexOfSheafMap φ).cycles (-1)).val.obj (op V),
      (((cotangentCochainComplexOfSheafMap φ).iCycles (-1)).val.app (op V)).hom z =
          cotangentConormalCycleValue φ V (cotangentKernelSectionValue φ s) ∧
        ((((cotangentCochainComplexOfSheafMap φ).homologyπ (-1) ≫
            (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app
              (cotangentCochainComplexOfSheafMap φ) ≫
            homologyToSingleAddEquiv _ (-1) hK _ (conormalTruncationMap e)).val.app
              (op V)).hom z) = cotangentKernelSectionClass φ s := by
  obtain ⟨z, hz, hzs⟩ := he.exists_homology_value φ V s
  refine ⟨z, hz, ?_⟩
  rw [homology_conormalTruncationMap]
  exact hzs

/-- The map in degree `-1` cohomology given by the conormal truncation is an isomorphism. -/
private theorem isIso_homology_conormalTruncationMap
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧)
    (hK : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE (-1)) :
    IsIso (homologyToSingleAddEquiv _ (-1) hK _ (conormalTruncationMap e)) := by
  rw [homology_conormalTruncationMap]
  have h₁ : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)))) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ le_rfl
  have h₂ : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map (conormalTruncationMap e)) := by
    unfold conormalTruncationMap
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  infer_instance

/-- **Base change of the conormal truncation.** For a square of ringed topoi there is a map from the
pullback of `I/I²` to `I'/I'²` which sends the class of a section of the kernel to the class of its
image, and the cotangent map followed by the conormal truncation is the pullback of the conormal
truncation followed by this map. -/
theorem exists_conormalTruncationMap_baseChange
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ')) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ'))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e) (he' : isCotangentConormalTruncation φ' e') :
    ∃ c : (modulePullback B B' g).obj (cotangentKernelInQuotientRing φ) ⟶
        cotangentKernelInQuotientRing φ',
      (∀ (V : C) (U : D) (p : (g.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
        (s : (cotangentKernelInSourceRing φ).val.obj (op V))
        (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
        cotangentKernelSectionValue φ' s' =
            cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) →
          (c.val.app (op U)).hom (modulePullbackPointValue g _ p (cotangentKernelSectionClass φ s)) =
            cotangentKernelSectionClass φ' s') ∧
      ringedToposCotangentMap φ φ' g a comm ≫ conormalTruncationMap e' =
      (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap e) ≫
        ringedToposSinglePullbackComparison g (-1) _ ≫
        (DerivedCategory.singleFunctor _ (-1)).map c := by
  have hK := isLE_of_conormalTruncation e
  have hK' := isLE_of_conormalTruncation e'
  have hF := (derivedPullbackTopHomology_isIso g _ (-1) hK).choose
  have hi := isIso_homology_conormalTruncationMap φ e hK
  let t := derivedPullbackTopHomologyIso g
    (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)) (-1) hK
  let θ := homologyToSingleAddEquiv _ (-1) hK _ (conormalTruncationMap e)
  let θ' := homologyToSingleAddEquiv _ (-1) hK' _ (conormalTruncationMap e')
  let Φ := t.inv ≫ (DerivedCategory.homologyFunctor _ (-1)).map (ringedToposCotangentMap φ φ' g a comm)
  refine ⟨(modulePullback B B' g).map (inv θ) ≫ Φ ≫ θ', fun V U p s s' hs' => ?_, ?_⟩
  · obtain ⟨z, hz, hzs⟩ := he.exists_cycle φ hK s
    obtain ⟨z', hz', hzs'⟩ := he'.exists_cycle φ' hK' s'
    have hval := ringedToposCotangentMap_value_on_cycle φ φ' g a comm hK p _ z hz z'
      (hz'.trans (congrArg _ hs'))
    let r := (DerivedCategory.homologyFunctorFactors _ (-1)).app
      (cotangentCochainComplexOfSheafMap.{u + 1} φ')
    let π := (cotangentCochainComplexOfSheafMap.{u + 1} φ).homologyπ (-1) ≫
      (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app
        (cotangentCochainComplexOfSheafMap.{u + 1} φ)
    have hinv : ((inv θ).val.app (op V)).hom (cotangentKernelSectionClass φ s) =
        (π.val.app (op V)).hom z := by
      refine (congrArg ((inv θ).val.app (op V)).hom hzs.symm).trans ?_
      refine congrArg (fun m => (m.val.app (op V)).hom z) (?_ : (_ ≫ _ ≫ θ) ≫ inv θ = π)
      simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, π]
    have hpt := (modulePullbackPointValue_naturality g (inv θ) p
      (cotangentKernelSectionClass φ s)).trans (congrArg (modulePullbackPointValue g _ p) hinv)
    have hΦ : Φ ≫ θ' = (Φ ≫ r.hom) ≫ r.inv ≫ θ' := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hval' : ((Φ ≫ r.hom).val.app (op U)).hom (modulePullbackPointValue g _ p
        ((π.val.app (op V)).hom z)) =
          (((cotangentCochainComplexOfSheafMap.{u + 1} φ').homologyπ (-1)).val.app (op U)).hom z' := by
      have hassoc : Φ ≫ r.hom = t.inv ≫ (DerivedCategory.homologyFunctor _ (-1)).map
          (ringedToposCotangentMap φ φ' g a comm) ≫ r.hom := Category.assoc _ _ _
      rw [hassoc]
      exact hval
    refine (congrArg (fun m => (((modulePullback B B' g).map (inv θ) ≫ m).val.app (op U)).hom
      (modulePullbackPointValue g _ p (cotangentKernelSectionClass φ s))) hΦ).trans ?_
    refine (congrArg (((Φ ≫ r.hom) ≫ r.inv ≫ θ').val.app (op U)).hom hpt).trans ?_
    refine (congrArg ((r.inv ≫ θ').val.app (op U)).hom hval').trans ?_
    exact hzs'
  · apply (homologyToSingleAddEquiv _ (-1) hF _).injective
    refine (homologyToSingleAddEquiv_comp hK' hF _ _ _).trans ?_
    rw [← Category.assoc ((ringedToposTotalLeftPullback B B' g).map _),
      homologyToSingleAddEquiv_comp_single, homologyToSingleAddEquiv_pullback g (-1) hK hF,
      Category.assoc, ← CategoryTheory.Functor.map_comp_assoc, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    simp only [Φ, Category.assoc]
    exact (t.hom_inv_id_assoc _).symm

/-- The square of the base change of the conormal truncation, for any map with the right values on the
classes of the sections of the kernel. -/
theorem conormalTruncationMap_baseChange
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ')) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ'))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e) (he' : isCotangentConormalTruncation φ' e')
    (c : (modulePullback B B' g).obj (cotangentKernelInQuotientRing φ) ⟶
      cotangentKernelInQuotientRing φ')
    (hc : ∀ (V : C) (U : D) (p : (g.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
        (s : (cotangentKernelInSourceRing φ).val.obj (op V))
        (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
        cotangentKernelSectionValue φ' s' =
            cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) →
          (c.val.app (op U)).hom (modulePullbackPointValue g _ p (cotangentKernelSectionClass φ s)) =
            cotangentKernelSectionClass φ' s') :
    ringedToposCotangentMap φ φ' g a comm ≫ conormalTruncationMap e' =
      (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap e) ≫
        ringedToposSinglePullbackComparison g (-1) _ ≫
        (DerivedCategory.singleFunctor _ (-1)).map c := by
  obtain ⟨c₀, hc₀, h⟩ := exists_conormalTruncationMap_baseChange φ φ' g a comm he he'
  obtain rfl : c = c₀ := pullback_kernelInQuotient_hom_ext φ g _ _ fun V U p s => by
    obtain ⟨s', hs'⟩ := exists_kernelSection φ φ' g a comm p s
    exact (hc V U p s s' hs').trans (hc₀ V U p s s' hs').symm
  exact h

end HodgeAtoms.Stack
