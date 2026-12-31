module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ObjectSections.DerivedSectionsVanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.OlssonLaszloSituation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.section_pair_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_situations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.VanishingFromSectionsFormula

/-!
# Vanishing of higher direct images from cartesian charts

If every affine étale chart of the target has a cartesian chart upstairs over which a module has
no higher cohomology, then the higher direct images of that module vanish.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Let `p` be a section over `U` of the inverse image of the sheaf represented by `W`, at which
every sheaf evaluates bijectively. If a map of modules is surjective on sections over `U`, then its
direct image is surjective on sections over `W`. -/
@[blueprint "direct_image_map_surjective_of_point_evaluation"]
theorem directImage_map_surjective_of_pointEvaluation
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    (φ : RingedToposMorphism R S) {N N' : SheafOfModules.{u + 1} (ringCatSheaf S)} {W : C} {U : D}
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W))).obj.obj (op U))
    (hev : ∀ F : Sheaf K (Type (u + 1)),
      Function.Bijective (evaluateDirectImageSection (F := F) φ.geometric p))
    (g : N ⟶ N') (hg : Function.Surjective (g.val.app (op U))) :
    Function.Surjective (((moduleDirectImage φ).map g).val.app (op W)) := by
  intro y
  let G := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{u + 1})
  obtain ⟨z, hz⟩ := hg (evaluateDirectImageSection (F := G.obj N') φ.geometric p y)
  obtain ⟨x, hx⟩ := (hev (G.obj N)).2 z
  refine ⟨x, (hev (G.obj N')).1 ?_⟩
  exact (congrArg (evaluateDirectImageSection (F := G.obj N') φ.geometric p)
    (moduleDirectImage_map_app φ g (op W) x)).trans
      ((evaluateDirectImageSection_map φ.geometric (G.map g) p x).trans
        ((congrArg (g.val.app (op U)) hx).trans hz))

/-- The affine étale charts of a Deligne–Mumford stack generate its étale topology. -/
private theorem mem_etaleTopology_of_affine {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (T : Sieve V)
    (hT : ∀ ⦃U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄ (a : U ⟶ V),
      IsAffineEtaleObject U → T a) : T ∈ etaleTopology X.toSchPseudofunctor V := by
  obtain ⟨I, Ui, a, ha, hI⟩ := etale_hasEnoughObjects V
  refine (etaleTopology X.toSchPseudofunctor).superset_covering ?_ ha
  intro Z b hb
  obtain ⟨Y, c, _, ⟨i⟩, rfl⟩ := hb
  exact T.downward_closed (hT (a i) (hI i)) c

/-- Let `f : Y ⟶ X` be a morphism of Deligne–Mumford stacks and `N` a module on `Y`. If every
affine étale chart `V` of `X` admits a cartesian section pair from a chart `W` of `Y` over which `N`
has no higher cohomology, then all higher direct images of `N` vanish. -/
@[blueprint "higher_direct_image_isZero_of_cartesian_charts"]
theorem isZero_rightDerived_directImage_of_cartesian {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    [HasSheafify (etaleTopology Y.toSchPseudofunctor) AddCommGrpCat.{u + 1}]
    [(etaleTopology Y.toSchPseudofunctor).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [EnoughInjectives (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    (h : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, IsAffineEtaleObject V →
      ∃ (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (s : (sectionPairPresheaf f V hX hY).obj (op W)),
        (∀ T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
          Function.Bijective (fun a : T ⟶ W => (sectionPairPresheaf f V hX hY).map a.op s)) ∧
        ∀ m : ℕ, 0 < m → IsZero (Stacks.Cohomology.moduleCohomology
          (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) W m N)) (n : ℕ) :
    letI : (moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).Additive :=
      _root_.Child1 (inducedEtaleRingedToposMorphism f hX hY)
    IsZero (((moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).rightDerived
      (n + 1)).obj N) := by
  letI : (moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).Additive :=
    _root_.Child1 (inducedEtaleRingedToposMorphism f hX hY)
  haveI : (moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY)).IsRightAdjoint :=
    ⟨⟨_, ⟨modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism f hX hY)⟩⟩⟩
  haveI : (etaleTopology X.toSchPseudofunctor).HasSheafCompose
      (CategoryTheory.forget AddCommGrpCat.{u + 1}) := inferInstance
  refine Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_succ_of_effaceable
    (moduleDirectImage (inducedEtaleRingedToposMorphism f hX hY))
    (fun M => ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, IsAffineEtaleObject V →
      ∃ (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (s : (sectionPairPresheaf f V hX hY).obj (op W)),
        (∀ T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
          Function.Bijective (fun a : T ⟶ W => (sectionPairPresheaf f V hX hY).map a.op s)) ∧
        ∀ m : ℕ, 0 < m → IsZero (Stacks.Cohomology.moduleCohomology
          (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) W m M)) ?_ n N h
  intro M hM
  let S₀ := ShortComplex.mk (Injective.ι M) (cokernel.π (Injective.ι M)) (cokernel.condition _)
  have hS₀ : S₀.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  haveI : Injective S₀.X₂ := inferInstanceAs (Injective (Injective.under M))
  refine ⟨S₀, hS₀, inferInstance, ⟨Iso.refl _⟩, fun V hV => ?_, ?_⟩
  · obtain ⟨W, s, hcart, hvan⟩ := hM V hV
    exact ⟨W, s, hcart, (Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_cokernel_and_epi
      (SheafOfModules.evaluation (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
        (op W)) hS₀ hvan).1⟩
  · refine Stacks.SheafOfModules.epi_of_surjective_on_covering_objects
      (fun V => IsAffineEtaleObject V) mem_etaleTopology_of_affine _ (fun V hV => ?_)
    obtain ⟨W, s, hcart, hvan⟩ := hM V hV
    have hepi := (Stacks.Cohomology.RightDerivedDelta.isZero_rightDerived_cokernel_and_epi
      (SheafOfModules.evaluation (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
        (op W)) hS₀ hvan).2
    exact directImage_map_surjective_of_pointEvaluation (inducedEtaleRingedToposMorphism f hX hY)
      ((sectionPairsToEtaleInverseImage hX hY f V).hom.app (op W) s)
      (evaluateDirectImageSection_sectionPair_bijective f hX hY V W s hcart) S₀.g
      ((ModuleCat.epi_iff_surjective _).mp hepi)

end HodgeAtoms.Stack
