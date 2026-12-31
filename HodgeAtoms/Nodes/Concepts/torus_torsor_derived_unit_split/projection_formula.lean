module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.test_scheme_torsor
public import HodgeAtoms.Nodes.Concepts.torus_torsor_affine_test_schemes
public import HodgeAtoms.Nodes.Concepts.dm_affine_flat_base_change
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_preserves_small_qcoh
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_projection_morphism_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_mate_equiv_app_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_smooth_atlas_derived_pullback_conservative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.triangle_comparison_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_direct_image_preserves_qcoh
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.tensor_preserves_qcoh
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks.of_representable
public import HodgeAtoms.Nodes.def.stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_of_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.projection_morphism_monoidal_mate_square
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_qcoh_tensor
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso.higher_vanishing
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# The derived projection formula for a split-torus torsor

For the principal split-torus bundle obtained by pulling back the quotient map
`P ⟶ Z` to any test scheme, the canonical projection morphism at the tensor unit
is an isomorphism.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

local instance projectionStrongTransHomCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  CategoryTheory.Pseudofunctor.StrongTrans.homCategory

attribute [local instance] CategoryTheory.uliftCategory
  HodgeAtoms.Stack.smallEtaleHasDerivedCategory
  HodgeAtoms.Stack.instModObjOverSchemeSpecOfMkId_hodgeAtoms
  _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet" X => ringCatSheaf (structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X))
local notation "Ret" X => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)

/-- A space representation whose representing presheaf is a scheme gives the scheme-stack
equivalence over the atlas, with the projection 2-isomorphism. -/
private theorem spaceRep_schemeEquivalence_of
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T U : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) (d : R.space ≅ yoneda.obj U) (k : U ⟶ T)
    (hk : d.inv ≫ R.toBase = yoneda.map k) :
    ∃ e : Bicategory.Equivalence (schemeStack U).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U).toSchPseudofunctor)
        (G := (schemeStack T).toSchPseudofunctor))
        (e.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))
        (schemeStackMap k)) := by
  let eta : (schemeStack U).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    ofPresheafHom d.inv
  have etaeqv : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (eta.app a).toFunctor.IsEquivalence := by
    intro ⟨b⟩
    let e_b : (yoneda.obj U).obj b ≃ R.space.obj b := (d.symm.app b).toEquiv
    exact
      { faithful := ⟨by
          intro X Y f g _
          rcases f with ⟨f⟩; rcases g with ⟨g⟩; rfl⟩
        full := ⟨fun {x y} k => by
          obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
          have hpxy : px = py := e_b.injective (hom_eq R.space (T := b.unop) k)
          subst hpxy; exact ⟨𝟙 _, Subsingleton.elim _ _⟩⟩
        essSurj := ⟨fun y => by
          obtain ⟨⟨py⟩⟩ := y
          refine ⟨⟨⟨e_b.symm py⟩⟩, ⟨eqToIso ?_⟩⟩
          exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj b))))
            (e_b.apply_symm_apply py)⟩ }
  have : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (eta.app a).toFunctor.IsEquivalence := etaeqv
  let e₁ := eta.equivalenceOfIsEquivalence
  let e := e₁.trans R.bicategoricalEquivalence
  have hmap : CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1}
      (d.inv ≫ R.toBase) = schemeStackMap k := by
    rw [hk, ← HodgeAtoms.schemeStackMap_def]
  refine ⟨e, ⟨?_⟩⟩
  exact (Bicategory.associator eta R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) ≪≫
    Bicategory.whiskerLeftIso eta R.bicategoricalEquivalenceToBase ≪≫
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp d.inv R.toBase).symm ≪≫
    eqToIso hmap

/-- The structure morphism of the stack associated to a scheme over `S` is the induced stack
map of the structure morphism. -/
private theorem schemeOverStack_toBase_eq_schemeStackMap {S : Scheme.{u}} (G : Over S) :
    (schemeOverStack G).toBase = schemeStackMap G.hom := by
  change HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map G.hom).hom =
    HodgeAtoms.schemeStackMap G.hom
  rw [HodgeAtoms.schemeStackMap_def,
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom]

/-- A scheme pullback represents the product of two scheme stacks over `S`, with projection
compatibility. -/
private theorem spaceRep_schemeOverStack_pullback {S : Scheme.{u}} (G : Over S)
    {W : Scheme.{u}} (sW : W ⟶ S) :
    ∃ (R : SpaceRep (schemeOverStack G).toBase
        (schemeOverStack (Over.mk sW)).toBase)
      (d : R.space ≅ yoneda.obj (Limits.pullback G.hom sW)),
      d.inv ≫ R.toBase = yoneda.map (Limits.pullback.snd G.hom sW) := by
  have hG := schemeOverStack_toBase_eq_schemeStackMap G
  have hW : (schemeOverStack (Over.mk sW)).toBase = schemeStackMap sW :=
    schemeOverStack_toBase_eq_schemeStackMap (Over.mk sW)
  rw [hG, hW]
  obtain ⟨R, e, hpre⟩ := HodgeAtoms.Stack.spaceRep_schemePullback G.hom sW
  refine ⟨R, e.symm, ?_⟩
  rw [Iso.symm_inv]
  calc
    e.hom ≫ R.toBase = yoneda.map (yoneda.preimage (e.hom ≫ R.toBase)) :=
      (yoneda.map_preimage _).symm
    _ = yoneda.map (Limits.pullback.snd G.hom sW) := by rw [hpre]

/-- In any abelian category with a derived category, the homology of the degree-zero single
complex on a quasi-coherent module is quasi-coherent in every degree. -/
private theorem homology_single_unit_isQuasicoherent (X : StackInGroupoids.{u})
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent) :
    ∀ i : ℤ,
      SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
        ((DerivedCategory.homologyFunctor (DifferentialStackModules X) i).obj
          ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj M)) := by
  intro i
  by_cases hi : i = 0
  · subst hi
    refine (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso ?_ hM
    exact ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (DifferentialStackModules X) 0).app M).symm
  · have hz : IsZero
        ((DerivedCategory.homologyFunctor (DifferentialStackModules X) i).obj
          ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj M)) := by
      refine IsZero.of_iso
        (HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 M i hi)
        ((DerivedCategory.homologyFunctor (DifferentialStackModules X) i).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules X) 0).app M) ≪≫
          (DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) i).app _)
    exact isQuasicoherent_of_zero_object
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      ((DerivedCategory.homologyFunctor (DifferentialStackModules X) i).obj
        ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj M)) hz

/-- The derived tensor unit has quasi-coherent homology in every degree. -/
private theorem derivedTensorUnit_qcoh (X : StackInGroupoids.{u}) :
    ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor (DifferentialStackModules X) i).obj
        (𝟙_ (DerivedCategory (DifferentialStackModules X)))).IsQuasicoherent := by
  intro i
  have hsingle := homology_single_unit_isQuasicoherent X
    (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (structureSheafUnit_isQuasicoherent X) i
  refine (SheafOfModules.isQuasicoherent
    (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso ?_ hsingle
  exact ((DerivedCategory.homologyFunctor (DifferentialStackModules X) i).mapIso
    (etaleDerivedTensorUnitIso X)).symm

/-- The comparison of a derived base-change square, with its canonical composition
comparisons, is an isomorphism at a quasi-coherent complex. -/
private theorem dmAffineFlatBaseChange_comparison_isIso
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T)
    (hf : IsRepresentableWith (affineOverTest.{u}) f)
    (hg : IsFlatMorphismDMStacks g)
    (A : DerivedCategory (DifferentialStackModules X)) (hA : IsDmSmallQcoh hX A) :
    IsIso ((dmDerivedBaseChangeComparison f g hX hS hT
      (dmStackFibreProduct_isDeligneMumford f g hX hS hT)).app A) := by
  let P := twoFibreProductStack f g
  let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let q : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  let hP := dmStackFibreProduct_isDeligneMumford f g hX hS hT
  have hcanonical : dmDerivedBaseChangeComparisonOfCell (Y := P) f g p q
      (twoFibreProductComm.{u, u + 1} f g) hX hS hP hT
      (dmDerivedPullbackCompIso (Z := P) g q hS hT hP)
      (dmDerivedPullbackCompIso (Z := P) f p hS hX hP) =
      dmDerivedBaseChangeComparison f g hX hS hT hP := by
    obtain ⟨-, -, -, -, -, -, -, hcomp⟩ :=
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
    rw [dmDerivedBaseChangeComparison_eq, hcomp, hcomp]
  have h := dmAffineFlatBaseChange f g hX hS hT hf hg A hA
  simpa only [P, p, q, hP, hcanonical] using h

/-- The projection square for two adjunctions with a monoidal mate. -/
private theorem projectionSquareAux
    {𝒮 𝒳 𝒯 𝒲 𝒱 : Type*} [Category 𝒮] [Category 𝒳] [Category 𝒯] [Category 𝒲] [Category 𝒱]
    [MonoidalCategory 𝒮] [MonoidalCategory 𝒳] [MonoidalCategory 𝒯] [MonoidalCategory 𝒲]
    [MonoidalCategory 𝒱]
    (Lφ : 𝒮 ⥤ 𝒳) (Rφ : 𝒳 ⥤ 𝒮) (Lψ : 𝒮 ⥤ 𝒯) (Lπ : 𝒳 ⥤ 𝒲) (Lρ : 𝒯 ⥤ 𝒲) (Rρ : 𝒲 ⥤ 𝒯)
    (Li : 𝒲 ⥤ 𝒱) (Lν : 𝒯 ⥤ 𝒱) (Rν : 𝒱 ⥤ 𝒯)
    [Lφ.Monoidal] [Lψ.Monoidal] [Lπ.Monoidal] [Lρ.Monoidal] [Li.Monoidal] [Lν.Monoidal]
    (aρ : Lρ ⊣ Rρ) (aν : Lν ⊣ Rν)
    (θ : 𝟭 𝒯 ⋙ Lν ≅ Lρ ⋙ Li) [NatTrans.IsMonoidal θ.hom]
    (hβ : ∀ B, IsIso ((mateEquiv aρ aν θ.hom).app B))
    (A : 𝒳) (K : 𝒮) (γφ : Rφ.obj A ⊗ K ⟶ Rφ.obj (A ⊗ Lφ.obj K))
    (hγν : IsIso (aν.homEquiv (Rν.obj (Li.obj (Lπ.obj A)) ⊗ Lψ.obj K)
      (Li.obj (Lπ.obj A) ⊗ Lν.obj (Lψ.obj K))
      ((Functor.Monoidal.μIso Lν (Rν.obj (Li.obj (Lπ.obj A))) (Lψ.obj K)).inv ≫
        tensorHom (aν.counit.app (Li.obj (Lπ.obj A))) (𝟙 (Lν.obj (Lψ.obj K))))))
    (b : Lψ.obj (Rφ.obj A) ⟶ Rρ.obj (Lπ.obj A)) (hb : IsIso b)
    (b' : Lψ.obj (Rφ.obj (A ⊗ Lφ.obj K)) ⟶ Rρ.obj (Lπ.obj (A ⊗ Lφ.obj K))) (hb' : IsIso b')
    (t : Lπ.obj (A ⊗ Lφ.obj K) ⟶ Lπ.obj A ⊗ Lρ.obj (Lψ.obj K)) (ht : IsIso t)
    (hsq : Lψ.map γφ ≫ b' ≫ Rρ.map t =
      (Functor.Monoidal.μIso Lψ (Rφ.obj A) K).inv ≫ tensorHom b (𝟙 (Lψ.obj K)) ≫
        aρ.homEquiv (Rρ.obj (Lπ.obj A) ⊗ Lψ.obj K) (Lπ.obj A ⊗ Lρ.obj (Lψ.obj K))
          ((Functor.Monoidal.μIso Lρ (Rρ.obj (Lπ.obj A)) (Lψ.obj K)).inv ≫
            tensorHom (aρ.counit.app (Lπ.obj A)) (𝟙 (Lρ.obj (Lψ.obj K))))) :
    IsIso (Lψ.map γφ) := by
  have hmate := projectionMorphismMonoidalMateSquare Lρ Rρ (𝟭 𝒯) Li Lν Rν aρ aν θ
    (Lπ.obj A) (Lψ.obj K)
  simp only [Functor.id_obj, Functor.id_map] at hmate
  have hγρ : IsIso (aρ.homEquiv (Rρ.obj (Lπ.obj A) ⊗ Lψ.obj K)
      (Lπ.obj A ⊗ Lρ.obj (Lψ.obj K))
      ((Functor.Monoidal.μIso Lρ (Rρ.obj (Lπ.obj A)) (Lψ.obj K)).inv ≫
        tensorHom (aρ.counit.app (Lπ.obj A)) (𝟙 (Lρ.obj (Lψ.obj K))))) := by
    haveI := hβ (Lπ.obj A ⊗ Lρ.obj (Lψ.obj K))
    haveI := hβ (Lπ.obj A)
    haveI := hγν
    have hr : IsIso ((Functor.Monoidal.μIso (𝟭 𝒯) (Rρ.obj (Lπ.obj A)) (Lψ.obj K)).inv ≫
        tensorHom ((mateEquiv aρ aν θ.hom).app (Lπ.obj A)) (𝟙 (Lψ.obj K)) ≫
          aν.homEquiv (Rν.obj (Li.obj (Lπ.obj A)) ⊗ Lψ.obj K)
            (Li.obj (Lπ.obj A) ⊗ Lν.obj (Lψ.obj K))
            ((Functor.Monoidal.μIso Lν (Rν.obj (Li.obj (Lπ.obj A))) (Lψ.obj K)).inv ≫
              tensorHom (aν.counit.app (Li.obj (Lπ.obj A))) (𝟙 (Lν.obj (Lψ.obj K))))) := by
      refine IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ?_ hγν)
      exact (MonoidalCategory.tensorIso
        (asIso ((mateEquiv aρ aν θ.hom).app (Lπ.obj A)))
        (Iso.refl (Lψ.obj K))).isIso_hom
    haveI := (congrArg IsIso hmate).mpr hr
    exact IsIso.of_isIso_comp_right _
      ((mateEquiv aρ aν θ.hom).app (Lπ.obj A ⊗ Lρ.obj (Lψ.obj K)) ≫
        Rν.map ((Functor.Monoidal.μIso Li (Lπ.obj A) (Lρ.obj (Lψ.obj K))).inv ≫
          tensorHom (𝟙 (Li.obj (Lπ.obj A))) (θ.inv.app (Lψ.obj K))))
  haveI := hb
  haveI := hb'
  haveI := ht
  have hr : IsIso ((Functor.Monoidal.μIso Lψ (Rφ.obj A) K).inv ≫
      tensorHom b (𝟙 (Lψ.obj K)) ≫
      aρ.homEquiv (Rρ.obj (Lπ.obj A) ⊗ Lψ.obj K) (Lπ.obj A ⊗ Lρ.obj (Lψ.obj K))
        ((Functor.Monoidal.μIso Lρ (Rρ.obj (Lπ.obj A)) (Lψ.obj K)).inv ≫
          tensorHom (aρ.counit.app (Lπ.obj A)) (𝟙 (Lρ.obj (Lψ.obj K))))) := by
    refine IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ?_ hγρ)
    exact (MonoidalCategory.tensorIso (asIso b) (Iso.refl (Lψ.obj K))).isIso_hom
  haveI := (congrArg IsIso hsq).mpr hr
  exact IsIso.of_isIso_comp_right _ (b' ≫ Rρ.map t)

/-- The derived projection morphism at the tensor unit for the torsor `q`. -/
@[blueprint "torus_torsor_derived_projection_is_iso"]
theorem torusTorsor_derivedProjection_isIso {R : Type u} [CommRing R] (r : ℕ)
    {P Z : StackOver (Spec (CommRingCat.of R))} (q : StackOver.Hom P Z)
    (hP : IsDeligneMumford P.X) (hZ : IsDeligneMumford Z.X)
    (K : DerivedCategory (DifferentialStackModules Z.X)) (hK : IsDmSmallQcoh hZ K) :
    let S := Spec (CommRingCat.of R)
    let T := TauCeti.SplitTorus.groupScheme R (ULift (Fin r))
    let point := Over.mk (𝟙 S)
    let B := quotientStackOver T.X point
    ∀ (z : StackOver.Hom Z B) (e : StackOver.Hom (schemeOverStack point) B)
      (p : StackOver.Hom P (schemeOverStack point)),
      IsTwoCartesian q.left p.left z.left e.left →
      IsIso ((Sheaf.canonicalProjectionMorphism
        (structureSheafCommRing Z.X.toSchPseudofunctor)
        (structureSheafCommRing P.X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism q.left hZ hP)).1
          (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules P.X))) K) := by
  intro S T point B z e p hcart
  -- Step 1: a smooth surjective atlas of `Z` over which `q` is trivialized by a scheme torsor.
  obtain ⟨U, u, huEt, huSurj⟩ := hZ.exists_etale_atlas
  obtain ⟨M, _⟩ := torusTorsor_testSchemeModel_exists r q z e p hcart U u
  let W : Scheme.{u} := M.W.left
  let f : W ⟶ U := M.π.left
  let sW : W ⟶ S := M.W.hom
  letI : ModObj (M := T.X) M.W := M.act
  let v : (schemeStack W).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap f).vcomp u
  have huSmooth : IsRepresentableWith (HoldsViaSome @Smooth) u := by
    refine ⟨huEt.1, huEt.2.1, fun V t => ?_⟩
    obtain ⟨RV, hRV⟩ := huEt.2.2 V t
    refine ⟨RV, ?_⟩
    rw [holdsViaSome_iff_exists] at hRV ⊢
    obtain ⟨π, hπ⟩ := hRV
    exact ⟨π, by haveI := hπ; infer_instance⟩
  have hfSmooth : IsRepresentableWith (HoldsViaSome @Smooth) (HodgeAtoms.schemeStackMap f) :=
    schemeMap_isRepresentableWith f M.isSmooth
  have hfSurj : IsRepresentableWith (HoldsViaSome @Surjective) (HodgeAtoms.schemeStackMap f) :=
    schemeMap_isRepresentableWith f M.isTorsor.isSurjective
  have hvSmooth : IsRepresentableWith (HoldsViaSome @Smooth) v :=
    compositionRepresentableSmooth (HodgeAtoms.schemeStackMap f) u hfSmooth huSmooth
  have hvSurj : IsRepresentableWith (HoldsViaSome @Surjective) v :=
    compositionRepresentable_of_comp (P₁ := @Surjective) (P₂ := @Surjective)
      (P₃ := @Surjective)
      (fun {X Y Z} k l hk hl => by
        haveI := hk
        haveI := hl
        infer_instance)
      (HodgeAtoms.schemeStackMap f) u hfSurj huSurj
  have hvFlatRep : IsRepresentableWith (HoldsViaSome @Flat) v := by
    refine ⟨hvSmooth.1, hvSmooth.2.1, fun V t => ?_⟩
    obtain ⟨RV, hRV⟩ := hvSmooth.2.2 V t
    refine ⟨RV, ?_⟩
    rw [holdsViaSome_iff_exists] at hRV ⊢
    obtain ⟨π, hπ⟩ := hRV
    exact ⟨π, by haveI := hπ; infer_instance⟩
  let atlasZ : SmoothAtlas Z.X.toSchPseudofunctor :=
    { U := W, map := v, isSmooth := hvSmooth, isSurjective := hvSurj }
  have hW : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  obtain ⟨hfAff, _⟩ := torusTorsorAffineTestSchemes r q z e p hcart
  -- Step 2: quasi-coherence of the source and target of the canonical projection morphism.
  let A : DerivedCategory (DifferentialStackModules P.X) :=
    𝟙_ (DerivedCategory (DifferentialStackModules P.X))
  let φ := inducedEtaleRingedToposMorphism q.left hZ hP
  let Lq := ringedToposTotalLeftPullback (Ret Z.X) (Ret P.X) φ
  let Rq := unboundedTotalDirectImage φ
  have hAqc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor (DifferentialStackModules P.X) i).obj A).IsQuasicoherent :=
    derivedTensorUnit_qcoh P.X
  have hKqc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) i).obj K).IsQuasicoherent :=
    (isDmSmallQcoh_iff hZ K).mp hK
  have hLqKqc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor (DifferentialStackModules P.X) i).obj
        (Lq.obj K)).IsQuasicoherent :=
    stacksTag08F4DerivedPullbackQcoh q.left hZ hP K hKqc
  have hTensorQc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor (DifferentialStackModules P.X) i).obj
        (A ⊗ Lq.obj K)).IsQuasicoherent :=
    fun i => dmAtlasSchemeProjectionQcohTensor hP A (Lq.obj K) hAqc hLqKqc i
  have hAff := affineRepresentable_qcSeparated q.left hfAff
  have hAffScheme := affineRepresentable_scheme q.left hfAff
  have hRqAqc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) i).obj
        (Rq.obj A)).IsQuasicoherent :=
    fun i => dmDirectImage_homology_isQuasicoherent q.left hP hZ hAff hAffScheme A hAqc i
  have hRqTensorQc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) i).obj
        (Rq.obj (A ⊗ Lq.obj K))).IsQuasicoherent :=
    fun i => dmDirectImage_homology_isQuasicoherent q.left hP hZ hAff hAffScheme
      (A ⊗ Lq.obj K) hTensorQc i
  have hSrcQc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor (DifferentialStackModules Z.X) i).obj
        (Rq.obj A ⊗ K)).IsQuasicoherent :=
    fun i => dmAtlasSchemeProjectionQcohTensor hZ (Rq.obj A) K hRqAqc hKqc i
  let gamma : Rq.obj A ⊗ K ⟶ Rq.obj (A ⊗ Lq.obj K) :=
    (Sheaf.canonicalProjectionMorphism (Ret Z.X) (Ret P.X) φ).1 A K
  -- Step 3: reduce to the pullback along the atlas.
  have hOneQc : IsDmSmallQcoh hP A := (isDmSmallQcoh_iff hP A).mpr hAqc
  have hTensorQcDM : IsDmSmallQcoh hP (A ⊗ Lq.obj K) :=
    (isDmSmallQcoh_iff hP _).mpr hTensorQc
  -- Step 4: base change along `v`.
  let Q : StackInGroupoids.{u} := twoFibreProductStack q.left v
  let hQ : IsDeligneMumford Q := dmStackFibreProduct_isDeligneMumford q.left v hP hZ hW
  let Lv := ringedToposTotalLeftPullback (Ret Z.X) (Ret (schemeStack W))
    (inducedEtaleRingedToposMorphism v hZ hW)
  have hvFlat : IsFlatMorphismDMStacks v :=
    isFlatMorphismDMStacks_of_isRepresentableWith v hvFlatRep
  have hbA : IsIso ((dmDerivedBaseChangeComparison q.left v hP hZ hW hQ).app A) :=
    dmAffineFlatBaseChange_comparison_isIso q.left v hP hZ hW hfAff hvFlat A hOneQc
  have hbT : IsIso ((dmDerivedBaseChangeComparison q.left v hP hZ hW hQ).app (A ⊗ Lq.obj K)) :=
    dmAffineFlatBaseChange_comparison_isIso q.left v hP hZ hW hfAff hvFlat
      (A ⊗ Lq.obj K) hTensorQcDM
  -- Step 5: identify `Q` with the trivial split-torus bundle and conclude.
  let T' : Grp (Over S) := splitTorusOver S (ULift.{u} (Fin r))
  let YW : StackOver S := schemeOverStack (Over.mk sW)
  let Ptriv : StackOver S := groupSchemeActionProduct T'.X YW
  let hPtriv : IsDeligneMumford Ptriv.X :=
    groupSchemeActionProduct_isDeligneMumford T' YW hW
  let pr₂ : Ptriv.X.toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
    groupSchemeActionProjectionPseudofunctor T'.X YW
  let UT : Scheme.{u} := Limits.pullback T'.X.hom sW
  -- Space representation of `q` pulled back to `U`, then to `W`.
  obtain ⟨Rv, eRv, heRv⟩ := spaceRep_comp_schemeStackMap q.left u M.rep f
  have hbase : M.rep.toBase = M.spaceIso.hom ≫ yoneda.map f := by
    rw [← M.toBase_eq, ← Category.assoc, M.spaceIso.hom_inv_id, Category.id_comp]
  let d0 : Limits.pullback M.rep.toBase (yoneda.map f) ≅
      Limits.pullback (yoneda.map f) (yoneda.map f) :=
    asIso (Limits.pullback.map M.rep.toBase (yoneda.map f)
      (yoneda.map f) (yoneda.map f) M.spaceIso.hom (𝟙 (yoneda.obj W))
      (𝟙 (yoneda.obj U)) (by simpa using hbase) (by simp))
  have hd0_snd : d0.hom ≫ Limits.pullback.snd (yoneda.map f) (yoneda.map f) =
      Limits.pullback.snd M.rep.toBase (yoneda.map f) := by
    simp [d0]
  let dY : Rv.space ≅ yoneda.obj (Limits.pullback f f) :=
    eRv ≪≫ d0 ≪≫ (Limits.PreservesPullback.iso yoneda f f).symm
  have hkY : dY.inv ≫ Rv.toBase = yoneda.map (Limits.pullback.snd f f) := by
    rw [show dY.inv = (Limits.PreservesPullback.iso yoneda f f).hom ≫ d0.inv ≫ eRv.inv from rfl]
    rw [Category.assoc, Category.assoc, show eRv.inv ≫ Rv.toBase =
      Limits.pullback.snd M.rep.toBase (yoneda.map f) from ?_]
    · rw [← hd0_snd]
      simp only [Category.assoc, d0.inv_hom_id_assoc]
      exact Limits.PreservesPullback.iso_hom_snd yoneda f f
    · rw [← heRv, ← Category.assoc, eRv.inv_hom_id, Category.id_comp]
  -- Scheme isomorphism `UT = pullback T'.X.hom sW` to `pullback f f`.
  let eG : T'.X ≅ T.X :=
    (Grp.forget (Over S)).mapIso (splitTorusOverSpecIso R (ULift.{u} (Fin r)))
  let eT1 : Limits.pullback T'.X.hom sW ≅ Limits.pullback T.X.hom sW :=
    asIso (Limits.pullback.map T'.X.hom sW T.X.hom sW eG.hom.left (𝟙 W) (𝟙 S)
      (by simpa using (Over.w eG.hom).symm) (by simp))
  have heT1_snd : eT1.hom ≫ Limits.pullback.snd T.X.hom sW =
      Limits.pullback.snd T'.X.hom sW := by
    simp [eT1]
  let eTensor : (T.X ⊗ M.W).left ≅ Limits.pullback T.X.hom sW :=
    eqToIso (CategoryTheory.Over.tensorObj_left T.X M.W)
  have hIsoTors : IsIso (fppfTorsorMap M.π M.isTorsor.actOver) :=
    M.isTorsor.isTorsorIso
  let eFhom : Limits.pullback T.X.hom sW ⟶ Limits.pullback f f :=
    eTensor.inv ≫ fppfTorsorMap M.π M.isTorsor.actOver
  let eF : Limits.pullback T.X.hom sW ≅ Limits.pullback f f := asIso eFhom
  have heF_snd : eF.hom ≫ Limits.pullback.snd f f =
      Limits.pullback.snd T.X.hom sW := by
    have hfp := HodgeAtoms.Stack.fppfTorsorMap_snd M.π M.isTorsor.actOver
    have hsnd := CategoryTheory.Over.snd_left (R := T.X) (S := M.W)
    have hfp' : fppfTorsorMap M.π M.isTorsor.actOver ≫ Limits.pullback.snd f f =
        Limits.pullback.snd T.X.hom M.W.hom := hfp.trans hsnd
    change (eTensor.inv ≫ fppfTorsorMap M.π M.isTorsor.actOver) ≫
      Limits.pullback.snd f f = _
    rw [Category.assoc, hfp']
    simp [eTensor]
    change 𝟙 (Limits.pullback T.X.hom M.W.hom) ≫
      Limits.pullback.snd T.X.hom M.W.hom = Limits.pullback.snd T.X.hom M.W.hom
    rw [Category.id_comp]
  let eSch : UT ≅ Limits.pullback f f := eT1 ≪≫ eF
  have heSch_snd : eSch.hom ≫ Limits.pullback.snd f f =
      Limits.pullback.snd T'.X.hom sW := by
    rw [Iso.trans_hom, Category.assoc, heF_snd, heT1_snd]
  let dT : Rv.space ≅ yoneda.obj UT :=
    dY ≪≫ (yoneda.mapIso eSch).symm
  have hkT : dT.inv ≫ Rv.toBase = yoneda.map (Limits.pullback.snd T'.X.hom sW) := by
    rw [show dT.inv = (yoneda.mapIso eSch).hom ≫ dY.inv from rfl]
    rw [Category.assoc, hkY]
    simp only [Functor.mapIso_hom]
    rw [← Functor.map_comp, heSch_snd]
  obtain ⟨EQ, ⟨αQ⟩⟩ := spaceRep_schemeEquivalence_of Rv dT
    (Limits.pullback.snd T'.X.hom sW) hkT
  obtain ⟨RP, dP, hkP⟩ := spaceRep_schemeOverStack_pullback T'.X sW
  obtain ⟨EP, ⟨αP⟩⟩ := spaceRep_schemeEquivalence_of
    RP dP (Limits.pullback.snd T'.X.hom sW) hkP
  -- Compose the two equivalences.
  let E : Bicategory.Equivalence Ptriv.X.toSchPseudofunctor Q.toSchPseudofunctor :=
    EP.symm.trans EQ
  let sndQ : StackInGroupoids.Hom Q (schemeStack W) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left v
  have hEhom : E.hom = EP.inv.vcomp EQ.hom := by
    simp [E]
    rfl
  let α : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Ptriv.X.toSchPseudofunctor) (G := (schemeStack W).toSchPseudofunctor))
      (E.hom.vcomp sndQ) pr₂ :=
    eqToIso (by
      rw [hEhom, HodgeAtoms.Stack.strongTrans_vcomp_assoc EP.inv EQ.hom sndQ]
      rfl) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) EP.inv αQ ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) EP.inv αP.symm ≪≫
    (eqToIso (HodgeAtoms.Stack.strongTrans_vcomp_assoc EP.inv EP.hom pr₂)).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) EP.counit pr₂ ≪≫
    Pseudofunctor.StrongTrans.leftUnitor pr₂
  -- The pullback comparison `θ` from `L_{pr₂}` to `L_{snd} ⋙ L_{E.hom}`.
  let fstQ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left v
  let φQ := inducedEtaleRingedToposMorphism sndQ hW hQ
  let φFst := inducedEtaleRingedToposMorphism fstQ hP hQ
  let φE := inducedEtaleRingedToposMorphism E.hom hQ hPtriv
  let ψW := inducedEtaleRingedToposMorphism pr₂ hW hPtriv
  let Lsnd := dmStackDerivedPullback sndQ hW hQ
  let LE := dmStackDerivedPullback E.hom hQ hPtriv
  let Lpr := dmStackDerivedPullback pr₂ hW hPtriv
  let Lψ := Lv
  let Lπ := Sheaf.ringedToposTotalLeftPullback (Ret P.X) (Ret Q) φFst
  let Lρ := Lsnd
  let Li := LE
  let Lν := Lpr
  let Rν := unboundedTotalDirectImage ψW
  let aρ := (Sheaf.derivedPullbackDirectImageAdjunction (Ret (schemeStack W)) (Ret Q) φQ).derivedAdj
  let aν := (Sheaf.derivedPullbackDirectImageAdjunction (Ret (schemeStack W)) (Ret Ptriv.X)
    ψW).derivedAdj
  letI iLq : Lq.Braided := Sheaf.pullback_symmetric_monoidal (Ret Z.X) (Ret P.X) φ
  letI iLv : Lv.Braided := Sheaf.pullback_symmetric_monoidal (Ret Z.X)
    (Ret (schemeStack W)) (inducedEtaleRingedToposMorphism v hZ hW)
  letI iLsnd : Lsnd.Braided := Sheaf.pullback_symmetric_monoidal
    (Ret (schemeStack W)) (Ret Q) φQ
  letI iLE : LE.Braided := Sheaf.pullback_symmetric_monoidal (Ret Q) (Ret Ptriv.X) φE
  letI iLpr : Lpr.Braided := Sheaf.pullback_symmetric_monoidal
    (Ret (schemeStack W)) (Ret Ptriv.X) ψW
  letI iLπ : Lπ.Braided := Sheaf.pullback_symmetric_monoidal (Ret P.X) (Ret Q) φFst
  let tri := dmEtaleDerivedTriangleComparison sndQ E.hom pr₂ α hQ hW hPtriv
  let θ : 𝟭 (DerivedCategory (DifferentialStackModules (schemeStack W))) ⋙ Lpr ≅ Lsnd ⋙ LE :=
    (Functor.leftUnitor Lpr) ≪≫ tri.symm
  have htri_mono : NatTrans.IsMonoidal tri.hom :=
    dmEtaleDerivedTriangleComparison_isMonoidal sndQ E.hom pr₂ α hQ hW hPtriv
  haveI : NatTrans.IsMonoidal tri.hom := htri_mono
  haveI : NatTrans.IsMonoidal tri.inv := inferInstance
  have hθhom : θ.hom = (Functor.leftUnitor Lpr).hom ≫ tri.inv := rfl
  haveI hθmono : NatTrans.IsMonoidal θ.hom := by
    rw [hθhom]
    exact NatTrans.IsMonoidal.comp (Functor.leftUnitor Lpr).hom tri.inv
  let Rρ := unboundedTotalDirectImage φQ
  have hEquiv : LE.IsEquivalence :=
    dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence E hQ hPtriv
  have hβ : ∀ B : DerivedCategory (DifferentialStackModules Q),
      IsIso ((mateEquiv aρ aν θ.hom).app B) := by
    intro B
    exact mateEquivAppIsIsoOfIsEquivalence aρ aν θ.hom B
  -- Transport the known split-torus projection formula to the unit pulled back along `E`.
  have hKv : IsDmSmallQcoh hW (Lv.obj K) := by
    change IsDmSmallQcoh hW ((dmStackDerivedPullback v hZ hW).obj K)
    exact dmDerivedPullbackPreservesSmallQcoh v hW hZ K hK
  have hsplit := splitTorusDerivedProjectionIsIso r YW hW (Lψ.obj K) hKv
  haveI hsplitI : IsIso ((Sheaf.canonicalProjectionMorphism (Ret (schemeStack W)) (Ret Ptriv.X) ψW).1
      (𝟙_ (DerivedCategory (DifferentialStackModules Ptriv.X))) (Lψ.obj K)) := hsplit
  let eUnit : LE.obj (Lπ.obj A) ≅ 𝟙_ (DerivedCategory (DifferentialStackModules Ptriv.X)) := by
    let e1 : 𝟙_ (DerivedCategory (DifferentialStackModules Q)) ≅ Lπ.obj A :=
      Functor.Monoidal.εIso Lπ
    let e2 : 𝟙_ (DerivedCategory (DifferentialStackModules Ptriv.X)) ≅ LE.obj (Lπ.obj A) :=
      (Functor.Monoidal.εIso LE) ≪≫ LE.mapIso e1
    exact e2.symm
  have hγν : IsIso (aν.homEquiv (Rν.obj (LE.obj (Lπ.obj A)) ⊗ Lψ.obj K)
      (LE.obj (Lπ.obj A) ⊗ Lν.obj (Lψ.obj K))
      ((Functor.Monoidal.μIso Lν (Rν.obj (LE.obj (Lπ.obj A))) (Lψ.obj K)).inv ≫
        tensorHom (aν.counit.app (LE.obj (Lπ.obj A))) (𝟙 (Lν.obj (Lψ.obj K))))) := by
    have hnat := (Sheaf.canonicalProjectionMorphism (Ret (schemeStack W)) (Ret Ptriv.X) ψW).2.2.1
      eUnit.hom (Lψ.obj K)
    haveI : IsIso (tensorHom eUnit.hom (𝟙 (Lν.obj (Lψ.obj K)))) :=
      (MonoidalCategory.tensorIso eUnit (Iso.refl (Lν.obj (Lψ.obj K)))).isIso_hom
    haveI : IsIso (Rν.map (tensorHom eUnit.hom (𝟙 (Lν.obj (Lψ.obj K))))) :=
      Functor.map_isIso Rν _
    haveI : IsIso (Rν.map eUnit.hom) := Functor.map_isIso Rν eUnit.hom
    haveI : IsIso (tensorHom (Rν.map eUnit.hom) (𝟙 (Lψ.obj K))) :=
      (MonoidalCategory.tensorIso (asIso (Rν.map eUnit.hom))
        (Iso.refl (Lψ.obj K))).isIso_hom
    haveI hRHS : IsIso (tensorHom (Rν.map eUnit.hom) (𝟙 (Lψ.obj K)) ≫
        (Sheaf.canonicalProjectionMorphism (Ret (schemeStack W)) (Ret Ptriv.X) ψW).1
          (𝟙_ (DerivedCategory (DifferentialStackModules Ptriv.X))) (Lψ.obj K)) := by
      infer_instance
    have hγunit : IsIso ((Sheaf.canonicalProjectionMorphism (Ret (schemeStack W)) (Ret Ptriv.X) ψW).1
        (LE.obj (Lπ.obj A)) (Lψ.obj K)) :=
      IsIso.of_isIso_fac_right hnat
    change IsIso ((Sheaf.canonicalProjectionMorphism (Ret (schemeStack W)) (Ret Ptriv.X) ψW).1
      (LE.obj (Lπ.obj A)) (Lψ.obj K))
    exact hγunit
  have hsq := dmProjectionMorphismBaseChangeSquare q.left v hP hZ hW hQ A K
  dsimp only at hsq
  have hγρform := (Sheaf.canonicalProjectionMorphism (Ret (schemeStack W)) (Ret Q) φQ).2.1
  rw [hγρform] at hsq
  have hγνform := (Sheaf.canonicalProjectionMorphism (Ret (schemeStack W)) (Ret Ptriv.X) ψW).2.1
  have hγν' : IsIso (aν.homEquiv (Rν.obj (LE.obj (Lπ.obj A)) ⊗ Lψ.obj K)
      (LE.obj (Lπ.obj A) ⊗ Lν.obj (Lψ.obj K))
      ((Functor.Monoidal.μIso Lν (Rν.obj (LE.obj (Lπ.obj A))) (Lψ.obj K)).inv ≫
        tensorHom (aν.counit.app (LE.obj (Lπ.obj A))) (𝟙 (Lν.obj (Lψ.obj K))))) := by
    exact hγν
  have hLvγ : IsIso (Lv.map gamma) := by
    exact projectionSquareAux Lq Rq Lψ Lπ Lρ Rρ Li Lν Rν
      aρ aν θ hβ A K gamma hγν' _ hbA _ hbT _ inferInstance hsq
  have hγ : IsIso gamma := by
    refine dmSmoothAtlasDerivedPullbackConservative hZ atlasZ hSrcQc hRqTensorQc gamma ?_
    exact hLvγ
  exact hγ

end HodgeAtoms
