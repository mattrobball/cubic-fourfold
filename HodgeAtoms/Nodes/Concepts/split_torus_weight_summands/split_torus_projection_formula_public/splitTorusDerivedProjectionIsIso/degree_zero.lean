module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso.higher_vanishing
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.derived_unit_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusModuleProjectionCanonicalIsIso.chart_monomial_sums
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.coproduct_on_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.single_zero_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
import TauCeti.Algebra.Homology.DerivedCategory.Coproduct
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

/-!
# The projection formula along the split torus for a quasi-coherent module in degree zero
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u w

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- Conjugating an endomorphism by an isomorphism from the tensor unit does not depend on the
isomorphism, since endomorphisms of the tensor unit commute. -/
theorem unit_conj_eq {C : Type*} [Category* C] [MonoidalCategory C] {X : C} (u v : 𝟙_ C ≅ X)
    (t : X ⟶ X) : u.hom ≫ t ≫ u.inv = v.hom ≫ t ≫ v.inv := by
  have h : ∀ a b : 𝟙_ C ⟶ 𝟙_ C, a ≫ b = b ≫ a := fun a b => by
    have ha : (λ_ (𝟙_ C)).inv ≫ (a ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = a := by
      rw [unitors_equal, unitors_inv_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]
    have := unit_action_naturality a b
    rwa [ha] at this
  have h1 : u.hom ≫ t ≫ u.inv =
      (u.hom ≫ v.inv) ≫ (v.hom ≫ t ≫ v.inv) ≫ (v.hom ≫ u.inv) := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [h1, ← Category.assoc, h (u.hom ≫ v.inv), Category.assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Derived tensor product with a fixed object on the right preserves colimits. -/
theorem preservesColimitsOfSize_derived_tensorRight
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (X : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) (I : Type*) :
    PreservesColimitsOfShape (Discrete I) (tensorRight X) := by
  obtain ⟨h⟩ := derivedSheafMonoidalClosed R
  let := h
  have : (tensorLeft X).IsLeftAdjoint := (ihom.adjunction X).isLeftAdjoint
  exact preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

section

attribute [local irreducible] CategoryTheory.Sheaf.moduleDirectImage
  CategoryTheory.Sheaf.modulePullback inducedEtaleRingedToposMorphism

/-- Let `φ` be a morphism of small étale ringed topoi of stacks with exact module pullback, and `M`
a module on the target. Suppose the derived direct image of the unit is a coproduct `G` of copies of
the unit along the transposes of endomorphisms `s i` of the structure sheaf, that the derived direct
image of the pullback `N` of `M` has no cohomology in positive degrees, and that the transposes of
the actions of the `s i` on `N` exhibit the direct image of `N` as a coproduct of copies of `M`.
Then the derived projection morphism at the unit and `M` is an isomorphism. -/
private theorem isIso_projection_single_zero_of_unit_data {X Z : StackInGroupoids.{u}}
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Z.toSchPseudofunctor))
    [PreservesFiniteLimits (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ)]
    [PreservesFiniteColimits (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ)]
    (M : DifferentialStackModules X) {I : Type (u + 1)} (G : DifferentialStackModules X)
    (κ : I → (SheafOfModules.unit
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⟶ G))
    (hG : IsColimit (Cofan.mk G κ))
    (s : I → (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))))
    (e : (unboundedTotalDirectImage φ).obj
        (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Z))) ≅
      (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj G)
    (he : ∀ i,
      letI : (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Z.toSchPseudofunctor) φ).Braided :=
        Sheaf.pullback_symmetric_monoidal (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Z.toSchPseudofunctor) φ
      (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).map (κ i) ≫ e.inv =
        (etaleDerivedTensorUnitIso X).inv ≫
          (Sheaf.derivedPullbackDirectImageAdjunction (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing Z.toSchPseudofunctor) φ).derivedAdj.homEquiv _ _
            ((Functor.Monoidal.εIso (Sheaf.ringedToposTotalLeftPullback
                (structureSheafCommRing X.toSchPseudofunctor)
                (structureSheafCommRing Z.toSchPseudofunctor) φ)).inv ≫
              (etaleDerivedTensorUnitIso Z).hom ≫
              (DerivedCategory.singleFunctor (DifferentialStackModules Z) 0).map (s i) ≫
              (etaleDerivedTensorUnitIso Z).inv))
    (hv : ∀ q : ℤ, 0 < q → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor (DifferentialStackModules X)
        (ComplexShape.up ℤ) q).obj ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (DifferentialStackModules Z) 0).obj
            ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ).obj M)))))
    (hm : IsIso (Sigma.desc fun i : I =>
      (Sheaf.modulePullbackDirectImageAdjunction (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ).homEquiv M
        ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ).obj M)
        ((λ_ ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ).obj M)).inv ≫
          (s i ▷ (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ).obj M) ≫
          (λ_ ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ).obj M)).hom))) :
    IsIso ((Sheaf.canonicalProjectionMorphism (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Z.toSchPseudofunctor) φ).1
      (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Z)))
      ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj M)) := by
  let RM := structureSheafCommRing X.toSchPseudofunctor
  let RU := structureSheafCommRing Z.toSchPseudofunctor
  let Ld := Sheaf.ringedToposTotalLeftPullback RM RU φ
  let : Ld.Braided := Sheaf.pullback_symmetric_monoidal RM RU φ
  let da := (Sheaf.derivedPullbackDirectImageAdjunction RM RU φ).derivedAdj
  let N := (Sheaf.modulePullback RM RU φ).obj M
  let ord := Sheaf.modulePullbackDirectImageAdjunction RM RU φ
  obtain ⟨e₁, he₁⟩ := Sheaf.exists_directImage_single_iso φ N hv
  have hc : IsIso (ringedToposSinglePullbackComparison φ 0 M) :=
    isIso_singlePullbackComparison_of_exact φ M
  let t : I → (N ⟶ N) := fun i => (λ_ N).inv ≫ (s i ▷ N) ≫ (λ_ N).hom
  have hNcolim : IsColimit (Cofan.mk ((Sheaf.moduleDirectImage φ).obj N)
      fun i : I => ord.homEquiv M N (t i)) :=
    Cofan.isColimitOfIsIsoSigmaDesc _ (hc := hm)
  have hsA : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.singleFunctor (DifferentialStackModules X) 0) :=
    preservesColimitsOfShape_of_natIso
      (DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules X) 0).symm
  have := preservesColimitsOfSize_derived_tensorRight RM
    ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj M) I
  have hact : ∀ i, (λ_ ((DerivedCategory.singleFunctor (DifferentialStackModules Z) 0).obj N)).inv ≫
      (((Functor.Monoidal.εIso Ld).hom ≫ (Functor.Monoidal.εIso Ld).inv ≫
          (etaleDerivedTensorUnitIso Z).hom ≫
          (DerivedCategory.singleFunctor (DifferentialStackModules Z) 0).map (s i) ≫
          (etaleDerivedTensorUnitIso Z).inv) ▷
        (DerivedCategory.singleFunctor (DifferentialStackModules Z) 0).obj N) ≫
      (λ_ ((DerivedCategory.singleFunctor (DifferentialStackModules Z) 0).obj N)).hom =
      (DerivedCategory.singleFunctor (DifferentialStackModules Z) 0).map (t i) := fun i => by
    rw [Iso.hom_inv_id_assoc, unit_conj_eq (etaleDerivedTensorUnitIso Z)
      ((DerivedCategory.quotientCompQhIso (DifferentialStackModules Z)).app
        (HomologicalComplex.tensorUnit (DifferentialStackModules Z) (ComplexShape.up ℤ)))]
    exact derivedUnit_action_single RU (s i) N
  have h := isIso_unit_projection_single
    (DerivedCategory.singleFunctor (DifferentialStackModules X) 0)
    (DerivedCategory.singleFunctor (DifferentialStackModules Z) 0) Ld da
    (etaleDerivedTensorUnitIso X) e κ hG _ he
    (H := M) (N := N) (ringedToposSinglePullbackComparison φ 0 M) e₁
    (fun k => ord.homEquiv M N k) (he₁ M) t hact hNcolim
  rw [(Sheaf.canonicalProjectionMorphism RM RU φ).2.1]
  exact h

end

/-- For a quasi-coherent module `H` on `Y`, the maps adjoint to multiplication by the Laurent
monomials exhibit the direct image of the pullback of `H` as a coproduct of copies of `H`. -/
private theorem isIso_sigmaDesc_monomials {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)
    {L : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor))}
    (a : L ⊣ Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism
      (groupSchemeActionProjectionPseudofunctor
        (splitTorusOver S (ULift.{u} (Fin r))).X Y) hY hP))
    (H : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)))
    (hH : H.IsQuasicoherent) :
    IsIso (Sigma.desc fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
      a.homEquiv H (L.obj H)
        ((λ_ (L.obj H)).inv ≫ (splitTorusMonomialMultiplication Y i.down ▷ L.obj H) ≫
          (λ_ (L.obj H)).hom)) :=
  isIso_sigmaDesc_of_sections _ _ _ (affineEtale_coversByProperty Y.X.toSchPseudofunctor)
    (splitTorus_chart_monomial_sum_bijective r Y hY hP a H hH)

/-- The degree-zero case along the split torus, for the ringed topos morphism written out and given
the description of the derived direct image of the unit. -/
private theorem splitTorus_isIso_single_zero_aux {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor))
    (hφ : φ = inducedEtaleRingedToposMorphism (groupSchemeActionProjectionPseudofunctor
      (splitTorusOver S (ULift.{u} (Fin r))).X Y) hY hP)
    (hunit :
      letI : (Sheaf.ringedToposTotalLeftPullback _ _ φ).Braided :=
        Sheaf.pullback_symmetric_monoidal _ _ φ
      ∃ e : (unboundedTotalDirectImage φ).obj
          (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules (groupSchemeActionProduct
            (splitTorusOver S (ULift.{u} (Fin r))).X Y).X))) ≅
        (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).obj
          (groupAlgebraSheaf Y.X r),
        ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
          (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).map
              (groupAlgebraCoordIncl Y.X r χ) ≫ e.inv =
          (etaleDerivedTensorUnitIso Y.X).inv ≫
            (Sheaf.derivedPullbackDirectImageAdjunction _ _ φ).derivedAdj.homEquiv _ _
              ((Functor.Monoidal.εIso (Sheaf.ringedToposTotalLeftPullback _ _ φ)).inv ≫
                (etaleDerivedTensorUnitIso _).hom ≫
                (DerivedCategory.singleFunctor (DifferentialStackModules _) 0).map
                  (splitTorusMonomialMultiplication Y χ) ≫
                (etaleDerivedTensorUnitIso _).inv))
    (M : DifferentialStackModules Y.X) (hM : M.IsQuasicoherent) :
    IsIso ((Sheaf.canonicalProjectionMorphism _ _ φ).1
      (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)))
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).obj M)) := by
  obtain ⟨e, he⟩ := hunit
  have hex : PreservesFiniteLimits (Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (groupSchemeActionProduct
          (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor) φ) ∧
      PreservesFiniteColimits (Sheaf.modulePullback (structureSheafCommRing Y.X.toSchPseudofunctor)
        (structureSheafCommRing (groupSchemeActionProduct
          (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor) φ) := by
    subst hφ
    exact splitTorus_projection_pullback_exact r Y hY hP
  have := hex.1
  have := hex.2
  have hG : IsColimit (Cofan.mk (groupAlgebraSheaf Y.X r)
      fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        groupAlgebraCoordIncl Y.X r i.down) := by
    have h : (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        groupAlgebraCoordIncl Y.X r i.down) = fun i => Sigma.ι
          (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
            SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)))
          i := by
      funext i
      exact groupAlgebraCoordIncl_def Y.X r i.down
    rw [h]
    exact coproductIsCoproduct _
  refine isIso_projection_single_zero_of_unit_data φ M (groupAlgebraSheaf Y.X r) _ hG
    (fun i => splitTorusMonomialMultiplication Y i.down) e (fun i => he i.down) ?_ ?_
  · subst hφ
    exact splitTorus_directImage_homology_isZero r Y hY hP _
      (modulePullback_isQuasicoherent _ hY hP M hM)
  · subst hφ
    exact isIso_sigmaDesc_monomials r Y hY hP _ M hM

/-- Let `T` be the split torus of rank `r` over `S`, `Y` a Deligne–Mumford stack over `S` and
`p : T ×_S Y ⟶ Y` the projection. The canonical derived projection morphism of `p` at the tensor
unit is an isomorphism at every quasi-coherent module placed in degree zero. -/
theorem splitTorusDerivedProjection_isIso_single_zero {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let RM := structureSheafCommRing Y.X.toSchPseudofunctor
    let RU := structureSheafCommRing P.toSchPseudofunctor
    ∀ (M : DifferentialStackModules Y.X), M.IsQuasicoherent →
      IsIso ((Sheaf.canonicalProjectionMorphism RM RU φ).1
        (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules P)))
        ((DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).obj M)) :=
  splitTorus_isIso_single_zero_aux r Y hY
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Y hY) _ rfl
    (splitTorusDerivedDirectImageUnitIso r Y hY)

end HodgeAtoms
