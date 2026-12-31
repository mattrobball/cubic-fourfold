module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso.degree_zero_topos
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso.higher_vanishing
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusModuleProjectionCanonicalIsIso.chart_monomial_sums
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.coproduct_on_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.single_zero_transpose

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- In a monoidal category, multiplication by an endomorphism `s` of the unit on `N` corresponds to
`s` under every map from `N` to the unit. -/
private theorem unit_action_comp {C : Type*} [Category* C] [MonoidalCategory C] {N : C}
    (s : 𝟙_ C ⟶ 𝟙_ C) (a : N ⟶ 𝟙_ C) :
    ((λ_ N).inv ≫ (s ▷ N) ≫ (λ_ N).hom) ≫ a = a ≫ s := by
  have h : (s ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ s := by
    rw [unitors_equal, rightUnitor_naturality]
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc, h,
    leftUnitor_naturality_assoc, Iso.inv_hom_id_assoc]

/-- The endomorphism of a module `N` on the small étale site of `P` given by an endomorphism `s` of the
structure sheaf. -/
private def unitAction {P : StackInGroupoids.{u}}
    (s : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))) :
    N ⟶ N :=
  (λ_ N).inv ≫ (s ▷ N) ≫ (λ_ N).hom

/-- The action of an endomorphism `s` of the structure sheaf corresponds to `s` under every map to the
structure sheaf. -/
private theorem unitAction_comp {P : StackInGroupoids.{u}}
    (s : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))
    (a : N ⟶ SheafOfModules.unit _) : unitAction s N ≫ a = a ≫ s :=
  unit_action_comp s a

/-- Let `φ` be a morphism between the small étale ringed topoi of two stacks `P` and `X`, such that the
pullback `N` of the structure sheaf of `X` has no higher direct images, and let `G` be a module on `X`
with an isomorphism to the direct image of `N` under which maps `c i : 𝒪_X ⟶ G` are the transposes of
the actions on `N` of endomorphisms `s i` of the structure sheaf of `P`. Then the derived direct image of
the derived unit is `G` in degree zero, and `c i` is the derived transpose of `s i`. -/
private theorem exists_unit_iso_of_action {X P : StackInGroupoids.{u}}
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing P.toSchPseudofunctor))
    (G : DifferentialStackModules X) {I : Type*}
    (c : I → (SheafOfModules.unit
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⟶ G))
    (s : I → (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))))
    (hv : ∀ q : ℤ, 0 < q → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor (DifferentialStackModules X)
        (ComplexShape.up ℤ) q).obj ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj
            ((Sheaf.modulePullback _ _ φ).obj (SheafOfModules.unit _))))))
    (m : G ≅ (Sheaf.moduleDirectImage φ).obj
      ((Sheaf.modulePullback _ _ φ).obj (SheafOfModules.unit _)))
    (hm : ∀ i, c i ≫ m.hom = (Sheaf.modulePullbackDirectImageAdjunction _ _ φ).homEquiv _ _
      (unitAction (s i) ((Sheaf.modulePullback _ _ φ).obj (SheafOfModules.unit _)))) :
    letI : (Sheaf.ringedToposTotalLeftPullback _ _ φ).Braided :=
      Sheaf.pullback_symmetric_monoidal _ _ φ
    ∃ e : (unboundedTotalDirectImage φ).obj
        (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules P))) ≅
      (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj G,
      ∀ i, (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).map (c i) ≫ e.inv =
        (etaleDerivedTensorUnitIso X).inv ≫
          (Sheaf.derivedPullbackDirectImageAdjunction _ _ φ).derivedAdj.homEquiv _ _
            ((Functor.Monoidal.εIso (Sheaf.ringedToposTotalLeftPullback _ _ φ)).inv ≫
              (etaleDerivedTensorUnitIso P).hom ≫
              (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).map (s i) ≫
              (etaleDerivedTensorUnitIso P).inv) := by
  let _ : (Sheaf.ringedToposTotalLeftPullback _ _ φ).Braided :=
    Sheaf.pullback_symmetric_monoidal _ _ φ
  exact exists_derivedDirectImage_unit_iso φ (SheafOfModules.unit _) G (SheafOfModules.unit _) hv
    (structureSheafUnit_singleComparison_isIso φ) (etaleDerivedTensorUnitIso X)
    (etaleDerivedTensorUnitIso P)
    (Functor.Monoidal.εIso (Sheaf.ringedToposTotalLeftPullback _ _ φ)) c
    (fun i => unitAction (s i) _) s (fun a i => unitAction_comp (s i) _ a) m hm

/-- For a quasi-coherent module `H` on `Y`, the maps adjoint to multiplication by the Laurent
monomials exhibit the direct image of the pullback of `H` as a coproduct of copies of `H`. -/
private theorem isIso_sigmaDesc_unitAction {S : Scheme.{u}} (r : ℕ)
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
        (unitAction (splitTorusMonomialMultiplication Y i.down) (L.obj H))) :=
  isIso_sigmaDesc_of_sections _ _ _ (affineEtale_coversByProperty Y.X.toSchPseudofunctor)
    (splitTorus_chart_monomial_sum_bijective r Y hY hP a H hH)

/-- If maps from the structure sheaf to `N`, indexed by the characters, exhibit `N` as a coproduct of
copies of the structure sheaf, then `𝒪_X[ℤ^r]` is isomorphic to `N`, the coordinate inclusions
corresponding to the given maps. -/
private theorem exists_groupAlgebra_iso_of_components (X : StackInGroupoids.{u}) (r : ℕ)
    {N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    {n : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⟶ N)}
    (hn : IsIso (Sigma.desc n)) :
    ∃ m : groupAlgebraSheaf X r ≅ N, ∀ χ, groupAlgebraCoordIncl X r χ ≫ m.hom = n ⟨χ⟩ := by
  refine ⟨@asIso _ _ _ _ _ hn, fun χ => ?_⟩
  rw [groupAlgebraCoordIncl_def]
  exact Sigma.ι_comp_desc _ _

/-- The unit isomorphism for the split torus projection, for the ringed topos morphism written out. -/
private theorem splitTorus_unit_iso_aux {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)
    (φ : Sheaf.RingedToposMorphism (structureSheafCommRing Y.X.toSchPseudofunctor)
      (structureSheafCommRing (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor))
    (hφ : φ = inducedEtaleRingedToposMorphism (groupSchemeActionProjectionPseudofunctor
      (splitTorusOver S (ULift.{u} (Fin r))).X Y) hY hP) :
    letI : (Sheaf.ringedToposTotalLeftPullback _ _ φ).Braided :=
      Sheaf.pullback_symmetric_monoidal _ _ φ
    ∃ e : (unboundedTotalDirectImage φ).obj
        (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules (groupSchemeActionProduct
          (splitTorusOver S (ULift.{u} (Fin r))).X Y).X))) ≅
      (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).obj (groupAlgebraSheaf Y.X r),
      ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
        (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).map
            (groupAlgebraCoordIncl Y.X r χ) ≫ e.inv =
        (etaleDerivedTensorUnitIso Y.X).inv ≫
          (Sheaf.derivedPullbackDirectImageAdjunction _ _ φ).derivedAdj.homEquiv _ _
            ((Functor.Monoidal.εIso (Sheaf.ringedToposTotalLeftPullback _ _ φ)).inv ≫
              (etaleDerivedTensorUnitIso _).hom ≫
              (DerivedCategory.singleFunctor (DifferentialStackModules _) 0).map
                (splitTorusMonomialMultiplication Y χ) ≫
              (etaleDerivedTensorUnitIso _).inv) := by
  have hO := structureSheafUnit_isQuasicoherent Y.X
  have h1 : IsIso (Sigma.desc fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
      (Sheaf.modulePullbackDirectImageAdjunction _ _ φ).homEquiv (SheafOfModules.unit _) _
        (unitAction (splitTorusMonomialMultiplication Y i.down)
          ((Sheaf.modulePullback _ _ φ).obj (SheafOfModules.unit _)))) := by
    subst hφ
    exact isIso_sigmaDesc_unitAction r Y hY hP _ _ hO
  have h2 : ∀ q : ℤ, 0 < q → IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor (DifferentialStackModules Y.X)
        (ComplexShape.up ℤ) q).obj ((unboundedTotalDirectImage φ).obj
          ((DerivedCategory.singleFunctor (DifferentialStackModules _) 0).obj
            ((Sheaf.modulePullback _ _ φ).obj (SheafOfModules.unit _))))) := by
    subst hφ
    exact splitTorus_directImage_homology_isZero r Y hY hP _
      (modulePullback_isQuasicoherent _ hY hP _ hO)
  obtain ⟨m, hm⟩ := exists_groupAlgebra_iso_of_components Y.X r h1
  exact exists_unit_iso_of_action φ (groupAlgebraSheaf Y.X r)
    (fun χ => groupAlgebraCoordIncl Y.X r χ) (fun χ => splitTorusMonomialMultiplication Y χ) h2 m hm

/-- There is an isomorphism, on the small étale site, from the derived direct image
of the derived tensor unit along the split torus projection
`p : 𝔾_{m,S}^r ×_S Y ⟶ Y` to `𝒪_Y[ℤ^r]` in degree zero, such that for every character
`χ` of the split torus, the degree-zero `χ`-coordinate inclusion followed by its inverse
equals the adjoint (for the derived pullback/direct-image adjunction of the induced small
étale ringed-topos morphism) of the composite given by the monoidal unit comparison of the
derived pullback, the degree-zero unit identification on the product, degree-zero
multiplication by the Laurent monomial `χ`, and the inverse unit identification on the
product, precomposed with the inverse degree-zero unit identification on `Y`. -/
@[blueprint "split_torus_derived_direct_image_unit_iso"]
theorem splitTorusDerivedDirectImageUnitIso {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let Ld := Sheaf.ringedToposTotalLeftPullback RX RP φ
    letI : Ld.Braided := Sheaf.pullback_symmetric_monoidal RX RP φ
    let da := (Sheaf.derivedPullbackDirectImageAdjunction RX RP φ).derivedAdj
    ∃ e : (unboundedTotalDirectImage φ).obj
        (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules P))) ≅
        (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).obj
          (groupAlgebraSheaf Y.X r),
      ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
        let uP := HodgeAtoms.Stack.etaleDerivedTensorUnitIso P
        let uX := HodgeAtoms.Stack.etaleDerivedTensorUnitIso Y.X
        let t := (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).map
          (splitTorusMonomialMultiplication Y χ)
        let d := (Functor.Monoidal.εIso Ld).inv ≫ uP.hom ≫ t ≫ uP.inv
        (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).map
              (groupAlgebraCoordIncl Y.X r χ) ≫ e.inv =
          uX.inv ≫ da.homEquiv _ _ d :=
  splitTorus_unit_iso_aux r Y hY
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Y hY) _ rfl

end HodgeAtoms
