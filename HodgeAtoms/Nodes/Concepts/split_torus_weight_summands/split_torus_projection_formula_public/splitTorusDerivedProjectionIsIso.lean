module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.direct_image_upper_bound
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.iso_of_single_degrees
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.single_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism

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

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- The derived projection formula along the split torus, for the ringed topos morphism written out
and given the description of the derived direct image of the unit. -/
private theorem splitTorus_isIso_projection_aux {S : Scheme.{u}} (r : ℕ)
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
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Y.X))
    (hKq : ∀ j : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))
      ((DerivedCategory.homologyFunctor (DifferentialStackModules Y.X) j).obj K)) :
    IsIso ((Sheaf.canonicalProjectionMorphism _ _ φ).1
      (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules (groupSchemeActionProduct
            (splitTorusOver S (ULift.{u} (Fin r))).X Y).X))) K) := by
  obtain ⟨e, -⟩ := hunit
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
  refine isIso_canonicalProjection_of_single_degrees φ (groupAlgebraSheaf Y.X r) _ hG e ?_ ?_ ?_ K hKq
  · intro M hM
    subst hφ
    exact modulePullback_isQuasicoherent _ hY hP M hM
  · intro E n hq hE
    subst hφ
    exact splitTorus_directImage_isLE r Y hY hP E n hq hE
  · intro M hM n
    subst hφ
    exact splitTorusDerivedProjection_isIso_single r Y hY M hM n

/-- Let `Y` be a Deligne–Mumford stack over any scheme `S`, i.e. `IsDeligneMumford Y.X`
(the provider `def.stack_layer.deligne_mumford_stack`). For every quasi-coherent complex
`K` on `Y`, the canonical derived projection morphism for the split torus projection
`p : 𝔾_{m,S}^r ×_S Y ⟶ Y` at the tensor unit is an isomorphism. -/
@[blueprint "split_torus_derived_projection_is_iso"]
theorem splitTorusDerivedProjectionIsIso {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let RM := structureSheafCommRing Y.X.toSchPseudofunctor
    let RU := structureSheafCommRing P.toSchPseudofunctor
    ∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules Y.X)),
      IsDmSmallQcoh hY K →
      IsIso ((Sheaf.canonicalProjectionMorphism RM RU φ).1
        (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules P))) K) :=
  fun K hK => by
    have hP := groupSchemeActionProduct_isDeligneMumford
      (splitTorusOver S (ULift.{u} (Fin r))) Y hY
    exact splitTorus_isIso_projection_aux r Y hY hP _ rfl
      (splitTorusDerivedDirectImageUnitIso r Y hY) K ((isDmSmallQcoh_iff hY K).1 hK)

end HodgeAtoms
