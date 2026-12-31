module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_scalar
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_coproduct
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.exact_comparison.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derived_monomial_coefficient
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.conjugation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_coefficient
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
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

open scoped Classical in
unseal dmModulePullback in
/-- A comparison square carries each degreewise coefficient to the corresponding derived
coefficient, for any morphism with exact pullback whose projection formula matches a family of
functions. -/
theorem ProjectionFormulaMatches.cochain_transfer {U M : StackInGroupoids.{u}} {r : ℕ}
    {p : StackInGroupoids.Hom U M} {hM : IsDeligneMumford M} {hU : IsDeligneMumford U}
    {pf : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)}
    {m : TauCeti.SplitTorus.characterGroup (Fin r) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)) ⟶
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))}
    (h : ProjectionFormulaMatches r p hM hU pf m)
    {pf' : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)} (hpf : pf = pf')
    {K : DerivedCategory.{u + 1} (DifferentialStackModules M)}
    (C : CochainComplex (DifferentialStackModules M) ℤ)
    (hQc : ∀ n, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) (C.X n))
    (iso : DerivedCategory.Q.obj C ≅ K)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (e : C ⟶ C)
    [hL : (dmModulePullback p hM hU).Additive]
    (c : DerivedCategory.Q ⋙ (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)) ⟶
      (dmModulePullback p hM hU).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [IsIso (c.app C)]
    (hcof : ∀ n, Nonempty (IsColimit (Cofan.mk
      ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hM hU)).obj ((dmModulePullback p hM hU).obj (C.X n)))
      (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        (dmModulePullbackAdj p hM hU).homEquiv (C.X n) ((dmModulePullback p hM hU).obj (C.X n))
          ((λ_ ((dmModulePullback p hM hU).obj (C.X n))).inv ≫
            (m i.down ▷ (dmModulePullback p hM hU).obj (C.X n)) ≫
            (λ_ ((dmModulePullback p hM hU).obj (C.X n))).hom)))))
    (q : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hM hU)).obj ((Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).obj K) ⟶ K)
    (hq : ∀ i, (Sheaf.derivedPullbackDirectImageAdjunction (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).derivedAdj.homEquiv K _
        (derivedUnitAction (Z := U) (m i) ((Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).obj K)) ≫ q =
      if i = χ then 𝟙 K else 0)
    (α : ((dmModulePullback p hM hU).mapHomologicalComplex (ComplexShape.up ℤ)).obj C ⟶
      ((dmModulePullback p hM hU).mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
    (β : (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).obj K ⟶ (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).obj K)
    (he : ∀ n, e.f n = dmModuleWeightProjectorOfProjFormula r p hM hU pf' (C.X n) (hQc n)
      (α.f n) χ)
    (hsquare : (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).map iso.hom ≫ β ≫ (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).map iso.inv ≫ c.app C =
      c.app C ≫ DerivedCategory.Q.map α) :
    DerivedCategory.Q.map e ≫ iso.hom = iso.hom ≫ (Sheaf.derivedPullbackDirectImageAdjunction (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).derivedAdj.homEquiv K _ β ≫ q := by
  subst hpf
  let I := ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))
  have : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hM hU)).IsRightAdjoint :=
    (dmModulePullbackAdj p hM hU).isRightAdjoint
  have : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hM hU)).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isRightAdjoint _
  refine cochain_scalar_coefficients (I := I) (X := M) (P := U) (ULift.up χ)
    (dmModulePullbackAdj p hM hU) (Sheaf.derivedPullbackDirectImageAdjunction (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hM hU)).derivedAdj c C iso (fun i : I => m i.down)
    (fun n => projectionFormulaCoefficient r p hM hU pf (C.X n) (hQc n) χ) q e α β
    (fun n => (hcof n).some) ?_ ?_ ?_ hsquare
  · rintro ⟨i⟩ n
    refine (h.coefficient (C.X n) (hQc n) i χ).trans ?_
    by_cases hi : i = χ
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi (congrArg ULift.down h))]
  · intro n
    exact (he n).trans
      (dmModuleWeightProjectorOfProjFormula_eq_coefficient r p hM hU pf (C.X n) (hQc n) (α.f n) χ)
  · rintro ⟨i⟩
    refine (hq i).trans ?_
    by_cases hi : i = χ
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi (congrArg ULift.down h))]

unseal dmModulePullback in
/-- A comparison square over a torus projection carries each degreewise
coefficient to the corresponding derived coefficient. -/
theorem splitTorus_cochain_transfer {S : Scheme.{u}} (r : ℕ)
    (Z : StackOver S) (hY : IsDeligneMumford Z.X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Z.X))
    (hK : IsDmSmallQcoh hY K)
    (C : CochainComplex (DifferentialStackModules Z.X) ℤ)
    (hQc : ∀ n, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) (C.X n))
    (iso : DerivedCategory.Q.obj C ≅ K)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (e : C ⟶ C) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let hP := groupSchemeActionProduct_isDeligneMumford T Z hY
    let P := (groupSchemeActionProduct T.X Z).X
    let p : StackInGroupoids.Hom P Z.X := groupSchemeActionProjectionPseudofunctor T.X Z
    let RX := structureSheafCommRing Z.X.toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let L := dmModulePullback p hY hP
    let hL : L.Additive := by
      unfold L dmModulePullback
      exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP φ).choose
    let M := (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj C
    let F := DerivedCategory.Q (C := DifferentialStackModules Z.X)
    let G := DerivedCategory.Q (C := DifferentialStackModules P)
    let D := Sheaf.ringedToposTotalLeftPullback RX RP φ
    let adj := (Sheaf.derivedPullbackDirectImageAdjunction RX RP φ).derivedAdj
    let c := Sheaf.ringedToposPullbackCochainComparison RX RP φ
    let q : (unboundedTotalDirectImage φ).obj (D.obj K) ⟶ K := (splitTorusDerivedProjectionIso r Z hY K hK).hom ≫
      (𝟙 K ⊗ₘ ((DerivedCategory.singleFunctor (DifferentialStackModules Z.X) 0).map
          (groupAlgebraCoordProj Z.X r χ) ≫
        (HodgeAtoms.Stack.etaleDerivedTensorUnitIso Z.X).inv)) ≫ (ρ_ K).hom
    ∀ (α : M ⟶ M) (β : D.obj K ⟶ D.obj K),
      (∀ n, e.f n = dmModuleWeightProjectorOfProjFormula (Z := P) (X := Z.X) r p hY hP
        (splitTorusProjectionFormula r Z hY) (C.X n) (hQc n) (α.f n) χ) →
      D.map iso.hom ≫ β ≫ D.map iso.inv ≫ c.app C = c.app C ≫ G.map (by
        have h := α
        unfold M L dmModulePullback at h
        exact h) →
      F.map e ≫ iso.hom = iso.hom ≫ adj.homEquiv K (D.obj K) β ≫ q := by
  classical
  refine fun α β he hsquare => ?_
  have hL : (dmModulePullback
      (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hY
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        Z hY)).Additive := by
    unfold dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing Z.X.toSchPseudofunctor)
      (structureSheafCommRing (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X Z).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hY
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
          Z hY))).choose
  have hlim := (splitTorus_projection_pullback_exact r Z hY
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY)).1
  have hcol := (splitTorus_projection_pullback_exact r Z hY
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY)).2
  have hc := isIso_pullbackCochainComparison_of_exact (inducedEtaleRingedToposMorphism
    (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hY
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY)) C
  exact (splitTorusStackProjectionFormula_matches r Z hY).cochain_transfer
    (splitTorusStackProjectionFormula_eq r Z hY) C hQc iso χ e _
    (fun n => splitTorus_monomialCofan r Z hY (C.X n) (hQc n)) _
    (fun i => derivedMonomial_coefficient r Z hY K hK i χ) α β he hsquare

unseal dmModulePullback in
/-- Pullback of differential stack modules along any morphism of Deligne-Mumford stacks
is additive. -/
theorem dmModulePullback_additive {U M : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom U M) (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) :
    (dmModulePullback p hM hU).Additive := by
  unfold dmModulePullback
  exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
    (structureSheafCommRing M.toSchPseudofunctor)
    (structureSheafCommRing U.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism p hM hU)).choose

open scoped Classical in
unseal dmModulePullback in
/-- Abstract cochain transfer with two equal morphisms `p₀ = p`: eliminates `p₀` in favor of `p`
so concrete projection morphisms need not be substituted under `dmModulePullback`. -/
theorem ProjectionFormulaMatches.cochain_transfer_of_eq {U M : StackInGroupoids.{u}} {r : ℕ}
    {p₀ p : StackInGroupoids.Hom U M} (hp : p₀ = p)
    {hM : IsDeligneMumford M} {hU : IsDeligneMumford U}
    {pf : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)}
    {m : TauCeti.SplitTorus.characterGroup (Fin r) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)) ⟶
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))}
    (h : ProjectionFormulaMatches r p hM hU pf m)
    {pf' : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)} (hpf : pf = pf')
    {K : DerivedCategory.{u + 1} (DifferentialStackModules M)}
    (C : CochainComplex (DifferentialStackModules M) ℤ)
    (hQc : ∀ n, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) (C.X n))
    (iso : DerivedCategory.Q.obj C ≅ K)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (e : C ⟶ C)
    [IsIso ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hM hU)).app C)]
    (hcof : ∀ n, Nonempty (IsColimit (Cofan.mk
      ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hM hU)).obj
        ((dmModulePullback p hM hU).obj (C.X n)))
      (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        (dmModulePullbackAdj p hM hU).homEquiv (C.X n) ((dmModulePullback p hM hU).obj (C.X n))
          ((λ_ ((dmModulePullback p hM hU).obj (C.X n))).inv ≫
            (m i.down ▷ (dmModulePullback p hM hU).obj (C.X n)) ≫
            (λ_ ((dmModulePullback p hM hU).obj (C.X n))).hom)))))
    (q : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hM hU)).obj
      ((Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hM hU)).obj K) ⟶ K)
    (hq : ∀ i, (Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing M.toSchPseudofunctor)
      (structureSheafCommRing U.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hM hU)).derivedAdj.homEquiv K _
        (derivedUnitAction (Z := U) (m i) ((Sheaf.ringedToposTotalLeftPullback
          (structureSheafCommRing M.toSchPseudofunctor)
          (structureSheafCommRing U.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism p hM hU)).obj K)) ≫ q =
      if i = χ then 𝟙 K else 0)
    [hL₀ : (dmModulePullback p₀ hM hU).Additive]
    [hL : (dmModulePullback p hM hU).Additive]
    (α : ((dmModulePullback p₀ hM hU).mapHomologicalComplex (ComplexShape.up ℤ)).obj C ⟶
      ((dmModulePullback p hM hU).mapHomologicalComplex (ComplexShape.up ℤ)).obj C)
    (β : (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p₀ hM hU)).obj K ⟶
      (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hM hU)).obj K)
    (he : ∀ n, e.f n = dmModuleWeightProjectorOfProjFormula r p hM hU pf' (C.X n) (hQc n)
      ((dmModulePullbackCongr hM hU hp.symm).hom.app (C.X n) ≫ α.f n) χ)
    (hsquare : (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p₀ hM hU)).map iso.hom ≫ β ≫
      (Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hM hU)).map iso.inv ≫
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hM hU)).app C =
      (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p₀ hM hU)).app C ≫
      (DerivedCategory.Q (C := DifferentialStackModules U)).map (by
        have h := α
        unfold dmModulePullback at h
        exact h)) :
    DerivedCategory.Q.map e ≫ iso.hom =
      iso.hom ≫ (Sheaf.derivedPullbackDirectImageAdjunction
        (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hM hU)).derivedAdj.homEquiv K _
        ((dmStackDerivedPullbackEqualityAppIso p p₀ hp.symm hM hU K).hom ≫ β) ≫ q := by
  subst hp
  have hL_eq : hL₀ = hL := Subsingleton.elim _ _
  subst hL_eq
  have hβ : (dmStackDerivedPullbackEqualityAppIso p₀ p₀ rfl hM hU K).hom ≫ β = β := by
    rw [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_hom]
    exact Category.id_comp β
  rw [hβ]
  exact h.cochain_transfer hpf C hQc iso χ e _ hcof q hq α β
    (fun n => (he n).trans (congrArg (fun f => dmModuleWeightProjectorOfProjFormula r p₀ hM hU
      pf' (C.X n) (hQc n) f χ)
      (by simp only [dmModulePullbackCongr_hom_app, eqToHom_refl, Category.id_comp]))) hsquare

open scoped Classical in
/-- For a group action whose action map equals the projection and whose projection formula matches
a family of scalar endomorphisms, a compatible cochain presentation intertwines a degreewise
weight projector with the corresponding derived weight projector. -/
theorem ProjectionFormulaMatches.cochain_transfer_of_compat {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {p : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X}
    (hp : p = groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
    (hs : action.smul = p)
    {r : ℕ}
    {pf : StackProjectionFormulaData p hX hProd (groupAlgebraSheaf X r)}
    {m : TauCeti.SplitTorus.characterGroup (Fin r) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing
          (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)) ⟶
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing
          (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)))}
    (h : ProjectionFormulaMatches r p hX hProd pf m)
    {pf' : StackProjectionFormulaData p hX hProd (groupAlgebraSheaf X r)} (hpf : pf = pf')
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (desc : EquivariantActionGroupoidDescent S G hX action K hProd
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct G ⟨X, toBase⟩).X)
      hTriple
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := G) toBase)))
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX action hProd hTriple (C.X n))
    (diff_eq : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hProd).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback action.smul hX hProd).map (C.d n (n + 1)))
    (iso : DerivedCategory.Q.obj C ≅ K)
    (hCompat : CochainPresentationCompatSquare hX action hProd hTriple desc C lin diff_eq iso)
    (hQc : ∀ n, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) (C.X n))
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (e : C ⟶ C)
    (he : ∀ n, e.f n = dmModuleWeightProjectorOfProjFormula r p hX hProd pf' (C.X n) (hQc n)
      ((dmModulePullbackCongr hX hProd hp).hom.app (C.X n) ≫
        (lin n).lin.hom ≫ (dmModulePullbackCongr hX hProd hs).hom.app (C.X n)) χ)
    [IsIso ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hX hProd)).app C)]
    (hcof : ∀ n, Nonempty (IsColimit (Cofan.mk
      ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hProd)).obj
          ((dmModulePullback p hX hProd).obj (C.X n)))
      (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        (dmModulePullbackAdj p hX hProd).homEquiv (C.X n)
          ((dmModulePullback p hX hProd).obj (C.X n))
          ((λ_ ((dmModulePullback p hX hProd).obj (C.X n))).inv ≫
            (m i.down ▷ (dmModulePullback p hX hProd).obj (C.X n)) ≫
            (λ_ ((dmModulePullback p hX hProd).obj (C.X n))).hom)))))
    (q : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hX hProd)).obj
        ((Sheaf.ringedToposTotalLeftPullback
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism p hX hProd)).obj K) ⟶ K)
    (hq : ∀ i, (Sheaf.derivedPullbackDirectImageAdjunction
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism p hX hProd)).derivedAdj.homEquiv K _
        (derivedUnitAction (Z := (groupSchemeActionProduct G ⟨X, toBase⟩).X) (m i)
          ((Sheaf.ringedToposTotalLeftPullback
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism p hX hProd)).obj K)) ≫ q =
      if i = χ then 𝟙 K else 0) :
    DerivedCategory.Q.map e ≫ iso.hom =
      iso.hom ≫ (Sheaf.derivedPullbackDirectImageAdjunction
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hX hProd)).derivedAdj.homEquiv K _
        ((dmStackDerivedPullbackEqualityAppIso p
          (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hp hX hProd K).hom ≫
          desc.descentIso.hom ≫
          (dmStackDerivedPullbackEqualityAppIso action.smul p hs hX hProd K).hom) ≫ q := by
  refine (cochain_trivialActionDescentAut_eq hX action hProd hTriple desc C lin diff_eq iso
    hCompat p hs).elim fun α ha => ?_
  have : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
      hX hProd).Additive := dmModulePullback_additive _ hX hProd
  have : (dmModulePullback p hX hProd).Additive := dmModulePullback_additive p hX hProd
  exact h.cochain_transfer_of_eq hp.symm hpf C hQc iso χ e hcof q hq α _
    (fun n => (he n).trans (congrArg (fun f => dmModuleWeightProjectorOfProjFormula r p hX hProd
      pf' (C.X n) (hQc n) f χ) (congrArg _ (ha.1 n).symm))) ha.2

end HodgeAtoms
