module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_endomorphism
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import StacksFrontier.Homology.DerivedCategory.LocallySmall
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_scalar
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.homology
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_coproduct
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.exact_comparison.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derived_monomial_coefficient
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.conjugation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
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

/-- For an action of the split torus whose action map equals projection, a compatible
presentation carries the degreewise coefficients to the derived coefficients. -/
theorem splitTorus_cochain_transfer_of_compat {S : Scheme.{u}} (r : ℕ)
    (Z : StackOver S) (hY : IsDeligneMumford Z.X)
    (hT : IsDeligneMumford (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X) Z.toBase))
    (act : DmStackGroupAction (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X) Z.X Z.toBase)
    (hs : act.smul = (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z))
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Z.X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY act K (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
      hT
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X) Z.toBase)))
    (C : CochainComplex (DifferentialStackModules Z.X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY act (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY) hT (C.X n))
    (diff_eq : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY)).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback act.smul hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY)).map (C.d n (n + 1)))
    (iso : DerivedCategory.Q.obj C ≅ K)
    (hCompat : CochainPresentationCompatSquare hY act (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY) hT desc C lin diff_eq iso)
    (hQc : ∀ n, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) (C.X n))
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (e : C ⟶ C)
    (he : ∀ n, e.f n = dmModuleWeightProjectorOfProjFormula r
      (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY)
      (splitTorusProjectionFormula r Z hY) (C.X n) (hQc n)
      ((lin n).lin.hom ≫ (dmModulePullbackCongr hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY) hs).hom.app (C.X n)) χ) :
    DerivedCategory.Q.map e ≫ iso.hom = iso.hom ≫
      (Sheaf.derivedPullbackDirectImageAdjunction (structureSheafCommRing Z.X.toSchPseudofunctor)
        (structureSheafCommRing (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY))).derivedAdj.homEquiv K _
        (desc.descentIso.hom ≫ (dmStackDerivedPullbackEqualityAppIso act.smul
          (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hs hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hY) K).hom) ≫
      (splitTorusDerivedProjectionIso r Z hY K desc.quasicoherent).hom ≫
      (𝟙 K ⊗ₘ ((DerivedCategory.singleFunctor (DifferentialStackModules Z.X) 0).map
          (groupAlgebraCoordProj Z.X r χ) ≫
        (HodgeAtoms.Stack.etaleDerivedTensorUnitIso Z.X).inv)) ≫ (ρ_ K).hom := by
  classical
  cases Z with
  | mk X b =>
  have h := cochain_trivialActionDescentAut_eq (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (toBase := b)
    (K := K) hY act (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, b⟩ : StackOver S) hY) hT desc C lin diff_eq iso hCompat (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, b⟩ : StackOver S)) hs
  dsimp only at h
  refine h.elim fun α ha => ?_
  have htransfer := splitTorus_cochain_transfer r (⟨X, b⟩ : StackOver S) hY K desc.quasicoherent C hQc iso χ e
  dsimp only at htransfer
  have hh := htransfer α
    (desc.descentIso.hom ≫ (dmStackDerivedPullbackEqualityAppIso act.smul (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, b⟩ : StackOver S)) hs hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, b⟩ : StackOver S) hY) K).hom)
  have hcoeff (n : ℤ) := congrArg (fun f : (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, b⟩ : StackOver S)) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, b⟩ : StackOver S) hY)).obj (C.X n) ⟶
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, b⟩ : StackOver S)) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, b⟩ : StackOver S) hY)).obj (C.X n) =>
    dmModuleWeightProjectorOfProjFormula (Z := (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, b⟩ : StackOver S)).X)
      (X := X) r (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, b⟩ : StackOver S)) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, b⟩ : StackOver S) hY) (splitTorusProjectionFormula r (⟨X, b⟩ : StackOver S) hY) (C.X n) (hQc n) f χ)
      (ha.1 n)
  have htr := hh (fun n => (he n).trans (hcoeff n).symm)
  have hsquare := ha.2
  dsimp only [id] at hsquare
  have hfinal := htr hsquare
  exact hfinal

end HodgeAtoms
