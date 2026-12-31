module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import StacksFrontier.Algebra.Homology.InternalHomComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose_single_pairing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_dual
public section
open CategoryTheory.Limits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
/-- Pullback commutes with taking the dual of a vector bundle placed in degree zero. -/
theorem bigJFixed_dualPullbackIso {M Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hY : IsDeligneMumford Y) (t : StackInGroupoids.Hom M Y) {A : D[Y]} (_ : IsBundleComplex A) :
    IsIso (dualPullback hY hM t A) := by
  have hA := ‹IsBundleComplex A›
  obtain ⟨T, hT, ⟨e⟩⟩ := hA
  let : MonoidalClosed D[M] := derivedSheafMonoidalClosedData Ret[M]
  let : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  let : (dmStackDerivedPullback t hY hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism t hY hM)
  have : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have : T.IsLocallyFree := hT.1
  have : T.IsFinitePresentation := hT.2
  have hTdual : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y])
      ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit T
  have hTf := isFiniteLocallyFree_flat Ret[Y] T hT
  have hDf := isFiniteLocallyFree_flat Ret[Y] _ hTdual
  let U := (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj T
  let V := (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj
    ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
  let : ExactPairing V U := exactPairing_singleDual_of_isFiniteLocallyFree T hT hTf hDf
  let P := dmStackDerivedPullback t hY hM
  have h : IsIso (P.ihomComparison U) :=
    CategoryTheory.Functor.ihomComparison_isIso_of_exactPairing P V U
  have : IsIso (P.ihomComparison A) := CategoryTheory.Functor.ihomComparison_isIso_of_iso P h e
  have : IsIso (Functor.OplaxMonoidal.η P) := by
    rw [← CategoryTheory.Functor.Monoidal.εIso_inv]
    infer_instance
  rw [dualPullback_eq]
  infer_instance

/-- The right component of a signed difference descends along commuting biproduct and node projectors. -/
theorem bigJFixed_nodeValue {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
    {A B U V Z W : C} (R : Retract (A ⊞ B) (U ⊞ V)) (N : Retract W Z)
    (r₁ : U ⟶ A) (r : V ⟶ B) (hr : R.r = biprod.map r₁ r)
    (v₁ : U ⟶ Z) (v₂ : V ⟶ Z) (w₁ : A ⟶ W) (w₂ : B ⟶ W)
    (hb : biprod.desc v₁ (-v₂) ≫ N.r ≫ N.i = R.r ≫ R.i ≫ biprod.desc v₁ (-v₂))
    (val : R.i ≫ biprod.desc v₁ (-v₂) ≫ N.r = biprod.desc w₁ (-w₂)) :
    R.r ≫ biprod.snd ≫ w₂ = (biprod.snd ≫ v₂) ≫ N.r := by
  have h := congrArg (fun f => (biprod.inr : V ⟶ U ⊞ V) ≫ f ≫ N.r) hb
  simp only [Category.assoc, N.retract, Category.comp_id, val] at h
  rw [hr] at h ⊢
  simp only [biprod.inr_desc_assoc, biprod.inr_map_assoc, biprod.inr_desc, Preadditive.neg_comp,
    Preadditive.comp_neg, neg_inj] at h
  rw [biprod.map_snd_assoc, Category.assoc, h]

/-- The transpose of a cotangent section defines the tangent retraction at every node. -/
theorem bigJFixed_nodeRetract {X F Q : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hQ : IsDeligneMumford Q) (u : Q.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
    (i : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor) {K : D[X]} {J : D[F]}
    (l : J ⟶ (dmStackDerivedPullback i hX hF).obj K)
    {A : D[X]} {B : D[F]} (φX : K ≅ A) (φF : J ≅ B)
    (p : (dmStackDerivedPullback i hX hF).obj A ⟶ B)
    (hl : l ≫ (dmStackDerivedPullback i hX hF).map φX.hom ≫ p = φF.hom) (hK : IsBundleComplex K) :
    let L := dmStackDerivedPullback u hF hQ
    let c := dmDerivedPullbackCompIso i u hX hF hQ
    ∃ N : Retract (L.obj (complexDual J)) ((dmStackDerivedPullback (u.vcomp i) hX hQ).obj (complexDual K)),
      N.r = c.hom.app (complexDual K) ≫ L.map (dualPullback hX hF i K ≫ complexDualMap l) ∧
      N.i ≫ c.hom.app (complexDual K) ≫ L.map (dualPullback hX hF i K) =
        L.map (complexDualMap ((dmStackDerivedPullback i hX hF).map φX.hom ≫ p ≫ φF.inv)) := by
  intro L c
  let q := (dmStackDerivedPullback i hX hF).map φX.hom ≫ p ≫ φF.inv
  have hq : l ≫ q = 𝟙 _ := by
    unfold q
    rw [← Category.assoc _ p, ← Category.assoc, hl, φF.hom_inv_id]
  let D := dualPullback hX hF i K
  have : IsIso D := bigJFixed_dualPullbackIso hF hX i hK
  refine ⟨⟨L.map (complexDualMap q ≫ inv D) ≫ c.inv.app (complexDual K),
    c.hom.app (complexDual K) ≫ L.map (D ≫ complexDualMap l), ?_⟩, rfl, ?_⟩
  · rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← L.map_comp, Category.assoc,
      IsIso.inv_hom_id_assoc, ← complexDualMap_comp, hq, complexDualMap_id, L.map_id]
  · change (L.map (complexDualMap q ≫ inv D) ≫ c.inv.app _) ≫ c.hom.app _ ≫ L.map D = _
    rw [Category.assoc, Iso.inv_hom_id_app_assoc, ← L.map_comp, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]

/-- The canonical tangent retract and pulled cotangent section satisfy the three fixed node descent identities for a projected normalization triangle. -/
theorem bigJFixed_nodeProjection {X F Q : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hQ : IsDeligneMumford Q) (u : Q.toSchPseudofunctor ⟶ F.toSchPseudofunctor)
    (i : F.toSchPseudofunctor ⟶ X.toSchPseudofunctor) {K : D[X]} {J : D[F]}
    (l : J ⟶ (dmStackDerivedPullback i hX hF).obj K)
    {A : D[X]} {B : D[F]} (φX : K ≅ A) (φF : J ≅ B)
    (p : (dmStackDerivedPullback i hX hF).obj A ⟶ B)
    (hl : l ≫ (dmStackDerivedPullback i hX hF).map φX.hom ≫ p = φF.hom) (hK : IsBundleComplex K) :
    let L := dmStackDerivedPullback u hF hQ
    let c := dmDerivedPullbackCompIso i u hX hF hQ
    ∃ N : Retract (L.obj (complexDual J)) ((dmStackDerivedPullback (u.vcomp i) hX hQ).obj (complexDual K)),
      N.r = c.hom.app (complexDual K) ≫ L.map (dualPullback hX hF i K ≫ complexDualMap l) ∧
      N.i ≫ c.hom.app (complexDual K) ≫ L.map (dualPullback hX hF i K) =
        L.map (complexDualMap ((dmStackDerivedPullback i hX hF).map φX.hom ≫ p ≫ φF.inv)) ∧
      pullbackToDual hQ hF u J ≫ complexDualMap N.r =
        (L.map l ≫ c.inv.app K) ≫ pullbackToDual hQ hX (u.vcomp i) K ∧
      (L.map l ≫ c.inv.app K) ≫ (dmStackDerivedPullback (u.vcomp i) hX hQ).map φX.hom ≫
        c.hom.app A ≫ L.map p = L.map φF.hom ∧
      ∀ {Y₁ Y₂ U V : D[Q]} (R : Retract (Y₁ ⊞ Y₂) (U ⊞ V))
        (r₁ : U ⟶ Y₁) (r₂ : V ⟶ Y₂), R.r = biprod.map r₁ r₂ →
        ∀ (v₁ : U ⟶ (dmStackDerivedPullback (u.vcomp i) hX hQ).obj (complexDual K))
          (v₂ : V ⟶ (dmStackDerivedPullback (u.vcomp i) hX hQ).obj (complexDual K))
          (w₁ : Y₁ ⟶ L.obj (complexDual J)) (w₂ : Y₂ ⟶ L.obj (complexDual J)),
          biprod.desc v₁ (-v₂) ≫ N.r ≫ N.i = R.r ≫ R.i ≫ biprod.desc v₁ (-v₂) →
          R.i ≫ biprod.desc v₁ (-v₂) ≫ N.r = biprod.desc w₁ (-w₂) →
          R.r ≫ biprod.snd ≫ w₂ = (biprod.snd ≫ v₂) ≫ N.r := by
  intro L c
  obtain ⟨N,hr,hi⟩ := bigJFixed_nodeRetract hX hF hQ u i l φX φF p hl hK
  refine ⟨N,hr,hi,?_,bigJFixed_nodeSplit hX hF hQ u i l φX φF p hl,?_⟩
  · rw [hr]
    exact bigJFixed_nodeDual hX hF hQ u i l
  · intro Y₁ Y₂ U V R r₁ r₂ h
    exact bigJFixed_nodeValue R N r₁ r₂ h

end HodgeAtoms.Stack
