module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_restriction_derived_monoidal_general
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.slice_restriction_quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_chart_scheme_stack_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_qc_tensor_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- Transport tensor closure back along a derived pullback which detects
quasi-coherence, then compute on flat-term K-flat representatives. -/
private theorem tensorHomology_of_pullback
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (S : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    (T : Sheaf.RingedToposMorphism R S)
    (E : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)) ≌
      DerivedCategory (SheafOfModules.{u} (ringCatSheaf S)))
    (e : E.functor ≅ Sheaf.ringedToposTotalLeftPullback R S T)
    (hE : ∀ M j, SheafOfModules.isQuasicoherent (ringCatSheaf R)
        ((DerivedCategory.homologyFunctor _ j).obj M) ↔
      SheafOfModules.isQuasicoherent (ringCatSheaf S)
        ((DerivedCategory.homologyFunctor _ j).obj (E.functor.obj M)))
    (hS : let qc := fun M : DerivedCategory (SheafOfModules.{u} (ringCatSheaf S)) =>
            ∀ j, SheafOfModules.isQuasicoherent (ringCatSheaf S)
              ((DerivedCategory.homologyFunctor _ j).obj M)
          ∀ M N, qc M → qc N → qc (M ⊗ N))
    (P Q : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hP : P.IsKFlat ∧ ∀ i, Flat R (P.X i)) (hQ : Q.IsKFlat ∧ ∀ i, Flat R (Q.X i))
    (hp : ∀ j, (P.homology j).IsQuasicoherent)
    (hq : ∀ j, (Q.homology j).IsQuasicoherent) (i : ℤ) :
    ((HomologicalComplex.tensorObj P Q).homology i).IsQuasicoherent := by
  let L := Sheaf.ringedToposTotalLeftPullback R S T
  let : L.Braided := Sheaf.pullback_symmetric_monoidal R S T
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let B := SheafOfModules.{u} (ringCatSheaf S)
  have liftQC (V : CochainComplex A ℤ) (hV : ∀ j, (V.homology j).IsQuasicoherent) (j : ℤ) :
      ((DerivedCategory.homologyFunctor B j).obj (E.functor.obj (DerivedCategory.Q.obj V))).IsQuasicoherent :=
    (hE _ j).mp ((SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
      ((DerivedCategory.homologyFunctorFactors A j).app V).symm (hV j))
  let M := DerivedCategory.Q.obj P
  let N := DerivedCategory.Q.obj Q
  let comp : E.functor.obj M ⊗ E.functor.obj N ≅ E.functor.obj (M ⊗ N) :=
    tensorIso (e.app M) (e.app N) ≪≫ Functor.Monoidal.μIso L M N ≪≫ (e.app (M ⊗ N)).symm
  let t : M ⊗ N ≅ DerivedCategory.Q.obj (HomologicalComplex.tensorObj P Q) :=
    HodgeAtoms.ringedSiteDerivedFlatTensorIso R P Q hP hQ
  apply (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
    ((DerivedCategory.homologyFunctor A i).mapIso t ≪≫
      (DerivedCategory.homologyFunctorFactors A i).app (HomologicalComplex.tensorObj P Q))
  apply (hE (M ⊗ N) i).mpr
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf S)).prop_of_iso
    ((DerivedCategory.homologyFunctor B i).mapIso comp)
    (hS _ _ (liftQC P hp) (liftQC Q hq) i)

/-- Let `X` be a Deligne--Mumford stack and `R` the structure presheaf of `X_et` viewed as a
sheaf of commutative rings. Let `P`, `P'` be K-flat cochain complexes of `R`-modules with flat
terms whose cohomology sheaves are quasi-coherent in every degree, and let `U` be an affine
object of `X_et`. Then the total tensor complex of the restrictions of `P` and `P'` to the slice
site over `U` has quasi-coherent homology in every degree. -/
@[blueprint "def.stack_layer.users.relative_duality.tensor_preserves_qcoh_affine_slice"]
theorem tensorPreservesQcoh_affineSlice (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    let R : Sheaf (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1} :=
      ⟨structurePresheaf X.toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_forget
          (J := etaleTopology X.toSchPseudofunctor) (P' := structurePresheaf X.toSchPseudofunctor)
          (s := forget CommRingCat)).2
          ((Presheaf.isSheaf_iff_isSheaf_forget
            (J := etaleTopology X.toSchPseudofunctor)
            (P' := structurePresheaf X.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
            (s := forget RingCat)).1 (structurePresheaf_isSheaf X))⟩
    ∀ (P P' : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R)) ℤ),
      (CochainComplex.IsKFlat P ∧ ∀ n, Flat.{u + 1} R (P.X n)) →
      (CochainComplex.IsKFlat P' ∧ ∀ n, Flat.{u + 1} R (P'.X n)) →
      (∀ j : ℤ, (SheafOfModules.isQuasicoherent (ringCatSheaf R)) (P.homology j)) →
      (∀ j : ℤ, (SheafOfModules.isQuasicoherent (ringCatSheaf R)) (P'.homology j)) →
      ∀ (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor), IsAffineEtaleObject U →
      ∀ i : ℤ, (SheafOfModules.isQuasicoherent (ringCatSheaf (R.over U)))
        (((((curriedTensor (SheafOfModules (ringCatSheaf (R.over U)))).map₂CochainComplex).obj
          (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)).obj
          (((SheafOfModules.overFunctor (ringCatSheaf R) U).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P')).homology i) := by
  intro R P P' hP hP' hPq hP'q U hU i
  have hPk := (HodgeAtoms.sliceRestriction_preserves_flatKFlat U R).2 P hP.2 hP.1
  have hP'k := (HodgeAtoms.sliceRestriction_preserves_flatKFlat U R).2 P' hP'.2 hP'.1
  let F := SheafOfModules.overFunctor (ringCatSheaf R) U
  have : PreservesFiniteLimits F := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.1
  have : PreservesFiniteColimits F := (sliceModuleRestriction_exact (ringCatSheaf R) U).1.2
  have : F.Additive := preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  have : F.PreservesHomology := CategoryTheory.Functor.preservesHomologyOfExact F
  have hq (Q : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R)) ℤ)
      (hQ : ∀ j, (Q.homology j).IsQuasicoherent) (j : ℤ) :
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Q).homology j).IsQuasicoherent := by
    apply (SheafOfModules.isQuasicoherent (ringCatSheaf (R.over U))).prop_of_iso
      ((Q.sc j).mapHomologyIso F).symm
    exact sliceRestriction_isQuasicoherent (Q.homology j) (hQ j) U
  have hPqU := hq P hPq
  have hP'qU := hq P' hP'q
  let PU := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P
  let P'U := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P'
  have hflat := (HodgeAtoms.sliceRestriction_preserves_flatKFlat U R).1
  obtain ⟨A, hA, ⟨eA⟩⟩ := (isAffineEtaleObject_iff U).mp hU
  obtain ⟨e, hi, hf, hfc, hic, hfo, hio, ⟨hL⟩, hT⟩ :=
    chartSchemeStackSiteEquivalence hX U A eA
  have : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have : HasPullbacks (AlgebraicSpaceEtaleObject (schemeStack A).toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  let S := structureSheafCommRing (schemeStack A).toSchPseudofunctor
  let : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf S)) :=
    HodgeAtoms.SchemeEtaleZariski.etaleHasDerivedCategory A
  -- The chart morphism uses the sheafification of the already sheaf-valued R.
  let iR : R ≅ structureSheafCommRing X.toSchPseudofunctor :=
    (asIso ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor)
      CommRingCat.{u + 1}).counit.app R)).symm
  let iU := ((etaleTopology X.toSchPseudofunctor).overPullback CommRingCat.{u + 1} U).mapIso iR
  let T := chartSchemeStackRingedMorphism hX U A eA
  have : IsIso T.structureMap := hT
  let σ : (Sheaf.ringedInverseImage T.geometric).obj (R.over U) ≅ S :=
    (Sheaf.ringedInverseImage T.geometric).mapIso iU ≪≫ asIso T.structureMap
  let T' : Sheaf.RingedToposMorphism (R.over U) S := ⟨T.geometric, σ.hom⟩
  have : IsIso T'.structureMap := σ.isIso_hom
  obtain ⟨E, ⟨t⟩, hE⟩ := stacks08F4RingedSiteEquivalence (R.over U) S e T' hL
  exact tensorHomology_of_pullback (R.over U) S T' E t hE
    (HodgeAtoms.SchemeEtaleZariski.schemeEtaleZariskiQcTensorOperations A).2.2.2
    PU P'U ⟨hPk, fun j => hflat _ (hP.2 j)⟩ ⟨hP'k, fun j => hflat _ (hP'.2 j)⟩
    hPqU hP'qU i

end HodgeAtoms.Stack
