module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_tensor_kflat_model_monoidal_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_tensor_restrict_iso
import StacksFrontier.Homology.TotalComplexTransport
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# Quasi-coherence of derived tensor products along an isomorphism of sheaves of rings
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe v w

namespace HodgeAtoms.Stack

/-- Let `e` be an isomorphism between the sheaves of rings underlying two sheaves of commutative
rings `R` and `R'` on a small site. If over `R` the total tensor product of any two flat-term
K-flat complexes with quasi-coherent homology has quasi-coherent homology, then over `R'` the
derived tensor product preserves quasi-coherent cohomology. -/
@[blueprint "tensor_preserves_qcoh_ring_iso"]
theorem tensorPreservesQcohOfRingIso {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{v})]
    [HasWeakSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    {R R' : Sheaf J CommRingCat.{v}} (e : ringCatSheaf R ≅ ringCatSheaf R')
    (hR : ∀ P Q : CochainComplex (SheafOfModules.{v} (ringCatSheaf R)) ℤ,
      CochainComplex.IsKFlat P → (∀ n, Flat R (P.X n)) →
      CochainComplex.IsKFlat Q → (∀ n, Flat R (Q.X n)) →
      (∀ i : ℤ, (P.homology i).IsQuasicoherent) →
      (∀ i : ℤ, (Q.homology i).IsQuasicoherent) →
      ∀ i : ℤ, ((HomologicalComplex.tensorObj P Q).homology i).IsQuasicoherent)
    [HasDerivedCategory.{w} (SheafOfModules.{v} (ringCatSheaf R'))]
    (U V : DerivedCategory (SheafOfModules.{v} (ringCatSheaf R')))
    (hU : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj U).IsQuasicoherent)
    (hV : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj V).IsQuasicoherent) :
    letI := derived_monoidal_structure R'
    ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj (U ⊗ V)).IsQuasicoherent := by
  let := derived_monoidal_structure R'
  intro i
  let A := SheafOfModules.{v} (ringCatSheaf R')
  let B := SheafOfModules.{v} (ringCatSheaf R)
  let c := ComplexShape.up ℤ
  -- flat-term K-flat models of `U` and `V`
  let := (SchemeFlatCochain.sourceData R').monoidal
  let : (SchemeFlatCochain.sourceData R').flatKFlat.IsMonoidal := flat_kflat_monoidal_closure R'
  let L := (SchemeFlatCochain.localizationData R').functor
  let W := (SchemeFlatCochain.localizationData R').weakEquivalences
  have : L.IsLocalization W := (SchemeFlatCochain.localizationData R').isLocalization
  have : L.EssSurj := Localization.essSurj L W
  obtain ⟨X, ⟨eX⟩⟩ : ∃ X, Nonempty (L.obj X ≅ U) := ⟨L.objPreimage U, ⟨L.objObjPreimageIso U⟩⟩
  obtain ⟨Y, ⟨eY⟩⟩ : ∃ Y, Nonempty (L.obj Y ≅ V) := ⟨L.objPreimage V, ⟨L.objObjPreimageIso V⟩⟩
  have hL : ∀ (Z : (SchemeFlatCochain.sourceData R').flatKFlat.FullSubcategory) (j : ℤ),
      Nonempty ((DerivedCategory.homologyFunctor A j).obj (L.obj Z) ≅ Z.obj.homology j) :=
    fun Z j => ⟨(DerivedCategory.homologyFunctor A j).mapIso
        ((DerivedCategory.quotientCompQhIso A).app Z.obj) ≪≫
      (DerivedCategory.homologyFunctorFactors A j).app Z.obj⟩
  have hXh : ∀ j : ℤ, (X.obj.homology j).IsQuasicoherent := fun j => by
    obtain ⟨h⟩ := hL X j
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf R')).prop_of_iso
      ((DerivedCategory.homologyFunctor A j).mapIso eX.symm ≪≫ h) (hU j)
  have hYh : ∀ j : ℤ, (Y.obj.homology j).IsQuasicoherent := fun j => by
    obtain ⟨h⟩ := hL Y j
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf R')).prop_of_iso
      ((DerivedCategory.homologyFunctor A j).mapIso eY.symm ≪≫ h) (hV j)
  -- the derived tensor product is computed by the total tensor of the models
  have eT : L.obj X ⊗ L.obj Y ≅ L.obj (X ⊗ Y) := by
    have : X.obj.IsKFlat := X.property.1
    letI := derivedTensorKFlatModelMonoidalLift R' X.obj X.property.2
    exact (Localization.Lifting.iso L W (MonoidalCategory.tensorLeft X ⋙ L)
      (MonoidalCategory.tensorLeft (L.obj X))).app Y
  have key : ((HomologicalComplex.tensorObj X.obj Y.obj).homology i).IsQuasicoherent := by
    -- transport to `R` along restriction of scalars
    let E := sheafRestrictEquiv.{v} e
    let F : A ⥤ B := E.functor
    let G : B ⥤ A := E.inverse
    have : F.IsEquivalence := E.isEquivalence_functor
    have : G.IsEquivalence := E.isEquivalence_inverse
    have : F.Additive := Functor.additive_of_preserves_binary_products F
    have : G.Additive := Functor.additive_of_preserves_binary_products G
    let μ : ∀ M N : A, F.obj (M ⊗ N) ≅ F.obj M ⊗ F.obj N :=
      fun M N => sheafRestrictTensorIso e M N
    have eTot : ∀ K K' : CochainComplex A ℤ,
        Nonempty ((F.mapHomologicalComplex c).obj (HomologicalComplex.tensorObj K K') ≅
          HomologicalComplex.tensorObj ((F.mapHomologicalComplex c).obj K)
            ((F.mapHomologicalComplex c).obj K')) := fun K K' =>
      ⟨Stacks.CategoryTheory.Functor.mapBifunctorTotalIso (curriedTensor A) (curriedTensor B)
        F F F μ c c c
        (fun {a a'} f b => by
          simpa [μ, F, E, sheafRestrictEquiv] using
            (sheafRestrictTensorIso_natural_left e f b).symm)
        (fun a {b b'} g => by
          simpa [μ, F, E, sheafRestrictEquiv] using
            (sheafRestrictTensorIso_natural_right e a g).symm)
        K K'⟩
    have hKF : ∀ K : CochainComplex A ℤ, K.IsKFlat →
        CochainComplex.IsKFlat
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
      intro K hK
      constructor
      intro Z hZ
      let Z' := (G.mapHomologicalComplex c).obj Z
      have hZ' : Z'.Acyclic := fun n =>
        (G.mapHomologicalComplex_obj_exactAt_iff Z n).2 ((hZ n).map G)
      have hT := hK.acyclic_tensor Z' hZ'
      have hFT : ((F.mapHomologicalComplex c).obj
          (HomologicalComplex.tensorObj K Z')).Acyclic := fun n =>
        (F.mapHomologicalComplex_obj_exactAt_iff _ n).2 ((hT n).map F)
      have eZ : (F.mapHomologicalComplex c).obj Z' ≅ Z :=
        HomologicalComplex.Hom.isoOfComponents (fun n => E.counitIso.app (Z.X n))
          (fun i j _ => (E.counitIso.hom.naturality (Z.d i j)).symm)
      obtain ⟨eq⟩ := eTot K Z'
      intro n
      exact ExactAt.of_iso (hFT n) (eq ≪≫
        (((curriedTensor B).map₂CochainComplex).obj
          ((F.mapHomologicalComplex c).obj K)).mapIso eZ)
    have hFl : ∀ M : A, Flat R' M → Flat R (F.obj M) := by
      intro M hM
      have h : G ⋙ tensorLeft M ⋙ F ≅ tensorLeft (F.obj M) :=
        NatIso.ofComponents (fun N => μ M (G.obj N) ≪≫
          whiskerLeftIso (F.obj M) (E.counitIso.app N)) (fun {N N'} f => by
            have nr : (μ M (G.obj N)).hom ≫ F.obj M ◁ F.map (G.map f) =
                F.map (M ◁ G.map f) ≫ (μ M (G.obj N')).hom := by
              simpa [μ, F, E, sheafRestrictEquiv] using
                sheafRestrictTensorIso_natural_right e M (G.map f)
            have nc : F.map (G.map f) ≫ E.counitIso.hom.app N' = E.counitIso.hom.app N ≫ f :=
              E.counitIso.hom.naturality f
            change F.map (M ◁ G.map f) ≫ (μ M (G.obj N')).hom ≫ F.obj M ◁ E.counitIso.hom.app N' =
              ((μ M (G.obj N)).hom ≫ F.obj M ◁ E.counitIso.hom.app N) ≫ F.obj M ◁ f
            rw [← Category.assoc, ← nr, Category.assoc, Category.assoc, ← whiskerLeft_comp,
              ← whiskerLeft_comp, nc])
      change exactFunctor _ _ (tensorLeft M) at hM
      change exactFunctor _ _ (tensorLeft (F.obj M))
      have := exactFunctor.preservesFiniteLimits hM
      have := exactFunctor.preservesFiniteColimits hM
      exact ⟨preservesFiniteLimits_of_natIso h, preservesFiniteColimits_of_natIso h⟩
    have hFh : ∀ K : CochainComplex A ℤ, (∀ j : ℤ, (K.homology j).IsQuasicoherent) →
        ∀ j : ℤ, (((F.mapHomologicalComplex c).obj K).homology j).IsQuasicoherent := by
      intro K hK j
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
        ((K.sc j).mapHomologyIso F).symm (isQuasicoherent_restrictScalars_of_iso e (hK j))
    have hFQ := hR _ _ (hKF X.obj X.property.1) (fun n => hFl _ (X.property.2 n))
      (hKF Y.obj Y.property.1) (fun n => hFl _ (Y.property.2 n)) (hFh _ hXh) (hFh _ hYh) i
    let T := HomologicalComplex.tensorObj X.obj Y.obj
    have hFT : (F.obj (T.homology i)).IsQuasicoherent := by
      obtain ⟨eq⟩ := eTot X.obj Y.obj
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf R)).prop_of_iso
        ((HomologicalComplex.homologyFunctor B c i).mapIso eq.symm ≪≫
          (T.sc i).mapHomologyIso F) hFQ
    exact (SheafOfModules.isQuasicoherent (ringCatSheaf R')).prop_of_iso
      (E.unitIso.app (T.homology i)).symm (isQuasicoherent_restrictScalars_of_iso e.symm hFT)
  obtain ⟨h⟩ := hL (X ⊗ Y) i
  exact (SheafOfModules.isQuasicoherent (ringCatSheaf R')).prop_of_iso
    (h.symm ≪≫ (DerivedCategory.homologyFunctor A i).mapIso
      (eT.symm ≪≫ MonoidalCategory.tensorIso eX eY)) key

end HodgeAtoms.Stack
