module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
public import TauCeti.Algebra.Homology.InternalHomComplex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_right_derived
import TauCeti.Algebra.Homology.InternalHomComplex.Adjunction
import TauCeti.Algebra.Homology.InternalHomComplex.KInjective
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Yoneda
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Generator.Basic

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

universe u w

/-- The complex model of the derived internal Hom into a fixed object `E`: if `I` is a
K-injective complex with an isomorphism `E ≅ Q.obj I`, then for any closed structure on the
derived category compatible with `derived_monoidal_structure R`, the derived image of the
internal Hom complex into `I` is naturally isomorphic to the contravariant derived internal Hom
into `E`. -/
theorem derivedSheafDual_complex_model
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (I : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    [CochainComplex.IsKInjective I]
    (E : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))
    (eI : E ≅ (DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))).obj I) :
    letI := derived_monoidal_structure R
    ∀ [MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))],
      Nonempty ((TauCeti.internalHomComplexFunctor
            (SheafOfModules.{u} (ringCatSheaf R))).flip.obj I ⋙
            DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R)) ≅
          (DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))).op ⋙
            (MonoidalClosed.internalHom.flip).obj E) := by
  intro _instD
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  let Q := DerivedCategory.Q (C := A)
  letI : MonoidalClosed (CochainComplex A ℤ) :=
    { closed := fun X =>
        { rightAdj := (TauCeti.internalHomComplexFunctor A).obj (op X)
          adj := TauCeti.tensorLeftInternalHomComplexAdjunction X } }
  obtain ⟨α, hα⟩ :=
    derivedSheafDual_alpha_exists_of_iso (R := R) (I := I) (E := E) (eI := eI)
  have hFlatSep : CategoryTheory.ObjectProperty.IsSeparating (fun G : A => Flat R G) := by
    refine (SheafOfModules.isSeparating_freeYonedaFunctor (ringCatSheaf R)).of_le ?_
    intro G hG
    cases hG with
    | mk X =>
        exact ⟨SheafOfModules.preservesFiniteLimits_tensorLeft_freeYonedaFunctor_obj (R := R) X,
          inferInstance⟩
  have hFlatAcyc : ∀ G : A, Flat R G →
      ∀ X : CochainComplex A ℤ, X.Acyclic →
        (((tensorRight G).mapHomologicalComplex (ComplexShape.up ℤ)).obj X).Acyclic := by
    intro G hG X hX
    have : PreservesFiniteLimits (tensorLeft G) := hG.1
    have : PreservesFiniteColimits (tensorLeft G) := hG.2
    exact HomologicalComplex.Acyclic.mapHomologicalComplex_tensorRight hX G
  have hpre : ∀ (M X Y : CochainComplex A ℤ) (f : X ⟶ Y),
      (MonoidalClosed.pre f).app M = TauCeti.internalHomComplexPrecomp f M := by
    intro M X Y f
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre]
    let L := (ihom Y).obj M
    let g : (Y ⊗ L) ⟶ M :=
      (TauCeti.tensorObjInternalHomComplexHomEquiv Y L M).symm (𝟙 L)
    have hcounit : (ihom.ev Y).app M = g := by
      symm
      have h' := CategoryTheory.Adjunction.homEquiv_symm_apply (ihom.adjunction Y) L M (𝟙 L)
      rw [show ihom.adjunction Y = TauCeti.tensorLeftInternalHomComplexAdjunction Y from rfl]
        at h'
      rw [TauCeti.tensorLeftInternalHomComplexAdjunction_homEquiv] at h'
      change (TauCeti.tensorObjInternalHomComplexHomEquiv Y L M).symm (𝟙 L) =
        (TauCeti.tensorLeftInternalHomComplexAdjunction Y).counit.app M
      rw [show (tensorLeft Y).map (𝟙 L) = 𝟙 ((tensorLeft Y).obj L) from
        CategoryTheory.Functor.map_id (tensorLeft Y) L] at h'
      rw [Category.id_comp] at h'
      exact h'
    have hnat := TauCeti.tensorObjInternalHomComplexHomEquiv_naturality_fst
      (K := Y) (L := L) (M := M) (K' := X) f g
    have hval : (TauCeti.tensorObjInternalHomComplexHomEquiv Y L M) g = 𝟙 L :=
      Equiv.apply_symm_apply (TauCeti.tensorObjInternalHomComplexHomEquiv Y L M) (𝟙 L)
    rw [hval, Category.id_comp] at hnat
    rw [hcounit]
    change HomologicalComplex.tensorHom f (𝟙 L) ≫ g =
      uncurry (TauCeti.internalHomComplexPrecomp f M)
    have hun : uncurry (TauCeti.internalHomComplexPrecomp f M) =
        (TauCeti.tensorObjInternalHomComplexHomEquiv X L M).symm
          (TauCeti.internalHomComplexPrecomp f M) := by
      change ((ihom.adjunction X).homEquiv L M).symm _ = _
      rw [show ihom.adjunction X = TauCeti.tensorLeftInternalHomComplexAdjunction X from rfl]
      rw [TauCeti.tensorLeftInternalHomComplexAdjunction_homEquiv]
      rfl
    rw [hun, ← hnat]
    exact (Equiv.symm_apply_apply (TauCeti.tensorObjInternalHomComplexHomEquiv X L M)
      (HomologicalComplex.tensorHom f (𝟙 L) ≫ g)).symm
  let eC : (MonoidalClosed.internalHom.flip).obj I ≅
      (TauCeti.internalHomComplexFunctor A).flip.obj I :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun {X Y} f => by
      change ((MonoidalClosed.internalHom.flip).obj I).map f =
        ((TauCeti.internalHomComplexFunctor A).flip.obj I).map f
      exact hpre I Y.unop X.unop f.unop)
  have hα_iso_all : ∀ K : CochainComplex A ℤ, IsIso (α.app (op K)) := by
    intro K
    obtain ⟨S⟩ := (FlatKResolution.exists R).1 K
    let s : S.P ⟶ K := S.toK
    haveI hs_qi : QuasiIso s := S.quasi_iso
    have hαP : IsIso (α.app (op S.P)) := hα S.P S.kFlat S.flat_terms
    have hqi : QuasiIso (TauCeti.internalHomComplexPrecomp s I) :=
      TauCeti.quasiIso_internalHomComplexPrecomp (P := fun G : A => Flat R G)
        hFlatSep hFlatAcyc s I
    let F : (CochainComplex A ℤ)ᵒᵖ ⥤ DerivedCategory A :=
      (MonoidalClosed.internalHom.flip).obj I ⋙ Q
    let G : (CochainComplex A ℤ)ᵒᵖ ⥤ DerivedCategory A :=
      Q.op ⋙ (MonoidalClosed.internalHom.flip).obj E
    have hFmap : F.map s.op = Q.map (TauCeti.internalHomComplexPrecomp s I) := by
      change Q.map (((MonoidalClosed.internalHom.flip).obj I).map s.op) = _
      congr 1
      exact hpre I S.P K s
    haveI : IsIso (Q.map s) :=
      Localization.inverts Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) s S.quasi_iso
    haveI : IsIso (Q.map s).op := (CategoryTheory.isIso_op_iff (Q.map s)).2 inferInstance
    have hGmap : G.map s.op = ((MonoidalClosed.internalHom.flip).obj E).map (Q.map s).op := rfl
    haveI : IsIso (G.map s.op) := by
      rw [hGmap]
      infer_instance
    haveI : IsIso (F.map s.op) := by
      rw [hFmap]
      exact Localization.inverts Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
        (TauCeti.internalHomComplexPrecomp s I) hqi
    haveI : IsIso (α.app (op S.P)) := hαP
    haveI hcomp : IsIso (α.app (op K) ≫ G.map s.op) := by
      rw [← α.naturality s.op]
      infer_instance
    exact IsIso.of_isIso_comp_right (α.app (op K)) (G.map s.op)
  have hα_app : ∀ X : (CochainComplex A ℤ)ᵒᵖ, IsIso (α.app X) := by
    intro X
    cases X with
    | op K => exact hα_iso_all K
  haveI : IsIso α := NatIso.isIso_of_isIso_app α
  let αIso : ((MonoidalClosed.internalHom.flip).obj I ⋙ Q) ≅
      (Q.op ⋙ (MonoidalClosed.internalHom.flip).obj E) := asIso α
  exact ⟨Functor.isoWhiskerRight eC.symm Q ≪≫ αIso⟩

end HodgeAtoms
