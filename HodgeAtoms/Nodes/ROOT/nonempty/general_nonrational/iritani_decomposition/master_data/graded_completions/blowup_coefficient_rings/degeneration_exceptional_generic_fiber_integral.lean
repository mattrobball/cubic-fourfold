module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.NormalCone.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The affine projective bundle of the generic fibre sections of the conormal sheaf
plus the trivial summand is integral: the sections form a nonzero free module over the
global sections of the spectrum of the residue field at the generic point (a field),
the trivial summand gives a nonzero section, and the symmetric algebra is a domain. -/
@[blueprint "degeneration_exceptional_generic_fiber_integral"]
theorem degenerationExceptionalGenericFiberIntegral
    {K : Type} [Field K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (_g : degenerationGeometry X I model) :
    AlgebraicGeometry.IsIntegral (affineProjectiveBundle
      Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤)
      Γ((Scheme.Modules.pullback
        (I.subscheme.fromSpecResidueField (genericPoint I.subscheme))).obj
        (@CategoryTheory.Limits.biprod I.subscheme.Modules _ _
          ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules)
          (𝟙_ I.subscheme.Modules)
          (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)), ⊤)) := by
  have hfieldR : IsField
      Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤) := by
    let e := Iso.commRingCatIsoToRingEquiv
      (Scheme.ΓSpecIso (I.subscheme.residueField (genericPoint I.subscheme)))
    refine ⟨⟨0, 1, ?_⟩, mul_comm, ?_⟩
    · intro h
      have h' := congrArg e h
      rw [map_zero, map_one] at h'
      exact zero_ne_one h'
    · intro a ha
      have haκ : e a ≠ 0 := by
        intro h0
        apply ha
        have h1 : e a = e 0 := by simp [h0]
        exact EquivLike.injective e h1
      obtain ⟨b, hb⟩ := (Field.toIsField
        ↥(I.subscheme.residueField (genericPoint I.subscheme))).mul_inv_cancel haκ
      refine ⟨e.symm b, ?_⟩
      apply EquivLike.injective e
      simp [hb]
  haveI : IsDomain
      Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤) :=
    hfieldR.isDomain
  haveI : Nontrivial
      Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤) :=
    hfieldR.nontrivial
  let f := I.subscheme.fromSpecResidueField (genericPoint I.subscheme)
  let P := Scheme.Modules.pullback f
  let S := Scheme.Modules.sectionsFunctor
    (⊤ : (Spec (I.subscheme.residueField (genericPoint I.subscheme))).Opens)
  let s0 : ↥(S.obj (P.obj (𝟙_ I.subscheme.Modules))) :=
    S.map (Scheme.Modules.pullbackObjUnitIso f).inv
      (1 : Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤))
  have hs0 : s0 ≠ 0 := by
    intro h
    have key : S.map (Scheme.Modules.pullbackObjUnitIso f).hom s0 =
        (1 : Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤)) := by
      have hmor : S.map (Scheme.Modules.pullbackObjUnitIso f).inv ≫
            S.map (Scheme.Modules.pullbackObjUnitIso f).hom = 𝟙 _ := by
        rw [← S.map_comp, Iso.inv_hom_id, S.map_id]
      have happ := ConcreteCategory.congr_hom hmor
        (1 : Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤))
      show S.map (Scheme.Modules.pullbackObjUnitIso f).hom
          (S.map (Scheme.Modules.pullbackObjUnitIso f).inv
            (1 : Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤))) =
        (1 : Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤))
      exact happ
    rw [h] at key
    have h01 : (0 : Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤)) =
        1 :=
      (map_zero (ConcreteCategory.hom
        (S.map (Scheme.Modules.pullbackObjUnitIso f).hom))).symm.trans key
    exact zero_ne_one h01
  let inrF : (𝟙_ I.subscheme.Modules) ⟶
        (@CategoryTheory.Limits.biprod I.subscheme.Modules _ _
          ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules)
          (𝟙_ I.subscheme.Modules)
          (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)) :=
    @biprod.inr _ _ _ _ _
      (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)
  let sndF : (@CategoryTheory.Limits.biprod I.subscheme.Modules _ _
          ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules)
          (𝟙_ I.subscheme.Modules)
          (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)) ⟶
        (𝟙_ I.subscheme.Modules) :=
    @biprod.snd _ _ _ _ _
      (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)
  let v0 : Γ((Scheme.Modules.pullback
        (I.subscheme.fromSpecResidueField (genericPoint I.subscheme))).obj
        (@CategoryTheory.Limits.biprod I.subscheme.Modules _ _
          ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules)
          (𝟙_ I.subscheme.Modules)
          (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)), ⊤) :=
    S.map (P.map inrF) s0
  have hv0 : v0 ≠ 0 := by
    intro h
    have hret : inrF ≫ sndF = 𝟙 _ :=
      @biprod.inr_snd _ _ _ _ _
        (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)
    have key : S.map (P.map sndF) v0 = s0 := by
      have hmor : S.map (P.map inrF) ≫ S.map (P.map sndF) = 𝟙 _ := by
        rw [← S.map_comp, ← P.map_comp, hret, P.map_id, S.map_id]
      have happ := ConcreteCategory.congr_hom hmor s0
      show S.map (P.map sndF) (S.map (P.map inrF) s0) = s0
      simpa using happ
    rw [h] at key
    exact hs0 (key.symm.trans (map_zero _))
  haveI : Nontrivial
      Γ((Scheme.Modules.pullback
        (I.subscheme.fromSpecResidueField (genericPoint I.subscheme))).obj
        (@CategoryTheory.Limits.biprod I.subscheme.Modules _ _
          ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules)
          (𝟙_ I.subscheme.Modules)
          (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)), ⊤) :=
    ⟨v0, 0, hv0⟩
  have hfree : Module.Free
      Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤)
      Γ((Scheme.Modules.pullback
        (I.subscheme.fromSpecResidueField (genericPoint I.subscheme))).obj
        (@CategoryTheory.Limits.biprod I.subscheme.Modules _ _
          ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules)
          (𝟙_ I.subscheme.Modules)
          (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)), ⊤) := by
    letI : Field
        Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤) :=
      hfieldR.toField
    exact inferInstance
  haveI := hfree
  have hirr : HomogeneousIdeal.irrelevant (SymmetricAlgebra.grading
      Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤)
      Γ((Scheme.Modules.pullback
        (I.subscheme.fromSpecResidueField (genericPoint I.subscheme))).obj
        (@CategoryTheory.Limits.biprod I.subscheme.Modules _ _
          ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules)
          (𝟙_ I.subscheme.Modules)
          (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)), ⊤)) ≠ ⊥ := by
    intro hbot
    have hmem : SymmetricAlgebra.ι
          Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤)
          Γ((Scheme.Modules.pullback
            (I.subscheme.fromSpecResidueField (genericPoint I.subscheme))).obj
            (@CategoryTheory.Limits.biprod I.subscheme.Modules _ _
              ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules)
              (𝟙_ I.subscheme.Modules)
              (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)), ⊤) v0 ∈
        HomogeneousIdeal.irrelevant (SymmetricAlgebra.grading
          Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤)
          Γ((Scheme.Modules.pullback
            (I.subscheme.fromSpecResidueField (genericPoint I.subscheme))).obj
            (@CategoryTheory.Limits.biprod I.subscheme.Modules _ _
              ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules)
              (𝟙_ I.subscheme.Modules)
              (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)), ⊤)) := by
      refine HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos ?_
      simpa only [SymmetricAlgebra.grading, pow_one] using
        LinearMap.mem_range_self (SymmetricAlgebra.ι
          Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤)
          Γ((Scheme.Modules.pullback
            (I.subscheme.fromSpecResidueField (genericPoint I.subscheme))).obj
            (@CategoryTheory.Limits.biprod I.subscheme.Modules _ _
              ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules)
              (𝟙_ I.subscheme.Modules)
              (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)), ⊤)) v0
    rw [hbot, ← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot,
      Ideal.mem_bot] at hmem
    exact hv0 ((SymmetricAlgebra.ι_injective
      Γ(Spec (I.subscheme.residueField (genericPoint I.subscheme)), ⊤)
      Γ((Scheme.Modules.pullback
        (I.subscheme.fromSpecResidueField (genericPoint I.subscheme))).obj
        (@CategoryTheory.Limits.biprod I.subscheme.Modules _ _
          ((Scheme.Hom.conormal I.subschemeι).obj : I.subscheme.Modules)
          (𝟙_ I.subscheme.Modules)
          (CategoryTheory.Limits.HasBinaryBiproducts.has_binary_biproduct _ _)), ⊤))
      (hmem.trans (map_zero _).symm))
  exact Proj.isIntegral_of_isDomain _ hirr

end HodgeAtoms.BlowupCoefficientRings
