module
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange
import TauCeti.AlgebraicGeometry.NormalCone.Pullback
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

attribute [local instance] CategoryTheory.uliftCategory

open AlgebraicGeometry CategoryTheory Limits Polynomial

open TauCeti.AlgebraicGeometry in
private theorem normalConeAlgebra_openRestrict {U P : Scheme.{u}}
    (i : U ⟶ P) [IsClosedImmersion i] (W : P.Opens) :
    Nonempty (Over.mk (i ∣_ W).normalConeToBase ≅ Over.mk
      ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        ((GradedQuasicoherentAlgebra.pullback (i ⁻¹ᵁ W).ι).obj i.normalConeAlgebra)).obj.relativeSpecToBase)) := by
  -- Step 1: iso of graded quasi-coherent algebras on `i⁻¹ᵁ W`: the comparison of normal cone
  -- algebras under the base change along the open immersion `W.ι` is an isomorphism (its only
  -- non-isomorphic factor is the Rees algebra comparison along the flat morphism of coborder
  -- ranges, whose homogeneous components are the `pullbackSheafHom` comparisons of the flat
  -- open immersion, hence isomorphisms).
  have hAlg : Nonempty ((i ∣_ W).normalConeAlgebra ≅
      (GradedQuasicoherentAlgebra.pullback (i ⁻¹ᵁ W).ι).obj i.normalConeAlgebra) := by
    -- The base-change square of the restricted immersion.
    have hPB : IsPullback (i ∣_ W) (i ⁻¹ᵁ W).ι W.ι i :=
      AlgebraicGeometry.isPullback_morphismRestrict i W
    -- The comparison of normal cone algebras under the flat base change is an isomorphism.
    exact ⟨(asIso (Scheme.Hom.normalConeAlgebraPullbackHom hPB)).symm⟩
  -- Step 2: apply the relative spectrum functor.
  obtain ⟨α⟩ := hAlg
  have hSpec := (relativeSpec (i ⁻¹ᵁ W : Scheme.{u})).mapIso
    ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.mapIso α).op)
  have hw : hSpec.symm.hom.left ≫
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        ((GradedQuasicoherentAlgebra.pullback (i ⁻¹ᵁ W).ι).obj i.normalConeAlgebra)).obj.relativeSpecToBase =
      (i ∣_ W).normalConeToBase :=
    hSpec.symm.hom.w
  have hLeftIso : IsIso hSpec.symm.hom.left := by
    have h : IsIso ((MorphismProperty.Over.forget
        (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ (i ⁻¹ᵁ W : Scheme.{u}) ⋙
          CategoryTheory.Over.forget (i ⁻¹ᵁ W : Scheme.{u})).map hSpec.symm.hom) :=
      Functor.map_isIso _ _
    change IsIso hSpec.symm.hom.left at h
    exact h
  let eLeft :
      ((relativeSpec (i ⁻¹ᵁ W : Scheme.{u})).obj
        (Opposite.op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
          (Scheme.Hom.normalConeAlgebra (i ∣_ W))))).left ≅
      ((relativeSpec (i ⁻¹ᵁ W : Scheme.{u})).obj
        (Opposite.op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
          ((GradedQuasicoherentAlgebra.pullback (i ⁻¹ᵁ W).ι).obj i.normalConeAlgebra)))).left :=
    asIso hSpec.symm.hom.left
  exact ⟨Over.isoMk eLeft hw⟩

open TauCeti.AlgebraicGeometry in
private theorem relativeSpec_openRestrict {X : Scheme.{u}} (A : GradedQuasicoherentAlgebra X)
    (V : X.Opens) :
    Nonempty (Over.mk
        ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
          ((GradedQuasicoherentAlgebra.pullback V.ι).obj A)).obj.relativeSpecToBase) ≅
      Over.mk ((Over.mk
        ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A).obj.relativeSpecToBase)).hom ∣_ V)) := by
  let B := GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj A
  let eQ := (GradedQuasicoherentAlgebra.pullbackToQuasicoherentAlgebraIso V.ι).app A
  let eSpec := (relativeSpec V).mapIso eQ.op ≪≫ relativeSpecPullbackIso B V.ι
  have hSpec :
      eSpec.hom.left ≫ pullback.snd B.obj.relativeSpecToBase V.ι =
        ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
          ((GradedQuasicoherentAlgebra.pullback V.ι).obj A)).obj.relativeSpecToBase) :=
    eSpec.hom.w
  have hLeftIso : IsIso eSpec.hom.left := by
    have h : IsIso ((MorphismProperty.Over.forget
        (@IsAffineHom : MorphismProperty Scheme.{u}) ⊤ (V : Scheme.{u}) ⋙
          CategoryTheory.Over.forget (V : Scheme.{u})).map eSpec.hom) :=
      Functor.map_isIso _ _
    change IsIso eSpec.hom.left at h
    exact h
  let eLeft :
      ((relativeSpec V).obj (Opposite.op
        (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
          ((GradedQuasicoherentAlgebra.pullback V.ι).obj A)))).left ≅
      ((baseChangeAffineSchemeOver V.ι).obj
        ((relativeSpec X).obj (Opposite.op B))).left :=
    asIso eSpec.hom.left
  let eOver :
      Over.mk ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        ((GradedQuasicoherentAlgebra.pullback V.ι).obj A)).obj.relativeSpecToBase) ≅
      Over.mk (pullback.snd B.obj.relativeSpecToBase V.ι) :=
    Over.isoMk eLeft hSpec
  let hRestrict := AlgebraicGeometry.isPullback_morphismRestrict
    B.obj.relativeSpecToBase V
  let eRestrictLeft := hRestrict.isoPullback ≪≫
    pullbackSymmetry V.ι B.obj.relativeSpecToBase
  have hRestrictOver :
      eRestrictLeft.hom ≫ pullback.snd B.obj.relativeSpecToBase V.ι =
        B.obj.relativeSpecToBase ∣_ V := by
    change hRestrict.isoPullback.hom ≫
        (pullbackSymmetry V.ι B.obj.relativeSpecToBase).hom ≫
        pullback.snd B.obj.relativeSpecToBase V.ι = B.obj.relativeSpecToBase ∣_ V
    rw [pullbackSymmetry_hom_comp_snd]
    exact IsPullback.isoPullback_hom_fst hRestrict
  let eRestrict' :
      Over.mk (B.obj.relativeSpecToBase ∣_ V) ≅
        Over.mk (pullback.snd B.obj.relativeSpecToBase V.ι) :=
    Over.isoMk eRestrictLeft hRestrictOver
  let eRestrict :
      Over.mk ((Over.mk B.obj.relativeSpecToBase).hom ∣_ V) ≅
        Over.mk (pullback.snd B.obj.relativeSpecToBase V.ι) := by
    simpa using eRestrict'
  exact ⟨eOver ≪≫ eRestrict.symm⟩

section
variable {P : Scheme.{u}}


/-- Compatibility with restriction to open subsets of `P`: the cone of the restricted closed
immersion `i ∣_ W : i⁻¹W → W` is isomorphic, over `i⁻¹W`, to the part of `C_{U/P}` lying over
`i⁻¹W`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.restriction_compatibility"]
theorem normalCone_restrict {U : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] (W : P.Opens) :
    Nonempty ((Over.mk (i ∣_ W).normalConeToBase) ≅ Over.mk (((Over.mk i.normalConeToBase)).hom ∣_ (i ⁻¹ᵁ W))) := by
  obtain ⟨e₁⟩ := normalConeAlgebra_openRestrict i W
  obtain ⟨e₂⟩ := relativeSpec_openRestrict i.normalConeAlgebra (i ⁻¹ᵁ W)
  rw [i.normalConeToBase_eq_relativeSpecToBase]
  exact ⟨e₁ ≪≫ e₂⟩

end

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
