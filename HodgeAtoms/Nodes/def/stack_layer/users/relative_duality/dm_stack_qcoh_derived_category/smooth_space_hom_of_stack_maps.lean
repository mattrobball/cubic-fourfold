module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.smooth_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory ZeroObject Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The strong transformation induced by an isomorphism of algebraic spaces is
representable by algebraic spaces with smooth projections. -/
theorem isRepresentableWithSmooth_ofPresheafMap_iso {A B : AlgSpace.{u}} (ψ : A ≅ B) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ψ.hom.hom) := by
  refine ⟨fun T => (ofAlgSpace A).isGroupoid T, fun T => (ofAlgSpace B).isGroupoid T,
    fun T t => ?_⟩
  obtain ⟨R, eR, hb⟩ := exists_spaceRep_toBase_eq (X := A) (Y := B)
    (m := CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} ψ.hom.hom) (t := t)
    (isAlgebraicSpace_pullback ψ.hom.hom (homOfStrongTrans t)
      A.property (IsAlgebraicSpace.yoneda_obj T) B.property)
    (IsPullback.of_hasPullback ψ.hom.hom (homOfStrongTrans t))
  refine ⟨R, ?_⟩
  have key : ∀ {S : SchemePresheaf.{u}}
      (hS : IsAlgebraicSpace S) (eS : S = pullback ψ.hom.hom (homOfStrongTrans t)),
      HoldsViaSome @Smooth (eqToHom eS ≫ pullback.snd ψ.hom.hom (homOfStrongTrans t)) := by
    rintro S hS rfl
    rw [eqToHom_refl, Category.id_comp]
    have hq : IsIso (pullback.snd ψ.hom.hom (homOfStrongTrans t)) := inferInstance
    obtain ⟨U0, a0, ha0⟩ := hS.exists_etaleAtlas
    refine ⟨⟨U0, a0, ha0⟩, ?_⟩
    have het : Etale (yoneda.preimage (a0 ≫ pullback.snd ψ.hom.hom (homOfStrongTrans t))) := by
      apply (MorphismProperty.relative_map_iff (F := yoneda) (P := @Etale)).mp
      rw [yoneda.map_preimage]
      have hatlas : EtaleAtlas (a0 ≫ pullback.snd ψ.hom.hom (homOfStrongTrans t)) := by
        have h := ha0.comp_iso (asIso (pullback.snd ψ.hom.hom (homOfStrongTrans t)))
        simpa using h
      exact hatlas.etale
    have : Etale (yoneda.preimage (a0 ≫ pullback.snd ψ.hom.hom (homOfStrongTrans t))) := het
    exact inferInstanceAs (Smooth (yoneda.preimage (a0 ≫ pullback.snd ψ.hom.hom (homOfStrongTrans t))))
  exact hb ▸ key R.isAlgebraicSpace eR

/-- If algebraic spaces `A` and `B` have a representable smooth map `a` and a
representable étale map `c` to a stack `W`, and `a` is isomorphic to `c` precomposed
with the map of stacks induced by `φ : A ⟶ B`, then the map of stacks induced by `φ`
is representable with smooth projections. Smooth analogue of
`isEtaleSpaceHom_of_stackMaps_repEtale`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.smooth_space_hom_of_stack_maps"]
theorem isRepresentableWithSmooth_of_stackMaps {A B : AlgSpace.{u}} {W : SchPseudofunctor.{u}}
    (φ : A ⟶ B) (a : (ofAlgSpace A).toSchPseudofunctor ⟶ W)
    (c : (ofAlgSpace B).toSchPseudofunctor ⟶ W)
    (e : a ≅ CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} φ.hom ≫ c)
    (ha : IsRepresentableWith (HoldsViaSome @Smooth) a)
    (hc : IsRepresentableWith (HoldsViaSome @Etale) c) :
    IsRepresentableWith (HoldsViaSome @Smooth)
      (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} φ.hom) := by
  have hcS : IsRepresentableWith (HoldsViaSome @Smooth) c := by
    refine ⟨hc.1, hc.2.1, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hc.2.2 T t
    refine ⟨R, ?_⟩
    obtain ⟨π, hπ⟩ := hR
    refine ⟨π, ?_⟩
    have := hπ
    exact inferInstanceAs (Smooth (yoneda.preimage (π.a ≫ R.toBase)))
  let U₀ : AlgebraicSpaceEtaleObject W @Smooth := ⟨A, a, ha⟩
  let V₀ : AlgebraicSpaceEtaleObject W @Smooth := ⟨B, c, hcS⟩
  let f₀ : U₀ ⟶ V₀ := ⟨φ, e⟩
  refine ⟨fun T => (ofAlgSpace A).isGroupoid T, fun T => (ofAlgSpace B).isGroupoid T,
    fun T t => ?_⟩
  obtain ⟨RU, hU⟩ := ha.2.2 T (t ≫ c)
  obtain ⟨RV, hV⟩ := hc.2.2 T (t ≫ c)
  obtain ⟨ψ, σ, eP, h₁, h₂, h₃⟩ := chartHom_sectionPresentation a c φ
    (EtaleSiteHom.α f₀) (fun k x => EtaleSiteHom.α_naturality f₀ k x) t RU RV
  have hq := holdsViaSome_smooth_of_section_pullback RV.isAlgebraicSpace RU.toBase RV.toBase
    ψ σ _ eP h₁ h₂ h₃ hU hV
  obtain ⟨R, eR, hb⟩ := exists_spaceRep_toBase_eq (X := A) (Y := B)
    (m := CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} φ.hom) (t := t)
    (isAlgebraicSpace_pullback φ.hom (homOfStrongTrans t)
      A.property (IsAlgebraicSpace.yoneda_obj T) B.property)
    (IsPullback.of_hasPullback φ.hom (homOfStrongTrans t))
  refine ⟨R, ?_⟩
  have key : ∀ {S : SchemePresheaf.{u}}
      (eS : S = pullback φ.hom (homOfStrongTrans t)),
      HoldsViaSome @Smooth (eqToHom eS ≫ pullback.snd φ.hom (homOfStrongTrans t)) := by
    rintro S rfl
    rw [eqToHom_refl, Category.id_comp]
    exact hq
  exact hb ▸ key eR

end HodgeAtoms.Stack
