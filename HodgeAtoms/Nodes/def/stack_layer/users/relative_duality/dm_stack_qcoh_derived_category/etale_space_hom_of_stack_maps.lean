module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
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

/-- If algebraic spaces `A` and `B` have representable étale maps `a` and `c` to a stack
`W`, and `a` is isomorphic to `c` precomposed with the map of stacks induced by
`φ : A ⟶ B`, then `φ` is an étale morphism of algebraic spaces. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps"]
theorem isEtaleSpaceHom_of_stackMaps_repEtale {A B : AlgSpace.{u}} {W : SchPseudofunctor.{u}}
    (φ : A ⟶ B) (a : (ofAlgSpace A).toSchPseudofunctor ⟶ W)
    (c : (ofAlgSpace B).toSchPseudofunctor ⟶ W)
    (e : a ≅ CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom ≫ c)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hc : IsRepresentableWith (HoldsViaSome @Etale) c) :
    IsEtaleSpaceHom φ := by
  let U₀ : AlgebraicSpaceEtaleObject W := ⟨A, a, ha⟩
  let V₀ : AlgebraicSpaceEtaleObject W := ⟨B, c, hc⟩
  let f₀ : U₀ ⟶ V₀ := ⟨φ, e⟩
  rw [isEtaleSpaceHom_iff]
  refine ⟨fun T => (ofAlgSpace A).isGroupoid T, fun T => (ofAlgSpace B).isGroupoid T,
    fun T t => ?_⟩
  obtain ⟨RU, hU⟩ := ha.2.2 T (t ≫ c)
  obtain ⟨RV, hV⟩ := hc.2.2 T (t ≫ c)
  obtain ⟨ψ, σ, eP, h₁, h₂, h₃⟩ := chartHom_sectionPresentation a c φ
    (EtaleSiteHom.α f₀) (fun k x => EtaleSiteHom.α_naturality f₀ k x) t RU RV
  have hq := holdsViaSome_etale_of_section_pullback RV.isAlgebraicSpace RU.toBase RV.toBase
    ψ σ _ eP h₁ h₂ h₃ hU hV
  obtain ⟨R, eR, hb⟩ := exists_spaceRep_toBase_eq (X := A) (Y := B)
    (m := CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom) (t := t)
    (isAlgebraicSpace_pullback φ.hom (homOfStrongTrans t)
      A.property (IsAlgebraicSpace.yoneda_obj T) B.property)
    (IsPullback.of_hasPullback φ.hom (homOfStrongTrans t))
  refine ⟨R, ?_⟩
  have key : ∀ {S : SchemePresheaf.{u}}
      (eS : S = pullback φ.hom (homOfStrongTrans t)),
      HoldsViaSome @Etale (eqToHom eS ≫ pullback.snd φ.hom (homOfStrongTrans t)) := by
    rintro S rfl
    rw [eqToHom_refl, Category.id_comp]
    exact hq
  rw [hb]
  exact key eR

end HodgeAtoms.Stack
