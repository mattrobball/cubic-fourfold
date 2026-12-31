module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space
public import HodgeAtoms.Nodes.def.stack_layer.representation_projection
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation_maps
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation_fiber_product

/-!
# A morphism of charts as a base change of a section

For charts `a : h_A ⟶ X`, `c : h_B ⟶ X` and a morphism `φ : A ⟶ B` over `X`, the base change of
`φ` along `t : h_T ⟶ h_B` is the fibre product of the induced map `A ×_X T ⟶ B ×_X T` with the
section of `B ×_X T ⟶ T` given by `t`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `a : h_A ⟶ X` and `c : h_B ⟶ X` be morphisms from the stacks of algebraic spaces to a
pseudofunctor `X`, and `φ : A ⟶ B` a morphism with isomorphisms `a(x) ≅ c(φ x)` natural in the
test scheme. For `t : h_T ⟶ h_B` and spaces `RU`, `RV` representing `A ×_X h_T` and `B ×_X h_T`
along `t` followed by `c`, there are a map `ψ : RU ⟶ RV` over `T` and a section `σ` of
`RV ⟶ T` such that `A ×_B h_T` is, over `T`, the fibre product of `ψ` and `σ`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation"]
theorem chartHom_sectionPresentation {X : SchPseudofunctor.{u}} {A B : AlgSpace.{u}}
    (a : (ofAlgSpace A).toSchPseudofunctor ⟶ X) (c : (ofAlgSpace B).toSchPseudofunctor ⟶ X)
    (φ : A ⟶ B)
    (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : A.obj.obj T),
      (a.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (c.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T x))))
    (hα : ∀ {T T' : Scheme.{u}ᵒᵖ} (k : T ⟶ T') (x : A.obj.obj T),
      (a.naturality k.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.map k.toLoc).toFunctor.map (α T x).hom =
        (α T' (A.obj.map k x)).hom ≫
          (c.app ⟨T'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply φ.hom k x⟩ :
              (ULift.up (Discrete.mk (φ.hom.app T' (A.obj.map k x)))) ⟶
                (ULift.up (Discrete.mk (B.obj.map k (φ.hom.app T x))))) ≫
          (c.naturality k.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (φ.hom.app T x))))
    {T : Scheme.{u}} (t : (schemeStack T).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor)
    (RU : SpaceRep a (t ≫ c)) (RV : SpaceRep c (t ≫ c)) :
    ∃ (ψ : RU.space ⟶ RV.space) (σ : yoneda.obj T ⟶ RV.space)
      (eP : pullback φ.hom (homOfStrongTrans t) ≅ pullback ψ σ),
      ψ ≫ RV.toBase = RU.toBase ∧ σ ≫ RV.toBase = 𝟙 (yoneda.obj T) ∧
        eP.hom ≫ pullback.snd ψ σ = pullback.snd φ.hom (homOfStrongTrans t) := by
  obtain ⟨ψ, σ, hψ, hσ, hψPoint, hσPoint⟩ :=
    chartHom_sectionPresentation_maps a c φ α hα t RU RV
  obtain ⟨eP, heP⟩ :=
    chartHom_sectionPresentation_fiberProduct a c φ α t RU RV ψ σ hψ hσ hψPoint hσPoint
  exact ⟨ψ, σ, eP, hψ, hσ, heP⟩

end HodgeAtoms.Stack
