module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.universe_lift_main
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.unlift_both
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.id_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_bundle_translation_quotient_is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import StacksFrontier.CategoryTheory.Sites.UniverseLiftInjective
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

/-- Assembly of the chart-slice comparison from the site transport, the universe lift,
the both-lift unlift lemma and the identity-precomposition lemma. -/
theorem csa_assembly {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {A B : Sheaf J AddCommGrpCat.{0}} (d : A ⟶ B)
    {K : Type 1} [Category.{1} K] {JK : GrothendieckTopology K}
    (Θ : C ⥤ K) [Θ.IsEquivalence] (hJ : Θ.inducedTopology JK = J)
    {AK BK : Sheaf JK AddCommGrpCat.{1}} (dK : AK ⟶ BK)
    [∀ U : LocallyDiscrete Cᵒᵖ,
      LocallySmall.{0} ((abelianQuotientStack J A B d).obj U)]
    (a : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj A).obj ≅
      Θ.op ⋙ AK.obj)
    (b : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).obj B).obj ≅
      Θ.op ⋙ BK.obj)
    (h : ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map d).hom ≫ b.hom =
      a.hom ≫ Functor.whiskerLeft Θ.op dK.hom)
    (QW Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0, 1})
    (hcoh : ∃ η : (QW.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2} ⟶
        Θ.op.toPseudofunctor.comp (abelianQuotientStack JK AK BK dK),
      ∀ t : C, (η.app ⟨op t⟩).toFunctor.IsEquivalence)
    (hβ : ∃ β : Pseudofunctor.shrinkHoms.{0} (abelianQuotientStack J A B d) ⟶
        (𝟭 C).op.toPseudofunctor.comp Q,
      ∀ t : C, (β.app ⟨op t⟩).toFunctor.IsEquivalence) :
    ∃ η : QW ⟶ Q, ∀ t : C, (η.app ⟨op t⟩).toFunctor.IsEquivalence := by
  obtain ⟨η₁, h₁⟩ := hcoh
  obtain ⟨η₂, h₂⟩ := csa_siteTransport1 Θ hJ dK
    ((Stacks.Sheaves.UniverseLift.uliftSheafFunctor.{1} J).map d) a b h
  obtain ⟨η₃, h₃⟩ := csa_universeLift (J := J) d
  obtain ⟨β, h₄⟩ := hβ
  obtain ⟨ι, h₅⟩ := exists_strongTrans_id_precomp Q
  have : ∀ x, (η₃.app x).toFunctor.IsEquivalence := fun x => h₃ x.as.unop
  let E := η₃.equivalenceOfIsEquivalence
  have hE : ∀ x, (E.inv.app x).toFunctor.IsEquivalence := fun x => by
    have : (E.inv.app x).toFunctor = (η₃.app x).toFunctor.inv := by
      rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
      rfl
    rw [this]
    infer_instance
  obtain ⟨η₀, h₀⟩ := exists_strongTrans_of_universeLift_both (η₁ ≫ η₂ ≫ E.inv) (fun t => by
    have := h₁ t
    have := h₂ t
    have := hE ⟨op t⟩
    exact inferInstanceAs ((η₁.app ⟨op t⟩).toFunctor ⋙ (η₂.app ⟨op t⟩).toFunctor ⋙
      (E.inv.app ⟨op t⟩).toFunctor).IsEquivalence)
  refine ⟨η₀ ≫ β ≫ ι, fun t => ?_⟩
  have := h₀ t
  have := h₄ t
  have := h₅ t
  exact inferInstanceAs ((η₀.app ⟨op t⟩).toFunctor ⋙ (β.app ⟨op t⟩).toFunctor ⋙
    (ι.app ⟨op t⟩).toFunctor).IsEquivalence

end HodgeAtoms.Stack
