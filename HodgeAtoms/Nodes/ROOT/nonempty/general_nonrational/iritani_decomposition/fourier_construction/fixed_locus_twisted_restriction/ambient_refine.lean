module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_baseCell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_whisker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.DmSquare
universe u
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
open TauCeti.AlgebraicGeometry.Spaces
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))
local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)

set_option cleanup.letToHave false in
/-- Refine the ambient bases at a marked test so that the chosen comparison
of the marked lifts induces the comparison of the new bases. -/
theorem bigJFixed_ambient_refine {B C : StackInGroupoids.{0}}
    {X₁ X₂ D₁ D₂ S : Scheme.{0}} {p : St[B] ⟶ St[C]}
    {w₁ : St[schemeStack X₁] ⟶ St[C]} {w₂ : St[schemeStack X₂] ⟶ St[C]}
    {v₁ : St[schemeStack D₁] ⟶ St[B]} {v₂ : St[schemeStack D₂] ⟶ St[B]}
    {s₁ : D₁ ⟶ X₁} {s₂ : D₂ ⟶ X₂}
    {χ₁ : v₁ ≫ p ≅ sm(s₁;D₁,X₁) ≫ w₁}
    {χ₂ : v₂ ≫ p ≅ sm(s₂;D₂,X₂) ≫ w₂}
    (hC : IsDeligneMumford C)
    (hw₁ : IsRepresentableWith (HoldsViaSome @Etale) w₁)
    (hw₂ : IsRepresentableWith (HoldsViaSome @Etale) w₂)
    (y₁ : S ⟶ D₁) (y₂ : S ⟶ D₂)
    (η : sm(y₁;S,D₁) ≫ v₁ ≅ sm(y₂;S,D₂) ≫ v₂) (x : S) :
    ∃ (R A : CommRingCat.{0}) (e : Spec A ⟶ S) (f₁ : Spec R ⟶ X₁) (f₂ : Spec R ⟶ X₂)
      (δ : Spec A ⟶ Spec R), Etale e ∧ x ∈ Set.range e ∧ Etale f₁ ∧ Etale f₂ ∧
      (e ≫ y₁) ≫ s₁ = δ ≫ f₁ ∧ (e ≫ y₂) ≫ s₂ = δ ≫ f₂ ∧
      ∃ (β : sm(f₁;Spec R,X₁) ≫ w₁ ≅ sm(f₂;Spec R,X₂) ≫ w₂)
        (θ : sm(e ≫ y₁;Spec A,D₁) ≫ v₁ ≅ sm(e ≫ y₂;Spec A,D₂) ≫ v₂),
      (∀ V (t : St[schemeStack (Spec A)].obj V)
        (i : fib[schemeStackMap (e ≫ y₁),V].obj t ⟶ fib[schemeStackMap y₁,V].obj (fib[schemeStackMap e,V].obj t))
        (j : fib[schemeStackMap (e ≫ y₂),V].obj t ⟶ fib[schemeStackMap y₂,V].obj (fib[schemeStackMap e,V].obj t)),
        cellAt θ.hom V t ≫ fib[v₂,V].map j = fib[v₁,V].map i ≫ cellAt η.hom V (fib[schemeStackMap e,V].obj t)) ∧
    (∀ V (t : St[schemeStack (Spec A)].obj V)
      (i : fib[schemeStackMap s₁,V].obj (fib[schemeStackMap (e ≫ y₁),V].obj t) ⟶
        fib[schemeStackMap f₁,V].obj (fib[schemeStackMap δ,V].obj t))
      (j : fib[schemeStackMap s₂,V].obj (fib[schemeStackMap (e ≫ y₂),V].obj t) ⟶
        fib[schemeStackMap f₂,V].obj (fib[schemeStackMap δ,V].obj t)),
      cellAt χ₁.hom V (fib[schemeStackMap (e ≫ y₁),V].obj t) ≫ fib[w₁,V].map i ≫
        cellAt β.hom V (fib[schemeStackMap δ,V].obj t) =
      fib[p,V].map (cellAt θ.hom V t) ≫ cellAt χ₂.hom V (fib[schemeStackMap (e ≫ y₂),V].obj t) ≫
        fib[w₂,V].map j) := by
  let Y₁ := sm(y₁;S,D₁)
  let Y₂ := sm(y₂;S,D₂)
  let a₁ : Y₁ ≫ sm(s₁;D₁,X₁) ≅ sm(y₁ ≫ s₁;S,X₁) := eqToIso (schemeStackMap_comp_eq y₁ s₁).symm
  let a₂ : Y₂ ≫ sm(s₂;D₂,X₂) ≅ sm(y₂ ≫ s₂;S,X₂) := eqToIso (schemeStackMap_comp_eq y₂ s₂).symm
  obtain ⟨b,hb'⟩ := bigJFixed_ambient_baseCell χ₁ χ₂ a₁ a₂ η
  obtain ⟨R,A,e,f₁,f₂,δ,he,hx,h₁,h₂,l₁,l₂,β,H⟩ :=
    bigJFixed_test_refine hC w₁ w₂ hw₁ hw₂ (y₁ ≫ s₁) (y₂ ≫ s₂) b x
  let E := sm(e;Spec A,S)
  let i₁ : sm(e ≫ y₁;Spec A,D₁) ≅ E ≫ Y₁ := eqToIso (schemeStackMap_comp_eq e y₁)
  let i₂ : sm(e ≫ y₂;Spec A,D₂) ≅ E ≫ Y₂ := eqToIso (schemeStackMap_comp_eq e y₂)
  obtain ⟨θ,ht⟩ := bigJFixed_ambient_whisker i₁ i₂ η
  refine ⟨R,A,e,f₁,f₂,δ,he,hx,h₁,h₂,(Category.assoc ..).trans l₁.symm,
    (Category.assoc ..).trans l₂.symm,β,θ,?_,?_⟩
  · intro V t i j
    erw [show i = cellAt i₁.hom V t from Discrete.hom_eq (X := _) (Y := _),
      show j = cellAt i₂.hom V t from Discrete.hom_eq (X := _) (Y := _)]
    exact ht V t
  intro V t i j
  let z := fib[E,V].obj t
  have hi : IsIso i := ((schemeStack X₁).isGroupoid V.as.unop).all_isIso i
  have hj : IsIso j := ((schemeStack X₂).isGroupoid V.as.unop).all_isIso j
  have hn : IsIso (fib[schemeStackMap s₂,V].map (cellAt i₂.hom V t)) :=
    ((schemeStack X₂).isGroupoid V.as.unop).all_isIso _
  have ha : IsIso (cellAt a₂.hom V z) := ((schemeStack X₂).isGroupoid V.as.unop).all_isIso _
  exact @bigJFixed_ambient_paste _ _ _ _ _ _ _ _ fib[p,V] fib[w₁,V] fib[w₂,V] _ _ _ _ _ _ _ _ _ _ _ _
    (fib[v₁,V].map (cellAt i₁.hom V t)) (fib[v₂,V].map (cellAt i₂.hom V t))
    (fib[schemeStackMap s₁,V].map (cellAt i₁.hom V t))
    (fib[schemeStackMap s₂,V].map (cellAt i₂.hom V t))
    (cellAt χ₁.hom V (fib[schemeStackMap (e ≫ y₁),V].obj t)) (cellAt χ₁.hom V (fib[Y₁,V].obj z))
    (cellAt χ₂.hom V (fib[schemeStackMap (e ≫ y₂),V].obj t)) (cellAt χ₂.hom V (fib[Y₂,V].obj z))
    (cellAt a₁.hom V z) (cellAt a₂.hom V z) i j hi hj hn ha
    (cellAt η.hom V z) (cellAt θ.hom V t) (cellAt β.hom V (fib[schemeStackMap δ,V].obj t))
    (cellAt b.hom V z) ((χ₁.hom.as.app V).toNatTrans.naturality (cellAt i₁.hom V t))
    ((χ₂.hom.as.app V).toNatTrans.naturality (cellAt i₂.hom V t)) (ht V t) (hb' V z) (H V t)
end HodgeAtoms.Stack
