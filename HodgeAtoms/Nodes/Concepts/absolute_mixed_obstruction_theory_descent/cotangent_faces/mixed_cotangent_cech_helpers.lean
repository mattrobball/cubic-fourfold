module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Two invertible 2-cells between the same two morphisms into a stack fibrewise
equivalent to the stack of a scheme are equal. -/
theorem iso_eq_of_isFiberwiseEquiv_schemeStack {A W : StackInGroupoids.{u}} {Q : Scheme.{u}}
    (s : StackInGroupoids.Hom W (schemeStack Q)) (hs : s.IsFiberwiseEquiv)
    {F G : A.toSchPseudofunctor ⟶ W.toSchPseudofunctor} (α β : F ≅ G) : α = β := by
  have hs' : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, (s.app V).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hs T
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro V
  apply Cat.Hom₂.ext
  ext x
  apply (s.app V).toFunctor.map_injective
  exact hom_schemeFibre_eq _ _

/-- An isomorphism after composing with a fibrewise equivalence onto the stack of a
scheme lifts to an isomorphism before composing. -/
theorem exists_iso_of_iso_comp_isFiberwiseEquiv_schemeStack {A W : StackInGroupoids.{u}}
    {Q : Scheme.{u}} (s : StackInGroupoids.Hom W (schemeStack Q)) (hs : s.IsFiberwiseEquiv)
    {p q : A.toSchPseudofunctor ⟶ W.toSchPseudofunctor} (α : p ≫ s ≅ q ≫ s) :
    Nonempty (p ≅ q) := by
  have hs' : ∀ V : LocallyDiscrete Scheme.{u}ᵒᵖ, (s.app V).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hs T
  have hinv : ∃ r : (schemeStack Q).toSchPseudofunctor ⟶ W.toSchPseudofunctor,
      Nonempty (𝟙 W.toSchPseudofunctor ≅ s ≫ r) ∧
      Nonempty (r ≫ s ≅ 𝟙 (schemeStack Q).toSchPseudofunctor) := by
    let e := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence s
    exact ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  obtain ⟨r, ⟨unit⟩, -⟩ := hinv
  exact ⟨(Bicategory.rightUnitor p).symm ≪≫ Bicategory.whiskerLeftIso p unit ≪≫
    (Bicategory.associator p s r).symm ≪≫ Bicategory.whiskerRightIso α r ≪≫
    Bicategory.associator q s r ≪≫ Bicategory.whiskerLeftIso q unit.symm ≪≫
    Bicategory.rightUnitor q⟩

/-- An isomorphism after composing with `s`, for maps that already agree after
composing with the projection `π`, gives an isomorphism after composing with `s`
before composing with the middle map. -/
theorem exists_iso_comp_comp_of_comp_iso_of_eq {A B W Z : StackInGroupoids.{u}}
    {p q : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {b : B.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {s : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {π : B.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hb : b ≫ s ≅ π) (h : p ≫ π = q ≫ π) : Nonempty ((p ≫ b) ≫ s ≅ (q ≫ b) ≫ s) :=
  ⟨Bicategory.associator p b s ≪≫ Bicategory.whiskerLeftIso p hb ≪≫ eqToIso h ≪≫
    Bicategory.whiskerLeftIso q hb.symm ≪≫ (Bicategory.associator q b s).symm⟩

/-- If two maps agree after composing with a projection that a middle map becomes
after composing with a fibrewise equivalence onto a scheme stack, then the two
composites with the middle map are isomorphic. -/
theorem exists_iso_comp_of_comp_eq_of_isFiberwiseEquiv {A B W : StackInGroupoids.{u}}
    {Q : Scheme.{u}} (s : StackInGroupoids.Hom W (schemeStack Q)) (hs : s.IsFiberwiseEquiv)
    {p q : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {b : B.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {π : B.toSchPseudofunctor ⟶ (schemeStack Q).toSchPseudofunctor}
    (hb : b ≫ s ≅ π) (h : p ≫ π = q ≫ π) : Nonempty (p ≫ b ≅ q ≫ b) := by
  obtain ⟨α⟩ := exists_iso_comp_comp_of_comp_iso_of_eq hb h
  exact exists_iso_of_iso_comp_isFiberwiseEquiv_schemeStack s hs α

/-- The two pastings of a kernel-pair square through a scheme-factorised stage are
equal when the stage is fibrewise equivalent to a scheme stack. -/
theorem twoCell_pasting_eq_of_isFiberwiseEquiv {R P Z E W Vs : StackInGroupoids.{u}}
    {Q : Scheme.{u}} (s : StackInGroupoids.Hom W (schemeStack Q)) (hs : s.IsFiberwiseEquiv)
    {p₁ p₂ : R.toSchPseudofunctor ⟶ P.toSchPseudofunctor}
    {cover : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {f : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {u : P.toSchPseudofunctor ⟶ E.toSchPseudofunctor}
    {b : E.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {w : R.toSchPseudofunctor ⟶ Vs.toSchPseudofunctor}
    {g d : Vs.toSchPseudofunctor ⟶ E.toSchPseudofunctor}
    (θ0 : p₁ ≫ cover ≅ p₂ ≫ cover) (β : g ≫ b ≅ d ≫ b)
    (cell : cover ≫ f ≅ u ≫ b) (l : p₁ ≫ u ≅ w ≫ g) (n : p₂ ≫ u ≅ w ≫ d) :
    Bicategory.whiskerRightIso θ0 f ≪≫
        ((Bicategory.associator p₂ cover f) ≪≫ Bicategory.whiskerLeftIso p₂ cell ≪≫
          (Bicategory.associator p₂ u b).symm ≪≫ Bicategory.whiskerRightIso n b ≪≫
          Bicategory.associator w d b) =
      ((Bicategory.associator p₁ cover f) ≪≫ Bicategory.whiskerLeftIso p₁ cell ≪≫
        (Bicategory.associator p₁ u b).symm ≪≫ Bicategory.whiskerRightIso l b ≪≫
        Bicategory.associator w g b) ≪≫ Bicategory.whiskerLeftIso w β :=
  iso_eq_of_isFiberwiseEquiv_schemeStack s hs _ _

end HodgeAtoms.Stack
