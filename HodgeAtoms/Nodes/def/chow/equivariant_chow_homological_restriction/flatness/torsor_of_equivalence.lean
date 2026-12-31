module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_comp_full

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The 2-cells moving a torsor square along two equivalences. -/
private theorem equivalence_chase {B : Type*} [Bicategory B] {E Q₁ Q₂ M X : B} (A : E ⟶ Q₁)
    (q : Q₁ ⟶ Q₂) (qE : E ⟶ M) (e : M ⟶ Q₂) (q' : Q₂ ⟶ Q₁) (e' : Q₂ ⟶ M)
    (i : A ≫ q ≅ qE ≫ e) (hq : q' ≫ q ≅ 𝟙 Q₂) (he : e ≫ e' ≅ 𝟙 M) (a : X ⟶ M) :
    Nonempty (A ≫ q ≫ e' ≅ qE) ∧ Nonempty (((a ≫ e) ≫ q') ≫ q ≫ e' ≅ a) :=
  ⟨⟨(α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso i e' ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso qE he ≪≫ ρ_ qE⟩,
    ⟨(α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso (α_ _ _ _ ≪≫
        Bicategory.whiskerLeftIso (a ≫ e) hq ≪≫ ρ_ _) e' ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso a he ≪≫ ρ_ a⟩⟩

/-- Let `E ⟶ Q₁` pull back along maps from schemes to smooth surjections of relative dimension
`s`. Then so does `E ⟶ M`, when `Q₁` and `M` are identified with one stack `Q₂` compatibly with
the two maps from `E`. -/
theorem exists_torsor_of_equivalence {S : Scheme.{u}} {E : StackInGroupoids.{u}}
    {Q₁ Q₂ M : StackOver S} (A : StackInGroupoids.Hom E Q₁.X) (q : StackOver.Hom Q₁ Q₂)
    (hq : q.left.IsFiberwiseEquiv) (qE : StackInGroupoids.Hom E M.X) (e : StackOver.Hom M Q₂)
    (he : e.left.IsFiberwiseEquiv)
    (i : @Iso (E.toSchPseudofunctor ⟶ Q₂.X.toSchPseudofunctor) _ (A ≫ q.left) (qE ≫ e.left))
    {s : ℕ}
    (hA : ∀ {B : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack B) Q₁.X),
      ∃ (P : Scheme.{u}) (π : P ⟶ B) (b : StackInGroupoids.Hom (schemeStack P) E),
        Surjective π ∧ SmoothOfRelativeDimension s π ∧ IsTwoCartesian b (schemeStackMap π) A a)
    {B : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack B) M.X) :
    ∃ (P : Scheme.{u}) (π : P ⟶ B) (b : StackInGroupoids.Hom (schemeStack P) E),
      Surjective π ∧ SmoothOfRelativeDimension s π ∧
        IsTwoCartesian b (schemeStackMap π) qE a := by
  obtain ⟨q', -, ⟨hq'⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv q hq
  obtain ⟨e', he', -, ⟨hee⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  obtain ⟨P, π, b, hπ, sπ, hsq⟩ := hA ((a.vcomp e.left).vcomp q'.left)
  obtain ⟨⟨c₁⟩, ⟨c₂⟩⟩ := equivalence_chase (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    A q.left qE e.left q'.left e'.left i hq' hee a
  have hv : ∀ x : LocallyDiscrete Scheme.{u}ᵒᵖ, ((q.left.vcomp e'.left).app x).toFunctor.Full ∧
      ((q.left.vcomp e'.left).app x).toFunctor.Faithful := by
    intro x
    have h₁ : (q.left.app x).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hq x.as.unop
    have h₂ : (e'.left.app x).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp he' x.as.unop
    have h : ((q.left.app x).toFunctor ⋙ (e'.left.app x).toFunctor).IsEquivalence := inferInstance
    exact ⟨h.full, h.faithful⟩
  have h := isTwoCartesian_of_iso_bottom c₂ (isTwoCartesian_comp_full hv hsq)
  exact ⟨P, π, b, hπ, sπ, isTwoCartesian_swap (isTwoCartesian_of_iso_bottom c₁
    (isTwoCartesian_swap h))⟩

end HodgeAtoms.Stack
