module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_common
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_refine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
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
/-- A marked comparison admits a simultaneous étale model of the ambient
curve and its base, with both marked lifts and both comparison equations. -/
theorem bigJFixed_ambient_span {B C : StackInGroupoids.{0}}
    {X₁ X₂ D₁ D₂ T₁ T₂ S : Scheme.{0}} {p : St[B] ⟶ St[C]}
    {w₁ : St[schemeStack X₁] ⟶ St[C]} {w₂ : St[schemeStack X₂] ⟶ St[C]}
    {v₁ : St[schemeStack D₁] ⟶ St[B]} {v₂ : St[schemeStack D₂] ⟶ St[B]}
    {s₁ : D₁ ⟶ X₁} {s₂ : D₂ ⟶ X₂}
    {χ₁ : v₁ ≫ p ≅ sm(s₁;D₁,X₁) ≫ w₁}
    {χ₂ : v₂ ≫ p ≅ sm(s₂;D₂,X₂) ≫ w₂}
    (h₁ : IsTwoCartesianWithCell p w₁ v₁ sm(s₁;D₁,X₁) χ₁)
    (h₂ : IsTwoCartesianWithCell p w₂ v₂ sm(s₂;D₂,X₂) χ₂)
    (hC : IsDeligneMumford C)
    (hw₁ : IsRepresentableWith (HoldsViaSome @Etale) w₁)
    (hw₂ : IsRepresentableWith (HoldsViaSome @Etale) w₂)
    (y₁ : S ⟶ D₁) (y₂ : S ⟶ D₂)
    (η : sm(y₁;S,D₁) ≫ v₁ ≅ sm(y₂;S,D₂) ≫ v₂)
    (g₁ : T₁ ⟶ D₁) (g₂ : T₂ ⟶ D₂) [Etale g₁] [Etale g₂]
    (a₁ : S ⟶ T₁) (a₂ : S ⟶ T₂) (ha₁ : a₁ ≫ g₁ = y₁) (ha₂ : a₂ ≫ g₂ = y₂) (x : S) :
    ∃ (R A : CommRingCat.{0}) (e : Spec A ⟶ S) (f₁ : Spec R ⟶ X₁) (f₂ : Spec R ⟶ X₂)
      (δ : Spec A ⟶ Spec R), Etale e ∧ x ∈ Set.range e ∧ Etale f₁ ∧ Etale f₂ ∧
      (e ≫ y₁) ≫ s₁ = δ ≫ f₁ ∧ (e ≫ y₂) ≫ s₂ = δ ≫ f₂ ∧
      ∃ (β : sm(f₁;Spec R,X₁) ≫ w₁ ≅ sm(f₂;Spec R,X₂) ≫ w₂)
        (θ : sm(e ≫ y₁;Spec A,D₁) ≫ v₁ ≅ sm(e ≫ y₂;Spec A,D₂) ≫ v₂),
      (∀ V (t : St[schemeStack (Spec A)].obj V)
        (i : fib[schemeStackMap (e ≫ y₁),V].obj t ⟶ fib[schemeStackMap y₁,V].obj (fib[schemeStackMap e,V].obj t))
        (j : fib[schemeStackMap (e ≫ y₂),V].obj t ⟶ fib[schemeStackMap y₂,V].obj (fib[schemeStackMap e,V].obj t)),
        cellAt θ.hom V t ≫ fib[v₂,V].map j = fib[v₁,V].map i ≫ cellAt η.hom V (fib[schemeStackMap e,V].obj t)) ∧
    ∃ (Z : Scheme.{0}) (r : Z ⟶ Spec R) (k₁ : Z ⟶ D₁) (k₂ : Z ⟶ D₂),
    IsPullback k₁ r s₁ f₁ ∧ IsPullback k₂ r s₂ f₂ ∧
    ∃ γ : sm(k₁;Z,D₁) ≫ v₁ ≅ sm(k₂;Z,D₂) ≫ v₂,
    (∀ V (x : St[schemeStack Z].obj V)
      (b₁ : ((schemeStackMap s₁).app V).toFunctor.obj (((schemeStackMap k₁).app V).toFunctor.obj x) ⟶
        ((schemeStackMap f₁).app V).toFunctor.obj (((schemeStackMap r).app V).toFunctor.obj x))
      (b₂ : ((schemeStackMap s₂).app V).toFunctor.obj (((schemeStackMap k₂).app V).toFunctor.obj x) ⟶
        ((schemeStackMap f₂).app V).toFunctor.obj (((schemeStackMap r).app V).toFunctor.obj x)),
      cellAt χ₁.hom V (((schemeStackMap k₁).app V).toFunctor.obj x) ≫
        (w₁.app V).toFunctor.map b₁ ≫
          cellAt β.hom V (((schemeStackMap r).app V).toFunctor.obj x) =
        (p.app V).toFunctor.map (cellAt γ.hom V x) ≫
          cellAt χ₂.hom V (((schemeStackMap k₂).app V).toFunctor.obj x) ≫
          (w₂.app V).toFunctor.map b₂) ∧
    ∃ l : Spec A ⟶ Z, l ≫ r = δ ∧ l ≫ k₁ = e ≫ y₁ ∧ l ≫ k₂ = e ≫ y₂ ∧
    (∀ V (t : St[schemeStack (Spec A)].obj V)
      (i : fib[schemeStackMap k₁,V].obj (fib[schemeStackMap l,V].obj t) ⟶
        fib[schemeStackMap (e ≫ y₁),V].obj t)
      (j : fib[schemeStackMap k₂,V].obj (fib[schemeStackMap l,V].obj t) ⟶
        fib[schemeStackMap (e ≫ y₂),V].obj t),
      cellAt γ.hom V (fib[schemeStackMap l,V].obj t) ≫ fib[v₂,V].map j =
      fib[v₁,V].map i ≫ cellAt θ.hom V t) ∧
    ∃ (P F : CommRingCat.{0}) (j : Spec F ⟶ Spec A), IsOpenImmersion j ∧ x ∈ Set.range (j ≫ e) ∧
      ∃ (u : Spec P ⟶ Z) (b₁ : Spec P ⟶ T₁) (b₂ : Spec P ⟶ T₂), Etale u ∧ Etale b₁ ∧
        Etale b₂ ∧ u ≫ k₁ = b₁ ≫ g₁ ∧ u ≫ k₂ = b₂ ≫ g₂ ∧
        ∃ w : Spec F ⟶ Spec P, w ≫ u = j ≫ l ∧ w ≫ b₁ = (j ≫ e) ≫ a₁ ∧ w ≫ b₂ = (j ≫ e) ≫ a₂ := by
  obtain ⟨R,A,e,f₁,f₂,δ,he,hx,hf₁,hf₂,d₁,d₂,β,θ,Hθ,Hβ⟩ :=
    bigJFixed_ambient_refine (χ₁ := χ₁) (χ₂ := χ₂) hC hw₁ hw₂ y₁ y₂ η x
  refine ⟨R,A,e,f₁,f₂,δ,he,hx,hf₁,hf₂,d₁,d₂,β,θ,Hθ,?_⟩
  obtain ⟨k₂,hk₂,γ,H,l,hl,hl₁,hl₂,Hl⟩ :=
    bigJFixed_ambient_pair h₁ h₂ f₁ f₂ β δ (e ≫ y₁) (e ≫ y₂) d₁ d₂ θ Hβ
      (pullback.fst s₁ f₁) (pullback.snd s₁ f₁) (IsPullback.of_hasPullback _ _)
  refine ⟨_,_,_,_,IsPullback.of_hasPullback _ _,hk₂,γ,H,l,hl,hl₁,hl₂,Hl,?_⟩
  have hk : Etale k₂ := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Etale) hk₂.flip hf₂
  obtain ⟨z,hz⟩ := hx
  obtain ⟨P,F,j,hj,hz',u,b₁,b₂,hu,hb₁,hb₂,c₁,c₂,w,hw,hw₁,hw₂⟩ :=
    bigJFixed_ambient_common (pullback.fst s₁ f₁) k₂ g₁ g₂ (e ≫ a₁) (e ≫ a₂) l
      (by rw [hl₁,Category.assoc,ha₁]) (by rw [hl₂,Category.assoc,ha₂]) z
  refine ⟨P,F,j,hj,?_,u,b₁,b₂,hu,hb₁,hb₂,c₁,c₂,w,hw,hw₁.trans (Category.assoc ..).symm,
    hw₂.trans (Category.assoc ..).symm⟩
  obtain ⟨t,rfl⟩ := hz'
  exact ⟨t,hz⟩
end HodgeAtoms.Stack
