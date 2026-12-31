module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ambient_section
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

/-- The comparison of pulled curves carries compatible marked sections to one another. -/
theorem bigJFixed_ambient_pair {B C : StackInGroupoids.{0}}
    {X₁ X₂ D₁ D₂ U Z : Scheme.{0}} {p : St[B] ⟶ St[C]}
    {w₁ : St[schemeStack X₁] ⟶ St[C]} {w₂ : St[schemeStack X₂] ⟶ St[C]}
    {v₁ : St[schemeStack D₁] ⟶ St[B]} {v₂ : St[schemeStack D₂] ⟶ St[B]}
    {s₁ : D₁ ⟶ X₁} {s₂ : D₂ ⟶ X₂}
    {χ₁ : v₁ ≫ p ≅ sm(s₁;D₁,X₁) ≫ w₁}
    {χ₂ : v₂ ≫ p ≅ sm(s₂;D₂,X₂) ≫ w₂}
    (h₁ : IsTwoCartesianWithCell p w₁ v₁ sm(s₁;D₁,X₁) χ₁)
    (h₂ : IsTwoCartesianWithCell p w₂ v₂ sm(s₂;D₂,X₂) χ₂)
    (f₁ : U ⟶ X₁) (f₂ : U ⟶ X₂) (β : sm(f₁;U,X₁) ≫ w₁ ≅ sm(f₂;U,X₂) ≫ w₂)
    {T : Scheme.{0}} (δ : T ⟶ U) (y₁ : T ⟶ D₁) (y₂ : T ⟶ D₂)
    (hy₁ : y₁ ≫ s₁ = δ ≫ f₁) (hy₂ : y₂ ≫ s₂ = δ ≫ f₂)
    (η : sm(y₁;T,D₁) ≫ v₁ ≅ sm(y₂;T,D₂) ≫ v₂)
    (hη : ∀ V (t : St[schemeStack T].obj V)
      (i : fib[schemeStackMap s₁,V].obj (fib[schemeStackMap y₁,V].obj t) ⟶
        fib[schemeStackMap f₁,V].obj (fib[schemeStackMap δ,V].obj t))
      (j : fib[schemeStackMap s₂,V].obj (fib[schemeStackMap y₂,V].obj t) ⟶
        fib[schemeStackMap f₂,V].obj (fib[schemeStackMap δ,V].obj t)),
      cellAt χ₁.hom V (fib[schemeStackMap y₁,V].obj t) ≫ fib[w₁,V].map i ≫
        cellAt β.hom V (fib[schemeStackMap δ,V].obj t) =
      fib[p,V].map (cellAt η.hom V t) ≫ cellAt χ₂.hom V (fib[schemeStackMap y₂,V].obj t) ≫
        fib[w₂,V].map j)
    (k₁ : Z ⟶ D₁) (r : Z ⟶ U) (hk₁ : IsPullback k₁ r s₁ f₁) :
    ∃ k₂ : Z ⟶ D₂, IsPullback k₂ r s₂ f₂ ∧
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
    ∃ l : T ⟶ Z, l ≫ r = δ ∧ l ≫ k₁ = y₁ ∧ l ≫ k₂ = y₂ ∧
    ∀ V (t : St[schemeStack T].obj V)
      (i : fib[schemeStackMap k₁,V].obj (fib[schemeStackMap l,V].obj t) ⟶
        fib[schemeStackMap y₁,V].obj t)
      (j : fib[schemeStackMap k₂,V].obj (fib[schemeStackMap l,V].obj t) ⟶
        fib[schemeStackMap y₂,V].obj t),
      cellAt γ.hom V (fib[schemeStackMap l,V].obj t) ≫ fib[v₂,V].map j =
      fib[v₁,V].map i ≫ cellAt η.hom V t := by
  obtain ⟨k₂,hk₂,γ,H⟩ := bigJFixed_ambient_compare h₁ h₂ f₁ f₂ β k₁ r hk₁
  let l := hk₁.lift y₁ δ hy₁
  have hl : l ≫ r = δ := hk₁.lift_snd _ _ _
  have he : l ≫ k₁ = y₁ := hk₁.lift_fst _ _ _
  clear_value l
  subst δ y₁
  let L := sm(l;T,Z)
  let i₁ : L ≫ sm(k₁;Z,D₁) ≅ sm(l ≫ k₁;T,D₁) := eqToIso (schemeStackMap_comp_eq l k₁).symm
  let i₂ : L ≫ sm(k₂;Z,D₂) ≅ sm(l ≫ k₂;T,D₂) := eqToIso (schemeStackMap_comp_eq l k₂).symm
  let a := (L ◁ᵢ γ) ≪≫ (α_ L _ _).symm ≪≫ (i₂ ▷ᵢ v₂)
  let b := (α_ L sm(k₁;Z,D₁) v₁).symm ≪≫ (i₁ ▷ᵢ v₁) ≪≫ η
  have hh : (l ≫ k₂) ≫ s₂ = (l ≫ r) ≫ f₂ := by rw [Category.assoc,hk₂.w,Category.assoc]
  refine ⟨k₂,hk₂,γ,H,l,rfl,rfl,?_⟩
  obtain ⟨e,E⟩ := bigJFixed_ambient_section h₂ _ _ _ hh hy₂ a b (by
    intro V t
    dsimp only
    intro x y
    let z := fib[L,V].obj t
    let d := cellAt (eqToIso (show sm(l ≫ r;T,U) = L ≫ sm(r;Z,U) from schemeStackMap_comp_eq l r)).hom V t
    let u := cellAt (eqToIso (show sm(l ≫ k₁;T,D₁) ≫ sm(s₁;D₁,X₁) =
        sm(l ≫ r;T,U) ≫ sm(f₁;U,X₁) by
      exact (schemeStackMap_comp_eq _ _).symm.trans
        ((congrArg schemeStackMap hy₁).trans (schemeStackMap_comp_eq _ _)))).hom V t
    let m := fib[schemeStackMap s₁,V].map (cellAt i₁.hom V t) ≫ u ≫ fib[schemeStackMap f₁,V].map d
    let n := fib[schemeStackMap s₂,V].map (cellAt i₂.hom V t) ≫ x ≫ fib[schemeStackMap f₂,V].map d
    have h := H V z m n
    have hβ := (β.hom.as.app V).toNatTrans.naturality d
    have hχ := (χ₁.hom.as.app V).toNatTrans.naturality (cellAt i₁.hom V t)
    have hψ := (χ₂.hom.as.app V).toNatTrans.naturality (cellAt i₂.hom V t)
    have hd : IsIso d := ((schemeStack U).isGroupoid V.as.unop).all_isIso d
    apply (cancel_mono (fib[w₂,V].map (fib[schemeStackMap f₂,V].map d))).mp
    simp only [a,b,cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom]
    unfold m n at h
    let u₁ := fib[schemeStackMap s₁,V].map (cellAt i₁.hom V t)
    let u₂ := fib[schemeStackMap s₂,V].map (cellAt i₂.hom V t)
    let d₁ := fib[schemeStackMap f₁,V].map d
    let d₂ := fib[schemeStackMap f₂,V].map d
    erw [fib[w₁,V].map_comp u₁ (u ≫ d₁),fib[w₁,V].map_comp u d₁,
      fib[w₂,V].map_comp u₂ (x ≫ d₂),fib[w₂,V].map_comp x d₂,
      Category.assoc (fib[w₁,V].map u₁),Category.assoc (fib[w₁,V].map u),hβ,
      ← Category.assoc (cellAt χ₁.hom V _), ← hχ,
      ← Category.assoc (cellAt χ₂.hom V _), ← hψ] at h
    erw [Category.id_comp (fib[v₂,V].map _), Category.id_comp (fib[v₁,V].map _ ≫ _),
      fib[p,V].map_comp (cellAt γ.hom V z) (fib[v₂,V].map _),
      fib[p,V].map_comp (fib[v₁,V].map _) (cellAt η.hom V t),
      Category.assoc (fib[p,V].map (cellAt γ.hom V z)),
      Category.assoc (fib[p,V].map (cellAt γ.hom V z)),
      Category.assoc (fib[p,V].map (fib[v₂,V].map _)),
      Category.assoc (cellAt χ₂.hom V _),
      Category.assoc (fib[p,V].map (fib[v₁,V].map _)),
      ← hη V t u y,
      Category.assoc (fib[p,V].map (fib[v₁,V].map _)),
      Category.assoc (cellAt χ₁.hom V _), Category.assoc (fib[w₁,V].map u)]
    erw [Category.assoc (fib[p,V].map (fib[v₁,V].map _)),
      Category.assoc (fib[p,V].map (fib[v₂,V].map _))] at h
    exact h.symm)
  refine ⟨e,?_⟩
  intro V t i j
  have h := E V t (inv (cellAt i₂.hom V t) ≫ j)
  simp only [a,b,cellAt_trans_hom,cellAt_whiskerLeftIso_hom,cellAt_whiskerRightIso_hom,Iso.symm_hom] at h
  change (cellAt γ.hom V (fib[L,V].obj t) ≫ 𝟙 _ ≫ fib[v₂,V].map (cellAt i₂.hom V t)) ≫
    fib[v₂,V].map (inv (cellAt i₂.hom V t) ≫ j) =
    𝟙 _ ≫ fib[v₁,V].map (cellAt i₁.hom V t) ≫ cellAt η.hom V t at h
  erw [Category.id_comp (fib[v₂,V].map _), Category.id_comp (fib[v₁,V].map _ ≫ _), Category.assoc, ← Functor.map_comp] at h
  erw [
    IsIso.hom_inv_id_assoc, show cellAt i₁.hom V t = i from Discrete.hom_eq (X := _) (Y := _)] at h
  exact h
end HodgeAtoms.Stack
