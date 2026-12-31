module
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_marked_parameter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_ambient_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_pushed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_projection_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.space_pullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_lift_etale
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

/-- Common smooth base refinement for two marked charts with étale lifts into the two base changes. -/
theorem bigJFixed_smooth_span {C M : StackInGroupoids.{0}}
    {Y B X₁ X₂ T₁ T₂ S : Scheme.{0}} {f : Y ⟶ B} {p : St[C] ⟶ St[M]}
    {l : St[schemeStack B] ⟶ St[M]} {v : St[schemeStack Y] ⟶ St[C]}
    {c : v ≫ p ≅ sm(f;Y,B) ≫ l}
    (hc : IsTwoCartesianWithCell p l v sm(f;Y,B) c) (hM : IsAlgebraicStack M)
    (hl : IsRepresentableWith (HoldsViaSome @Smooth) l)
    (b₁ : X₁ ⟶ B) (g₁ : T₁ ⟶ Y) (q₁ : T₁ ⟶ X₁) [Etale b₁] [Etale g₁] (h₁ : g₁ ≫ f = q₁ ≫ b₁)
    (b₂ : X₂ ⟶ B) (g₂ : T₂ ⟶ Y) (q₂ : T₂ ⟶ X₂) [Etale b₂] [Etale g₂] (h₂ : g₂ ≫ f = q₂ ≫ b₂)
    (a₁ : S ⟶ T₁) (a₂ : S ⟶ T₂) (x₁ x₂ : S ⟶ Y)
    (hx₁ : a₁ ≫ g₁ = x₁) (hx₂ : a₂ ≫ g₂ = x₂)
    (η : sm(x₁;S,Y) ≫ v ≅ sm(x₂;S,Y) ≫ v) (x : S) :
    ∃ (R A : CommRingCat.{0}) (e : Spec A ⟶ S) (f₁ : Spec R ⟶ X₁) (f₂ : Spec R ⟶ X₂),
      Etale e ∧ Smooth f₁ ∧ Smooth f₂ ∧
    ∃ (Z : Scheme.{0}) (r : Z ⟶ Spec R) (y₁ y₂ : Z ⟶ Y) (a : Spec A ⟶ Z)
      (β : sm(f₁;Spec R,X₁) ≫ (sm(b₁;X₁,B) ≫ l) ≅ sm(f₂;Spec R,X₂) ≫ (sm(b₂;X₂,B) ≫ l))
      (γ : sm(y₁;Z,Y) ≫ v ≅ sm(y₂;Z,Y) ≫ v),
      (∀ V (t : St[schemeStack Z].obj V),
        ∃ (i : fib[schemeStackMap f,V].obj (fib[schemeStackMap y₁,V].obj t) ⟶
            fib[schemeStackMap b₁,V].obj (fib[schemeStackMap f₁,V].obj (fib[schemeStackMap r,V].obj t)))
          (j : fib[schemeStackMap f,V].obj (fib[schemeStackMap y₂,V].obj t) ⟶
            fib[schemeStackMap b₂,V].obj (fib[schemeStackMap f₂,V].obj (fib[schemeStackMap r,V].obj t))),
          cellAt c.hom V (fib[schemeStackMap y₁,V].obj t) ≫ fib[l,V].map i ≫ cellAt β.hom V (fib[schemeStackMap r,V].obj t) =
          fib[p,V].map (cellAt γ.hom V t) ≫ cellAt c.hom V (fib[schemeStackMap y₂,V].obj t) ≫ fib[l,V].map j) ∧
      (∀ V (t : St[schemeStack (Spec A)].obj V),
        ∃ (i : fib[schemeStackMap y₁,V].obj (fib[schemeStackMap a,V].obj t) ⟶
            fib[schemeStackMap x₁,V].obj (fib[schemeStackMap e,V].obj t))
          (j : fib[schemeStackMap y₂,V].obj (fib[schemeStackMap a,V].obj t) ⟶
            fib[schemeStackMap x₂,V].obj (fib[schemeStackMap e,V].obj t)),
          cellAt γ.hom V (fib[schemeStackMap a,V].obj t) ≫ fib[v,V].map j =
          fib[v,V].map i ≫ cellAt η.hom V (fib[schemeStackMap e,V].obj t)) ∧
    ∃ (P F : CommRingCat.{0}) (j : Spec F ⟶ Spec A), IsOpenImmersion j ∧ x ∈ Set.range (j ≫ e) ∧
      ∃ (u : Spec P ⟶ Z) (i₁ : Spec P ⟶ T₁) (i₂ : Spec P ⟶ T₂), Etale u ∧ 
        u ≫ y₁ = i₁ ≫ g₁ ∧ u ≫ y₂ = i₂ ≫ g₂ ∧ ∃ (hi₁ : i₁ ≫ q₁ = (u ≫ r) ≫ f₁) (hi₂ : i₂ ≫ q₂ = (u ≫ r) ≫ f₂),
        Etale (pullback.lift i₁ (u ≫ r) hi₁) ∧ Etale (pullback.lift i₂ (u ≫ r) hi₂) ∧
        ∃ w : Spec F ⟶ Spec P, w ≫ u = j ≫ a ∧ w ≫ i₁ = (j ≫ e) ≫ a₁ ∧ w ≫ i₂ = (j ≫ e) ≫ a₂ := by
  obtain ⟨hw₁,D₁,d₁,s₁,k₁,_,hk₁,hd₁,hs₁,b₁',χ₁,hχ₁,H₁⟩ :=
    bigJFixed_smooth_marked_parameter hc hl b₁ g₁ q₁ h₁
  obtain ⟨hw₂,D₂,d₂,s₂,k₂,_,hk₂,hd₂,hs₂,b₂',χ₂,hχ₂,H₂⟩ :=
    bigJFixed_smooth_marked_parameter hc hl b₂ g₂ q₂ h₂
  let A₁ := a₁ ≫ k₁
  let A₂ := a₂ ≫ k₂
  let I₁ : sm(A₁;S,D₁) ≫ sm(d₁;D₁,Y) ≅ sm(x₁;S,Y) := eqToIso
    ((schemeStackMap_comp_eq A₁ d₁).symm.trans (congrArg schemeStackMap (by unfold A₁; rw [Category.assoc,hd₁,hx₁])))
  let I₂ : sm(A₂;S,D₂) ≫ sm(d₂;D₂,Y) ≅ sm(x₂;S,Y) := eqToIso
    ((schemeStackMap_comp_eq A₂ d₂).symm.trans (congrArg schemeStackMap (by unfold A₂; rw [Category.assoc,hd₂,hx₂])))
  obtain ⟨η',Hη⟩ := bigJFixed_marked_transfer I₁ I₂ η
  obtain ⟨R,A,e,f₁,f₂,δ,he,_,hf₁,hf₂,_,_,β,θ,Hθ,Z,r,m₁,m₂,hm₁,hm₂,γ,Hγ,a,_,ha₁,ha₂,Ha,
    P,F,j,hj,hx,u,i₁,i₂,hu,hi,hj',w,hw,hw₁',hw₂'⟩ :=
    bigJFixed_smooth_ambient_span hχ₁ hχ₂ hM hw₁ hw₂ A₁ A₂ η' k₁ k₂ a₁ a₂ rfl rfl x
  let L₁ : sm(m₁ ≫ d₁;Z,Y) ≅ sm(m₁;Z,D₁) ≫ sm(d₁;D₁,Y) := eqToIso (schemeStackMap_comp_eq m₁ d₁)
  let L₂ : sm(m₂ ≫ d₂;Z,Y) ≅ sm(m₂;Z,D₂) ≫ sm(d₂;D₂,Y) := eqToIso (schemeStackMap_comp_eq m₂ d₂)
  obtain ⟨γ',H⟩ := bigJFixed_marked_pushed L₁ L₂ γ
  have hi₁ : i₁ ≫ q₁ = (u ≫ r) ≫ f₁ := by rw [← hs₁,← Category.assoc,← hi,Category.assoc,hm₁.w,Category.assoc]
  have hi₂ : i₂ ≫ q₂ = (u ≫ r) ≫ f₂ := by rw [← hs₂,← Category.assoc,← hj',Category.assoc,hm₂.w,Category.assoc]
  refine ⟨R,A,e,f₁,f₂,he,hf₁,hf₂,Z,r,_,_,a,β,γ',?_,?_,P,F,j,hj,hx,u,i₁,i₂,hu,
    ?_,?_,hi₁,hi₂,bigJFixed_smooth_lift_etale hm₁ k₁ hs₁ hi hi₁,
    bigJFixed_smooth_lift_etale hm₂ k₂ hs₂ hj' hi₂,w,hw,hw₁',hw₂'⟩
  · intro V t
    let n₁ := cellAt (eqToIso (show sm(m₁;Z,D₁) ≫ sm(s₁;D₁,X₁) = sm(r;Z,Spec R) ≫ sm(f₁;Spec R,X₁) from
      (schemeStackMap_comp_eq m₁ s₁).symm.trans ((congrArg schemeStackMap hm₁.w).trans (schemeStackMap_comp_eq r f₁)))).hom V t
    let n₂ := cellAt (eqToIso (show sm(m₂;Z,D₂) ≫ sm(s₂;D₂,X₂) = sm(r;Z,Spec R) ≫ sm(f₂;Spec R,X₂) from
      (schemeStackMap_comp_eq m₂ s₂).symm.trans ((congrArg schemeStackMap hm₂.w).trans (schemeStackMap_comp_eq r f₂)))).hom V t
    have h := Hγ V t n₁ n₂
    erw [H₁,H₂,Category.assoc,Category.assoc (cellAt c.hom V _)] at h
    let p₁ := cellAt b₁'.hom V (fib[schemeStackMap m₁,V].obj t) ≫ fib[schemeStackMap b₁,V].map n₁
    let p₂ := cellAt b₂'.hom V (fib[schemeStackMap m₂,V].obj t) ≫ fib[schemeStackMap b₂,V].map n₂
    refine ⟨_,_,bigJFixed_marked_projection_cell fib[v,V] fib[p,V] fib[schemeStackMap f,V] fib[l,V]
      (c.hom.as.app V).toNatTrans (cellAt L₁.hom V t) (cellAt L₂.hom V t) p₁ p₂
      (cellAt γ.hom V t) (cellAt γ'.hom V t) (cellAt β.hom V (fib[schemeStackMap r,V].obj t)) ?_ (H V t)⟩
    unfold p₁ p₂
    erw [fib[l,V].map_comp _ (fib[schemeStackMap b₁,V].map n₁),
      fib[l,V].map_comp _ (fib[schemeStackMap b₂,V].map n₂),Category.assoc]
    exact h
  · intro V t
    let m := cellAt (eqToIso (show sm(a;Spec A,Z) ≫ sm(m₁;Z,D₁) = sm(e ≫ A₁;Spec A,D₁) from
      (schemeStackMap_comp_eq a m₁).symm.trans (congrArg schemeStackMap ha₁))).hom V t
    let m' := cellAt (eqToIso (show sm(a;Spec A,Z) ≫ sm(m₂;Z,D₂) = sm(e ≫ A₂;Spec A,D₂) from
      (schemeStackMap_comp_eq a m₂).symm.trans (congrArg schemeStackMap ha₂))).hom V t
    let n := cellAt (eqToIso (show sm(e ≫ A₁;Spec A,D₁) = sm(e;Spec A,S) ≫ sm(A₁;S,D₁) from schemeStackMap_comp_eq e A₁)).hom V t
    let n' := cellAt (eqToIso (show sm(e ≫ A₂;Spec A,D₂) = sm(e;Spec A,S) ≫ sm(A₂;S,D₂) from schemeStackMap_comp_eq e A₂)).hom V t
    let z := fib[schemeStackMap a,V].obj t
    let s := fib[schemeStackMap e,V].obj t
    exact ⟨_,_,bigJFixed_marked_restriction fib[v,V] fib[schemeStackMap d₁,V] fib[schemeStackMap d₂,V]
      (cellAt L₁.hom V z) (cellAt L₂.hom V z) m m' n n' (cellAt I₁.hom V s) (cellAt I₂.hom V s)
      (cellAt γ'.hom V z) (cellAt η.hom V s) (cellAt γ.hom V z) (cellAt θ.hom V t) (cellAt η'.hom V s)
      (H V z) (Ha V t m m') (Hθ V t n n') (Hη V s)⟩
  · rw [← Category.assoc,hi,Category.assoc,hd₁]
  · rw [← Category.assoc,hj',Category.assoc,hd₂]
end HodgeAtoms.Stack
