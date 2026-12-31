module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_matching
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i
local notation "Hom" => StackOver.Hom
local notation "valAt(" f "," V "," z ")" => (((Over.Hom.left f).app V).toFunctor.obj z).down.as
local notation "Bz(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)

/-- Two maps from a stack to a scheme with the same value at every object are equal. -/
theorem Stack.bigJFixed_map_eq_of_values {N : StackInGroupoids.{0}} {Z : Scheme.{0}}
    (a b : St N ⟶ rep Z)
    (h : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (St N).obj V),
      ((a.app V).toFunctor.obj x).down.as = ((b.app V).toFunctor.obj x).down.as) : a = b :=
  strongTrans_eq_of_pt (P := yoneda.obj Z) (η := a) (θ := b) fun _ x => h _ x

/-- The two evaluations of a map to the product of a power with itself lie over the ground
field, also after each projection of the power. -/
theorem Stack.bigJFixed_tail_structure (F : Over SC) (n : ℕ) {P : StackOver SC}
    (t : Hom P (schemeOverStack Bz(schemePower F n))) :
    let Y := schemePower F n
    let t₁ : St P.X ⟶ rep Y.left := t.left.vcomp (sm (pullback.fst Y.hom Y.hom))
    let t₂ : St P.X ⟶ rep Y.left := t.left.vcomp (sm (pullback.snd Y.hom Y.hom))
    t₁ ≫ sm Y.hom = P.toBase ∧ t₂ ≫ sm Y.hom = P.toBase ∧
    (∀ j, (t₁ ≫ sm pr(F,n,j)) ≫ sm F.hom = P.toBase) ∧
    ∀ j, (t₂ ≫ sm pr(F,n,j)) ≫ sm F.hom = P.toBase := by
  intro Y t₁ t₂
  have hs : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St P.X).obj V), valAt(t,V,z) ≫ pullback.fst Y.hom Y.hom ≫ Y.hom =
      ((P.toBase.app V).toFunctor.obj z).down.as := fun V z => StackOver.Hom.str_app t V.as.unop z
  have hs' : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St P.X).obj V), valAt(t,V,z) ≫ pullback.snd Y.hom Y.hom ≫ Y.hom =
      ((P.toBase.app V).toFunctor.obj z).down.as := fun V z => by
    rw [← pullback.condition]; exact hs V z
  have aux : ∀ {A B C D E : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (k : D ⟶ E) (l : C ⟶ E),
      h ≫ k = l → ((f ≫ g) ≫ h) ≫ k = f ≫ g ≫ l := by
    intro A B C D E f g h k l e
    rw [Category.assoc,Category.assoc,e]
  have hp : ∀ j, pr(F,n,j) ≫ F.hom = Y.hom := fun j => WidePullback.π_arrow _ _
  refine ⟨Stack.bigJFixed_map_eq_of_values _ _ fun V z => ?_,
    Stack.bigJFixed_map_eq_of_values _ _ fun V z => ?_,
    fun j => Stack.bigJFixed_map_eq_of_values _ _ fun V z => ?_,
    fun j => Stack.bigJFixed_map_eq_of_values _ _ fun V z => ?_⟩
  · exact (Category.assoc _ _ _).trans (hs V z)
  · exact (Category.assoc _ _ _).trans (hs' V z)
  · exact (aux _ _ _ _ _ (hp j)).trans (hs V z)
  · exact (aux _ _ _ _ _ (hp j)).trans (hs' V z)

/-- The evaluations at the arms and at the marked points of the centre are the coordinates of
the two evaluations of the product. -/
theorem Stack.bigJFixed_tail_values (F : Over SC) (n : ℕ) {P X C : StackOver SC}
    (t : Hom P (schemeOverStack Bz(schemePower F n))) (x : Hom P X) (y : Hom P C)
    (β : Hom X (schemeOverStack (schemePower F n))) (c : Hom C (schemeOverStack (schemePower F n)))
    (h₁ : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St P.X).obj V), valAt(t,V,z) ≫
      pullback.fst (schemePower F n).hom (schemePower F n).hom =
        valAt(β,V,((Over.Hom.left x).app V).toFunctor.obj z))
    (h₂ : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St P.X).obj V), valAt(t,V,z) ≫
      pullback.snd (schemePower F n).hom (schemePower F n).hom =
        valAt(c,V,((Over.Hom.left y).app V).toFunctor.obj z)) :
    let Y := schemePower F n
    let t₁ : St P.X ⟶ rep Y.left := t.left.vcomp (sm (pullback.fst Y.hom Y.hom))
    let t₂ : St P.X ⟶ rep Y.left := t.left.vcomp (sm (pullback.snd Y.hom Y.hom))
    (∀ (j : Fin n) {B : StackOver SC} (p : Hom X B) (b : Hom B (schemeOverStack F)),
      (∀ V z, valAt(β,V,z) ≫ pr(F,n,j) = valAt(b,V,((Over.Hom.left p).app V).toFunctor.obj z)) →
      (x.left ≫ p.left) ≫ b.left = t₁ ≫ sm pr(F,n,j)) ∧
    ∀ (j : Fin n) (b : Hom C (schemeOverStack F)),
      (∀ V z, valAt(c,V,z) ≫ pr(F,n,j) = valAt(b,V,z)) →
      y.left ≫ b.left = t₂ ≫ sm pr(F,n,j) := by
  intro Y t₁ t₂
  refine ⟨fun j B p b h => Stack.bigJFixed_map_eq_of_values _ _ fun V z => ?_,
    fun j b h => Stack.bigJFixed_map_eq_of_values _ _ fun V z => ?_⟩
  · exact (h V _).symm.trans (congrArg (fun f => f ≫ pr(F,n,j)) (h₁ V z)).symm
  · exact (h V _).symm.trans (congrArg (fun f => f ≫ pr(F,n,j)) (h₂ V z)).symm

/-- On a stack over the preimage of the diagonal both evaluations of the product are the map to
the power, also after each projection. -/
theorem Stack.bigJFixed_tail_diagonal (F : Over SC) (n : ℕ) {P W : StackOver SC}
    (t : Hom P (schemeOverStack Bz(schemePower F n)))
    (j : Hom (schemeOverStack (schemePower F n)) (schemeOverStack Bz(schemePower F n)))
    (hj : j.left = sm (pullback.diagonal (schemePower F n).hom))
    (w : Hom W (StackOver.twoFibreProduct t j)) :
    let Y := schemePower F n
    let t₁ : St P.X ⟶ rep Y.left := t.left.vcomp (sm (pullback.fst Y.hom Y.hom))
    let t₂ : St P.X ⟶ rep Y.left := t.left.vcomp (sm (pullback.snd Y.hom Y.hom))
    let g : St W.X ⟶ St P.X := w.left.vcomp (StackOver.twoFibreProductFst t j).left
    let u : St W.X ⟶ rep Y.left := w.left.vcomp (StackOver.twoFibreProductSnd t j).left
    g.vcomp t₁ = u ∧ g.vcomp t₂ = u ∧
    (∀ k, g.vcomp (t₁.vcomp (sm pr(F,n,k))) = u.vcomp (sm pr(F,n,k))) ∧
    ∀ k, g.vcomp (t₂.vcomp (sm pr(F,n,k))) = u.vcomp (sm pr(F,n,k)) := by
  intro Y t₁ t₂ g u
  have key : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St W.X).obj V),
      valAt(t,V,(g.app V).toFunctor.obj z) = ((u.app V).toFunctor.obj z).down.as ≫
        pullback.diagonal Y.hom := by
    intro V z
    have e := eq_of_hom_schemeFibre (((w.left.app V).toFunctor.obj z).iso.hom)
    have h : ∀ q, valAt(j,V,q) = q.down.as ≫ pullback.diagonal Y.hom := by
      intro q
      rw [hj]
      rfl
    exact (congrArg (fun q => q.down.as) e).trans (h _)
  have k₁ : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St W.X).obj V), valAt(t,V,(g.app V).toFunctor.obj z) ≫
      pullback.fst Y.hom Y.hom = ((u.app V).toFunctor.obj z).down.as := fun V z => by
    rw [key,Category.assoc,pullback.diagonal_fst,Category.comp_id]
  have k₂ : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St W.X).obj V), valAt(t,V,(g.app V).toFunctor.obj z) ≫
      pullback.snd Y.hom Y.hom = ((u.app V).toFunctor.obj z).down.as := fun V z => by
    rw [key,Category.assoc,pullback.diagonal_snd,Category.comp_id]
  refine ⟨Stack.bigJFixed_map_eq_of_values _ _ fun V z => k₁ V z,
    Stack.bigJFixed_map_eq_of_values _ _ fun V z => k₂ V z,
    fun k => Stack.bigJFixed_map_eq_of_values _ _ fun V z =>
      congrArg (fun f => f ≫ pr(F,n,k)) (k₁ V z),
    fun k => Stack.bigJFixed_map_eq_of_values _ _ fun V z =>
      congrArg (fun f => f ≫ pr(F,n,k)) (k₂ V z)⟩

end HodgeAtoms
