module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Uniqueness step of the coarse divisor formula comparison: any isomorphism of function
fields satisfying the comparison condition (for some lift of the coarse map through the
whole substack) is determined by its chart data, since the chart open immersion has
dense range and hence injective pullback on function fields; so two such isomorphisms
agree. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.comparison_exists_unique.unique"]
theorem coarseModuli_divisorFormula_comparison_unique {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (e₁ e₂ : substackFunctionField X W ≃+*
      substackFunctionField (StackOver.ofAlgSpace M) MWhole)
    (h₁ : ∃ π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
        π.left) ∧
      StackFunctionFieldPullback (StackOver.ofAlgSpace M) ν.source MWhole ν.sourceWhole π₀
        (ν.fieldIso.toRingHom.comp e₁.symm.toRingHom))
    (h₂ : ∃ π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
        π.left) ∧
      StackFunctionFieldPullback (StackOver.ofAlgSpace M) ν.source MWhole ν.sourceWhole π₀
        (ν.fieldIso.toRingHom.comp e₂.symm.toRingHom)) :
    e₁ = e₂ := by
  obtain ⟨π₀₁, hmod₁, hpull₁⟩ := h₁
  obtain ⟨π₀₂, hmod₂, hpull₂⟩ := h₂
  rw [stackFunctionFieldPullback_eq_substack] at hpull₁ hpull₂
  rw [substackFunctionFieldPullback_def] at hpull₁ hpull₂
  obtain ⟨c₁, U₁, i₁, j₁, hcmod₁, hyon₁, hi₁open, hi₁dense, hU₁int, hi₁dom, hj₁dom, h₁eq⟩ := hpull₁
  obtain ⟨c₂, U₂, i₂, j₂, hcmod₂, hyon₂, hi₂open, hi₂dense, hU₂int, hi₂dom, hj₂dom, h₂eq⟩ := hpull₂
  have hgroup : ∀ s, IsGroupoid ↥(((StackOver.ofAlgSpace M).X.toSchPseudofunctor).obj s) :=
    fun s => inferInstance
  have hc : c₁ = c₂ := by
    obtain ⟨m₁⟩ := hmod₁
    obtain ⟨m₂⟩ := hmod₂
    haveI : ∀ s, IsIso (m₁.app s) := fun s => Cat.Hom₂.isIso_of_isIso_app (m₁.app s)
    haveI : ∀ s, IsIso (m₂.app s) := fun s => Cat.Hom₂.isIso_of_isIso_app (m₂.app s)
    let e₁mod := Pseudofunctor.StrongTrans.isoMk (fun s => asIso (m₁.app s)) (fun f => m₁.naturality f)
    let e₂mod := Pseudofunctor.StrongTrans.isoMk (fun s => asIso (m₂.app s)) (fun f => m₂.naturality f)
    obtain ⟨ηπ, -⟩ := liftModification_closedSubstack (StackOver.ofAlgSpace M) MWhole.W
      π₀₁.left π₀₂.left (e₁mod ≪≫ e₂mod.symm)
    -- The two composite stack morphisms into the coarse space of `MWhole` are isomorphic.
    have egMod : Pseudofunctor.StrongTrans.Modification
        (((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp π₀₁.left).vcomp
          (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.1.left)
        (((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp π₀₂.left).vcomp
          (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.1.left) :=
      (Pseudofunctor.StrongTrans.associator
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left π₀₁.left
        (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.1.left).hom.as.vcomp
        ((Pseudofunctor.StrongTrans.whiskerLeft
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
          (Pseudofunctor.StrongTrans.whiskerRight ηπ.hom
            (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.1.left)).as.vcomp
          (Pseudofunctor.StrongTrans.associator
            (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left π₀₂.left
            (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.1.left).inv.as)
    obtain ⟨mc₁⟩ := hcmod₁
    have hc1cond : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left.vcomp
          (ofPresheafHom c₁.left.hom))
        (((show (ν.sourceWhole.W.toStackOver ν.source).toOver ⟶
            (MWhole.W.toStackOver (StackOver.ofAlgSpace M)).toOver from
            ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W ≫ π₀₂).left).vcomp
          (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.1.left)) :=
      ⟨mc₁.vcomp egMod⟩
    have hCoarseZ := (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.2.2.2.2.1
    have huniq := hCoarseZ.1 (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).1.left
      (((show (ν.sourceWhole.W.toStackOver ν.source).toOver ⟶
          (MWhole.W.toStackOver (StackOver.ofAlgSpace M)).toOver from
          ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W ≫ π₀₂).left).vcomp
        (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.1.left)
    have hleft : c₁.left = c₂.left := huniq.unique hc1cond hcmod₂
    exact Over.OverMorphism.ext hleft
  have hψ : ∀ x : substackFunctionField (StackOver.ofAlgSpace M) MWhole,
      ν.fieldIso (e₁.symm x) = ν.fieldIso (e₂.symm x) := by
    haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
    haveI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties (StackOver.ofAlgSpace M) MWhole).2.2
    haveI : AlgebraicGeometry.IsIntegral U₁ := hU₁int
    haveI : AlgebraicGeometry.IsIntegral U₂ := hU₂int
    haveI : IsOpenImmersion i₁ := hi₁open
    haveI : IsOpenImmersion i₂ := hi₂open
    haveI : IsDominant i₁ := hi₁dom
    haveI : IsDominant i₂ := hi₂dom
    haveI : IsDominant j₁ := hj₁dom
    haveI : IsDominant j₂ := hj₂dom
    -- The common chart: intersection of the two dense open ranges in the source chart.
    have hne1 : (i₁.opensRange : Set (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1).Nonempty := by
      rw [Scheme.Hom.coe_opensRange]
      obtain ⟨p⟩ : Nonempty U₁ := inferInstance
      exact ⟨i₁ p, p, rfl⟩
    have hne2 : (i₂.opensRange : Set (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1).Nonempty := by
      rw [Scheme.Hom.coe_opensRange]
      obtain ⟨p⟩ : Nonempty U₂ := inferInstance
      exact ⟨i₂ p, p, rfl⟩
    have hinter : ((i₁.opensRange ⊓ i₂.opensRange :
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.Opens) :
        Set (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1).Nonempty := by
      rw [TopologicalSpace.Opens.coe_inf]
      exact nonempty_preirreducible_inter i₁.opensRange.isOpen i₂.opensRange.isOpen hne1 hne2
    haveI : Nonempty ↥(i₁.opensRange ⊓ i₂.opensRange) := by
      obtain ⟨x₀, hx₀⟩ := hinter
      exact ⟨⟨x₀, hx₀⟩⟩
    haveI : Nonempty ↥(i₁.opensRange ⊓ i₂.opensRange).toScheme := by
      obtain ⟨x₀, hx₀⟩ := hinter
      exact ⟨⟨x₀, hx₀⟩⟩
    haveI : AlgebraicGeometry.IsIntegral (i₁.opensRange ⊓ i₂.opensRange).toScheme :=
      AlgebraicGeometry.isIntegral_of_isOpenImmersion
        (Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange))
    have hWdense : Dense ((i₁.opensRange ⊓ i₂.opensRange :
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1.Opens) :
        Set (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1) :=
      (i₁.opensRange ⊓ i₂.opensRange).isOpen.dense hinter
    haveI : IsDominant (Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange)) :=
      AlgebraicGeometry.Opens.isDominant_ι hWdense
    have hsub1 : Set.range ⇑(Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange)) ⊆ Set.range ⇑i₁ := by
      simp only [Scheme.Opens.range_ι, TopologicalSpace.Opens.coe_inf, Scheme.Hom.coe_opensRange]
      exact Set.inter_subset_left
    have hsub2 : Set.range ⇑(Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange)) ⊆ Set.range ⇑i₂ := by
      simp only [Scheme.Opens.range_ι, TopologicalSpace.Opens.coe_inf, Scheme.Hom.coe_opensRange]
      exact Set.inter_subset_right
    let l₁ := IsOpenImmersion.lift i₁ (Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange)) hsub1
    let l₂ := IsOpenImmersion.lift i₂ (Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange)) hsub2
    have hl1fac : l₁ ≫ i₁ = Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange) :=
      IsOpenImmersion.lift_fac _ _ _
    have hl2fac : l₂ ≫ i₂ = Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange) :=
      IsOpenImmersion.lift_fac _ _ _
    haveI : IsDominant (l₁ ≫ i₁) := by rw [hl1fac]; infer_instance
    haveI : IsDominant (l₂ ≫ i₂) := by rw [hl2fac]; infer_instance
    haveI : IsDominant l₁ := IsDominant.of_comp_of_isOpenImmersion l₁ i₁
    haveI : IsDominant l₂ := IsDominant.of_comp_of_isOpenImmersion l₂ i₂
    -- The two maps into the target chart agree after composing into its coarse space.
    have hjEq : l₁ ≫ j₁ = l₂ ≫ j₂ := by
      haveI : Mono (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.2.2.1 :=
        MorphismProperty.presheaf_mono_of_le AlgebraicGeometry.IsOpenImmersion.le_monomorphisms
          (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.2.2.2.2.2.2.2.2.1
      apply yoneda.map_injective
      apply (cancel_mono (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.2.2.1).mp
      have key1 : yoneda.map (l₁ ≫ j₁) ≫
            (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.2.2.1 =
          yoneda.map (Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange)) ≫
            (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 ≫ c₁.left.hom := by
        rw [yoneda.map_comp, Category.assoc, ← hyon₁]
        simp only [← Category.assoc, ← yoneda.map_comp, hl1fac]
      have key2 : yoneda.map (l₂ ≫ j₂) ≫
            (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.2.2.1 =
          yoneda.map (Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange)) ≫
            (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 ≫ c₂.left.hom := by
        rw [yoneda.map_comp, Category.assoc, ← hyon₂]
        simp only [← Category.assoc, ← yoneda.map_comp, hl2fac]
      rw [key1, key2, hc]
    intro x
    have compApply : ∀ {A B C : Scheme.{u}} [IrreducibleSpace ↥A] [IrreducibleSpace ↥B]
        [IrreducibleSpace ↥C] (f : A ⟶ B) (g : B ⟶ C) [IsDominant f] [IsDominant g]
        (y : C.functionField),
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap f)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g) y) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (f ≫ g)) y := by
      intro A B C _ _ _ f g _ _ y
      rw [Scheme.Hom.functionFieldMap_comp]
      rfl
    have ffCongr : ∀ {A B : Scheme.{u}} [IrreducibleSpace ↥A] [IrreducibleSpace ↥B]
        {f f₁ : A ⟶ B} [IsDominant f] [IsDominant f₁] (h : f = f₁) (y : B.functionField),
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap f) y =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap f₁) y := by
      intro A B _ _ f f₁ _ _ h y
      subst h
      rfl
    have eq1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange)))
          ((ν.fieldIso.toRingHom.comp e₁.symm.toRingHom) x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (l₁ ≫ j₁)) x :=
      (ffCongr hl1fac _).symm.trans
        ((compApply l₁ i₁ _).symm.trans
          ((congrArg (fun y => (AlgebraicGeometry.Scheme.Hom.functionFieldMap l₁) y)
            (h₁eq x)).trans (compApply l₁ j₁ x)))
    have eq2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange)))
          ((ν.fieldIso.toRingHom.comp e₂.symm.toRingHom) x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (l₂ ≫ j₂)) x :=
      (ffCongr hl2fac _).symm.trans
        ((compApply l₂ i₂ _).symm.trans
          ((congrArg (fun y => (AlgebraicGeometry.Scheme.Hom.functionFieldMap l₂) y)
            (h₂eq x)).trans (compApply l₂ j₂ x)))
    have hEq : (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange)))
          ((ν.fieldIso.toRingHom.comp e₁.symm.toRingHom) x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange)))
          ((ν.fieldIso.toRingHom.comp e₂.symm.toRingHom) x) :=
      eq1.trans ((ffCongr hjEq x).trans eq2.symm)
    exact (AlgebraicGeometry.Scheme.Hom.functionFieldMap
      (Scheme.Opens.ι (i₁.opensRange ⊓ i₂.opensRange))).hom.injective hEq
  have hsymm : e₁.symm = e₂.symm := by
    ext x
    exact ν.fieldIso.injective (hψ x)
  have h := congrArg RingEquiv.symm hsymm
  simpa using h

end HodgeAtoms.Stack
