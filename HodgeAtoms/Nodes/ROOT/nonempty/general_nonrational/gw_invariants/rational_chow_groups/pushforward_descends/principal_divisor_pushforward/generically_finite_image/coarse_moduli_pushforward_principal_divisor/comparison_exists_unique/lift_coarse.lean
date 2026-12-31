module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.def.stack_layer.coarse_moduli_initiality_of_equiv
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of the coarse divisor formula comparison: the coarse map `π` of the normalization
source lifts through the inclusion of the whole closed substack `M_whole` of `M`, and the
coarse structure transports along the whole-substack inclusions (equivalences) to both the
whole substack of the normalization source and to `M_whole` itself. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.comparison_exists_unique.lift_coarse"]
theorem coarseModuli_divisorFormula_comparison_liftCoarse {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMtop : MWhole.W.objects.prop = ⊤) :
    ∃ π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
        π.left) ∧
      coarseModuliSpaceDMStack (ν.sourceWhole.W.toStackOver ν.source)
        (closedSubstack_inherits_stack_properties ν.source ν.sourceWhole).1
        (closedSubstack_inherits_stack_properties ν.source ν.sourceWhole).2.1
        (closedSubstack_inherits_stack_properties ν.source ν.sourceWhole).2.2
        M.left ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp π.left) ∧
      coarseModuliSpaceDMStack (MWhole.W.toStackOver (StackOver.ofAlgSpace M))
        (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) MWhole).1
        (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) MWhole).2.1
        (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) MWhole).2.2
        M.left (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left := by
  classical
  -- Every object of the stack of `M` lies in the whole closed substack `MWhole`.
  have hmemM : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (StackOver.ofAlgSpace M).X.toSchPseudofunctor.obj T),
      MWhole.W.objects.prop T x := by
    intro T x
    rw [hMtop]
    trivial
  -- The whole substack of the normalization source is the whole stack.
  have htopSrc : ν.sourceWhole.W.objects.prop = ⊤ := ν.source_is_whole
  have hmemSrc : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : ν.source.X.toSchPseudofunctor.obj T),
      ν.sourceWhole.W.objects.prop T x := by
    intro T x
    rw [htopSrc]
    trivial
  -- A whole closed substack inclusion is an equivalence on every fibre.
  have fibreEquiv : ∀ {F : StackOver (Spec (CommRingCat.of K))} (D : ClosedSubstack F.X),
      D.objects.prop = ⊤ →
      ∀ b : Scheme.{u}ᵒᵖ,
        (((ClosedSubstack.inclusionOver F D).left.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro F D hD b
    letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
    have e1 : (ClosedSubstack.inclusionOver F D).left = D.objects.ι := rfl
    rw [e1, Pseudofunctor.ObjectProperty.ι_app_toFunctor]
    have hprop : D.objects.prop ⟨b⟩ = ⊤ := by
      rw [hD]
      rfl
    have hmk : ∀ X : ↑(F.X.toSchPseudofunctor.obj ⟨b⟩), D.objects.prop ⟨b⟩ X :=
      fun X => by rw [hprop]; trivial
    refine CategoryTheory.Functor.IsEquivalence.mk'
      (CategoryTheory.ObjectProperty.lift _ (𝟭 _) hmk) ?_ ?_
    · exact CategoryTheory.NatIso.ofComponents
        (fun X => eqToIso (by cases X; rfl))
        (by intro X Y f; cases X; cases Y; simp; rfl)
    · exact CategoryTheory.NatIso.ofComponents (fun X => Iso.refl _) (by aesop_cat)
  -- Transport of the coarse property along a whole closed substack inclusion (source side).
  have transport : ∀ {F₂ : StackOver (Spec (CommRingCat.of K))} (D : ClosedSubstack F₂.X),
      D.objects.prop = ⊤
      → ∀ (h₁DM : IsDeligneMumford (D.toStackOver F₂).X)
        (h₁Sep : dmFiniteTypeProperStacks.IsSeparatedStack (D.toStackOver F₂))
        (h₁FT : dmFiniteTypeProperStacks.IsFiniteTypeStack (D.toStackOver F₂))
        (h₂DM : IsDeligneMumford F₂.X)
        (h₂Sep : dmFiniteTypeProperStacks.IsSeparatedStack F₂)
        (h₂FT : dmFiniteTypeProperStacks.IsFiniteTypeStack F₂)
        (q : StackInGroupoids.Hom F₂.X (ofAlgSpace M.left)),
        coarseModuliSpaceDMStack F₂ h₂DM h₂Sep h₂FT M.left q →
        coarseModuliSpaceDMStack (D.toStackOver F₂) h₁DM h₁Sep h₁FT M.left
          ((ClosedSubstack.inclusionOver F₂ D).left.vcomp q) := by
    intro F₂ D hD h₁DM h₁Sep h₁FT h₂DM h₂Sep h₂FT q hq
    have he : ∀ b : Scheme.{u}ᵒᵖ,
        (((ClosedSubstack.inclusionOver F₂ D).left.app ⟨b⟩).toFunctor).IsEquivalence :=
      fun b => fibreEquiv D hD b
    haveI : ∀ a, (((ClosedSubstack.inclusionOver F₂ D).left.app a).toFunctor).IsEquivalence :=
      fun a => he a.as
    constructor
    · exact coarseInitiality_of_equiv _ he q hq.1
    · let eqv := (ClosedSubstack.inclusionOver F₂ D).left.equivalenceOfIsEquivalence
      have hee' : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((ClosedSubstack.inclusionOver F₂ D).left.vcomp eqv.inv)
          (Pseudofunctor.StrongTrans.id _)) := ⟨eqv.unit.symm.hom.as⟩
      have he'e : Nonempty (Pseudofunctor.StrongTrans.Modification
          (eqv.inv.vcomp (ClosedSubstack.inclusionOver F₂ D).left)
          (Pseudofunctor.StrongTrans.id _)) := ⟨eqv.counit.hom.as⟩
      refine IsGeometricPointBijection.of_obj (fun L _ _ m => ?_) (fun L _ _ x₁ x₂ hEq => ?_)
      · obtain ⟨y, hy⟩ := hq.2.exists_obj L m
        let x : (D.toStackOver F₂).X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩ :=
          (eqv.inv.app ⟨op (Spec (.of L))⟩).toFunctor.obj y
        obtain ⟨Γ⟩ := he'e
        have _ : IsGroupoid (F₂.X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩) :=
          F₂.X.isGroupoid (Spec (.of L))
        let hIso : ((ClosedSubstack.inclusionOver F₂ D).left.app ⟨op (Spec (.of L))⟩).toFunctor.obj x ≅ y :=
          @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app y) (IsGroupoid.all_isIso _)
        refine ⟨x, ?_⟩
        exact (hom_eq M.left.obj ((q.app ⟨op (Spec (.of L))⟩).toFunctor.map hIso.hom)).trans hy
      · obtain ⟨i⟩ := hq.2.nonempty_iso_obj L hEq
        obtain ⟨Γ⟩ := hee'
        have _ : IsGroupoid ((D.toStackOver F₂).X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩) :=
          (D.toStackOver F₂).X.isGroupoid (Spec (.of L))
        let a₁ : (eqv.inv.app ⟨op (Spec (.of L))⟩).toFunctor.obj
            (((ClosedSubstack.inclusionOver F₂ D).left.app ⟨op (Spec (.of L))⟩).toFunctor.obj x₁) ≅ x₁ :=
          @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app x₁) (IsGroupoid.all_isIso _)
        let a₂ : (eqv.inv.app ⟨op (Spec (.of L))⟩).toFunctor.obj
            (((ClosedSubstack.inclusionOver F₂ D).left.app ⟨op (Spec (.of L))⟩).toFunctor.obj x₂) ≅ x₂ :=
          @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app x₂) (IsGroupoid.all_isIso _)
        exact ⟨a₁.symm ≪≫ (eqv.inv.app ⟨op (Spec (.of L))⟩).toFunctor.mapIso i ≪≫ a₂⟩
  -- The lift `π₀` of `π` through the whole substack of `M`.
  have hliftEq : (MWhole.W.lift π.left
        (fun T w => hmemM T ((π.left.app T).toFunctor.obj w))).vcomp
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left = π.left :=
    MWhole.W.lift_comp_inclusion π.left _
  let π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)) :=
    Over.homMk (MWhole.W.lift π.left (fun T w => hmemM T ((π.left.app T).toFunctor.obj w))) (by
      have h1 : (MWhole.W.lift π.left (fun T w => hmemM T ((π.left.app T).toFunctor.obj w))) ≫
          (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left = π.left :=
        hliftEq
      have step1 : (MWhole.W.lift π.left (fun T w => hmemM T ((π.left.app T).toFunctor.obj w))) ≫
            (MWhole.W.toStackOver (StackOver.ofAlgSpace M)).toOver.hom =
          ((MWhole.W.lift π.left (fun T w => hmemM T ((π.left.app T).toFunctor.obj w))) ≫
            (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left) ≫
            (StackOver.ofAlgSpace M).toBase := rfl
      rw [step1, h1]
      exact Over.w π)
  have hπ₀mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
      π.left) := by
    refine ⟨?_⟩
    have h2 : π₀.left = MWhole.W.lift π.left
        (fun T w => hmemM T ((π.left.app T).toFunctor.obj w)) := rfl
    rw [h2]
    exact Eq.mp (congrArg (fun f => Pseudofunctor.StrongTrans.Modification f π.left)
      hliftEq).symm (Pseudofunctor.StrongTrans.Modification.id _)
  refine ⟨π₀, hπ₀mod, ?_, ?_⟩
  · exact transport ν.sourceWhole.W htopSrc _ _ _ _ _ _ π.left hCoarse
  · -- The inclusion of the whole substack `MWhole` is itself a coarse moduli map to `M`:
    -- transport along its quasi-inverse, with the extracted presheaf map as the factorisation.
    have heM : ∀ b : Scheme.{u}ᵒᵖ,
        (((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left.app
          ⟨b⟩).toFunctor).IsEquivalence :=
      fun b => fibreEquiv MWhole.W hMtop b
    haveI : ∀ a, (((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left.app
        a).toFunctor).IsEquivalence := fun a => heM a.as
    let eqvM := (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left.equivalenceOfIsEquivalence
    constructor
    · intro A g
      obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap (η := eqvM.inv.vcomp g)
      refine ⟨⟨α⟩, ?_, ?_⟩
      · obtain ⟨Γ⟩ : Nonempty (Pseudofunctor.StrongTrans.Modification
            ((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left.vcomp
              (eqvM.inv.vcomp g)) g) := by
          have s1 : Pseudofunctor.StrongTrans.Modification
              (((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left).vcomp
                (eqvM.inv.vcomp g))
              ((((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left).vcomp
                eqvM.inv).vcomp g) :=
            (Pseudofunctor.StrongTrans.associator _ eqvM.inv g).inv.as
          have s2 : Pseudofunctor.StrongTrans.Modification
              ((((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left).vcomp
                  eqvM.inv).vcomp g)
              ((Pseudofunctor.StrongTrans.id _).vcomp g) :=
            (Pseudofunctor.StrongTrans.whiskerRight eqvM.unit.symm.hom g).as
          have s3 : Pseudofunctor.StrongTrans.Modification
              ((Pseudofunctor.StrongTrans.id _).vcomp g) g :=
            (Pseudofunctor.StrongTrans.leftUnitor g).hom.as
          exact ⟨s1.vcomp (s2.vcomp s3)⟩
        have Γ' : Pseudofunctor.StrongTrans.Modification
            ((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left.vcomp
              (CategoryTheory.Pseudofunctor.ofPresheafMap α)) g :=
          Eq.mp (congrArg
            (fun f => Pseudofunctor.StrongTrans.Modification
              ((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left.vcomp f) g)
            hα) Γ
        exact ⟨Γ'⟩
      · intro f' hf'
        obtain ⟨Γ⟩ := hf'
        have hmod : Pseudofunctor.StrongTrans.Modification
            (HodgeAtoms.Stack.ofPresheafHom f'.hom)
            (CategoryTheory.Pseudofunctor.ofPresheafMap α) := by
          have t1 : Pseudofunctor.StrongTrans.Modification
              (HodgeAtoms.Stack.ofPresheafHom f'.hom)
              ((Pseudofunctor.StrongTrans.id _).vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom)) :=
            (Pseudofunctor.StrongTrans.leftUnitor _).inv.as
          have t2 : Pseudofunctor.StrongTrans.Modification
              ((Pseudofunctor.StrongTrans.id _).vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom))
              ((eqvM.inv.vcomp
                (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left).vcomp
                (HodgeAtoms.Stack.ofPresheafHom f'.hom)) :=
            (Pseudofunctor.StrongTrans.whiskerRight eqvM.counit.symm.hom _).as
          have t3 : Pseudofunctor.StrongTrans.Modification
              ((eqvM.inv.vcomp
                  (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left).vcomp
                (HodgeAtoms.Stack.ofPresheafHom f'.hom))
              (eqvM.inv.vcomp ((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M)
                MWhole.W).left.vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom))) :=
            (Pseudofunctor.StrongTrans.associator eqvM.inv _ _).hom.as
          have t4 : Pseudofunctor.StrongTrans.Modification
              (eqvM.inv.vcomp ((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M)
                MWhole.W).left.vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom)))
              (eqvM.inv.vcomp g) :=
            (Pseudofunctor.StrongTrans.whiskerLeft eqvM.inv ⟨Γ⟩).as
          have t5 := t1.vcomp (t2.vcomp (t3.vcomp t4))
          exact Eq.mp (congrArg
            (fun f => Pseudofunctor.StrongTrans.Modification
              (HodgeAtoms.Stack.ofPresheafHom f'.hom) f) hα) t5
        have hhom : f'.hom = α :=
          Pseudofunctor.eq_of_ofPresheafMap_modification hmod
        obtain ⟨fhom⟩ := f'
        simp only [] at hhom
        rw [hhom]
    · refine IsGeometricPointBijection.of_obj (fun L _ _ m => ?_) (fun L _ _ x₁ x₂ hEq => ?_)
      · refine ⟨⟨ULift.up (Discrete.mk m), ?_⟩, ?_⟩
        · rw [hMtop]
          trivial
        · rfl
      · have hobj : x₁.obj = x₂.obj :=
          (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv _).injective hEq
        have hxx : x₁ = x₂ := by
          obtain ⟨a, ha⟩ := x₁
          obtain ⟨b, hb⟩ := x₂
          congr 1
        exact ⟨eqToIso hxx⟩

end HodgeAtoms.Stack
