module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Transport an `IntegralClosedSubstack` along a fiberwise equivalence `φ : Z₁.W.toStack ⟶ W₂.toStack`. -/
theorem integralClosedSubstack_of_fiberwiseEquiv
    {B : Scheme.{u}} {X₁ X₂ : StackOver B}
    (Z₁ : IntegralClosedSubstack X₁)
    (hSep₂ : dmFiniteTypeProperStacks.IsSeparatedStack X₂)
    (hFT₂ : dmFiniteTypeProperStacks.IsFiniteTypeStack X₂)
    (hDM₂ : IsDeligneMumford X₂.X)
    (W₂ : ClosedSubstack X₂.X)
    (φ : StackInGroupoids.Hom Z₁.W.toStack W₂.toStack)
    (hφ : φ.IsFiberwiseEquiv) :
    ∃ Z₂ : IntegralClosedSubstack X₂, Z₂.W = W₂ := by
  haveI : ∀ b, (φ.app b).toFunctor.IsEquivalence := fun b =>
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ).mp hφ b.as.unop
  let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence φ
  let ψ : StackInGroupoids.Hom W₂.toStack Z₁.W.toStack := eqv.inv
  -- Step 1: Continuous surjection `|Z₁.W.toStack| → |W₂.toStack|` transports `IrreducibleSpace`.
  let f : StackPoints Z₁.W.toStack → StackPoints W₂.toStack :=
    Quot.map (fun a => ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩) (by
      rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
      refine ⟨L, hL, i, j, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (φ.naturality i.op.toLoc)).symm.app a.x ≪≫
        (φ.app ⟨op L⟩).toFunctor.mapIso e ≪≫
        (Cat.Hom.toNatIso (φ.naturality j.op.toLoc)).app b.x)
  have hf_comp : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z₁.W.toStack) (s : T),
      f (StackPoints.ofScheme t s) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp t φ) s := by
    intro T t s
    refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (W₂.toStack.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
      (Cat.Hom.toNatIso (φ.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (W₂.toStack.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).symm.app _
  have hf_cont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z₁.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W₂.toStack) f := by
    change @Continuous _ _ (StackPoints.instTopologicalSpace Z₁.W.toStack)
      (StackPoints.instTopologicalSpace W₂.toStack) f
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
    rw [continuous_coinduced_dom]
    have hfun : f ∘ StackPoints.ofScheme p =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp p φ) :=
      funext (hf_comp U p)
    rw [hfun]
    exact continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := Pseudofunctor.StrongTrans.vcomp p φ) continuous_coinduced_rng)
  have hf_surj : Function.Surjective f := by
    intro y
    refine Quot.inductionOn y fun b => ?_
    refine ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, (ψ.app ⟨op b.S⟩).toFunctor.obj b.x⟩, ?_⟩
    refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 b.S, 𝟙 b.S, ⟨?_⟩⟩
    have hpsi : (ψ.app ⟨op b.S⟩).toFunctor = (φ.app ⟨op b.S⟩).toFunctor.inv := by
      have := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app φ ⟨op b.S⟩
      exact congrArg Cat.Hom.toFunctor this
    let e_mid : (φ.app ⟨op b.S⟩).toFunctor.obj ((ψ.app ⟨op b.S⟩).toFunctor.obj b.x) ≅ b.x :=
      eqToIso (congrArg (fun F => (φ.app ⟨op b.S⟩).toFunctor.obj (F.obj b.x)) hpsi) ≪≫
        (φ.app ⟨op b.S⟩).toFunctor.asEquivalence.counitIso.app b.x
    exact (Cat.Hom.toNatIso (W₂.toStack.toSchPseudofunctor.mapId ⟨op b.S⟩)).app _ ≪≫
      e_mid ≪≫
      (Cat.Hom.toNatIso (W₂.toStack.toSchPseudofunctor.mapId ⟨op b.S⟩)).symm.app _
  have hIrr₂ :
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points W₂.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology W₂.toStack
      IrreducibleSpace (dmFiniteTypeProperStacks.points W₂.toStack) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z₁.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z₁.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W₂.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W₂.toStack
    haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points Z₁.W.toStack) := Z₁.irreducible
    have h_univ : IsIrreducible (Set.univ : Set (dmFiniteTypeProperStacks.points W₂.toStack)) := by
      have e : (Set.univ : Set (dmFiniteTypeProperStacks.points W₂.toStack)) = f '' Set.univ := by
        refine (Set.eq_univ_of_forall fun y => ?_).symm
        obtain ⟨x, hx⟩ := hf_surj y
        exact ⟨x, trivial, hx⟩
      rw [e]
      exact (IrreducibleSpace.isIrreducible_univ
        (dmFiniteTypeProperStacks.points Z₁.W.toStack)).image f hf_cont.continuousOn
    exact (irreducibleSpace_def _).mpr h_univ
  -- Step 2: Transport étale surjective atlases via `isRepresentableWith_comp_of_section`.
  have hφ_ff : ∀ b : Scheme.{u}ᵒᵖ, (φ.app ⟨b⟩).toFunctor.Full ∧ (φ.app ⟨b⟩).toFunctor.Faithful :=
    fun b => ⟨inferInstance, inferInstance⟩
  have hψ_ff : ∀ b : Scheme.{u}ᵒᵖ, (ψ.app ⟨b⟩).toFunctor.Full ∧ (ψ.app ⟨b⟩).toFunctor.Faithful :=
    fun b => by
      have h := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app φ ⟨b⟩
      haveI : (ψ.app ⟨b⟩).toFunctor.IsEquivalence := by
        change (eqv.inv.app ⟨b⟩).toFunctor.IsEquivalence
        rw [h]
        exact inferInstanceAs ((φ.app ⟨b⟩).toFunctor.inv.IsEquivalence)
      exact ⟨inferInstance, inferInstance⟩
  have hAtlas : ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) W₂.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p := by
    obtain ⟨U, p, hpE, hpS⟩ := Z₁.etaleAtlas_exists
    exact ⟨U, _,
      isRepresentableWith_comp_of_section _ p φ ψ hφ_ff eqv.counit W₂.toStack.isGroupoid hpE,
      isRepresentableWith_comp_of_section _ p φ ψ hφ_ff eqv.counit W₂.toStack.isGroupoid hpS⟩
  have hRed : ∀ (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W₂.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Surjective) q → IsReduced U := by
    intro U q hqE hqS
    exact Z₁.etaleAtlases_reduced U _
      (isRepresentableWith_comp_of_section _ q ψ φ hψ_ff eqv.unit.symm Z₁.W.toStack.isGroupoid hqE)
      (isRepresentableWith_comp_of_section _ q ψ φ hψ_ff eqv.unit.symm Z₁.W.toStack.isGroupoid hqS)
  have hDim : ∀ (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) W₂.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Surjective) q →
      topologicalKrullDim U = Z₁.dimension := by
    intro U q hqE hqS
    exact Z₁.dimension_eq_atlas U _
      (isRepresentableWith_comp_of_section _ q ψ φ hψ_ff eqv.unit.symm Z₁.W.toStack.isGroupoid hqE)
      (isRepresentableWith_comp_of_section _ q ψ φ hψ_ff eqv.unit.symm Z₁.W.toStack.isGroupoid hqS)
  exact ⟨{
    isSeparated := hSep₂
    isFiniteType := hFT₂
    isDeligneMumford := hDM₂
    W := W₂
    irreducible := hIrr₂
    etaleAtlas_exists := hAtlas
    etaleAtlases_reduced := hRed
    dimension := Z₁.dimension
    dimension_eq_atlas := hDim }, rfl⟩

/-- Transport an `IntegralClosedSubstack` across a span of fiberwise equivalences
`Z₁.W.toStack ← Q → W₂.toStack`. -/
theorem integralClosedSubstack_of_fiberwiseEquiv_span
    {B : Scheme.{u}} {X₁ X₂ : StackOver B}
    (Z₁ : IntegralClosedSubstack X₁)
    (hSep₂ : dmFiniteTypeProperStacks.IsSeparatedStack X₂)
    (hFT₂ : dmFiniteTypeProperStacks.IsFiniteTypeStack X₂)
    (hDM₂ : IsDeligneMumford X₂.X)
    (W₂ : ClosedSubstack X₂.X)
    {Q : StackInGroupoids.{u}}
    (e₁ : StackInGroupoids.Hom Q Z₁.W.toStack) (he₁ : e₁.IsFiberwiseEquiv)
    (e₂ : StackInGroupoids.Hom Q W₂.toStack) (he₂ : e₂.IsFiberwiseEquiv) :
    ∃ Z₂ : IntegralClosedSubstack X₂, Z₂.W = W₂ := by
  haveI : ∀ b, (e₁.app b).toFunctor.IsEquivalence := fun b =>
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e₁).mp he₁ b.as.unop
  haveI : ∀ b, (e₂.app b).toFunctor.IsEquivalence := fun b =>
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e₂).mp he₂ b.as.unop
  let eqv₁ := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence e₁
  let φ : StackInGroupoids.Hom Z₁.W.toStack W₂.toStack := eqv₁.inv ≫ e₂
  have hφ : φ.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff φ).mpr fun S => by
    let b : LocallyDiscrete Scheme.{u}ᵒᵖ := .mk (op S)
    change (φ.app b).toFunctor.IsEquivalence
    have hinv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app e₁ b
    haveI : (eqv₁.inv.app b).toFunctor.IsEquivalence := by
      rw [hinv]
      exact inferInstanceAs ((e₁.app b).toFunctor.inv.IsEquivalence)
    exact Functor.isEquivalence_trans (eqv₁.inv.app b).toFunctor (e₂.app b).toFunctor
  exact integralClosedSubstack_of_fiberwiseEquiv Z₁ hSep₂ hFT₂ hDM₂ W₂ φ hφ

end HodgeAtoms.Stack
