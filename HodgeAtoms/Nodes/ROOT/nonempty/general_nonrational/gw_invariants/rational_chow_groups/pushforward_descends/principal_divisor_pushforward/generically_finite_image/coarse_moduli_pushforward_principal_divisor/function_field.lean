module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.choice_independence
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.def.stack_layer.coarse_moduli_initiality_of_equiv
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space_public.integral_coarse_moduli_space
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field_public.integralCoarseSpace_exists_dense_affine_open
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.modification_symm_of_presheaf_codomain

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The function field of `W` is isomorphic to the function field of the whole closed
substack of a coarse moduli space `M` of the source `S = W~` of a normalization datum
`ν : W~ ⟶ W`: compose the field isomorphism of the normalization datum (`ν.fieldIso`)
with the comparison of function fields of `S` and of the whole substack of `M` coming
from `coarsePairNativeComparison` for the coarse pair `(M, π)`. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_package.function_field"]
theorem coarsePackage_functionField {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (_ : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (_ : MWhole.W.objects.prop = ⊤) :
    Nonempty (substackFunctionField X W ≃+*
      substackFunctionField (StackOver.ofAlgSpace M) MWhole) := by
  rename_i hCoarseSrc hMwholeTop
  -- Selected coarse dense affine opens for the two whole substacks.
  set AS0 := selectedCoarseDenseAffineOpen ν.source ν.sourceWhole with hAS0
  set AS1 := selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole with hAS1
  have hDM0 := AS0.2.2.2.2.1
  have hSep0 := AS0.2.2.2.2.2.1
  have hFT0 := AS0.2.2.2.2.2.2.1
  have hCoarse0 := AS0.2.2.2.2.2.2.2.1
  have hV0 := AS0.2.2.2.2.2.2.2.2.1
  have hj0 := AS0.2.2.2.2.2.2.2.2.2.1
  have hd0 := AS0.2.2.2.2.2.2.2.2.2.2
  have hDM1 := AS1.2.2.2.2.1
  have hSep1 := AS1.2.2.2.2.2.1
  have hFT1 := AS1.2.2.2.2.2.2.1
  have hCoarse1 := AS1.2.2.2.2.2.2.2.1
  have hV1 := AS1.2.2.2.2.2.2.2.2.1
  have hj1 := AS1.2.2.2.2.2.2.2.2.2.1
  have hd1 := AS1.2.2.2.2.2.2.2.2.2.2
  letI : IsIntegral AS0.2.2.1 := hV0.2.2
  letI : IsIntegral AS1.2.2.1 := hV1.2.2
  -- Transport a coarse moduli structure along the inclusion of a whole substack:
  -- the inclusion is an equivalence (its inverse is the lift of the identity), and
  -- both parts of the coarse property (initiality, geometric-point bijection)
  -- transport along an equivalence.
  have transport : ∀ {B : Scheme.{u}} (Y : StackOver B) (Z : IntegralClosedSubstack Y)
      (hZ : Z.W.objects.prop = ⊤)
      (hDMZ : IsDeligneMumford Z.W.toStack)
      (hSepZ : dmFiniteTypeProperStacks.IsSeparatedStack (Z.W.toStackOver Y))
      (hFTZ : dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.W.toStackOver Y))
      (hDMY : IsDeligneMumford Y.X)
      (hSepY : dmFiniteTypeProperStacks.IsSeparatedStack Y)
      (hFTY : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (Q : AlgSpace.{u}) (q : StackInGroupoids.Hom Y.X (ofAlgSpace Q))
      (_ : coarseModuliSpaceDMStack Y hDMY hSepY hFTY Q q),
      coarseModuliSpaceDMStack (Z.W.toStackOver Y) hDMZ hSepZ hFTZ Q
        ((ClosedSubstack.inclusionOver Y Z.W).left.vcomp q) := by
    intro B Y Z hZ hDMZ hSepZ hFTZ hDMY hSepY hFTY Q q hC
    have mod_trans : ∀ {F G : SchPseudofunctor.{u}} {η₁ η₂ η₃ : F.StrongTrans G}
        (h₁ : Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₂))
        (h₂ : Nonempty (Pseudofunctor.StrongTrans.Modification η₂ η₃)),
        Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₃) :=
      fun h₁ h₂ => ⟨Pseudofunctor.StrongTrans.Modification.vcomp h₁.some h₂.some⟩
    have mod_symm_stack : ∀ {F : SchPseudofunctor.{u}} {G : StackInGroupoids.{u}}
        {η₁ η₂ : F.StrongTrans G.toSchPseudofunctor},
        Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₂) →
        Nonempty (Pseudofunctor.StrongTrans.Modification η₂ η₁) := by
      intro F G η₁ η₂ h
      obtain ⟨Γ⟩ := h
      have hIso : ∀ a, IsIso (Γ.app a) := fun a => by
        letI : IsGroupoid (G.toSchPseudofunctor.obj a) := G.isGroupoid a.as.unop
        exact Cat.Hom₂.isIso_of_isIso_app (Γ.app a)
      refine ⟨{
        app := fun a => inv (Γ.app a)
        naturality := fun {a b} f => by
          have _ := hIso a
          have _ := hIso b
          apply (cancel_epi (F.map f ◁ Γ.app b)).1
          apply (cancel_mono (Γ.app a ▷ G.toSchPseudofunctor.map f)).1
          simp only [Category.assoc]
          rw [← Bicategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id, Bicategory.whiskerLeft_id,
            Category.id_comp, ← Bicategory.comp_whiskerRight, IsIso.inv_hom_id,
            Bicategory.id_whiskerRight, Category.comp_id]
          exact (Γ.naturality f).symm }⟩
    have mod_of_eq : ∀ {F G : SchPseudofunctor.{u}} {η₁ η₂ : F.StrongTrans G},
        η₁ = η₂ → Nonempty (Pseudofunctor.StrongTrans.Modification η₁ η₂) := by
      intro F G η₁ η₂ h
      subst h
      exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
    let e := (ClosedSubstack.inclusionOver Y Z.W).left
    haveI : ∀ T, ((e.app T).toFunctor).IsEquivalence := by
      intro T
      letI : Z.W.objects.IsClosedUnderMapObj := Z.W.isClosedUnderMapObj
      refine { faithful := ?_, full := ?_, essSurj := ?_ }
      · change ((Z.W.objects.ι.app T).toFunctor).Faithful
        exact inferInstanceAs ((Z.W.objects.prop T).ι.Faithful)
      · change ((Z.W.objects.ι.app T).toFunctor).Full
        exact inferInstanceAs ((Z.W.objects.prop T).ι.Full)
      · exact ⟨fun y => ⟨⟨y, by rw [hZ]; trivial⟩, ⟨Iso.refl _⟩⟩⟩
    let equivE := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence e
    let e' := equivE.inv
    have he'e : Nonempty (Pseudofunctor.StrongTrans.Modification
        (e'.vcomp e) (Pseudofunctor.StrongTrans.id _)) :=
      ⟨equivE.counit.hom.as⟩
    have hee' : Nonempty (Pseudofunctor.StrongTrans.Modification
        (e.vcomp e') (Pseudofunctor.StrongTrans.id _)) :=
      ⟨equivE.unit.inv.as⟩
    constructor
    · intro A g
      obtain ⟨f, hf, huniq⟩ := hC.1 A (e'.vcomp g)
      refine ⟨f, ?_, fun f' hf' => ?_⟩
      · have h1 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft e ⟨Γ⟩).as) hf)
        have h2 := (hee'.map fun Γ => (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩ g).as)
        exact mod_trans (⟨(Pseudofunctor.StrongTrans.associator e q _).hom.as⟩)
          (mod_trans h1 (mod_trans (⟨(Pseudofunctor.StrongTrans.associator e e' g).inv.as⟩)
            (mod_trans h2 (⟨(Pseudofunctor.StrongTrans.leftUnitor g).hom.as⟩))))
      · apply huniq f'
        have h1 := (Nonempty.map (fun Γ => (Pseudofunctor.StrongTrans.whiskerLeft e' ⟨Γ⟩).as) hf')
        have h2 := ((mod_symm_stack he'e).map fun Γ =>
          (Pseudofunctor.StrongTrans.whiskerRight ⟨Γ⟩
            (q.vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom))).as)
        exact mod_trans (mod_symm_stack (G := ofAlgSpace A)
            (⟨(Pseudofunctor.StrongTrans.leftUnitor
              (q.vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom))).hom.as⟩))
          (mod_trans h2 (mod_trans (⟨(Pseudofunctor.StrongTrans.associator e' e _).hom.as⟩)
            (mod_trans (⟨(Pseudofunctor.StrongTrans.whiskerLeft e'
              ((Pseudofunctor.StrongTrans.associator e q _).inv)).as⟩) h1)))
    · refine IsGeometricPointBijection.of_obj (fun L _ _ m => ?_) (fun L _ _ x₁ x₂ hEq => ?_)
      · obtain ⟨y, hy⟩ := hC.2.exists_obj L m
        let x : Z.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩ :=
          (e'.app ⟨op (Spec (.of L))⟩).toFunctor.obj y
        obtain ⟨Γ⟩ := he'e
        have _ : IsGroupoid (Y.X.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩) :=
          Y.X.isGroupoid (Spec (.of L))
        let hIso : (e.app ⟨op (Spec (.of L))⟩).toFunctor.obj x ≅ y :=
          @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app y) (IsGroupoid.all_isIso _)
        refine ⟨x, ?_⟩
        exact (hom_eq Q.obj ((q.app ⟨op (Spec (.of L))⟩).toFunctor.map hIso.hom)).trans hy
      · obtain ⟨i⟩ := hC.2.nonempty_iso_obj L hEq
        obtain ⟨Γ⟩ := hee'
        have _ : IsGroupoid (Z.W.toStack.toSchPseudofunctor.obj ⟨op (Spec (.of L))⟩) :=
          Z.W.toStack.isGroupoid (Spec (.of L))
        let a₁ : (e'.app ⟨op (Spec (.of L))⟩).toFunctor.obj
            ((e.app ⟨op (Spec (.of L))⟩).toFunctor.obj x₁) ≅ x₁ :=
          @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app x₁) (IsGroupoid.all_isIso _)
        let a₂ : (e'.app ⟨op (Spec (.of L))⟩).toFunctor.obj
            ((e.app ⟨op (Spec (.of L))⟩).toFunctor.obj x₂) ≅ x₂ :=
          @asIso _ _ _ _ ((Γ.app ⟨op (Spec (.of L))⟩).toNatTrans.app x₂) (IsGroupoid.all_isIso _)
        exact ⟨a₁.symm ≪≫ (e'.app ⟨op (Spec (.of L))⟩).toFunctor.mapIso i ≪≫ a₂⟩
  -- Transport of the given coarse structure on `ν.source` to its whole substack.
  have hCoarseF0 : coarseModuliSpaceDMStack (ν.sourceWhole.W.toStackOver ν.source)
      hDM0 hSep0 hFT0 M.left
      ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp π.left) :=
    transport ν.source ν.sourceWhole ν.source_is_whole hDM0 hSep0 hFT0
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated ν.sourceWhole.isFiniteType
      M.left π.left hCoarseSrc
  have hIntM : integralAlgebraicSpace M.left :=
    integral_coarse_moduli_space ν.source ν.sourceWhole M.left
      ⟨hDM0, hSep0, hFT0, _, hCoarseF0⟩
  obtain ⟨Va, hVaAff, hVaNe, hVaInt, ja, hja, hda⟩ :=
    integralCoarseSpace_exists_dense_affine_open ν.source ν.sourceWhole M.left
      ⟨hDM0, hSep0, hFT0, _, hCoarseF0⟩ hIntM
  letI : IsIntegral Va := hVaInt
  -- Comparison for `ν.sourceWhole` between its selected coarse pair and `(M, π)`.
  obtain ⟨_, _, _, _, φa, _⟩ :=
    substackFunctionField_canonicalCFieldComparison ν.source ν.sourceWhole
      AS0.1.left M.left hDM0 hSep0 hFT0 AS0.2.1.left
      ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp π.left)
      hCoarse0 hCoarseF0 AS0.2.2.1 Va hV0 ⟨hVaAff, hVaNe, hVaInt⟩ AS0.2.2.2.1 ja hj0 hja hd0 hda
  -- The identity of `M.left`, as a stack, is its own coarse moduli space.
  have hCoarseId : coarseModuliSpaceDMStack (StackOver.ofAlgSpace M)
      hM.1 hM.2.1 hM.2.2 M.left (Pseudofunctor.StrongTrans.id _) := by
    constructor
    · intro A g
      have hex : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((Pseudofunctor.StrongTrans.id _).vcomp (ofPresheafHom (homOfStrongTrans g))) g) :=
        ⟨Pseudofunctor.StrongTrans.Modification.vcomp
          (Pseudofunctor.StrongTrans.leftUnitor _).hom.as
          (mapNatTransHomOfStrongTransIso g).hom.as⟩
      refine ⟨ObjectProperty.homMk (homOfStrongTrans g), hex, ?_⟩
      intro f' hf'
      have key : ∀ {φ₁ φ₂ : (Pseudofunctor.ofPresheaf M.left.obj).StrongTrans
            (Pseudofunctor.ofPresheaf A.obj)}
          (Γ : Pseudofunctor.StrongTrans.Modification φ₁ φ₂),
          homOfStrongTrans φ₁ = homOfStrongTrans φ₂ := by
        intro φ₁ φ₂ Γ
        ext c x
        exact Pseudofunctor.ofPresheaf.eq_of_hom ((Γ.app ⟨c⟩).toNatTrans.app ⟨⟨x⟩⟩)
      have hsymm : Nonempty (Pseudofunctor.StrongTrans.Modification g
          ((Pseudofunctor.StrongTrans.id _).vcomp
            (ofPresheafHom (homOfStrongTrans g)))) :=
        strongTransModification_symm_ofPresheaf
          (B := (StackOver.ofAlgSpace M).X.toSchPseudofunctor) hex.some
      have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((Pseudofunctor.StrongTrans.id _).vcomp (ofPresheafHom f'.hom))
          ((Pseudofunctor.StrongTrans.id _).vcomp
            (ofPresheafHom (homOfStrongTrans g)))) :=
        ⟨Pseudofunctor.StrongTrans.Modification.vcomp hf'.some hsymm.some⟩
      have hmod2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (ofPresheafHom f'.hom) (ofPresheafHom (homOfStrongTrans g))) :=
        ⟨Pseudofunctor.StrongTrans.Modification.vcomp
          (Pseudofunctor.StrongTrans.Modification.vcomp
            (Pseudofunctor.StrongTrans.leftUnitor _).inv.as hmod.some)
          (Pseudofunctor.StrongTrans.leftUnitor _).hom.as⟩
      have hhom : homOfStrongTrans (ofPresheafHom f'.hom) =
          homOfStrongTrans (ofPresheafHom (homOfStrongTrans g)) := key hmod2.some
      have hrw₁ : homOfStrongTrans (ofPresheafHom f'.hom) = f'.hom := by
        ext c x
        rfl
      have hrw₂ : homOfStrongTrans (ofPresheafHom (homOfStrongTrans g)) =
          homOfStrongTrans g := by
        ext c x
        rfl
      have hEq : f'.hom = (ObjectProperty.homMk (homOfStrongTrans g)).hom := by
        rw [← hrw₁, ← hrw₂]
        exact hhom
      exact ObjectProperty.hom_ext _ hEq
    · refine IsGeometricPointBijection.of_obj (fun L _ _ m => ?_) (fun L _ _ x₁ x₂ hEq => ?_)
      · exact ⟨⟨⟨m⟩⟩, rfl⟩
      · obtain ⟨⟨m₁⟩⟩ := x₁
        obtain ⟨⟨m₂⟩⟩ := x₂
        have hm : m₁ = m₂ := hEq
        subst hm
        exact ⟨Iso.refl _⟩
  -- Transport of that identity coarse structure to the whole substack `MWhole`.
  have hCoarseF1 : coarseModuliSpaceDMStack
      (MWhole.W.toStackOver (StackOver.ofAlgSpace M)) hDM1 hSep1 hFT1 M.left
      ((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left.vcomp
        (Pseudofunctor.StrongTrans.id _)) :=
    transport (StackOver.ofAlgSpace M) MWhole hMwholeTop hDM1 hSep1 hFT1
      hM.1 hM.2.1 hM.2.2 M.left (Pseudofunctor.StrongTrans.id _) hCoarseId
  -- Comparison for `MWhole` between `(M.left, id)` with open `Va` and its selected pair.
  obtain ⟨_, _, _, _, φb, _⟩ :=
    substackFunctionField_canonicalCFieldComparison (StackOver.ofAlgSpace M) MWhole
      M.left AS1.1.left hDM1 hSep1 hFT1
      ((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left.vcomp
        (Pseudofunctor.StrongTrans.id _))
      AS1.2.1.left hCoarseF1 hCoarse1 Va AS1.2.2.1 ⟨hVaAff, hVaNe, hVaInt⟩ hV1 ja AS1.2.2.2.1 hja hj1 hda hd1
  refine ⟨ν.fieldIso.trans ?_⟩
  have e0 : substackFunctionField ν.source ν.sourceWhole = AS0.2.2.1.functionField :=
    substackFunctionField_def _ _
  have e1 : substackFunctionField (StackOver.ofAlgSpace M) MWhole = AS1.2.2.1.functionField :=
    substackFunctionField_def _ _
  rw [e0, e1]
  exact RingEquiv.trans φa φb

end HodgeAtoms.Stack
