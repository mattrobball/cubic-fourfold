module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder_existsUnique
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

@[blueprint "closedSubstackFundamentalCycle_pushforward_maximal_coeff"]
theorem closedSubstackFundamentalCycle_pushforward_maximal_coeff
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (he : IsProperMorphismDMStacks hX hY e)
    (hIso : e.left.IsFiberwiseEquiv) (k : ℤ)
    (α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k)
    (hα : IsClosedSubstackFundamentalCycle X hX
      ((top_isClosedSubstack X.X).choose) k α)
    (Z : {W : IntegralClosedSubstack Y //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    (Z.1.W ≤ (top_isClosedSubstack Y.X).choose ∧
      ∀ V : IntegralClosedSubstack Y,
        V.W ≤ (top_isClosedSubstack Y.X).choose → Z.1.W ≤ V.W →
          V.W ≤ Z.1.W) →
      ∀ (A : Scheme.{u}) (hA : IsLocallyNoetherian A)
        (p : StackInGroupoids.Hom (schemeStack A)
          (top_isClosedSubstack Y.X).choose.toStack) (a : A),
        IsRepresentableWith (HoldsViaSome @Etale) p →
        IsRepresentableWith (HoldsViaSome @Surjective) p →
        (a ∈ genericPoints A ∧
          ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.1.W.toStack)
            (x : T),
            @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
              (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack T t x) Set.univ ∧
            dmFiniteTypeProperStacks.pointOfScheme Y.X T
                (t.vcomp (Z.1.W.inclusionOver Y).left) x =
              dmFiniteTypeProperStacks.pointOfScheme Y.X A
                (p.vcomp ((top_isClosedSubstack Y.X).choose.inclusionOver Y).left) a) →
        (cyclePushforward hX hY e he k α) Z =
          ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a : ℚ) := by
  classical
  open scoped Bicategory Pseudofunctor.StrongTrans in
  intro hmax A hA p a hpe hps hLie
  -- Step 1: Quasi-inverse `e' : Y ⟶ X` over `Spec K`.
  have he_app_eqv : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((CategoryTheory.Over.Hom.left e).app b).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hIso T
  let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence (CategoryTheory.Over.Hom.left e)
  let e' : StackOver.Hom Y X := StackOver.Hom.mk' eqv.inv fun T y => by
    rw [← e.str_app T ((eqv.inv.app (.mk (Opposite.op T))).toFunctor.obj y)]
    have happ : eqv.inv.app (.mk (Opposite.op T)) =
        ((CategoryTheory.Over.Hom.left e).app (.mk (Opposite.op T))).toFunctor.inv.toCatHom :=
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app (CategoryTheory.Over.Hom.left e)
        (.mk (Opposite.op T))
    have hcounit : ((CategoryTheory.Over.Hom.left e).app (.mk (Opposite.op T))).toFunctor.obj
        ((eqv.inv.app (.mk (Opposite.op T))).toFunctor.obj y) ⟶ y := by
      rw [happ]
      exact ((CategoryTheory.Over.Hom.left e).app (.mk (Opposite.op T))).toFunctor.asEquivalence.counit.app y
    exact hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
      ((Y.toBase.app (.mk (Opposite.op T))).toFunctor.map hcounit)
  have he'_proj : (CategoryTheory.Over.Hom.left e') = eqv.inv := by
    dsimp only [e']
    rfl
  have hIso' : e'.left.IsFiberwiseEquiv := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff (CategoryTheory.Over.Hom.left e')).mpr fun T => ?_
    rw [he'_proj, Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
    have := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hIso T
    exact ((CategoryTheory.Over.Hom.left e).app (.mk (Opposite.op T))).toFunctor.asEquivalence.symm.isEquivalence_functor
  have hunit : (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from e.left) ≫
      (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from e'.left) ≅
      𝟙 X.X.toSchPseudofunctor := by
    change (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
      CategoryTheory.Over.Hom.left e) ≫
        (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          CategoryTheory.Over.Hom.left e') ≅ 𝟙 X.X.toSchPseudofunctor
    rw [he'_proj]
    exact eqv.unit.symm
  have hcounit : (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from e'.left) ≫
      (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from e.left) ≅
      𝟙 Y.X.toSchPseudofunctor := by
    change (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
      CategoryTheory.Over.Hom.left e') ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          CategoryTheory.Over.Hom.left e) ≅ 𝟙 Y.X.toSchPseudofunctor
    rw [he'_proj]
    exact eqv.counit
  -- Step 2: Fiberwise equivalences are representably finite, hence `IsProperMorphismDMStacks`.
  have hrep_fin_id : ∀ (S : StackInGroupoids.{u}),
      IsRepresentableWith
        (fun {Z₀ : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z₀ ⟶ yoneda.obj T) =>
          ∃ (U : Scheme.{u}) (eu : yoneda.obj U ≅ Z₀), IsFinite (yoneda.preimage (eu.hom ≫ q)))
        (Pseudofunctor.StrongTrans.id S.toSchPseudofunctor) := by
    intro S
    refine ⟨S.isGroupoid, S.isGroupoid, fun T t => ?_⟩
    let eqvT (b : Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback ((Pseudofunctor.StrongTrans.id S.toSchPseudofunctor).app ⟨b⟩).toFunctor
            (t.app ⟨b⟩).toFunctor :=
      { obj := fun y =>
          { fst := (t.app ⟨b⟩).toFunctor.obj y
            snd := y
            iso := Iso.refl _ }
        map := fun k =>
          { fst := (t.app ⟨b⟩).toFunctor.map k
            snd := k
            w := by erw [Category.comp_id, Category.id_comp]; rfl }
        map_id := fun y => by
          apply Limits.CategoricalPullback.hom_ext
          · exact CategoryTheory.Functor.map_id _ _
          · rfl
        map_comp := fun k₁ k₂ => by
          apply Limits.CategoricalPullback.hom_ext
          · exact CategoryTheory.Functor.map_comp _ _ _
          · rfl }
    let R : SpaceRep (Pseudofunctor.StrongTrans.id S.toSchPseudofunctor) t :=
      { space := yoneda.obj T
        isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj T
        equiv := eqvT
        isEquivalence := fun b =>
          ({ functor := eqvT b
             inverse := Limits.CategoricalPullback.π₂ _ _
             unitIso := NatIso.ofComponents (fun y => Iso.refl y) (by
               intros; erw [Category.comp_id, Category.id_comp]; rfl)
             counitIso := NatIso.ofComponents
               (fun q => Limits.CategoricalPullback.mkIso q.iso.symm (Iso.refl q.snd) (by
                 change q.iso.inv ≫ q.iso.hom = 𝟙 _ ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 q.snd)
                 rw [q.iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]))
               (by
                 intro q₁ q₂ m
                 apply Limits.CategoricalPullback.hom_ext
                 · have hw : m.fst ≫ q₂.iso.hom = q₁.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map m.snd :=
                     m.w
                   refine (CategoryTheory.Iso.comp_inv_eq q₂.iso).mpr ?_
                   change (t.app ⟨b⟩).toFunctor.map m.snd = (q₁.iso.inv ≫ m.fst) ≫ q₂.iso.hom
                   erw [Category.assoc, hw, ← Category.assoc, q₁.iso.inv_hom_id, Category.id_comp]
                 · change m.snd ≫ 𝟙 q₂.snd = 𝟙 q₁.snd ≫ m.snd
                   rw [Category.comp_id, Category.id_comp])
             functor_unitIso_comp := fun y => by
               apply Limits.CategoricalPullback.hom_ext
               · change (t.app ⟨b⟩).toFunctor.map (𝟙 y) ≫ 𝟙 _ = 𝟙 _
                 erw [CategoryTheory.Functor.map_id, Category.comp_id]
               · change 𝟙 y ≫ 𝟙 y = 𝟙 y; rw [Category.comp_id] } :
            CategoryTheory.Equivalence ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨b⟩)
              (Limits.CategoricalPullback ((Pseudofunctor.StrongTrans.id S.toSchPseudofunctor).app ⟨b⟩).toFunctor
                (t.app ⟨b⟩).toFunctor)).isEquivalence_functor
        naturality := fun {b b'} u =>
          NatIso.ofComponents
            (fun y => Limits.CategoricalPullback.mkIso
              ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app y) (Iso.refl _) (by
                simp only [TauCeti.Stack.twoFiberProduct.map, twoFibreProductCospan, eqvT]
                simp [CatCommSq.iso, Cat.Hom.toNatIso]
                change (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.app y ≫
                    ((S.toSchPseudofunctor.map u.toLoc).toFunctor.rightUnitor.inv.app _ ≫
                      (S.toSchPseudofunctor.map u.toLoc).toFunctor.leftUnitor.hom.app _) ≫
                      (S.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 _) ≫
                        (Cat.Hom.toNatIso (t.naturality u.toLoc)).inv.app y =
                    𝟙 _ ≫ (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
                simp only [Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app,
                  CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
                erw [Category.comp_id, Category.id_comp]
                exact (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom_inv_id_app y))
            (by
              intro y₁ y₂ k
              apply Limits.CategoricalPullback.hom_ext
              · exact (Cat.Hom.toNatIso (t.naturality u.toLoc)).hom.naturality k
              · change ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map k ≫ 𝟙 _ =
                  𝟙 _ ≫ ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map u.toLoc).toFunctor.map k
                rw [Category.comp_id, Category.id_comp]) }
    have hto : R.toBase = 𝟙 (yoneda.obj T) := by ext b x; rfl
    refine ⟨R, T, Iso.refl (yoneda.obj T), ?_⟩
    have hpre_id : yoneda.preimage ((Iso.refl (yoneda.obj T)).hom ≫ R.toBase) = 𝟙 T := by
      apply yoneda.map_injective
      simp [hto]
    rw [hpre_id]
    infer_instance
  have hproper_of_fiberwiseEquiv :
      ∀ {S₁ S₂ : StackOver (Spec (CommRingCat.of K))}
        (hS₁ : IsDeligneMumford S₁.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S₁ ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack S₁)
        (hS₂ : IsDeligneMumford S₂.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S₂ ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack S₂)
        (f : StackOver.Hom S₁ S₂), f.left.IsFiberwiseEquiv →
          IsProperMorphismDMStacks hS₁ hS₂ f := by
    intro S₁ S₂ hS₁ hS₂ f hf
    have hrep : IsRepresentableWith
        (fun {Z₀ : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z₀ ⟶ yoneda.obj T) =>
          ∃ (U : Scheme.{u}) (eu : yoneda.obj U ≅ Z₀), IsFinite (yoneda.preimage (eu.hom ≫ q)))
        f.left :=
      isRepresentableWith_of_iso
        (Bicategory.rightUnitor (show S₁.X.toSchPseudofunctor ⟶ S₂.X.toSchPseudofunctor from f.left))
        (IsRepresentableWith.precomp_fiberwiseEquiv f.left hf
          (Pseudofunctor.StrongTrans.id S₂.X.toSchPseudofunctor) (hrep_fin_id S₂.X))
    exact ⟨isProperMorphismDMStacks_of_representable_finite_qc hS₁ hS₂ f hrep,
      isProperMorphismDMStacks_of_representable_finite_lft hS₁ hS₂ f hrep,
      isProperMorphismDMStacks_of_representable_finite_separated hS₁ hS₂ f hrep,
      isProperMorphismDMStacks_of_representable_finite_closed hS₁ hS₂ f hrep⟩
  have he' : IsProperMorphismDMStacks hY hX e' := hproper_of_fiberwiseEquiv hY hX e' hIso'
  have hidX : IsProperMorphismDMStacks hX hX (𝟙 (StackOver.toOver X)) :=
    hproper_of_fiberwiseEquiv hX hX (𝟙 (StackOver.toOver X)) (StackInGroupoids.Hom.isFiberwiseEquiv_id X.X)
  have hidY : IsProperMorphismDMStacks hY hY (𝟙 (StackOver.toOver Y)) :=
    hproper_of_fiberwiseEquiv hY hY (𝟙 (StackOver.toOver Y)) (StackInGroupoids.Hom.isFiberwiseEquiv_id Y.X)
  -- Step 3: `e'_* ∘ e_* = id` and `e_* ∘ e'_* = id`.
  have hcomp_ee' : (cyclePushforward hY hX e' he' k).comp (cyclePushforward hX hY e he k) =
      LinearMap.id := by
    have h := cyclePushforward_comp_eq_of_iso hX hY hX hX e e'
      (𝟙 (StackOver.toOver X)) (𝟙 (StackOver.toOver X)) he he' hidX hidX
      ⟨hunit ≪≫ (Bicategory.leftUnitor _).symm⟩ k
    rw [(properCyclePushforwardFunctoriality X hX k).1 hidX] at h
    simpa using h
  have hcomp_e'e : (cyclePushforward hX hY e he k).comp (cyclePushforward hY hX e' he' k) =
      LinearMap.id := by
    have h := cyclePushforward_comp_eq_of_iso hY hX hY hY e' e
      (𝟙 (StackOver.toOver Y)) (𝟙 (StackOver.toOver Y)) he' he hidY hidY
      ⟨hcounit ≪≫ (Bicategory.leftUnitor _).symm⟩ k
    rw [(properCyclePushforwardFunctoriality Y hY k).1 hidY] at h
    simpa using h
  -- Step 4: Generic stabilizer order is preserved by fiberwise equivalence on a reduced image.
  have hstab_eq : ∀ {S₁ S₂ : StackOver (Spec (CommRingCat.of K))}
      (f : StackOver.Hom S₁ S₂) (hf : f.left.IsFiberwiseEquiv)
      (W : IntegralClosedSubstack S₁) (V : IntegralClosedSubstack S₂)
      (r : StackOver.Hom (W.W.toStackOver S₁) (V.W.toStackOver S₂)),
      Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from r.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ S₂.X.toSchPseudofunctor from
            (V.W.inclusionOver S₂).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ S₁.X.toSchPseudofunctor from
          (W.W.inclusionOver S₁).left) ≫
          (show S₁.X.toSchPseudofunctor ⟶ S₂.X.toSchPseudofunctor from f.left)) →
      @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ b : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField, (r.left.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x⟩)} →
      genericStabilizerOrder S₁ W = genericStabilizerOrder S₂ V := by
    intro S₁ S₂ f hf W V r ⟨hiso_r⟩ hdense_r
    let : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V.W.toStack
    have : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
    have : IrreducibleSpace (dmFiniteTypeProperStacks.points V.W.toStack) := V.irreducible
    obtain ⟨U₁, i₁, f₁, himm₁, hcompat₁, hdense₁, hn₁⟩ :=
      Classical.epsilon_spec (genericStabilizerOrder_existsUnique S₁ W).exists
    obtain ⟨U₂, i₂, f₂, himm₂, hcompat₂, hdense₂, hn₂⟩ :=
      Classical.epsilon_spec (genericStabilizerOrder_existsUnique S₂ V).exists
    have hopen₁ : IsOpen (Set.range f₁) :=
      representableOpenImmersion_points_range_isOpen i₁.left himm₁.2.2.2.2.2.2 f₁ hcompat₁
    have hopen₂ : IsOpen (Set.range f₂) :=
      representableOpenImmersion_points_range_isOpen i₂.left himm₂.2.2.2.2.2.2 f₂ hcompat₂
    obtain ⟨g, hgc, hg⟩ :=
      exists_continuous_points_map_mk (X := W.W.toStack) (Y := V.W.toStack) r.left
    have hg_dense : Dense (Set.range g) := by
      refine hdense_r.mono ?_
      rintro y ⟨b, rfl⟩
      exact ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩, hg b⟩
    have hne₁ : (Set.range f₁).Nonempty :=
      have := hdense₁.nonempty; Set.range_nonempty f₁
    have hne₂ : (Set.range f₂).Nonempty :=
      have := hdense₂.nonempty; Set.range_nonempty f₂
    have hpre_ne : (g ⁻¹' Set.range f₂).Nonempty := by
      obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := hg_dense.exists_mem_open hopen₂ hne₂
      exact ⟨x₀, hx₀⟩
    obtain ⟨pt, hpt_pre, hpt₁⟩ :=
      (hopen₁.dense hne₁).inter_open_nonempty _ (hopen₂.preimage hgc) hpre_ne
    obtain ⟨⟨S, hS, y⟩, rfl⟩ := Quot.exists_rep pt
    obtain ⟨k0, hk0, ⟨eS⟩⟩ := id hS
    let : Field k0 := hk0.toField
    let L : Type u := AlgebraicClosure k0
    let m : Spec (.of L) ⟶ S :=
      Spec.map (CommRingCat.ofHom (algebraMap k0 L)) ≫ eS.inv
    let wL : W.W.toStack.toSchPseudofunctor.obj ⟨Opposite.op (Spec (.of L))⟩ :=
      (W.W.toStack.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj y
    have hclassW : (show dmFiniteTypeProperStacks.points W.W.toStack from
        Quot.mk _ ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩, wL⟩) =
        Quot.mk _ ⟨S, hS, y⟩ :=
      Quot.sound ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩, 𝟙 _, m,
        ⟨(Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
          (.mk (Opposite.op (Spec (.of L)))))).app wL⟩⟩
    obtain ⟨x₁, ⟨ex₁⟩⟩ := representableOpenImmersion_lift_field_point i₁.left himm₁.2.2.2.2.2.2 f₁
      hcompat₁ L wL (Set.mem_of_eq_of_mem hclassW hpt₁)
    have hmemV : (show dmFiniteTypeProperStacks.points V.W.toStack from
        Quot.mk _ ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩,
          (r.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj wL⟩) ∈ Set.range f₂ := by
      have hgw := hg ⟨Spec (.of L), ⟨.of L, Field.toIsField L, ⟨Iso.refl _⟩⟩, wL⟩
      rw [← hgw, hclassW]
      exact hpt_pre
    obtain ⟨x₂, ⟨ex₂⟩⟩ := representableOpenImmersion_lift_field_point i₂.left himm₂.2.2.2.2.2.2 f₂
      hcompat₂ L ((r.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj wL) hmemV
    have h₁ : Nat.card (Aut ((i₁.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj x₁)) =
        genericStabilizerOrder S₁ W := (hn₁ L x₁).2
    have h₂ : Nat.card (Aut ((i₂.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj x₂)) =
        genericStabilizerOrder S₂ V := (hn₂ L x₂).2
    rw [← h₁, ← h₂]
    -- Compare `Aut (i₁ x₁) ≃ Aut wL ≃ Aut (ι_W wL) ≃ Aut (f (ι_W wL)) ≃ Aut (ι_V (r wL)) ≃ Aut (r wL) ≃ Aut (i₂ x₂)`
    have : (f.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff f.left).mp hf (Spec (.of L))
    let ιW := (W.W.objects.prop ⟨Opposite.op (Spec (.of L))⟩).ι
    let ιV := (V.W.objects.prop ⟨Opposite.op (Spec (.of L))⟩).ι
    let fF := (f.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor
    let ffW := ObjectProperty.fullyFaithfulι (W.W.objects.prop ⟨Opposite.op (Spec (.of L))⟩)
    let ffV := ObjectProperty.fullyFaithfulι (V.W.objects.prop ⟨Opposite.op (Spec (.of L))⟩)
    let ffF := fF.asEquivalence.fullyFaithfulFunctor
    let isoApp : ιV.obj ((r.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj wL) ≅
        fF.obj (ιW.obj wL) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hiso_r
        (LocallyDiscrete.mk (Opposite.op (Spec (.of L)))))).app wL
    let e1 : Aut ((i₁.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj x₁) ≃ Aut wL :=
      { toFun := fun g => Aut.of (ex₁.symm ≪≫ g.asIso ≪≫ ex₁)
        invFun := fun g => Aut.of (ex₁ ≪≫ g.asIso ≪≫ ex₁.symm)
        left_inv := fun g => Aut.ext (Iso.ext (by
          change ex₁.hom ≫ (ex₁.inv ≫ g.asIso.hom ≫ ex₁.hom) ≫ ex₁.inv = g.asIso.hom
          erw [← Category.assoc, ← Category.assoc, ex₁.hom_inv_id, Category.id_comp,
            Category.assoc, ex₁.hom_inv_id, Category.comp_id]))
        right_inv := fun g => Aut.ext (Iso.ext (by
          change ex₁.inv ≫ (ex₁.hom ≫ g.asIso.hom ≫ ex₁.inv) ≫ ex₁.hom = g.asIso.hom
          erw [← Category.assoc, ← Category.assoc, ex₁.inv_hom_id, Category.id_comp,
            Category.assoc, ex₁.inv_hom_id, Category.comp_id])) }
    let e2 : Aut wL ≃ Aut (ιW.obj wL) :=
      { toFun := fun g => Aut.of (ιW.mapIso g.asIso)
        invFun := fun g => Aut.of (ffW.preimageIso g.asIso)
        left_inv := fun g => Aut.ext (Iso.ext (ffW.preimage_map g.asIso.hom))
        right_inv := fun g => Aut.ext (Iso.ext (ffW.map_preimage g.asIso.hom)) }
    let e3 : Aut (ιW.obj wL) ≃ Aut (fF.obj (ιW.obj wL)) :=
      { toFun := fun g => Aut.of (fF.mapIso g.asIso)
        invFun := fun g => Aut.of (ffF.preimageIso g.asIso)
        left_inv := fun g => Aut.ext (Iso.ext (ffF.preimage_map g.asIso.hom))
        right_inv := fun g => Aut.ext (Iso.ext (ffF.map_preimage g.asIso.hom)) }
    let e4 : Aut (fF.obj (ιW.obj wL)) ≃
        Aut (ιV.obj ((r.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj wL)) :=
      { toFun := fun g => Aut.of (isoApp ≪≫ g.asIso ≪≫ isoApp.symm)
        invFun := fun g => Aut.of (isoApp.symm ≪≫ g.asIso ≪≫ isoApp)
        left_inv := fun g => Aut.ext (Iso.ext (by
          change isoApp.inv ≫ (isoApp.hom ≫ g.asIso.hom ≫ isoApp.inv) ≫ isoApp.hom = g.asIso.hom
          erw [← Category.assoc, ← Category.assoc, isoApp.inv_hom_id, Category.id_comp,
            Category.assoc, isoApp.inv_hom_id, Category.comp_id]))
        right_inv := fun g => Aut.ext (Iso.ext (by
          change isoApp.hom ≫ (isoApp.inv ≫ g.asIso.hom ≫ isoApp.hom) ≫ isoApp.inv = g.asIso.hom
          erw [← Category.assoc, ← Category.assoc, isoApp.hom_inv_id, Category.id_comp,
            Category.assoc, isoApp.hom_inv_id, Category.comp_id])) }
    let e5 : Aut (ιV.obj ((r.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj wL)) ≃
        Aut ((r.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj wL) :=
      { toFun := fun g => Aut.of (ffV.preimageIso g.asIso)
        invFun := fun g => Aut.of (ιV.mapIso g.asIso)
        left_inv := fun g => Aut.ext (Iso.ext (ffV.map_preimage g.asIso.hom))
        right_inv := fun g => Aut.ext (Iso.ext (ffV.preimage_map g.asIso.hom)) }
    let e6 : Aut ((r.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj wL) ≃
        Aut ((i₂.left.app ⟨Opposite.op (Spec (.of L))⟩).toFunctor.obj x₂) :=
      { toFun := fun g => Aut.of (ex₂ ≪≫ g.asIso ≪≫ ex₂.symm)
        invFun := fun g => Aut.of (ex₂.symm ≪≫ g.asIso ≪≫ ex₂)
        left_inv := fun g => Aut.ext (Iso.ext (by
          change ex₂.inv ≫ (ex₂.hom ≫ g.asIso.hom ≫ ex₂.inv) ≫ ex₂.hom = g.asIso.hom
          erw [← Category.assoc, ← Category.assoc, ex₂.inv_hom_id, Category.id_comp,
            Category.assoc, ex₂.inv_hom_id, Category.comp_id]))
        right_inv := fun g => Aut.ext (Iso.ext (by
          change ex₂.hom ≫ (ex₂.inv ≫ g.asIso.hom ≫ ex₂.hom) ≫ ex₂.inv = g.asIso.hom
          erw [← Category.assoc, ← Category.assoc, ex₂.hom_inv_id, Category.id_comp,
            Category.assoc, ex₂.hom_inv_id, Category.comp_id])) }
    exact Nat.card_congr (((((e1.trans e2).trans e3).trans e4).trans e5).trans e6)
  -- Step 5: `cyclePushforward e` sends every generator to a single generator with coefficient `1`.
  have hsingle_e : ∀ w : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      ∃ V : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        cyclePushforward hX hY e he k (Finsupp.single w 1) = Finsupp.single V 1 := by
    intro w
    obtain ⟨V, r, d, -, hiso_r, hdense_r, -, hpos_r, hneg_r⟩ :=
      cyclePushforward_single_spec hX hY e he k w
    have hV_dim : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k := by
      by_contra hnot
      have h0 : cyclePushforward hX hY e he k (Finsupp.single w 1) = 0 := hneg_r hnot
      have h1 : Finsupp.single w (1 : ℚ) = 0 := by
        have hcomp := congrArg (fun L => L (Finsupp.single w 1)) hcomp_ee'
        simpa [h0] using hcomp.symm
      have h2 := congrArg (fun f => f w) h1
      simp at h2
    obtain ⟨W', r', d', -, hiso_r', hdense_r', -, hpos_r', hneg_r'⟩ :=
      cyclePushforward_single_spec hY hX e' he' k ⟨V, hV_dim⟩
    have hW'_dim : W'.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k := by
      by_contra hnot
      have h0 : cyclePushforward hY hX e' he' k (Finsupp.single ⟨V, hV_dim⟩ 1) = 0 := hneg_r' hnot
      have h1 : Finsupp.single w (1 : ℚ) = 0 := by
        have hcomp := congrArg (fun L => L (Finsupp.single w 1)) hcomp_ee'
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
        rw [hpos_r hV_dim] at hcomp
        have hsmul : Finsupp.single (⟨V, hV_dim⟩ : {W : IntegralClosedSubstack Y //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
            ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) / (genericStabilizerOrder X w.1 : ℚ)) =
            ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) / (genericStabilizerOrder X w.1 : ℚ)) •
              Finsupp.single ⟨V, hV_dim⟩ 1 := by simp
        rw [hsmul, map_smul, h0, smul_zero] at hcomp
        exact hcomp.symm
      have h2 := congrArg (fun f => f w) h1
      simp at h2
    have hcomp := congrArg (fun L => L (Finsupp.single w 1)) hcomp_ee'
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
    rw [hpos_r hV_dim] at hcomp
    have hsmul : Finsupp.single (⟨V, hV_dim⟩ : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) / (genericStabilizerOrder X w.1 : ℚ)) =
        ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) / (genericStabilizerOrder X w.1 : ℚ)) •
          Finsupp.single ⟨V, hV_dim⟩ 1 := by simp
    rw [hsmul, map_smul, hpos_r' hW'_dim, Finsupp.smul_single, smul_eq_mul] at hcomp
    have hW'_eq : (⟨W', hW'_dim⟩ : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) = w := by
      by_contra hne
      have h2 := congrArg (fun f => f w) hcomp
      rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same] at h2
      exact zero_ne_one h2
    have hW'_val : W' = w.1 := congrArg Subtype.val hW'_eq
    have hcoeff : ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) / (genericStabilizerOrder X w.1 : ℚ)) *
        ((d' : ℚ) * (genericStabilizerOrder X W' : ℚ) / (genericStabilizerOrder Y V : ℚ)) = 1 := by
      have h2 := congrArg (fun f => f w) hcomp
      rw [hW'_eq] at h2
      simpa using h2
    rw [hW'_val] at hcoeff
    have hposW : (genericStabilizerOrder X w.1 : ℚ) ≠ 0 := by
      exact_mod_cast (genericStabilizerOrder_pos X w.1).ne'
    have hposV : (genericStabilizerOrder Y V : ℚ) ≠ 0 := by
      exact_mod_cast (genericStabilizerOrder_pos Y V).ne'
    have hdd' : (d : ℚ) * (d' : ℚ) = 1 := by
      have h3 : ((d : ℚ) * (genericStabilizerOrder Y V : ℚ) / (genericStabilizerOrder X w.1 : ℚ)) *
          ((d' : ℚ) * (genericStabilizerOrder X w.1 : ℚ) / (genericStabilizerOrder Y V : ℚ)) =
          (d : ℚ) * (d' : ℚ) := by
        field_simp
      rw [← h3, hcoeff]
    have hd1 : d = 1 := by
      have hnat : d * d' = 1 := by exact_mod_cast hdd'
      exact Nat.eq_one_of_mul_eq_one_right hnat
    have hstab : genericStabilizerOrder X w.1 = genericStabilizerOrder Y V :=
      hstab_eq e hIso w.1 V r hiso_r hdense_r
    refine ⟨⟨V, hV_dim⟩, ?_⟩
    rw [hpos_r hV_dim, hd1, hstab]
    have hposV' : (genericStabilizerOrder Y V : ℚ) ≠ 0 := hposV
    simp [hposV']
  -- Symmetrically, get `w₀` for `Z` via `e'`.
  obtain ⟨W₀, r', d', -, ⟨hiso_r'⟩, hdense_r', -, hpos_r', hneg_r'⟩ :=
    cyclePushforward_single_spec hY hX e' he' k Z
  have hW₀_dim : W₀.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k := by
    by_contra hnot
    have h0 : cyclePushforward hY hX e' he' k (Finsupp.single Z 1) = 0 := hneg_r' hnot
    have h1 : Finsupp.single Z (1 : ℚ) = 0 := by
      have hcomp := congrArg (fun L => L (Finsupp.single Z 1)) hcomp_e'e
      simpa [h0] using hcomp.symm
    have h2 := congrArg (fun f => f Z) h1
    simp at h2
  let w₀ : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} := ⟨W₀, hW₀_dim⟩
  have he'_Z_eq_w₀ : cyclePushforward hY hX e' he' k (Finsupp.single Z 1) = Finsupp.single w₀ 1 := by
    obtain ⟨Z', hZ'⟩ := hsingle_e w₀
    have hcomp := congrArg (fun L => L (Finsupp.single Z 1)) hcomp_e'e
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hcomp
    rw [hpos_r' hW₀_dim] at hcomp
    have hsmul : Finsupp.single w₀
        ((d' : ℚ) * (genericStabilizerOrder X W₀ : ℚ) / (genericStabilizerOrder Y Z.1 : ℚ)) =
        ((d' : ℚ) * (genericStabilizerOrder X W₀ : ℚ) / (genericStabilizerOrder Y Z.1 : ℚ)) •
          Finsupp.single w₀ 1 := by simp
    rw [hsmul, map_smul, hZ', Finsupp.smul_single, smul_eq_mul, mul_one] at hcomp
    have hZ'_eq : Z' = Z := by
      by_contra hne
      have h2 := congrArg (fun f => f Z) hcomp
      rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same] at h2
      exact zero_ne_one h2
    have hcoeff : (d' : ℚ) * (genericStabilizerOrder X W₀ : ℚ) / (genericStabilizerOrder Y Z.1 : ℚ) = 1 := by
      have h2 := congrArg (fun f => f Z) hcomp
      rw [hZ'_eq] at h2
      simpa using h2
    rw [hpos_r' hW₀_dim, hcoeff]
  have he_w₀_eq_Z : cyclePushforward hX hY e he k (Finsupp.single w₀ 1) = Finsupp.single Z 1 := by
    have hcomp := congrArg (fun L => L (Finsupp.single Z 1)) hcomp_e'e
    simpa [he'_Z_eq_w₀] using hcomp
  have hpush_eq : (cyclePushforward hX hY e he k α) Z = α w₀ := by
    refine Finsupp.induction_linear α ?_ ?_ ?_
    · simp
    · intro f g hf hg
      simp [hf, hg]
    · intro w c
      have hsmul : Finsupp.single w c = c • Finsupp.single w (1 : ℚ) := by simp
      rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul]
      obtain ⟨V, hV⟩ := hsingle_e w
      rw [hV]
      by_cases hww : w = w₀
      · subst hww
        have hVZ : V = Z := by
          have h1 : Finsupp.single V (1 : ℚ) = Finsupp.single Z 1 := hV.symm.trans he_w₀_eq_Z
          by_contra hne
          have h2 := congrArg (fun f => f Z) h1
          rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.single_eq_same] at h2
          exact zero_ne_one h2
        subst hVZ
        simp
      · have hVZ : V ≠ Z := by
          intro hVZ
          subst hVZ
          have h1 : cyclePushforward hX hY e he k (Finsupp.single w 1) =
              cyclePushforward hX hY e he k (Finsupp.single w₀ 1) := hV.trans he_w₀_eq_Z.symm
          have h2 : Finsupp.single w (1 : ℚ) = Finsupp.single w₀ 1 := by
            have h3 := congrArg (cyclePushforward hY hX e' he' k) h1
            have hL1 := congrArg (fun L => L (Finsupp.single w 1)) hcomp_ee'
            have hL2 := congrArg (fun L => L (Finsupp.single w₀ 1)) hcomp_ee'
            simp only [LinearMap.comp_apply, LinearMap.id_apply] at hL1 hL2
            rw [hL1, hL2] at h3
            exact h3
          have h4 := congrArg (fun f => f w) h2
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hww] at h4
          exact one_ne_zero h4
        rw [Finsupp.single_eq_of_ne (Ne.symm hVZ), Finsupp.smul_apply,
          Finsupp.single_eq_of_ne (Ne.symm hww), smul_zero, mul_zero]
  -- Step 6: `w₀` is maximal in `(top_isClosedSubstack X.X).choose`.
  have hle_topX : ∀ U : ClosedSubstack X.X, U ≤ (top_isClosedSubstack X.X).choose := by
    intro U T x _
    rw [(top_isClosedSubstack X.X).choose_spec]
    trivial
  have hle_topY : ∀ U : ClosedSubstack Y.X, U ≤ (top_isClosedSubstack Y.X).choose := by
    intro U T x _
    rw [(top_isClosedSubstack Y.X).choose_spec]
    trivial
  have hmax_w₀ : w₀.1.W ≤ (top_isClosedSubstack X.X).choose ∧
      ∀ V : IntegralClosedSubstack X,
        V.W ≤ (top_isClosedSubstack X.X).choose → w₀.1.W ≤ V.W → V.W ≤ w₀.1.W := by
    refine ⟨hle_topX w₀.1.W, fun V _ hW₀V => ?_⟩
    obtain ⟨V', -, -, rV, -, ⟨eV⟩, -⟩ := reducedImageFactorization hX hY e he V
    have hZV' : Z.1.W ≤ V'.W := by
      refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
      exact IntegralClosedSubstack.map_mem_of_fieldPoints Z.1 (Z.1.W.inclusionOver Y).left V'.W
        (fun b => by
          let y₁ := (r'.left.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x
          let y₂ : V.W.toStack.toSchPseudofunctor.obj ⟨Opposite.op b.S⟩ :=
            ⟨y₁.obj, ClosedSubstack.le_iff.mp hW₀V _ _ y₁.property⟩
          let z := (rV.left.app ⟨Opposite.op b.S⟩).toFunctor.obj y₂
          have iso1 : z.obj ≅ (e.left.app ⟨Opposite.op b.S⟩).toFunctor.obj y₂.obj :=
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eV
              (LocallyDiscrete.mk (Opposite.op b.S)))).app y₂
          have iso2 : y₂.obj ≅ (e'.left.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x.obj :=
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hiso_r'
              (LocallyDiscrete.mk (Opposite.op b.S)))).app b.x
          have iso3 : (e.left.app ⟨Opposite.op b.S⟩).toFunctor.obj
              ((e'.left.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x.obj) ≅ b.x.obj :=
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hcounit
              (LocallyDiscrete.mk (Opposite.op b.S)))).app b.x.obj
          have isoTotal : z.obj ≅ b.x.obj :=
            iso1 ≪≫ (e.left.app ⟨Opposite.op b.S⟩).toFunctor.mapIso iso2 ≪≫ iso3
          exact (V'.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _).of_iso isoTotal z.property)
        T (⟨x, hx⟩ : Z.1.W.toStack.toSchPseudofunctor.obj T)
    have hV'Z : V'.W ≤ Z.1.W := hmax.2 V' (hle_topY V'.W) hZV'
    refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
    exact IntegralClosedSubstack.map_mem_of_fieldPoints V (V.W.inclusionOver X).left w₀.1.W
      (fun b => by
        let z₁ := (rV.left.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x
        let z₂ : Z.1.W.toStack.toSchPseudofunctor.obj ⟨Opposite.op b.S⟩ :=
          ⟨z₁.obj, ClosedSubstack.le_iff.mp hV'Z _ _ z₁.property⟩
        let w := (r'.left.app ⟨Opposite.op b.S⟩).toFunctor.obj z₂
        have iso1 : w.obj ≅ (e'.left.app ⟨Opposite.op b.S⟩).toFunctor.obj z₂.obj :=
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hiso_r'
            (LocallyDiscrete.mk (Opposite.op b.S)))).app z₂
        have iso2 : z₂.obj ≅ (e.left.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x.obj :=
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eV
            (LocallyDiscrete.mk (Opposite.op b.S)))).app b.x
        have iso3 : (e'.left.app ⟨Opposite.op b.S⟩).toFunctor.obj
            ((e.left.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x.obj) ≅ b.x.obj :=
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hunit
            (LocallyDiscrete.mk (Opposite.op b.S)))).app b.x.obj
        have isoTotal : w.obj ≅ b.x.obj :=
          iso1 ≪≫ (e'.left.app ⟨Opposite.op b.S⟩).toFunctor.mapIso iso2 ≪≫ iso3
        exact (w₀.1.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _).of_iso isoTotal w.property)
      T (⟨x, hx⟩ : V.W.toStack.toSchPseudofunctor.obj T)
  -- Step 7: Transport the étale atlas `p` along `e'` to `(top_isClosedSubstack X.X).choose`.
  have hrep_postcomp : ∀ {P : BaseHomProperty.{u}} {S₁ S₂ S₃ : StackInGroupoids.{u}}
      (f : StackInGroupoids.Hom S₁ S₂) (g : StackInGroupoids.Hom S₂ S₃),
      g.IsFiberwiseEquiv → IsRepresentableWith P f → IsRepresentableWith P (f.vcomp g) := by
    intro P S₁ S₂ S₃ f g hg hf
    have hg_app : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (g.app b).toFunctor.IsEquivalence :=
      fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff g).mp hg T
    let eqvG := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence g
    let gInv : StackInGroupoids.Hom S₃ S₂ := eqvG.inv
    refine ⟨S₁.isGroupoid, S₃.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, hPR⟩ := hf.2.2 T (t.vcomp gInv)
    let E : ∀ b : Scheme.{u}ᵒᵖ,
        CategoryTheory.Equivalence (S₂.toSchPseudofunctor.obj ⟨b⟩) (S₃.toSchPseudofunctor.obj ⟨b⟩) :=
      fun b =>
        have : (g.app ⟨b⟩).toFunctor.IsEquivalence := hg_app ⟨b⟩
        (g.app ⟨b⟩).toFunctor.asEquivalence
    let counitIso : ∀ (b : Scheme.{u}ᵒᵖ),
        (gInv.app ⟨b⟩ ≫ g.app ⟨b⟩) ≅ (𝟙 (S₃.toSchPseudofunctor.obj ⟨b⟩)) := fun b =>
      { hom := eqvG.counit.hom.as.app ⟨b⟩
        inv := eqvG.counit.inv.as.app ⟨b⟩
        hom_inv_id := congrArg (fun m : _ => m.as.app ⟨b⟩) eqvG.counit.hom_inv_id
        inv_hom_id := congrArg (fun m : _ => m.as.app ⟨b⟩) eqvG.counit.inv_hom_id }
    let counitApp : ∀ (b : Scheme.{u}ᵒᵖ) (y : S₃.toSchPseudofunctor.obj ⟨b⟩),
        (g.app ⟨b⟩).toFunctor.obj ((gInv.app ⟨b⟩).toFunctor.obj y) ≅ y := fun b y =>
      (Cat.Hom.toNatIso (counitIso b)).app y
    let Φ : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor ((t.vcomp gInv).app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun x =>
          { fst := x.fst
            snd := x.snd
            iso := (g.app ⟨b⟩).toFunctor.mapIso x.iso ≪≫ counitApp b ((t.app ⟨b⟩).toFunctor.obj x.snd) }
        map := fun {x₁ x₂} φ =>
          { fst := φ.fst
            snd := φ.snd
            w := by
              change (g.app ⟨b⟩).toFunctor.map ((f.app ⟨b⟩).toFunctor.map φ.fst) ≫
                  ((g.app ⟨b⟩).toFunctor.map x₂.iso.hom ≫
                    (counitApp b ((t.app ⟨b⟩).toFunctor.obj x₂.snd)).hom) =
                ((g.app ⟨b⟩).toFunctor.map x₁.iso.hom ≫
                  (counitApp b ((t.app ⟨b⟩).toFunctor.obj x₁.snd)).hom) ≫
                  (t.app ⟨b⟩).toFunctor.map φ.snd
              have hnat : (g.app ⟨b⟩).toFunctor.map ((gInv.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map φ.snd)) ≫
                  (counitApp b ((t.app ⟨b⟩).toFunctor.obj x₂.snd)).hom =
                  (counitApp b ((t.app ⟨b⟩).toFunctor.obj x₁.snd)).hom ≫
                    (t.app ⟨b⟩).toFunctor.map φ.snd :=
                (Cat.Hom.toNatIso (counitIso b)).hom.naturality ((t.app ⟨b⟩).toFunctor.map φ.snd)
              erw [← Category.assoc, ← CategoryTheory.Functor.map_comp, φ.w,
                CategoryTheory.Functor.map_comp, Category.assoc, hnat, ← Category.assoc] }
        map_id := fun x => by ext <;> rfl
        map_comp := fun φ ψ => by ext <;> rfl }
    let Ψ : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor ((t.vcomp gInv).app ⟨b⟩).toFunctor := fun b =>
      { obj := fun y =>
          { fst := y.fst
            snd := y.snd
            iso := (E b).fullyFaithfulFunctor.preimageIso
              (y.iso ≪≫ (counitApp b ((t.app ⟨b⟩).toFunctor.obj y.snd)).symm) }
        map := fun {y₁ y₂} φ =>
          { fst := φ.fst
            snd := φ.snd
            w := by
              apply (E b).fullyFaithfulFunctor.map_injective
              simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
                Functor.FullyFaithful.map_preimage]
              have hnat : (g.app ⟨b⟩).toFunctor.map ((gInv.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map φ.snd)) ≫
                  (counitApp b ((t.app ⟨b⟩).toFunctor.obj y₂.snd)).hom =
                  (counitApp b ((t.app ⟨b⟩).toFunctor.obj y₁.snd)).hom ≫
                    (t.app ⟨b⟩).toFunctor.map φ.snd :=
                (Cat.Hom.toNatIso (counitIso b)).hom.naturality ((t.app ⟨b⟩).toFunctor.map φ.snd)
              have hnat' : (counitApp b ((t.app ⟨b⟩).toFunctor.obj y₁.snd)).inv ≫
                  (g.app ⟨b⟩).toFunctor.map ((gInv.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map φ.snd)) =
                  (t.app ⟨b⟩).toFunctor.map φ.snd ≫
                    (counitApp b ((t.app ⟨b⟩).toFunctor.obj y₂.snd)).inv := by
                rw [Iso.inv_comp_eq, ← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id,
                  Category.comp_id]
              change (g.app ⟨b⟩).toFunctor.map ((f.app ⟨b⟩).toFunctor.map φ.fst) ≫
                  (y₂.iso.hom ≫ (counitApp b ((t.app ⟨b⟩).toFunctor.obj y₂.snd)).inv) =
                (y₁.iso.hom ≫ (counitApp b ((t.app ⟨b⟩).toFunctor.obj y₁.snd)).inv) ≫
                  (g.app ⟨b⟩).toFunctor.map ((gInv.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map φ.snd))
              rw [Category.assoc, hnat', ← Category.assoc (y₁.iso.hom)]
              erw [← Category.assoc]
              exact congrArg (· ≫ (counitApp b ((t.app ⟨b⟩).toFunctor.obj y₂.snd)).inv) φ.w }
        map_id := fun y => by ext <;> rfl
        map_comp := fun φ ψ => by ext <;> rfl }
    let eqvPB : ∀ b : Scheme.{u}ᵒᵖ,
        CategoryTheory.Equivalence
          (Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor ((t.vcomp gInv).app ⟨b⟩).toFunctor)
          (Limits.CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) := fun b =>
      CategoryTheory.Equivalence.mk (Φ b) (Ψ b)
        (NatIso.ofComponents
          (fun x => Limits.CategoricalPullback.mkIso (Iso.refl x.fst) (Iso.refl x.snd) (by
            simp only [Φ, Ψ, Iso.refl_hom]
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
            change ((E b).fullyFaithfulFunctor.preimage
              (((g.app ⟨b⟩).toFunctor.map x.iso.hom ≫
                (counitApp b ((t.app ⟨b⟩).toFunctor.obj x.snd)).hom) ≫
                (counitApp b ((t.app ⟨b⟩).toFunctor.obj x.snd)).inv)) = x.iso.hom
            apply (E b).fullyFaithfulFunctor.map_injective
            erw [(E b).fullyFaithfulFunctor.map_preimage, Category.assoc, Iso.hom_inv_id,
              Category.comp_id]
            rfl))
          (fun φ => by ext <;> simp [Φ, Ψ]))
        (NatIso.ofComponents
          (fun y => Limits.CategoricalPullback.mkIso (Iso.refl y.fst) (Iso.refl y.snd) (by
            simp only [Φ, Ψ, Iso.refl_hom]
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
            symm
            change (g.app ⟨b⟩).toFunctor.map ((E b).fullyFaithfulFunctor.preimage
              (y.iso.hom ≫ (counitApp b ((t.app ⟨b⟩).toFunctor.obj y.snd)).inv)) ≫
              (counitApp b ((t.app ⟨b⟩).toFunctor.obj y.snd)).hom = y.iso.hom
            erw [(E b).fullyFaithfulFunctor.map_preimage, Category.assoc, Iso.inv_hom_id,
              Category.comp_id]))
          (fun φ => by ext <;> simp [Φ, Ψ]))
    let natΦ : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := S₁.toSchPseudofunctor) (H := S₂.toSchPseudofunctor)
            (G := (schemeStack T).toSchPseudofunctor) f (t.vcomp gInv) u ⋙ Φ b' ≅
          Φ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := S₁.toSchPseudofunctor) (H := S₃.toSchPseudofunctor)
            (G := (schemeStack T).toSchPseudofunctor) (f.vcomp g) t u := fun {b b'} u =>
      NatIso.ofComponents
        (fun x => Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
          have hmap_iso : ∀ {F G : SchPseudofunctor.{u}} (h : F.StrongTrans G)
              (s : (schemeStack T).toSchPseudofunctor.StrongTrans G)
              (z : Limits.CategoricalPullback (h.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor),
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := F) (H := G) (G := (schemeStack T).toSchPseudofunctor)
                  h s u).obj z).iso.hom =
                (h.naturality u.toLoc).hom.toNatTrans.app z.fst ≫
                  (G.map u.toLoc).toFunctor.map z.iso.hom ≫
                    (s.naturality u.toLoc).inv.toNatTrans.app z.snd := fun h s z => by
            rfl
          have hmod := congrArg (fun τ : _ => τ.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj x.snd))
            (eqvG.counit.hom.as.naturality u.toLoc)
          let y := (t.app ⟨b⟩).toFunctor.obj x.snd
          have hmod' : (g.app ⟨b'⟩).toFunctor.map ((gInv.naturality u.toLoc).hom.toNatTrans.app y) ≫
              (g.naturality u.toLoc).hom.toNatTrans.app ((gInv.app ⟨b⟩).toFunctor.obj y) ≫
              (S₃.toSchPseudofunctor.map u.toLoc).toFunctor.map (counitApp b y).hom =
              (counitApp b' ((S₃.toSchPseudofunctor.map u.toLoc).toFunctor.obj y)).hom := by
            have h1 : ((gInv.vcomp g).naturality u.toLoc).hom.toNatTrans.app y ≫
                (S₃.toSchPseudofunctor.map u.toLoc).toFunctor.map (counitApp b y).hom =
                (counitApp b' ((S₃.toSchPseudofunctor.map u.toLoc).toFunctor.obj y)).hom ≫
                ((Pseudofunctor.StrongTrans.id S₃.toSchPseudofunctor).naturality u.toLoc).hom.toNatTrans.app y :=
              hmod.symm
            have hcomp_gInv_g : ((gInv.vcomp g).naturality u.toLoc).hom.toNatTrans.app y =
                (g.app ⟨b'⟩).toFunctor.map ((gInv.naturality u.toLoc).hom.toNatTrans.app y) ≫
                  (g.naturality u.toLoc).hom.toNatTrans.app ((gInv.app ⟨b⟩).toFunctor.obj y) := by
              simp [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
                Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
                Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
            have hid_nat : ((Pseudofunctor.StrongTrans.id S₃.toSchPseudofunctor).naturality u.toLoc).hom.toNatTrans.app y =
                𝟙 _ := by
              simp [Pseudofunctor.StrongTrans.id]
            rw [hcomp_gInv_g, hid_nat] at h1
            erw [Category.comp_id, Category.assoc] at h1
            exact h1
          have hcancel_gInv : (g.app ⟨b'⟩).toFunctor.map ((gInv.naturality u.toLoc).inv.toNatTrans.app y) ≫
              (counitApp b' ((S₃.toSchPseudofunctor.map u.toLoc).toFunctor.obj y)).hom =
              (g.naturality u.toLoc).hom.toNatTrans.app ((gInv.app ⟨b⟩).toFunctor.obj y) ≫
              (S₃.toSchPseudofunctor.map u.toLoc).toFunctor.map (counitApp b y).hom := by
            rw [← hmod', ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
            have hinv : (gInv.naturality u.toLoc).inv.toNatTrans.app y ≫
                (gInv.naturality u.toLoc).hom.toNatTrans.app y = 𝟙 _ :=
              (Cat.Hom.toNatIso (gInv.naturality u.toLoc)).inv_hom_id_app y
            rw [hinv, CategoryTheory.Functor.map_id, Category.id_comp]
          have hc_nat : (g.app ⟨b'⟩).toFunctor.map ((gInv.app ⟨b'⟩).toFunctor.map
                ((t.naturality u.toLoc).inv.toNatTrans.app x.snd)) ≫
              (counitApp b' ((t.app ⟨b'⟩).toFunctor.obj
                (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))).hom =
              (counitApp b' ((S₃.toSchPseudofunctor.map u.toLoc).toFunctor.obj y)).hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd :=
            (Cat.Hom.toNatIso (counitIso b')).hom.naturality ((t.naturality u.toLoc).inv.toNatTrans.app x.snd)
          have hg_nat : (g.app ⟨b'⟩).toFunctor.map ((S₂.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
              (g.naturality u.toLoc).hom.toNatTrans.app ((gInv.app ⟨b⟩).toFunctor.obj y) =
              (g.naturality u.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj x.fst) ≫
              (S₃.toSchPseudofunctor.map u.toLoc).toFunctor.map ((g.app ⟨b⟩).toFunctor.map x.iso.hom) :=
            (Cat.Hom.toNatIso (g.naturality u.toLoc)).hom.naturality x.iso.hom
          have hvcomp_fg : ((f.vcomp g).naturality u.toLoc).hom.toNatTrans.app x.fst =
              (g.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
                (g.naturality u.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj x.fst) := by
            simp [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
              Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
              Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
          have hvcomp_tg_inv : ((t.vcomp gInv).naturality u.toLoc).inv.toNatTrans.app x.snd =
              (gInv.naturality u.toLoc).inv.toNatTrans.app y ≫
                (gInv.app ⟨b'⟩).toFunctor.map ((t.naturality u.toLoc).inv.toNatTrans.app x.snd) := by
            simp [y, Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
              Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
              Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
          change ((f.vcomp g).app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t u).obj ((Φ b).obj x)).iso.hom =
            ((Φ b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f (t.vcomp gInv) u).obj x)).iso.hom ≫
              (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id]
          symm
          change (g.app ⟨b'⟩).toFunctor.map ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f (t.vcomp gInv) u).obj x).iso.hom ≫
              (counitApp b' ((t.app ⟨b'⟩).toFunctor.obj
                (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))).hom =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) t u).obj ((Φ b).obj x)).iso.hom
          rw [hmap_iso f (t.vcomp gInv) x, hmap_iso (f.vcomp g) t ((Φ b).obj x)]
          have hL_eq : (g.app ⟨b'⟩).toFunctor.map
                ((f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
                  (S₂.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
                    ((t.vcomp gInv).naturality u.toLoc).inv.toNatTrans.app x.snd) ≫
              (counitApp b' ((t.app ⟨b'⟩).toFunctor.obj
                (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))).hom =
              (g.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
              (g.app ⟨b'⟩).toFunctor.map ((S₂.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
              (g.app ⟨b'⟩).toFunctor.map ((gInv.naturality u.toLoc).inv.toNatTrans.app y) ≫
              (g.app ⟨b'⟩).toFunctor.map ((gInv.app ⟨b'⟩).toFunctor.map
                ((t.naturality u.toLoc).inv.toNatTrans.app x.snd)) ≫
              (counitApp b' ((t.app ⟨b'⟩).toFunctor.obj
                (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))).hom := by
            erw [hvcomp_tg_inv, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
              CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]
            rfl
          have hR_eq : ((f.vcomp g).naturality u.toLoc).hom.toNatTrans.app ((Φ b).obj x).fst ≫
              (S₃.toSchPseudofunctor.map u.toLoc).toFunctor.map ((Φ b).obj x).iso.hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app ((Φ b).obj x).snd =
              (g.app ⟨b'⟩).toFunctor.map ((f.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
              (g.naturality u.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj x.fst) ≫
              (S₃.toSchPseudofunctor.map u.toLoc).toFunctor.map ((g.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
              (S₃.toSchPseudofunctor.map u.toLoc).toFunctor.map (counitApp b y).hom ≫
              (t.naturality u.toLoc).inv.toNatTrans.app x.snd := by
            change ((f.vcomp g).naturality u.toLoc).hom.toNatTrans.app x.fst ≫
              (S₃.toSchPseudofunctor.map u.toLoc).toFunctor.map
                ((g.app ⟨b⟩).toFunctor.map x.iso.hom ≫ (counitApp b y).hom) ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd = _
            erw [hvcomp_fg, CategoryTheory.Functor.map_comp, Category.assoc]
            congr 1; congr 1
            exact Category.assoc _ _ _
          refine hL_eq.trans (Eq.trans ?_ hR_eq.symm)
          congr 1
          calc (g.app ⟨b'⟩).toFunctor.map ((S₂.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
                (g.app ⟨b'⟩).toFunctor.map ((gInv.naturality u.toLoc).inv.toNatTrans.app y) ≫
                (g.app ⟨b'⟩).toFunctor.map ((gInv.app ⟨b'⟩).toFunctor.map
                  ((t.naturality u.toLoc).inv.toNatTrans.app x.snd)) ≫
                (counitApp b' ((t.app ⟨b'⟩).toFunctor.obj
                  (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x.snd))).hom
              = (g.app ⟨b'⟩).toFunctor.map ((S₂.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
                ((g.app ⟨b'⟩).toFunctor.map ((gInv.naturality u.toLoc).inv.toNatTrans.app y) ≫
                (counitApp b' ((S₃.toSchPseudofunctor.map u.toLoc).toFunctor.obj y)).hom) ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd := by
                rw [hc_nat, Category.assoc]
            _ = ((g.app ⟨b'⟩).toFunctor.map ((S₂.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom) ≫
                (g.naturality u.toLoc).hom.toNatTrans.app ((gInv.app ⟨b⟩).toFunctor.obj y)) ≫
                (S₃.toSchPseudofunctor.map u.toLoc).toFunctor.map (counitApp b y).hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd := by
                erw [hcancel_gInv, Category.assoc, ← Category.assoc]
            _ = (g.naturality u.toLoc).hom.toNatTrans.app ((f.app ⟨b⟩).toFunctor.obj x.fst) ≫
                (S₃.toSchPseudofunctor.map u.toLoc).toFunctor.map ((g.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
                (S₃.toSchPseudofunctor.map u.toLoc).toFunctor.map (counitApp b y).hom ≫
                (t.naturality u.toLoc).inv.toNatTrans.app x.snd := by
                erw [hg_nat, Category.assoc]
                rfl))
        (fun φ => by
          apply Limits.CategoricalPullback.hom_ext
          · change (S₁.toSchPseudofunctor.map u.toLoc).toFunctor.map φ.fst ≫ 𝟙 _ =
              𝟙 _ ≫ (S₁.toSchPseudofunctor.map u.toLoc).toFunctor.map φ.fst
            rw [Category.comp_id, Category.id_comp]
          · change ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.snd ≫ 𝟙 _ =
              𝟙 _ ≫ ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map φ.snd
            rw [Category.comp_id, Category.id_comp])
    let R' : SpaceRep (f.vcomp g) t :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ Φ b
        isEquivalence := fun b => by
          have : (R.equiv b).IsEquivalence := R.isEquivalence b
          have : (Φ b).IsEquivalence := (eqvPB b).isEquivalence_functor
          infer_instance
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (R.naturality u) (Φ b') ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (R.equiv b) (natΦ u) ≪≫
            (Functor.associator _ _ _).symm }
    have htoBase : R'.toBase = R.toBase := by ext b x; rfl
    exact ⟨R', htoBase ▸ hPR⟩
  -- Top closed substack inclusions are fiberwise equivalences.
  have htop_iso : ∀ (S : StackInGroupoids.{u}) (B0 : StackOver (Spec (CommRingCat.of K)))
      (hBS : B0.X = S),
      ((top_isClosedSubstack B0.X).choose.inclusionOver B0).left.IsFiberwiseEquiv := by
    intro S B0 _
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => ?_
    let P := (top_isClosedSubstack B0.X).choose.objects
    have hP : P.prop = fun _ _ => ⊤ := (top_isClosedSubstack B0.X).choose_spec
    let invF : B0.X.toSchPseudofunctor.obj ⟨Opposite.op T⟩ ⥤
        (top_isClosedSubstack B0.X).choose.toStack.toSchPseudofunctor.obj ⟨Opposite.op T⟩ :=
      { obj := fun x => ⟨x, by rw [show P.prop ⟨Opposite.op T⟩ x = ⊤ from congrFun (congrFun hP _) x]; trivial⟩
        map := fun φ => ObjectProperty.homMk φ
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    exact ({ functor := (((top_isClosedSubstack B0.X).choose.inclusionOver B0).left.app ⟨Opposite.op T⟩).toFunctor
             inverse := invF
             unitIso := NatIso.ofComponents (fun x => Iso.refl x) (fun _ => by
               apply ObjectProperty.hom_ext
               erw [Category.comp_id, Category.id_comp]
               rfl)
             counitIso := NatIso.ofComponents (fun x => Iso.refl x) (fun _ => by
               erw [Category.comp_id, Category.id_comp]
               rfl)
             functor_unitIso_comp := fun x => by
               change (((top_isClosedSubstack B0.X).choose.inclusionOver B0).left.app ⟨Opposite.op T⟩).toFunctor.map (𝟙 x) ≫ 𝟙 _ = 𝟙 _
               rw [CategoryTheory.Functor.map_id, Category.comp_id] } :
      CategoryTheory.Equivalence _ _).isEquivalence_functor
  let topX := (top_isClosedSubstack X.X).choose
  let topY := (top_isClosedSubstack Y.X).choose
  let θ : StackInGroupoids.Hom topY.toStack topX.toStack :=
    topX.lift ((topY.inclusionOver Y).left.vcomp e'.left) (fun T w => by
      rw [show topX.objects.prop T _ = ⊤ from congrFun (congrFun (top_isClosedSubstack X.X).choose_spec T) _]
      trivial)
  have hθ_comp : θ.vcomp (topX.inclusionOver X).left = (topY.inclusionOver Y).left.vcomp e'.left :=
    topX.lift_comp_inclusion _ _
  have hθ_iso : θ.IsFiberwiseEquiv := by
    have htopY : (topY.inclusionOver Y).left.IsFiberwiseEquiv := htop_iso Y.X Y rfl
    have htopX : (topX.inclusionOver X).left.IsFiberwiseEquiv := htop_iso X.X X rfl
    exact StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_right htopX
      (hθ_comp.symm ▸ StackInGroupoids.Hom.IsFiberwiseEquiv.comp htopY hIso')
  let pX : StackInGroupoids.Hom (schemeStack A) topX.toStack := p.vcomp θ
  have hpXe : IsRepresentableWith (HoldsViaSome @Etale) pX :=
    hrep_postcomp p θ hθ_iso hpe
  have hpXs : IsRepresentableWith (HoldsViaSome @Surjective) pX :=
    hrep_postcomp p θ hθ_iso hps
  -- Generic point & lying-over condition on `X`.
  have hpoint_map : ∀ {S₁ S₂ : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom S₁ S₂)
      (g : dmFiniteTypeProperStacks.points S₁ → dmFiniteTypeProperStacks.points S₂),
      (∀ b : StackFieldPoint S₁.toSchPseudofunctor,
        g (show dmFiniteTypeProperStacks.points S₁ from
            Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩) =
          (show dmFiniteTypeProperStacks.points S₂ from
            Quot.mk _ ⟨b.S, b.isSpecOfField, (φ.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x⟩)) →
      ∀ (U : Scheme.{u}) (u : StackInGroupoids.Hom (schemeStack U) S₁) (s : U),
        g (dmFiniteTypeProperStacks.pointOfScheme S₁ U u s) =
          dmFiniteTypeProperStacks.pointOfScheme S₂ U (u.vcomp φ) s := by
    intro S₁ S₂ φ g hg U u s
    let b : StackFieldPoint S₁.toSchPseudofunctor :=
      ⟨Spec (U.residueField s), ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (S₁.toSchPseudofunctor.map (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((u.app ⟨Opposite.op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))))⟩
    have h1 : g (dmFiniteTypeProperStacks.pointOfScheme S₁ U u s) =
        (show dmFiniteTypeProperStacks.points S₂ from
          Quot.mk _ ⟨b.S, b.isSpecOfField, (φ.app ⟨Opposite.op b.S⟩).toFunctor.obj b.x⟩) :=
      hg b
    refine h1.trans (Quot.sound ⟨Spec (U.residueField s),
      ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩)
    exact (Cat.Hom.toNatIso (S₂.toSchPseudofunctor.mapId (.mk (Opposite.op (Spec (U.residueField s)))))).app _ ≪≫
      (Cat.Hom.toNatIso (φ.naturality (U.fromSpecResidueField s).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (S₂.toSchPseudofunctor.mapId (.mk (Opposite.op (Spec (U.residueField s)))))).symm.app _
  have hpoint_iso : ∀ {S : StackInGroupoids.{u}} {U : Scheme.{u}}
      (f₁ f₂ : StackInGroupoids.Hom (schemeStack U) S),
      ((show (schemeStack U).toSchPseudofunctor ⟶ S.toSchPseudofunctor from f₁) ≅
        (show (schemeStack U).toSchPseudofunctor ⟶ S.toSchPseudofunctor from f₂)) →
      ∀ s : U, dmFiniteTypeProperStacks.pointOfScheme S U f₁ s =
        dmFiniteTypeProperStacks.pointOfScheme S U f₂ s := by
    intro S U f₁ f₂ iso s
    change StackPoints.ofScheme f₁ s = StackPoints.ofScheme f₂ s
    refine Quot.sound ⟨Spec (U.residueField s),
      ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (S.toSchPseudofunctor.mapId (.mk (Opposite.op (Spec (U.residueField s)))))).app _ ≪≫
      (S.toSchPseudofunctor.map (U.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso
          (LocallyDiscrete.mk (Opposite.op U)))).app _) ≪≫
      (Cat.Hom.toNatIso (S.toSchPseudofunctor.mapId (.mk (Opposite.op (Spec (U.residueField s)))))).symm.app _
  rcases hLie with ⟨ha_gen, T, t, x, hgen, hpt_eq⟩
  let tX : StackInGroupoids.Hom (schemeStack T) w₀.1.W.toStack := t.vcomp r'.left
  have hgen_w₀ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology w₀.1.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme w₀.1.W.toStack T tX x) Set.univ := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack
    let : TopologicalSpace (dmFiniteTypeProperStacks.points w₀.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology w₀.1.W.toStack
    obtain ⟨g, hgc, hg⟩ :=
      exists_continuous_points_map_mk (X := Z.1.W.toStack) (Y := w₀.1.W.toStack) r'.left
    have hgt : g (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack T t x) =
        dmFiniteTypeProperStacks.pointOfScheme w₀.1.W.toStack T tX x :=
      hpoint_map (S₁ := Z.1.W.toStack) (S₂ := w₀.1.W.toStack) r'.left g hg T t x
    have hg_dense : Dense (Set.range g) := by
      refine hdense_r'.mono ?_
      rintro y ⟨b, rfl⟩
      exact ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩, hg b⟩
    change closure {dmFiniteTypeProperStacks.pointOfScheme w₀.1.W.toStack T tX x} = Set.univ
    rw [← hgt]
    have h1 : Set.range g ⊆ closure {g (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack T t x)} := by
      rw [← Set.image_univ, ← hgen]
      have hsub := image_closure_subset_closure_image hgc
        (s := {dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack T t x})
      simpa only [Set.image_singleton] using hsub
    have h2 : closure (Set.range g) ⊆ closure {g (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack T t x)} :=
      closure_minimal h1 isClosed_closure
    exact Set.eq_univ_of_subset h2 hg_dense.closure_eq
  have hpt_eq_X : dmFiniteTypeProperStacks.pointOfScheme X.X T
        (tX.vcomp (w₀.1.W.inclusionOver X).left) x =
      dmFiniteTypeProperStacks.pointOfScheme X.X A
        (pX.vcomp (topX.inclusionOver X).left) a := by
    obtain ⟨gE', _, hgE'⟩ := exists_continuous_points_map_mk (X := Y.X) (Y := X.X) e'.left
    have happly : dmFiniteTypeProperStacks.pointOfScheme X.X T
          ((t.vcomp (Z.1.W.inclusionOver Y).left).vcomp e'.left) x =
        dmFiniteTypeProperStacks.pointOfScheme X.X A
          ((p.vcomp (topY.inclusionOver Y).left).vcomp e'.left) a := by
      calc dmFiniteTypeProperStacks.pointOfScheme X.X T
            ((t.vcomp (Z.1.W.inclusionOver Y).left).vcomp e'.left) x
          = gE' (dmFiniteTypeProperStacks.pointOfScheme Y.X T
              (t.vcomp (Z.1.W.inclusionOver Y).left) x) :=
            (hpoint_map (S₁ := Y.X) (S₂ := X.X) e'.left gE' hgE' T _ x).symm
        _ = gE' (dmFiniteTypeProperStacks.pointOfScheme Y.X A
              (p.vcomp (topY.inclusionOver Y).left) a) := congrArg gE' hpt_eq
        _ = dmFiniteTypeProperStacks.pointOfScheme X.X A
              ((p.vcomp (topY.inclusionOver Y).left).vcomp e'.left) a :=
            hpoint_map (S₁ := Y.X) (S₂ := X.X) e'.left gE' hgE' A _ a
    have hL : dmFiniteTypeProperStacks.pointOfScheme X.X T
          (tX.vcomp (w₀.1.W.inclusionOver X).left) x =
        dmFiniteTypeProperStacks.pointOfScheme X.X T
          ((t.vcomp (Z.1.W.inclusionOver Y).left).vcomp e'.left) x := by
      refine hpoint_iso _ _ ?_ x
      exact Bicategory.associator (show (schemeStack T).toSchPseudofunctor ⟶ Z.1.W.toStack.toSchPseudofunctor from t)
          (show Z.1.W.toStack.toSchPseudofunctor ⟶ w₀.1.W.toStack.toSchPseudofunctor from r'.left)
          (show w₀.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from (w₀.1.W.inclusionOver X).left) ≪≫
        Bicategory.whiskerLeftIso
          (show (schemeStack T).toSchPseudofunctor ⟶ Z.1.W.toStack.toSchPseudofunctor from t)
          hiso_r' ≪≫
        (Bicategory.associator (show (schemeStack T).toSchPseudofunctor ⟶ Z.1.W.toStack.toSchPseudofunctor from t)
          (show Z.1.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from (Z.1.W.inclusionOver Y).left)
          (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from e'.left)).symm
    have hR : dmFiniteTypeProperStacks.pointOfScheme X.X A
          (pX.vcomp (topX.inclusionOver X).left) a =
        dmFiniteTypeProperStacks.pointOfScheme X.X A
          ((p.vcomp (topY.inclusionOver Y).left).vcomp e'.left) a := by
      refine hpoint_iso _ _ ?_ a
      exact Bicategory.associator (show (schemeStack A).toSchPseudofunctor ⟶ topY.toStack.toSchPseudofunctor from p)
          (show topY.toStack.toSchPseudofunctor ⟶ topX.toStack.toSchPseudofunctor from θ)
          (show topX.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from (topX.inclusionOver X).left) ≪≫
        Bicategory.whiskerLeftIso
          (show (schemeStack A).toSchPseudofunctor ⟶ topY.toStack.toSchPseudofunctor from p)
          (eqToIso hθ_comp) ≪≫
        (Bicategory.associator (show (schemeStack A).toSchPseudofunctor ⟶ topY.toStack.toSchPseudofunctor from p)
          (show topY.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from (topY.inclusionOver Y).left)
          (show Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from e'.left)).symm
    exact hL.trans (happly.trans hR.symm)
  rw [hpush_eq]
  exact ((hα w₀).1 hmax_w₀).2 A hA pX a hpXe hpXs ⟨ha_gen, T, tX, x, hgen_w₀, hpt_eq_X⟩

end HodgeAtoms.Stack
