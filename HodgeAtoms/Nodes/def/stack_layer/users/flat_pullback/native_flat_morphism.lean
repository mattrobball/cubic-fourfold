module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import Mathlib.CategoryTheory.Subobject.MonoOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.representable_flat_of_flat_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition

/-!
# Flat morphisms of stacks, tested on étale atlases after base change by schemes

A morphism `f : X ⟶ Y` of pseudofunctors on all schemes is flat when, for every scheme `T`, every
`t : h_T ⟶ Y` and every étale surjective atlas `h_U ⟶ X ×_Y h_T` by a scheme `U`, the composite
scheme morphism `U ⟶ T` is flat. On schemes this is Mathlib's flatness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- For separated Deligne–Mumford stacks `X`, `Y` of finite type over a scheme `B` and a morphism
`f : X ⟶ Y` over `B`, every base change `X ×_Y h_T` by a scheme `T ⟶ Y` has an étale surjective
atlas by a scheme. So the flatness test of `IsFlatMorphismDMStacks` is never vacuous. -/
@[blueprint "def.stack_layer.users.flat_pullback.native_flat_morphism.native_flat_base_change_etale_atlas_exists"]
theorem exists_etale_surjective_atlas_of_dm_base_change {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
      ∃ (U : Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left t)),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p := by
  intro T t
  have hdm : IsDeligneMumford (twoFibreProductStack f.left t) :=
    dmStackFibreProduct_isDeligneMumford f.left t hX.1 hY.1
      (schemeStack_isDeligneMumford T)
  have hAtlas :
      ∃ (U : Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left t)),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p := by
    obtain ⟨U, p, hE, hS⟩ := hdm.exists_etale_atlas
    exact ⟨U, p, hE, hS⟩
  exact hAtlas

/-- For a morphism of schemes `g : U ⟶ T`, the flatness test of `IsFlatMorphismDMStacks` on the
induced morphism `h_g : h_U ⟶ h_T` of stacks holds iff every base change
`U ×_T S ⟶ S` along a morphism of schemes `s : S ⟶ T` is flat. -/
@[blueprint "def.stack_layer.users.flat_pullback.native_flat_morphism.native_flat_scheme_atlas_pullback_comparison"]
theorem native_flat_test_scheme_atlas_pullback_comparison {U T : Scheme.{u}} (g : U ⟶ T) :
    IsFlatMorphismDMStacks
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g) :
          (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ↔
      ∀ (S : Scheme.{u}) (s : S ⟶ T), Flat (pullback.snd g s) := by
  classical
  -- Key step: a representably flat strong map between scheme stacks has flat
  -- underlying scheme morphism. Test at the identity of the target: the
  -- representing algebraic space is then the pullback along the identity, so
  -- its first projection to the source is an isomorphism over the base, and
  -- flatness on some étale presentation transports along that isomorphism.
  have key : ∀ {U' T' : Scheme.{u}}
      (h : (schemeStack U').toSchPseudofunctor.StrongTrans
        (schemeStack T').toSchPseudofunctor),
      IsRepresentableWith (HoldsViaSome @Flat) h →
      Flat (yoneda.preimage (homOfStrongTrans h)) := by
    intro U' T' h hh
    obtain ⟨R, hR⟩ := hh.2.2 T'
      (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor))
    obtain ⟨k, hpb⟩ := SpaceRep.exists_isPullback
      (X := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U')
      (Y := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T') R
    have ht : homOfStrongTrans
        (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor)) =
        𝟙 (yoneda.obj T') := by
      ext b x
      rfl
    have hi : IsIso (homOfStrongTrans
        (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor))) := by
      rw [ht]
      infer_instance
    have : IsIso k := hpb.isIso_fst_of_isIso (inst := hi)
    have hk_eq : k ≫ homOfStrongTrans h = R.toBase := by
      calc k ≫ homOfStrongTrans h =
            R.toBase ≫ homOfStrongTrans
              (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor)) :=
          hpb.w
        _ = R.toBase := by
          rw [ht]
          simp
    obtain ⟨π, hπ⟩ := hR
    have hsome : HoldsViaSome @Flat
        (yoneda.map (yoneda.preimage (homOfStrongTrans h))) := by
      rw [yoneda.map_preimage]
      refine ⟨{ U := π.U
                a := π.a ≫ k
                isEtaleAtlas := π.isEtaleAtlas.comp_iso (asIso k) }, ?_⟩
      show Flat (yoneda.preimage ((π.a ≫ k) ≫ homOfStrongTrans h))
      have hcomp : (π.a ≫ k) ≫ homOfStrongTrans h = π.a ≫ R.toBase := by
        rw [Category.assoc, hk_eq]
      rw [hcomp]
      exact hπ
    exact ((scheme_agreement _).2.2.1).mp hsome
  constructor
  · intro hf
    have hrep1 := schemeMap_isRepresentableWith g (P := ⊤) trivial
    have hrepTrue : IsRepresentableWith (fun _ _ _ => True)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g) :
          (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) :=
      ⟨hrep1.1, hrep1.2.1, fun Tt t => ⟨(hrep1.2.2 Tt t).choose, trivial⟩⟩
    have hrepFlat := representableFlat_of_isFlatMorphismDMStacks hrepTrue hf
    have hgFlat : Flat g := by
      have hflat := key _ hrepFlat
      have hhom : homOfStrongTrans
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g) :
            (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) =
          yoneda.map g := by
        ext b x
        rfl
      rw [hhom] at hflat
      rwa [yoneda.preimage_map] at hflat
    intro S s
    have : Flat g := hgFlat
    exact inferInstance
  · intro hall
    have hgFlat : Flat g := by
      have hId := hall T (𝟙 T)
      have hEq : pullback.fst g (𝟙 T) ≫ g = pullback.snd g (𝟙 T) := by
        rw [pullback.condition]
        simp
      have hcomp : Flat (pullback.fst g (𝟙 T) ≫ g) := hEq.symm ▸ hId
      have hInv : Flat (inv (pullback.fst g (𝟙 T))) := inferInstance
      have hcancel : Flat (inv (pullback.fst g (𝟙 T)) ≫ (pullback.fst g (𝟙 T) ≫ g)) :=
        MorphismProperty.comp_mem (W := @Flat) (inv (pullback.fst g (𝟙 T)))
          (pullback.fst g (𝟙 T) ≫ g) hInv hcomp
      simpa using hcancel
    intro Tt t U' p hpE hpS
    apply key
    have : Flat g := hgFlat
    have hsndRep := twoFibreProductSnd_isRepresentableWith _
      t (schemeStackMap_representableFlat g)
    refine compositionRepresentable_of_comp ?_ p _ hpE hsndRep
    intro X Y Z k l hk hl
    have : Etale k := hk
    have : Flat l := hl
    exact MorphismProperty.comp_mem (W := @Flat) k l inferInstance inferInstance

/-- On schemes, the flatness test of `IsFlatMorphismDMStacks` agrees with Mathlib's flatness: for a
morphism of schemes `g : U ⟶ T`, the induced morphism `h_g : h_U ⟶ h_T` of stacks is flat in that
sense iff `g` is flat. -/
@[blueprint "def.stack_layer.users.flat_pullback.native_flat_morphism.native_flat_scheme_compatibility"]
theorem native_flat_test_scheme_compatibility {U T : Scheme.{u}} (g : U ⟶ T) :
    IsFlatMorphismDMStacks
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g) :
          (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) ↔
      Flat g := by
  constructor
  · intro h
    have hId := (native_flat_test_scheme_atlas_pullback_comparison g).mp h T (𝟙 T)
    have hEq : pullback.fst g (𝟙 T) ≫ g = pullback.snd g (𝟙 T) := by
      rw [pullback.condition]
      simp
    have hcomp : Flat (pullback.fst g (𝟙 T) ≫ g) := hEq.symm ▸ hId
    have hInv : Flat (inv (pullback.fst g (𝟙 T))) := inferInstance
    have hcancel : Flat (inv (pullback.fst g (𝟙 T)) ≫ (pullback.fst g (𝟙 T) ≫ g)) :=
      MorphismProperty.comp_mem (W := @Flat) (inv (pullback.fst g (𝟙 T)))
        (pullback.fst g (𝟙 T) ≫ g) hInv hcomp
    simpa using hcancel
  · intro hg
    apply (native_flat_test_scheme_atlas_pullback_comparison g).mpr
    intro S s
    exact inferInstance

end HodgeAtoms.Stack
