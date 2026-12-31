module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.cancel
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.change.atlas.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.equiv
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.natural
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.restrict_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
set_option quotPrecheck false in
local notation "Quot" n:max A:max => stackActionQuotient (Torus n) (A).stack (A).action
set_option quotPrecheck false in
local notation "Fn" X:max => StackInGroupoids.toSchPseudofunctor (StackOver.X X)

/-- Morphisms of stacks over the base compose. -/
theorem StackOver.exists_comp_hom {S : Scheme.{u}} {X Y Z : StackOver S} (a : StackOver.Hom X Y)
    (b : StackOver.Hom Y Z) : ∃ c : StackOver.Hom X Z, c.left = a.left.vcomp b.left :=
  ⟨(show StackOver.toOver X ⟶ StackOver.toOver Y from a) ≫
    (show StackOver.toOver Y ⟶ StackOver.toOver Z from b), rfl⟩

/-- Reassociation in the comparison of the two quotient presentations. -/
private theorem atlas_reassoc {B : Type*} [Bicategory B] {x p y t w m : B}
    (a : x ⟶ p) (l : p ⟶ y) (c : y ⟶ t) (e : t ⟶ m) (v : x ⟶ w) (b : w ⟶ t) (q : p ⟶ m)
    (n : a ≫ l ≫ c ≅ v ≫ b) (h : a ≫ q ≅ v ≫ b ≫ e) :
    Nonempty (a ≫ (l ≫ c) ≫ e ≅ a ≫ q) :=
  ⟨(α_ a (l ≫ c) e).symm ≪≫ Bicategory.whiskerRightIso n e ≪≫ α_ v b e ≪≫ h.symm⟩

/-- For an `H`-map `i : E ⟶ W` into a `T`-stack, with `[E/H]` and `[W/T]` both identified with
the same Deligne--Mumford stack `M` compatibly on `E`, the map `[E/H] ⟶ [W/T]` induced by `i` is
compatible with the two identifications. -/
theorem inducedQuotient_comparison (ρ : Torus s ⟶ Torus r)
    (E : AffineEquivariantDMStack k s) (W : AffineEquivariantDMStack k r)
    (i : E.action.action ⟶ (W.action.restrictGroup (yonedaGrp.map ρ)).action)
    (M : StackOver (Spec (CommRingCat.of k))) (hM : IsSeparatedDMFiniteType M)
    (q : StackOver.Hom (Quot s E) M)
    (hq : ∀ x : Scheme.{u}ᵒᵖ, (q.left.app ⟨x⟩).toFunctor.IsEquivalence)
    (e : StackOver.Hom (Quot r W) M)
    (hat : Nonempty (@Iso (E.toStackOver.X.toSchPseudofunctor ⟶ Fn M) _
      ((stackActionQuotientAtlasMap (Torus s) E.stack E.action).left ≫ q.left)
      ((coherentActionUnderlyingMap (Torus s) E.stack E.action W.stack
          (W.action.restrictGroup (yonedaGrp.map ρ)) i).left ≫
        (stackActionQuotientAtlasMap (Torus r) W.stack W.action).left ≫ e.left)))
    (c : W.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj (Torus r))
      (stackActionQuotientSliceStack (Torus r) W.stack W.action).val).action)
    (hc : IsTorsorQuotientCoconeEvaluationId (Torus r) W.stack
      (stackActionQuotientSliceStack (Torus r) W.stack W.action) W.action c (𝟙 _)) :
    Nonempty (@Iso (Fn (Quot s E) ⟶ Fn M) _
      (((stackActionQuotientMap (Torus s) E.stack W.stack E.action
          (W.action.restrictGroup (yonedaGrp.map ρ)) i).left ≫
        (stackActionQuotientChangeGroupMap (Torus r) ρ W.stack W.action c).left) ≫ e.left)
      q.left) := by
  obtain ⟨t, ht⟩ := StackOver.exists_comp_hom
    (stackActionQuotientMap (Torus s) E.stack W.stack E.action
      (W.action.restrictGroup (yonedaGrp.map ρ)) i)
    (stackActionQuotientChangeGroupMap (Torus r) ρ W.stack W.action c)
  obtain ⟨f, hf⟩ := StackOver.exists_comp_hom t e
  rw [ht] at hf
  have hT : IsSplitTorusOver (Torus s) :=
    ⟨ULift (Fin s), inferInstance, ⟨(splitTorusOverSpecIso k _).symm⟩⟩
  obtain ⟨n⟩ := changeGroupMap_atlas_naturality ρ E.stack W.stack E.action W.action i c hc
  obtain ⟨h⟩ := hat
  obtain ⟨m⟩ := atlas_reassoc (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (stackActionQuotientAtlasMap (Torus s) E.stack E.action).left
    (stackActionQuotientMap (Torus s) E.stack W.stack E.action
      (W.action.restrictGroup (yonedaGrp.map ρ)) i).left
    (stackActionQuotientChangeGroupMap (Torus r) ρ W.stack W.action c).left e.left
    (coherentActionUnderlyingMap (Torus s) E.stack E.action W.stack
      (W.action.restrictGroup (yonedaGrp.map ρ)) i).left
    (stackActionQuotientAtlasMap (Torus r) W.stack W.action).left q.left n h
  obtain ⟨z⟩ := quotientAtlas_rigid_equiv hT E.stack E.action M hM f q hq (by rw [hf]; exact m)
  rw [hf] at z
  exact ⟨z⟩

/-- Pasting used to compare the two sides of the quotient square on the source quotient. -/
private theorem square_paste {B : Type*} [Bicategory B] {x' y' t' y t x m m' : B}
    (l' : x' ⟶ y') (c' : y' ⟶ t') (φ : t' ⟶ t) (ψ : y' ⟶ y) (c : y ⟶ t) (σ : x' ⟶ x)
    (l : x ⟶ y) (n : x' ⟶ y) (e : t ⟶ m) (q : x ⟶ m) (q' : x' ⟶ m') (π : m' ⟶ m)
    (nat : c' ≫ φ ≅ ψ ≫ c) (h₁ : l' ≫ ψ ≅ n) (h₂ : σ ≫ l ≅ n) (hk : (l ≫ c) ≫ e ≅ q)
    (hq : σ ≫ q ≅ q' ≫ π) : Nonempty ((l' ≫ c') ≫ φ ≫ e ≅ q' ≫ π) :=
  ⟨α_ l' c' (φ ≫ e) ≪≫ Bicategory.whiskerLeftIso l'
      ((α_ c' φ e).symm ≪≫ Bicategory.whiskerRightIso nat e ≪≫ α_ ψ c e) ≪≫
    (α_ l' ψ (c ≫ e)).symm ≪≫ Bicategory.whiskerRightIso (h₁ ≪≫ h₂.symm) (c ≫ e) ≪≫
    α_ σ l (c ≫ e) ≪≫ Bicategory.whiskerLeftIso σ ((α_ l c e).symm ≪≫ hk) ≪≫ hq⟩

/-- Let `i' : E' ⟶ W'` and `i : E ⟶ W` be `H`-maps into `T`-stacks, with `[E'/H]`, `[W'/T]`
identified with `M'` and `[E/H]`, `[W/T]` with `M`. If a `T`-map `φ : W' ⟶ W` extends an `H`-map
`σ : E' ⟶ E` and `σ` induces `π : M' ⟶ M` on quotients by `H`, then `φ` induces `π` on quotients
by `T`. -/
theorem inducedQuotient_square (ρ : Torus s ⟶ Torus r)
    (E' E : AffineEquivariantDMStack k s) (W' W : AffineEquivariantDMStack k r)
    (i' : E'.action.action ⟶ (W'.action.restrictGroup (yonedaGrp.map ρ)).action)
    (i : E.action.action ⟶ (W.action.restrictGroup (yonedaGrp.map ρ)).action)
    (σ : E'.action.action ⟶ E.action.action) (φ : W'.action.action ⟶ W.action.action)
    (hφ : Nonempty (i' ≫ CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
      (A := W'.action) (A' := W.action) φ ≅ σ ≫ i))
    (M' M : StackOver (Spec (CommRingCat.of k)))
    (hM' : IsSeparatedDMFiniteType M') (hM : IsSeparatedDMFiniteType M)
    (q' : StackOver.Hom (Quot s E') M')
    (hq' : ∀ x : Scheme.{u}ᵒᵖ, (q'.left.app ⟨x⟩).toFunctor.IsEquivalence)
    (e' : StackOver.Hom (Quot r W') M')
    (he' : ∀ x : Scheme.{u}ᵒᵖ, (e'.left.app ⟨x⟩).toFunctor.IsEquivalence)
    (hat' : Nonempty (@Iso (E'.toStackOver.X.toSchPseudofunctor ⟶ Fn M') _
      ((stackActionQuotientAtlasMap (Torus s) E'.stack E'.action).left ≫ q'.left)
      ((coherentActionUnderlyingMap (Torus s) E'.stack E'.action W'.stack
          (W'.action.restrictGroup (yonedaGrp.map ρ)) i').left ≫
        (stackActionQuotientAtlasMap (Torus r) W'.stack W'.action).left ≫ e'.left)))
    (q : StackOver.Hom (Quot s E) M)
    (hq : ∀ x : Scheme.{u}ᵒᵖ, (q.left.app ⟨x⟩).toFunctor.IsEquivalence)
    (e : StackOver.Hom (Quot r W) M)
    (hat : Nonempty (@Iso (E.toStackOver.X.toSchPseudofunctor ⟶ Fn M) _
      ((stackActionQuotientAtlasMap (Torus s) E.stack E.action).left ≫ q.left)
      ((coherentActionUnderlyingMap (Torus s) E.stack E.action W.stack
          (W.action.restrictGroup (yonedaGrp.map ρ)) i).left ≫
        (stackActionQuotientAtlasMap (Torus r) W.stack W.action).left ≫ e.left)))
    (π : StackOver.Hom M' M)
    (hσ : Nonempty (@Iso (Fn (Quot s E') ⟶ Fn M) _
      ((stackActionQuotientMap (Torus s) E'.stack E.stack E'.action E.action σ).left ≫ q.left)
      (q'.left ≫ π.left))) :
    Nonempty (@Iso (Fn (Quot r W') ⟶ Fn M) _
      ((stackActionQuotientMap (Torus r) W'.stack W.stack W'.action W.action φ).left ≫ e.left)
      (e'.left ≫ π.left)) := by
  obtain ⟨c', hc'⟩ := exists_identityEvaluationCocone_concrete (Torus r) W'.stack W'.action
  obtain ⟨c, hc⟩ := exists_identityEvaluationCocone_concrete (Torus r) W.stack W.action
  obtain ⟨k'⟩ := inducedQuotient_comparison ρ E' W' i' M' hM' q' hq' e' hat' c' hc'
  obtain ⟨k₀⟩ := inducedQuotient_comparison ρ E W i M hM q hq e hat c hc
  obtain ⟨nat⟩ := changeGroupMap_evaluation_naturality ρ W'.stack W.stack W'.action W.action
    φ c' c hc' hc
  obtain ⟨h₁⟩ := stackActionQuotientMap_comp (Torus s) E'.stack W'.stack W.stack E'.action
    (W'.action.restrictGroup (yonedaGrp.map ρ)) (W.action.restrictGroup (yonedaGrp.map ρ)) i'
    (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
      (A := W'.action) (A' := W.action) φ)
  obtain ⟨h₂⟩ := stackActionQuotientMap_comp (Torus s) E'.stack E.stack W.stack E'.action
    E.action (W.action.restrictGroup (yonedaGrp.map ρ)) σ i
  obtain ⟨h₃⟩ := stackActionQuotientMap_congr (Torus s) E'.stack W.stack E'.action
    (W.action.restrictGroup (yonedaGrp.map ρ)) _ _ hφ.some
  obtain ⟨hσ⟩ := hσ
  obtain ⟨z⟩ := square_paste (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    _ _ _ _ _ _ _ _ _ _ _ _ nat (h₁ ≪≫ h₃) h₂ k₀ hσ
  obtain ⟨y⟩ := equivariantChowInducedTest_cancel _ _ _ π.left _ hq' he' k' z
  exact ⟨y.symm⟩

end HodgeAtoms.Stack
