module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_common_field_test
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_section_descends_generic_map_extensionality
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Agreement at one field-valued generic test determines a compatible section on all such tests. -/
@[blueprint "stack_coarse_generic_section_descends_on_substack_field_test_propagation"]
theorem coarseGenericSectionDescendsOnSubstack_fieldTestPropagation
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∀ (s : functionField X.X ξ)
      (T₀ : Scheme.{u}) (x₀ : W.W.toStack.toSchPseudofunctor.obj (.mk (op T₀)))
      (hT₀ : IsReduced T₀)
      (hx₀ : ∀ t : T₀, StackPoints.ofObj ((i.app (.mk (op T₀))).toFunctor.obj x₀) t = ξ)
      (g₀ : T₀ ⟶ Spec V.functionField) (f : substackFunctionField X W),
      IsSpecOfField T₀ →
      c.2.2.2.1.app (op T₀) (g₀ ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op T₀))).toFunctor.obj x₀) →
      s.1 ⟨⟨T₀, (i.app (.mk (op T₀))).toFunctor.obj x₀⟩, hT₀, hx₀⟩ =
        g₀.appTop ((Scheme.ΓSpecIso V.functionField).inv f) →
      ∀ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
        (hT : IsReduced T)
        (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
        (g : T ⟶ Spec V.functionField),
        IsSpecOfField T →
        c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
        s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
          g.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := by
  classical
  dsimp only
  let V := (selectedCoarseDenseAffineOpen X W).2.2.1
  letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let i := (ClosedSubstack.inclusionOver X W.W).left
  intro s T₀ x₀ hT₀ hx₀ g₀ f hField₀ hGeneric₀ hValue₀
  intro T x hT hx g hField hGeneric
  obtain ⟨L, hL, p₀, p, hLred, hLpoint₀, hLpoint, hIso⟩ :=
    coarseGenericSectionDescendsOnSubstack_commonFieldTest X W ξ T₀ T x₀ x
      hField₀ hx₀ hField hx
  let y₀ := (i.app (.mk (op T₀))).toFunctor.obj x₀
  let y := (i.app (.mk (op T))).toFunctor.obj x
  let yL₀ := (X.X.toSchPseudofunctor.map p₀.op.toLoc).toFunctor.obj y₀
  let yL := (X.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y
  let a₀ : {a : (T : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
    ⟨⟨T₀, y₀⟩, hT₀, hx₀⟩
  let a : {a : (T : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
    ⟨⟨T, y⟩, hT, hx⟩
  let b₀ : {a : (T : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
    ⟨⟨L, yL₀⟩, hLred, hLpoint₀⟩
  let b : {a : (T : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
    ⟨⟨L, yL⟩, hLred, hLpoint⟩
  let q := (Scheme.ΓSpecIso V.functionField).inv f
  have hSection₀ : s.1 b₀ = p₀.appTop (s.1 a₀) := by
    have h := s.2 a₀ b₀ p₀ ⟨Iso.refl _⟩
    simpa [Scheme.Hom.appTop] using h
  have hSection : s.1 b = p.appTop (s.1 a) := by
    have h := s.2 a b p ⟨Iso.refl _⟩
    simpa [Scheme.Hom.appTop] using h
  have hSectionIso : s.1 b = s.1 b₀ := by
    obtain ⟨e⟩ := hIso
    have hIsoPull : yL ≅
        (X.X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj yL₀ :=
      e.symm.trans
        ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op L)))).symm.app _)
    have hIsoCompat := s.2 b₀ b (𝟙 L) ⟨hIsoPull⟩
    calc
      s.1 b = (𝟙 L : L ⟶ L).appTop (s.1 b₀) := hIsoCompat
      _ = s.1 b₀ := by simp
  have hMap : p₀ ≫ g₀ = p ≫ g :=
    coarseGenericSectionDescendsOnSubstack_genericMapExtensionality
      X W T₀ T x₀ x g₀ g L p₀ p hIso hGeneric₀ hGeneric
  have hMapValue : p₀.appTop (g₀.appTop q) = p.appTop (g.appTop q) := by
    have h := congrArg (fun k : L ⟶ Spec V.functionField => k.appTop q) hMap
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h
  have hCommonValue : s.1 b = p.appTop (g.appTop q) := by
    calc
      s.1 b = s.1 b₀ := hSectionIso
      _ = p₀.appTop (s.1 a₀) := hSection₀
      _ = p₀.appTop (g₀.appTop q) := congrArg p₀.appTop hValue₀
      _ = p.appTop (g.appTop q) := hMapValue
  have hFieldSub : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun z w => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e z, ← Scheme.hom_inv_apply e w,
      Subsingleton.elim (e.hom z) (e.hom w)]
  have hTIntegral : IsIntegral T := by
    obtain ⟨K, hK, ⟨e⟩⟩ := hField
    let _ : Field K := hK.toField
    have hReduced : IsReduced T :=
      ObjectProperty.prop_of_iso (C := Scheme) (IsReduced ·) e.symm (by infer_instance)
    have hIrreducible : IrreducibleSpace T :=
      ObjectProperty.prop_of_iso (C := Scheme) (IrreducibleSpace ·) e.symm (by infer_instance)
    letI := hReduced
    letI := hIrreducible
    exact isIntegral_of_irreducibleSpace_of_isReduced T
  have hLIntegral : IsIntegral L := by
    obtain ⟨K, hK, ⟨e⟩⟩ := hL
    let _ : Field K := hK.toField
    have hReduced : IsReduced L :=
      ObjectProperty.prop_of_iso (C := Scheme) (IsReduced ·) e.symm (by infer_instance)
    have hIrreducible : IrreducibleSpace L :=
      ObjectProperty.prop_of_iso (C := Scheme) (IrreducibleSpace ·) e.symm (by infer_instance)
    letI := hReduced
    letI := hIrreducible
    exact isIntegral_of_irreducibleSpace_of_isReduced L
  have hPullbackInjective : Function.Injective p.appTop.hom := by
    letI : IsIntegral T := hTIntegral
    letI : IsIntegral L := hLIntegral
    have hTSub : Subsingleton T := (hFieldSub hField).1
    have hSurjective : Function.Surjective p := by
      intro z
      exact ⟨Classical.choice (hFieldSub hL).2, hTSub.elim _ _⟩
    letI : IsDominant p := ⟨hSurjective.denseRange⟩
    letI : Nonempty (⊤ : L.Opens) :=
      ⟨⟨Classical.choice (hFieldSub hL).2, trivial⟩⟩
    have hLE := p.appLE_injective_of_isDominant ⊤ ⊤ (by simp)
    have hLEeq : p.appLE ⊤ ⊤ (by simp) = p.appTop := by
      simpa using (p.appLE_eq_app (U := ⊤))
    intro z₁ z₂ hz
    apply hLE
    rw [hLEeq]
    exact hz
  have hPropagation :
      s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
        g.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := by
    apply hPullbackInjective
    simpa only [Scheme.Hom.appTop] using hSection.symm.trans hCommonValue
  exact hPropagation

end HodgeAtoms.Stack
