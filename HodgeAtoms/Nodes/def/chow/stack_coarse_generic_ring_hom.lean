module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_factorization_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Existence of the evaluation ring hom to R(ξ). -/
@[blueprint "stack_coarse_generic_ring_hom"]
theorem coarseGenericRingHom {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (hξ : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left))) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∃ φ : substackFunctionField X W →+* functionField X.X ξ,
      ∀ f : substackFunctionField X W,
        ∀ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
          (hT : IsReduced T)
          (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
          (g : T ⟶ Spec V.functionField),
          c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
            pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
          (φ f).1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
            g.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := by
  classical
  dsimp only
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  have : IsAffine V := (selectedCoarseDenseAffineOpen_properties X W).1
  have : Nonempty V := (selectedCoarseDenseAffineOpen_properties X W).2.1
  have : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let i := (ClosedSubstack.inclusionOver X W.W).left
  let j := c.2.2.2.1
  have hj : (@IsOpenImmersion).presheaf j := c.2.2.2.2.2.2.2.2.2.1
  have hMono_j : Mono j := by
    apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hj
    intro A B f hf
    exact (inferInstance : Mono f)
  have hAppTop_eq :
      ∀ (T : Scheme.{u}) (g₁ g₂ : T ⟶ Spec V.functionField),
        g₁ ≫ V.fromSpecStalk (genericPoint V) = g₂ ≫ V.fromSpecStalk (genericPoint V) →
        ∀ f : V.functionField,
          g₁.appTop ((Scheme.ΓSpecIso V.functionField).inv f) =
            g₂.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := by
    intro T g₁ g₂ hg f
    have : Nonempty (⊤ : V.Opens) := ⟨⟨Classical.arbitrary V, trivial⟩⟩
    have hFrac : IsFractionRing Γ(V, ⊤) V.functionField :=
      functionField_isFractionRing_of_isAffineOpen V ⊤ (isAffineOpen_top V)
    let ψ₁ : V.functionField →+* Γ(T, ⊤) :=
      ((Scheme.ΓSpecIso V.functionField).inv ≫ g₁.appTop).hom
    let ψ₂ : V.functionField →+* Γ(T, ⊤) :=
      ((Scheme.ΓSpecIso V.functionField).inv ≫ g₂.appTop).hom
    have hcomp : ψ₁.comp (algebraMap Γ(V, ⊤) V.functionField) =
        ψ₂.comp (algebraMap Γ(V, ⊤) V.functionField) := by
      ext a
      have h1 : (g₁ ≫ V.fromSpecStalk (genericPoint V)).appTop a =
          ψ₁ (algebraMap Γ(V, ⊤) V.functionField a) := by
        rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
        have htop : (Spec V.functionField).presheaf.map
            (homOfLE (le_top : (⊤ : (Spec V.functionField).Opens) ≤ ⊤)).op = 𝟙 _ := by
          rw [show homOfLE (le_top : (⊤ : (Spec V.functionField).Opens) ≤ ⊤) = 𝟙 ⊤ from rfl,
            op_id, CategoryTheory.Functor.map_id]
        rw [htop, Category.comp_id]
        rfl
      have h2 : (g₂ ≫ V.fromSpecStalk (genericPoint V)).appTop a =
          ψ₂ (algebraMap Γ(V, ⊤) V.functionField a) := by
        rw [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
        have htop : (Spec V.functionField).presheaf.map
            (homOfLE (le_top : (⊤ : (Spec V.functionField).Opens) ≤ ⊤)).op = 𝟙 _ := by
          rw [show homOfLE (le_top : (⊤ : (Spec V.functionField).Opens) ≤ ⊤) = 𝟙 ⊤ from rfl,
            op_id, CategoryTheory.Functor.map_id]
        rw [htop, Category.comp_id]
        rfl
      rw [RingHom.comp_apply, RingHom.comp_apply, ← h1, ← h2, hg]
    have hψ : ψ₁ = ψ₂ :=
      IsLocalization.ringHom_ext (nonZeroDivisors Γ(V, ⊤)) hcomp
    exact RingHom.congr_fun hψ f
  have hUniq :
      ∀ (T : Scheme.{u})
        (x₁ x₂ : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
        (g₁ g₂ : T ⟶ Spec V.functionField),
        Nonempty ((i.app (.mk (op T))).toFunctor.obj x₁ ≅
          (i.app (.mk (op T))).toFunctor.obj x₂) →
        j.app (op T) (g₁ ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x₁) →
        j.app (op T) (g₂ ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x₂) →
        ∀ f : V.functionField,
          g₁.appTop ((Scheme.ΓSpecIso V.functionField).inv f) =
            g₂.appTop ((Scheme.ΓSpecIso V.functionField).inv f) := by
    intro T x₁ x₂ g₁ g₂ hIso hg₁ hg₂ f
    obtain ⟨e⟩ := hIso
    let m : x₁ ⟶ x₂ := ⟨e.hom⟩
    have hpt : pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x₁) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x₂) :=
      hom_eq c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.map m)
    have hj_eq : j.app (op T) (g₁ ≫ V.fromSpecStalk (genericPoint V)) =
        j.app (op T) (g₂ ≫ V.fromSpecStalk (genericPoint V)) :=
      hg₁.trans (hpt.trans hg₂.symm)
    have hyon : yoneda.map (g₁ ≫ V.fromSpecStalk (genericPoint V)) ≫ j =
        yoneda.map (g₂ ≫ V.fromSpecStalk (genericPoint V)) ≫ j := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact hj_eq
    have hg_eq : g₁ ≫ V.fromSpecStalk (genericPoint V) =
        g₂ ≫ V.fromSpecStalk (genericPoint V) :=
      yoneda.map_injective ((cancel_mono j).mp hyon)
    exact hAppTop_eq T g₁ g₂ hg_eq f
  have hFac := coarseGenericFactorization_exists X W ξ hξ
  let A := {a : (T : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}
  let chosenX : ∀ a : A, W.W.toStack.toSchPseudofunctor.obj (.mk (op a.1.1)) :=
    fun a => (hFac a.1.1 a.1.2 a.2.1 a.2.2).choose
  let chosenG : ∀ a : A, a.1.1 ⟶ Spec V.functionField :=
    fun a => (hFac a.1.1 a.1.2 a.2.1 a.2.2).choose_spec.choose
  have hChosenIso : ∀ a : A,
      Nonempty ((i.app (.mk (op a.1.1))).toFunctor.obj (chosenX a) ≅ a.1.2) :=
    fun a => (hFac a.1.1 a.1.2 a.2.1 a.2.2).choose_spec.choose_spec.1
  have hChosenG : ∀ a : A,
      j.app (op a.1.1) (chosenG a ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op a.1.1))).toFunctor.obj (chosenX a)) :=
    fun a => (hFac a.1.1 a.1.2 a.2.1 a.2.2).choose_spec.choose_spec.2
  have hMem : ∀ f : V.functionField,
      (fun a : A => (chosenG a).appTop ((Scheme.ΓSpecIso V.functionField).inv f)) ∈
        functionField X.X ξ := by
    intro f a b h hIso_ab
    obtain ⟨e_b⟩ := hChosenIso b
    obtain ⟨e_a⟩ := hChosenIso a
    obtain ⟨e_ab⟩ := hIso_ab
    let x' := (W.W.toStack.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj (chosenX a)
    let g' : b.1.1 ⟶ Spec V.functionField := h ≫ chosenG a
    have hIso' : Nonempty ((i.app (.mk (op b.1.1))).toFunctor.obj (chosenX b) ≅
        (i.app (.mk (op b.1.1))).toFunctor.obj x') :=
      ⟨e_b.trans (e_ab.trans
        (((X.X.toSchPseudofunctor.map h.op.toLoc).toFunctor.mapIso e_a.symm).trans
          ((Cat.Hom.toNatIso (i.naturality h.op.toLoc)).symm.app (chosenX a))))⟩
    have hg' : j.app (op b.1.1) (g' ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op b.1.1))).toFunctor.obj x') := by
      calc j.app (op b.1.1) ((h ≫ chosenG a) ≫ V.fromSpecStalk (genericPoint V))
          = j.app (op b.1.1) ((yoneda.obj V).map h.op
              (chosenG a ≫ V.fromSpecStalk (genericPoint V))) := by
              simp [Category.assoc]
        _ = c.1.left.obj.map h.op (j.app (op a.1.1)
              (chosenG a ≫ V.fromSpecStalk (genericPoint V))) := by
              exact congrArg (fun k => k (chosenG a ≫ V.fromSpecStalk (genericPoint V)))
                (j.naturality h.op)
        _ = c.1.left.obj.map h.op
              (pt c.1.left.obj ((c.2.1.left.app (.mk (op a.1.1))).toFunctor.obj (chosenX a))) := by
              rw [hChosenG a]
        _ = pt c.1.left.obj ((c.2.1.left.app (.mk (op b.1.1))).toFunctor.obj x') :=
              (hom_eq c.1.left.obj
                ((Cat.Hom.toNatIso (c.2.1.left.naturality h.op.toLoc)).hom.app (chosenX a))).symm
    have hEq := hUniq b.1.1 (chosenX b) x' (chosenG b) g' hIso' (hChosenG b) hg' f
    dsimp only [g'] at hEq
    rw [Scheme.Hom.comp_appTop] at hEq
    exact hEq
  let φ : substackFunctionField X W →+* functionField X.X ξ :=
    { toFun := fun f => ⟨fun a => (chosenG a).appTop ((Scheme.ΓSpecIso V.functionField).inv f),
        hMem f⟩
      map_one' := by
        apply Subtype.ext; funext a; exact map_one ((Scheme.ΓSpecIso V.functionField).inv ≫ (chosenG a).appTop).hom
      map_mul' := fun f₁ f₂ => by
        apply Subtype.ext; funext a; exact map_mul ((Scheme.ΓSpecIso V.functionField).inv ≫ (chosenG a).appTop).hom f₁ f₂
      map_zero' := by
        apply Subtype.ext; funext a; exact map_zero ((Scheme.ΓSpecIso V.functionField).inv ≫ (chosenG a).appTop).hom
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext; funext a; exact map_add ((Scheme.ΓSpecIso V.functionField).inv ≫ (chosenG a).appTop).hom f₁ f₂ }
  refine ⟨φ, ?_⟩
  intro f T x hT hx g hg
  let a : A := ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩
  exact hUniq T (chosenX a) x (chosenG a) g (hChosenIso a) (hChosenG a) hg f

end HodgeAtoms.Stack
