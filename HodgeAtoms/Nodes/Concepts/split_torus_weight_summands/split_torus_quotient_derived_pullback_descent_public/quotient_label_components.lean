module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.def.stack_layer.stack_in_groupoids_on_site
public import HodgeAtoms.Nodes.def.stack_layer.coherent_group_presheaf_action
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.CoherentActionTrivialization
public import HodgeAtoms.Nodes.def.stack_layer.coherent_stack_action_quotient
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_public.ofSlice
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.Combinatorics.Quiver.Basic
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Iso
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia_public.quotientLabelledInertia_exists
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.label_family
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_mul
import HodgeAtoms.Nodes.def.stack_layer.labelled_total_category.cells

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_support

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

/-- On each test scheme the inertia components admit a common comparison with
multiplicative labels in the total category. The comparison reflects composition. -/
theorem quotientLabel_multiplicative_components {S : Scheme.{u}} (T : Grp (Over S))
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A) (V₀ : Scheme.{u}) :
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let X : StackInGroupoids.{u} := YOver.X
    let Z : StackInGroupoids.{u} := (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X
    let P : StackInGroupoids.{u} := (groupSchemeActionProduct T.X YOver).X
    let q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
      (coherentStackQuotientAtlas T Q).left
    let G := yonedaGrp.obj T
    let label := (quotientLabelledInertia_exists T triv Q).choose_spec.choose_spec.choose
    let B (y : X.toSchPseudofunctor.obj ⟨op V₀⟩) := (q.app ⟨op V₀⟩).toFunctor.obj y
    ∃ (D : X.toSchPseudofunctor.obj ⟨op V₀⟩ → Q.stack.val.CoGrothendieck)
      (L : ∀ y, G.obj (op y.1.base) → (D y ⟶ D y))
      (C : ∀ y, (B y ⟶ B y) → (D y ⟶ D y)),
      (∀ y g k, L y (g * k) = L y g ≫ L y k) ∧
      (∀ x : P.toSchPseudofunctor.obj ⟨op V₀⟩,
        C x.snd ((StrongTrans.isoApp label ⟨op V₀⟩).hom.toNatTrans.app x) =
          L x.snd (sliceExtensionActionGroupPoint Y.property.1 Y.property.2 V₀ x)) ∧
      (∀ y (a b c : B y ⟶ B y), C y a = C y b ≫ C y c → a = b ≫ c) := by
  intro YOver X Z P q G
  have H := (quotientLabelledInertia_exists T triv Q).choose_spec.choose_spec.choose_spec
  generalize (quotientLabelledInertia_exists T triv Q).choose_spec.choose_spec.choose = ℓ at H ⊢
  generalize (quotientLabelledInertia_exists T triv Q).choose = q' at H
  obtain ⟨ρ, _, hspec⟩ := H
  intro label B
  let J := G.singleObjSection.toFunctor.toPseudofunctor
  let j' : Y.val ⟶ Q.stack.val :=
    (trivialCoherentAction G Y.val).restrict ▸
      identityLabelProjection T Q.stack.val ▸ J.whiskerLeft q'
  obtain ⟨_, _, hLq⟩ := exists_trivialActionLabel_family G Y.val Q.stack.val Y.val Q.stack.val q'
    (trivialCoherentAction G Y.val).restrict (identityLabelProjection T Q.stack.val) j' rfl
  let z (y : X.toSchPseudofunctor.obj ⟨op V₀⟩) : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨V₀, y⟩
  let D (y : X.toSchPseudofunctor.obj ⟨op V₀⟩) :=
    (sliceExtensionTotalComparison Y.val ⋙ CoGrothendieck.map j').obj (z y)
  have e (y : X.toSchPseudofunctor.obj ⟨op V₀⟩) :
      (j'.app ⟨op y.1.base⟩).toFunctor.obj y.1.fiber =
        (q'.app (J.obj ⟨op y.1.base⟩)).toFunctor.obj y.1.fiber :=
    eq_of_heq (hLq y.1.base 1 y.1.fiber y.1.fiber HEq.rfl).1
  let L (y : X.toSchPseudofunctor.obj ⟨op V₀⟩) (g : G.obj (op y.1.base)) : D y ⟶ D y :=
    (CoGrothendieck.ι Q.stack.val y.1.base).map
      (eqToHom (e y) ≫ (trivialActionLabelIso G Y.val Q.stack.val q' y.1.base g y.1.fiber).hom ≫
        eqToHom (e y).symm)
  have hmul (y : X.toSchPseudofunctor.obj ⟨op V₀⟩) (g k : G.obj (op y.1.base)) :
      L y (g * k) = L y g ≫ L y k := by
    dsimp only [L]
    rw [trivialActionLabelIso_mul, ← Functor.map_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let C (y : X.toSchPseudofunctor.obj ⟨op V₀⟩) (m : B y ⟶ B y) : D y ⟶ D y :=
    ρ.inv.app (z y) ≫ m.val ≫ ρ.hom.app (z y)
  let pt (x : P.toSchPseudofunctor.obj ⟨op V₀⟩) :=
    sliceExtensionActionGroupPoint Y.property.1 Y.property.2 V₀ x
  let m (x : P.toSchPseudofunctor.obj ⟨op V₀⟩) :=
    (StrongTrans.isoApp ℓ ⟨op V₀⟩).hom.toNatTrans.app x
  have hx (x : P.toSchPseudofunctor.obj ⟨op V₀⟩) :
      C x.snd (m x) = L x.snd (pt x) := by
    have hs := hspec V₀ x
    have hi := iota_map_conj_heq (F := Q.stack.val) (U := x.snd.1.base)
      (e x.snd) (trivialActionLabelIso G Y.val Q.stack.val q' x.snd.1.base
        (pt x) x.snd.1.fiber).hom
    rw [CoGrothendieck.ι_map_fiber] at hi
    have hf := HEq.trans hs hi
    have ext {a b : Q.stack.val.CoGrothendieck} (i : a ≅ b) (f : a ⟶ a) (k : b ⟶ b)
        (hb : f.base = 𝟙 a.base) (hk : k.base = 𝟙 b.base)
        (h : HEq (i.inv ≫ f ≫ i.hom).fiber k.fiber) :
        i.inv ≫ f ≫ i.hom = k := by
      apply coGrothendieck_hom_ext _ h
      change i.inv.base ≫ f.base ≫ i.hom.base = k.base
      rw [hb, Category.id_comp, hk]
      exact congrArg (fun t : b ⟶ b => t.base) i.inv_hom_id
    have step := ext (ρ.app (z x.snd)) (m x).val (L x.snd (pt x))
      (fiber_hom_base_eq_id (m x)) rfl
    dsimp only [m, z, L, pt] at step
    exact step hf
  have cancel {a b : Q.stack.val.CoGrothendieck} (i : a ≅ b) (l m n : a ⟶ a)
      (h : i.inv ≫ l ≫ i.hom = (i.inv ≫ m ≫ i.hom) ≫ (i.inv ≫ n ≫ i.hom)) :
      l = m ≫ n := by
    apply (cancel_mono i.hom).mp
    apply (cancel_epi i.inv).mp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h
  refine ⟨D, L, C, hmul, hx, ?_⟩
  intro y a b c h
  apply Functor.Fiber.hom_ext
  exact cancel (ρ.app (z y)) a.val b.val c.val h

end HodgeAtoms.Stack
