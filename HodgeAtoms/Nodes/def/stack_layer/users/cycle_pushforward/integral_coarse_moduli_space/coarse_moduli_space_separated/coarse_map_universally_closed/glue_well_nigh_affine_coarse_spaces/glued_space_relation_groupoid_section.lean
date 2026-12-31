module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Reflexivity section of the diagonal chart, by initiality of the coarse map: the point
characterization with the diagonal object gives a morphism `W i ⟶ M i i` over `U i` for both
projections, and initiality of `w i` factors it uniquely through `w i`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_section"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_section (X : StackInGroupoids.{u})
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (U : I → Scheme.{u})
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (hw_init : ∀ i (A : AlgSpace.{u}) (h : StackInGroupoids.Hom (W i) (ofAlgSpace A)),
      ∃! d : AlgSpace.ofScheme.obj (U i) ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (M : I → I → Scheme.{u}) (mi : ∀ i j, M i j ⟶ U i) (mj : ∀ i j, M i j ⟶ U j)
    (het : ∀ i j, Etale (mi i j) ∧ Etale (mj i j) ∧ JointlyMono₂ (mi i j) (mj i j))
    (hchar : ∀ (i j : I) (T : Scheme.{u})
        (zᵢ : (W i).toSchPseudofunctor.obj ⟨op T⟩) (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (W j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((f i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((f j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
        ∃ r : T ⟶ M i j,
          r ≫ mi i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          r ≫ mj i j = uⱼ) :
    ∀ i, ∃ e : U i ⟶ M i i, e ≫ mi i i = 𝟙 (U i) ∧ e ≫ mj i i = 𝟙 (U i) := by
  classical
  intro i
  let q (T : Scheme.{u}ᵒᵖ) (z : (W i).toSchPseudofunctor.obj ⟨T⟩) :
      unop T ⟶ U i :=
    pt (yoneda.obj (U i)) (((w i).app ⟨T⟩).toFunctor.obj z)
  have hr (T : Scheme.{u}ᵒᵖ) (z : (W i).toSchPseudofunctor.obj ⟨T⟩) :
      ∃ r : unop T ⟶ M i i, r ≫ mi i i = q T z ∧ r ≫ mj i i = q T z :=
    (hchar i i (unop T) z (q T z)).mp ⟨z, Iso.refl _, rfl⟩
  choose r hr₁ hr₂ using hr
  let A := AlgSpace.ofScheme.obj (M i i)
  let lift : StackInGroupoids.Hom (W i) (ofAlgSpace A) :=
    { app T := Functor.toCatHom
        { obj z := ⟨⟨r T.as z⟩⟩
          map {x y} φ := Pseudofunctor.ofPresheaf.homMk (by
            change r T.as x = r T.as y
            apply (het i i).2.2.right_cancellation
            · rw [hr₁, hr₁]
              exact Pseudofunctor.ofPresheaf.eq_of_hom (((w i).app T).toFunctor.map φ)
            · rw [hr₂, hr₂]
              exact Pseudofunctor.ofPresheaf.eq_of_hom (((w i).app T).toFunctor.map φ))
          map_id _ := Subsingleton.elim _ _
          map_comp _ _ := Subsingleton.elim _ _ }
      naturality {T T'} g := Cat.Hom.isoMk (NatIso.ofComponents
        (fun z ↦ Pseudofunctor.ofPresheaf.isoMk (by
          change r T'.as (((W i).toSchPseudofunctor.map g).toFunctor.obj z) =
            g.as.unop ≫ r T.as z
          have hq : q T'.as (((W i).toSchPseudofunctor.map g).toFunctor.obj z) =
              g.as.unop ≫ q T.as z :=
            Pseudofunctor.ofPresheaf.eq_of_hom (((w i).naturality g).hom.toNatTrans.app z)
          apply (het i i).2.2.right_cancellation
          · rw [Category.assoc, hr₁, hr₁, hq]
          · rw [Category.assoc, hr₂, hr₂, hq]))
        (fun _ ↦ Subsingleton.elim _ _))
      naturality_naturality _ := by ext; exact Subsingleton.elim _ _
      naturality_id _ := by ext; exact Subsingleton.elim _ _
      naturality_comp _ _ := by ext; exact Subsingleton.elim _ _ }
  obtain ⟨d, ⟨α⟩, _⟩ := hw_init i A lift
  let e := AlgSpace.ofScheme.preimage d
  have he : AlgSpace.ofScheme.map e = d := AlgSpace.ofScheme.map_preimage d
  have hde (T : Scheme.{u}ᵒᵖ) (z : (W i).toSchPseudofunctor.obj ⟨T⟩) :
      q T z ≫ e = r T z := by
    have h := Pseudofunctor.ofPresheaf.eq_of_hom ((α.app ⟨T⟩).toNatTrans.app z)
    change d.hom.app T (q T z) = r T z at h
    rw [← he, AlgSpace.ofScheme_map_hom] at h
    exact h
  have hprojection (p : M i i ⟶ U i)
      (hp : ∀ T z, r T z ≫ p = q T z) : e ≫ p = 𝟙 (U i) := by
    let B := AlgSpace.ofScheme.obj (U i)
    let D := AlgSpace.ofScheme.map (e ≫ p)
    let identity : B ⟶ B := AlgSpace.ofScheme.map (𝟙 (U i))
    have hD : (w i).vcomp (ofPresheafHom D.hom) = w i := by
      apply strongTrans_eq_of_pt
      intro T z
      change q (op T) z ≫ (e ≫ p) = q (op T) z
      rw [← Category.assoc, hde, hp]
    have hI : (w i).vcomp (ofPresheafHom identity.hom) = w i := by
      apply strongTrans_eq_of_pt
      intro T z
      change q (op T) z ≫ 𝟙 (U i) = q (op T) z
      exact Category.comp_id _
    have hD' : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((w i).vcomp (ofPresheafHom D.hom)) (w i)) := by
      rw [hD]
      exact ⟨Pseudofunctor.StrongTrans.Modification.id (w i)⟩
    have hI' : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((w i).vcomp (ofPresheafHom identity.hom)) (w i)) := by
      rw [hI]
      exact ⟨Pseudofunctor.StrongTrans.Modification.id (w i)⟩
    obtain ⟨_, _, unique⟩ := hw_init i B (w i)
    exact AlgSpace.ofScheme.map_injective ((unique D hD').trans (unique identity hI').symm)
  exact ⟨e, hprojection (mi i i) hr₁, hprojection (mj i i) hr₂⟩

end HodgeAtoms.Stack
