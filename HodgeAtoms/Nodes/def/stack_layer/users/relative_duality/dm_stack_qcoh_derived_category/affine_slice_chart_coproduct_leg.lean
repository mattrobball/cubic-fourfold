module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_left_block_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_right_block_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_assoc_inv_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg_assoc_hom_comp

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The glued chart map restricts to the given maps on each summand: with data as in
`affineSlice_chartCoproduct_colimit`, a chart map `hchart` out of the coproduct chart
whose underlying algebraic-space map is `ψ.hom ≫ θ`, whose modification is transported
from the glued modification `m` along the presentation `ψ`, and whose restrictions
along the coproduct inclusions are the prescribed isomorphisms built from the legs,
satisfies `(ι k).left ≫ hchart = (f k).left` for every `k`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_leg"]
theorem affineSlice_chartCoproduct_leg (X : StackInGroupoids.{u})
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P)
    (K : Type*) (W' : K → Over U) (A : K → Scheme.{u}) [Limits.HasCoproduct A]
    (e : ∀ k, (W' k).left.V ≅ AlgSpace.ofScheme.obj (A k))
    (V : Over U) (ι : ∀ k, W' k ⟶ V) (ψ : V.left.V ≅ AlgSpace.ofScheme.obj (∐ A))
    (hcomp : ∀ k, EtaleSiteHom.φ (ι k).left ≫ ψ.hom =
      (e k).hom ≫ AlgSpace.ofScheme.map (Limits.Sigma.ι A k))
    (Z : Over U) (f : ∀ k, W' k ⟶ Z)
    (θ : AlgSpace.ofScheme.obj (∐ A) ⟶ Z.left.V)
    (hθ : ∀ k, AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ θ =
      (e k).inv ≫ EtaleSiteHom.φ (f k).left)
    (hpre1 : ∀ k, (yoneda.map (Limits.Sigma.ι A k)) ≫ ψ.inv.hom =
      (e k).inv.hom ≫ (EtaleSiteHom.φ (ι k).left).hom)
    (hpre2 : ∀ k, (yoneda.map (Limits.Sigma.ι A k)) ≫ θ.hom =
      (e k).inv.hom ≫ (EtaleSiteHom.φ (f k).left).hom)
    (m : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (∐ A)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom) V.left.v)
      (Pseudofunctor.StrongTrans.vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) Z.left.v))
    (hm : ∀ k, Pseudofunctor.StrongTrans.whiskerLeft
        (schemeStackMap (Limits.Sigma.ι A k)) m.hom =
      (((@Bicategory.associator SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (schemeStack (∐ A)).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor (schemeStackMap (Limits.Sigma.ι A k)) (CategoryTheory.Pseudofunctor.ofPresheafMap ψ.inv.hom) V.left.v).symm ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map (Limits.Sigma.ι A k)) ψ.inv.hom).symm V.left.v ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre1 k))) V.left.v ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (CategoryTheory.Pseudofunctor.ofPresheafMapComp (e k).inv.hom (EtaleSiteHom.φ (ι k).left).hom) V.left.v ≪≫ @Bicategory.associator SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor (ofAlgSpace V.left.V).toSchPseudofunctor X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) (CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (ι k).left).hom) V.left.v ≪≫ @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) _ _ (EtaleSiteHom.iso (ι k).left).symm) ≪≫ (((@Bicategory.associator SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (schemeStack (∐ A)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor (schemeStackMap (Limits.Sigma.ι A k)) (CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) Z.left.v).symm ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map (Limits.Sigma.ι A k)) θ.hom).symm Z.left.v ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre2 k))) Z.left.v ≪≫ @Bicategory.whiskerRightIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor _ _ (CategoryTheory.Pseudofunctor.ofPresheafMapComp (e k).inv.hom (EtaleSiteHom.φ (f k).left).hom) Z.left.v ≪≫ @Bicategory.associator SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) (CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (f k).left).hom) Z.left.v ≪≫ @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) _ _ (EtaleSiteHom.iso (f k).left).symm).symm)).hom)
    (hchart : EtaleSiteHom V.left Z.left) (hφ : hchart.φ = ψ.hom ≫ θ)
    (hα : ∀ T y, (hchart.α T y).hom =
      (𝟙 _) ≫ (V.left.v.app ⟨T⟩).toFunctor.map
          ((𝟙 _) ≫ (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
              ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                mm.hom.app T y) ψ.hom_inv_id).symm))) ≫ (𝟙 _)) ≫
        (𝟙 _) ≫
        (m.hom.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk (ψ.hom.hom.app T y))) ≫
        (𝟙 _) ≫ (Z.left.v.app ⟨T⟩).toFunctor.map (𝟙 _) ≫
          (Z.left.v.app ⟨T⟩).toFunctor.map
            (eqToHom ( congrArg (fun z => ULift.up (Discrete.mk z))
              ( congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                  mm.hom.app T y) hφ.symm)))) :
    ∀ k, (ι k).left ≫ hchart = (f k).left := by
  have compα : ∀ {A' B' C' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P}
      (f : A' ⟶ B') (g : B' ⟶ C') (T : Scheme.{u}ᵒᵖ)
      (x : A'.V.obj.obj T),
      (EtaleSiteHom.α (f ≫ g) T x).hom =
        (EtaleSiteHom.α f T x).hom ≫
          (EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T x)).hom := by
    intro A' B' C' f g T x
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (EtaleSiteHom.ofComponents (EtaleSiteHom.φ f ≫ EtaleSiteHom.φ g)
        (fun T x => EtaleSiteHom.α f T x ≪≫
          EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T x))
        _).iso ⟨T⟩)).hom.app (ULift.up (Discrete.mk x)) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have αhom : ∀ {A' B' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P}
      (a : EtaleSiteHom A' B') (T : Scheme.{u}ᵒᵖ) (x : A'.V.obj.obj T),
      (a.α T x).hom =
        (a.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
    fun a T x => congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_hom a.iso ⟨T⟩)
  have αinv : ∀ {A' B' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P}
      (a : EtaleSiteHom A' B') (T : Scheme.{u}ᵒᵖ) (x : A'.V.obj.obj T),
      (a.α T x).inv =
        (a.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
    fun a T x => congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_inv a.iso ⟨T⟩)
  have αcongr : ∀ {A' B' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor P}
      (a : EtaleSiteHom A' B') (T : Scheme.{u}ᵒᵖ) {p q : A'.V.obj.obj T} (e : p = q),
      (A'.v.app ⟨T⟩).toFunctor.map
          (⟨e⟩ : (ULift.up (Discrete.mk p)) ⟶ (ULift.up (Discrete.mk q))) ≫
        (a.α T q).hom =
      (a.α T p).hom ≫ (B'.v.app ⟨T⟩).toFunctor.map
          (⟨congrArg (a.φ.hom.app T) e⟩ :
            (ULift.up (Discrete.mk (a.φ.hom.app T p))) ⟶
              (ULift.up (Discrete.mk (a.φ.hom.app T q)))) := by
    intro A' B' a T p q e
    subst e
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  have hφcomp : ∀ k, EtaleSiteHom.φ (ι k).left ≫ (ψ.hom ≫ θ) =
      EtaleSiteHom.φ (f k).left := by
    intro k
    calc EtaleSiteHom.φ (ι k).left ≫ (ψ.hom ≫ θ)
        = (EtaleSiteHom.φ (ι k).left ≫ ψ.hom) ≫ θ := (Category.assoc _ _ _).symm
      _ = ((e k).hom ≫ AlgSpace.ofScheme.map (Limits.Sigma.ι A k)) ≫ θ := by
          rw [hcomp k]
      _ = (e k).hom ≫ (AlgSpace.ofScheme.map (Limits.Sigma.ι A k) ≫ θ) :=
          Category.assoc _ _ _
      _ = (e k).hom ≫ ((e k).inv ≫ EtaleSiteHom.φ (f k).left) := by rw [hθ k]
      _ = ((e k).hom ≫ (e k).inv) ≫ EtaleSiteHom.φ (f k).left :=
          (Category.assoc _ _ _).symm
      _ = EtaleSiteHom.φ (f k).left := by rw [(e k).hom_inv_id, Category.id_comp]
  intro k
  apply EtaleSiteHom.ext_α
  · show EtaleSiteHom.φ (ι k).left ≫ hchart.φ = EtaleSiteHom.φ (f k).left
    rw [hφ]
    exact hφcomp k
  · intro T x
    have eqToIso_hom'1 : ∀ {C : Type (u + 2)} [Category.{u + 2, u + 2} C] {X Y : C}
        (h : X = Y), (eqToIso h).hom = eqToHom h := fun h => by cases h; rfl
    have eqToIso_hom'2 : ∀ {C : Type (u + 1)} [Category.{u + 1, u + 1} C] {X Y : C}
        (h : X = Y), (eqToIso h).hom = eqToHom h := fun h => by cases h; rfl
    have eqToIso_hom'3 : ∀ {C : Type (u + 1)} [Category.{u, u + 1} C] {X Y : C}
        (h : X = Y), (eqToIso h).hom = eqToHom h := fun h => by cases h; rfl
    have hptψ : ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x) =
        (e k).hom.hom.app T x ≫ Limits.Sigma.ι A k := by
      have h1 : (EtaleSiteHom.φ (ι k).left).hom ≫ ψ.hom.hom =
          (e k).hom.hom ≫ yoneda.map (Limits.Sigma.ι A k) := by
        have hh := congrArg (fun mm : (W' k).left.V ⟶ AlgSpace.ofScheme.obj (∐ A) =>
              mm.hom) (hcomp k)
        have hh' : (EtaleSiteHom.φ (ι k).left).hom ≫ ψ.hom.hom =
            (e k).hom.hom ≫ (AlgSpace.ofScheme.map (Limits.Sigma.ι A k)).hom := hh
        rwa [AlgSpace.ofScheme_map_hom] at hh'
      have hh := congrArg (fun mm => mm.app T x) h1
      exact hh
    have hptinv : (e k).inv.hom.app T ((e k).hom.hom.app T x) = x := by
      have hh := congrArg (fun mm : (W' k).left.V ⟶ (W' k).left.V =>
            mm.hom.app T x) (e k).hom_inv_id
      exact hh
    have hpt1 : ψ.inv.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k) =
        (EtaleSiteHom.φ (ι k).left).hom.app T x := by
      have hh := congrArg (fun mm => mm.app T ((e k).hom.hom.app T x)) (hpre1 k)
      have hh' : ψ.inv.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k) =
          (EtaleSiteHom.φ (ι k).left).hom.app T
            ((e k).inv.hom.app T ((e k).hom.hom.app T x)) := hh
      rw [hptinv] at hh'
      exact hh'
    have hpt2 : θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k) =
        (EtaleSiteHom.φ (f k).left).hom.app T x := by
      have hh := congrArg (fun mm => mm.app T ((e k).hom.hom.app T x)) (hpre2 k)
      have hh' : θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k) =
          (EtaleSiteHom.φ (f k).left).hom.app T
            ((e k).inv.hom.app T ((e k).hom.hom.app T x)) := hh
      rw [hptinv] at hh'
      exact hh'
    have hptψinv : (ψ.hom ≫ ψ.inv).hom.app T
        ((EtaleSiteHom.φ (ι k).left).hom.app T x) =
        (EtaleSiteHom.φ (ι k).left).hom.app T x := by
      have hh := congrArg (fun mm : V.left.V ⟶ V.left.V => mm.hom.app T
        ((EtaleSiteHom.φ (ι k).left).hom.app T x)) ψ.hom_inv_id
      exact hh
    have hptId : (fun mm : V.left.V ⟶ V.left.V => mm.hom.app T
        ((EtaleSiteHom.φ (ι k).left).hom.app T x)) (𝟙 V.left.V) =
        (EtaleSiteHom.φ (ι k).left).hom.app T x := rfl
    have hpth : hchart.φ.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x) =
        (EtaleSiteHom.φ (f k).left).hom.app T x := by
      rw [hφ]
      have hh := congrArg (fun mm : (W' k).left.V ⟶ Z.left.V =>
            mm.hom.app T x) (hφcomp k)
      exact hh
    have hvcomp : ∀ {η θ ι : (schemeStack (A k)).toSchPseudofunctor ⟶
          X.toSchPseudofunctor} (Γ : η ⟶ θ) (Δ : θ ⟶ ι)
        (pt : ULift (Discrete ((yoneda.obj (A k)).obj T))),
        ((Γ ≫ Δ).as.app ⟨T⟩).toNatTrans.app pt =
          (Γ.as.app ⟨T⟩).toNatTrans.app pt ≫ (Δ.as.app ⟨T⟩).toNatTrans.app pt :=
      fun Γ Δ pt => congrArg (fun θ => θ.toNatTrans.app pt)
        (Pseudofunctor.StrongTrans.Modification.vcomp_app Γ.as Δ.as ⟨T⟩)
    have hleft : ((Pseudofunctor.StrongTrans.whiskerLeft
          (schemeStackMap (Limits.Sigma.ι A k)) m.hom).as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk ((e k).hom.hom.app T x))) =
        (m.hom.as.app ⟨T⟩).toNatTrans.app
          (((schemeStackMap (Limits.Sigma.ι A k)).app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((e k).hom.hom.app T x)))) := rfl
    have hobj : ((schemeStackMap (Limits.Sigma.ι A k)).app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((e k).hom.hom.app T x))) =
        ULift.up (Discrete.mk ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)) := by
      rw [schemeStackMap_def]
      rfl
    have hmp := congrArg (fun Γ => (Γ.as.app ⟨T⟩).toNatTrans.app
        (ULift.up (Discrete.mk ((e k).hom.hom.app T x)))) (hm k)

    have hpt1' : ψ.inv.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k) =
        (EtaleSiteHom.φ (ι k).left).hom.app T
          ((e k).inv.hom.app T ((e k).hom.hom.app T x)) := by
      have hh := congrArg (fun mm => mm.app T ((e k).hom.hom.app T x)) (hpre1 k)
      exact hh
    have hpt2' : θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k) =
        (EtaleSiteHom.φ (f k).left).hom.app T
          ((e k).inv.hom.app T ((e k).hom.hom.app T x)) := by
      have hh := congrArg (fun mm => mm.app T ((e k).hom.hom.app T x)) (hpre2 k)
      exact hh
    have hptcomp : (EtaleSiteHom.φ ((ι k).left ≫ hchart)).hom.app T x =
        (EtaleSiteHom.φ (f k).left).hom.app T x := hpth
    have hcast : ∀ {C : Type (u + 1)} [Category.{u, u + 1} C] {X Y S : C}
        (e : X = Y) (g : S ⟶ X), HEq (g ≫ eqToHom e) g := by
      intro C _ X Y S e g
      subst e
      exact heq_of_eq (by rw [eqToHom_refl _ _, Category.comp_id])
    have eobj : (Z.left.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((EtaleSiteHom.φ (f k).left).hom.app T x))) =
        (Z.left.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            ((EtaleSiteHom.φ ((ι k).left ≫ hchart)).hom.app T x))) :=
      congrArg (fun p => (Z.left.v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk p))) hptcomp.symm
    have stepA : (V.left.v.app ⟨T⟩).toFunctor.map
          (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
            ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
              mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
              ψ.hom_inv_id).symm))) ≫
        (m.hom.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk
            (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ≫
        (Z.left.v.app ⟨T⟩).toFunctor.map
          (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
            (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
              mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm))) =
      (V.left.v.app ⟨T⟩).toFunctor.map
          ((eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
            ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
              mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
              ψ.hom_inv_id).symm))) ≫
            (⟨congrArg (ψ.inv.hom.app T) hptψ⟩ :
              (ULift.up (Discrete.mk
                (ψ.inv.hom.app T
                  (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ⟶
                (ULift.up (Discrete.mk
                  (ψ.inv.hom.app T
                    ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))))) ≫
        (m.hom.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))) ≫
        (Z.left.v.app ⟨T⟩).toFunctor.map
          ((⟨congrArg (θ.hom.app T) hptψ.symm⟩ :
              (ULift.up (Discrete.mk
                (θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ⟶
                (ULift.up (Discrete.mk
                  (θ.hom.app T
                    (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))))) ≫
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
              (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm)))) := by
      have hnat := (m.hom.as.app ⟨T⟩).toNatTrans.naturality
        (⟨hptψ⟩ : (ULift.up (Discrete.mk
            (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ⟶
          (ULift.up (Discrete.mk ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))))
      have hid : (((Pseudofunctor.ofPresheafMap θ.hom).vcomp Z.left.v).app
            ⟨T⟩).toFunctor.map
          (⟨hptψ⟩ : (ULift.up.{u} (Discrete.mk
              (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ⟶
            (ULift.up.{u} (Discrete.mk ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ≫
          (((Pseudofunctor.ofPresheafMap θ.hom).vcomp Z.left.v).app
            ⟨T⟩).toFunctor.map
          (⟨hptψ.symm⟩ : (ULift.up.{u} (Discrete.mk
              ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))) ⟶
            (ULift.up.{u} (Discrete.mk
              (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) = 𝟙 _ :=
        (CategoryTheory.Functor.map_comp _ _ _).symm.trans
          ((congrArg ((((Pseudofunctor.ofPresheafMap θ.hom).vcomp Z.left.v).app
              ⟨T⟩).toFunctor.map)
            (show (⟨hptψ⟩ : (ULift.up.{u} (Discrete.mk
                (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ⟶
              (ULift.up.{u} (Discrete.mk ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ≫
            (⟨hptψ.symm⟩ : (ULift.up.{u} (Discrete.mk
                ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))) ⟶
              (ULift.up.{u} (Discrete.mk
                (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) = 𝟙 _
            from Discrete.hom_eq)).trans (CategoryTheory.Functor.map_id _ _))
      calc (V.left.v.app ⟨T⟩).toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
              ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                ψ.hom_inv_id).symm))) ≫
          (m.hom.as.app ⟨T⟩).toNatTrans.app
            (ULift.up (Discrete.mk
              (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ≫
          (Z.left.v.app ⟨T⟩).toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
              (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm)))
        _ = (V.left.v.app ⟨T⟩).toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                  mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                  ψ.hom_inv_id).symm))) ≫
            (m.hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk
                (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ≫
            (((Pseudofunctor.ofPresheafMap θ.hom).vcomp Z.left.v).app
                ⟨T⟩).toFunctor.map
              (⟨hptψ⟩ : (ULift.up (Discrete.mk
                  (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ⟶
                (ULift.up (Discrete.mk
                  ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ≫
            (((Pseudofunctor.ofPresheafMap θ.hom).vcomp Z.left.v).app
                ⟨T⟩).toFunctor.map
              (⟨hptψ.symm⟩ : (ULift.up (Discrete.mk
                  ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))) ⟶
                (ULift.up (Discrete.mk
                  (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ≫
            (Z.left.v.app ⟨T⟩).toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                  mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm))) := by
          exact (congrArg (fun f => (V.left.v.app ⟨T⟩).toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                  mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                  ψ.hom_inv_id).symm))) ≫
            (m.hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk
                (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ≫ f)
            ((congrArg (· ≫ (Z.left.v.app ⟨T⟩).toFunctor.map
                (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                    mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm)))) hid).trans
              (Category.id_comp _))).symm.trans
            (congrArg (fun f => (V.left.v.app ⟨T⟩).toFunctor.map
                (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                    mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                    ψ.hom_inv_id).symm))) ≫
              (m.hom.as.app ⟨T⟩).toNatTrans.app
                (ULift.up (Discrete.mk
                  (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ≫ f)
              (Category.assoc _ _ _))
        _ = (V.left.v.app ⟨T⟩).toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                  mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                  ψ.hom_inv_id).symm))) ≫
            (((Pseudofunctor.ofPresheafMap ψ.inv.hom).vcomp V.left.v).app
              ⟨T⟩).toFunctor.map
              (⟨hptψ⟩ : (ULift.up (Discrete.mk
                  (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ⟶
                (ULift.up (Discrete.mk
                  ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ≫
            (m.hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))) ≫
            (((Pseudofunctor.ofPresheafMap θ.hom).vcomp Z.left.v).app
              ⟨T⟩).toFunctor.map
              (⟨hptψ.symm⟩ : (ULift.up (Discrete.mk
                  ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))) ⟶
                (ULift.up (Discrete.mk
                  (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ≫
            (Z.left.v.app ⟨T⟩).toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                  mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm))) := by
          exact congrArg (fun f => (V.left.v.app ⟨T⟩).toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                  mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                  ψ.hom_inv_id).symm))) ≫ f)
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫
                  (((Pseudofunctor.ofPresheafMap θ.hom).vcomp Z.left.v).app
                    ⟨T⟩).toFunctor.map
                    (⟨hptψ.symm⟩ : (ULift.up (Discrete.mk
                        ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))) ⟶
                      (ULift.up (Discrete.mk
                        (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ≫
                  (Z.left.v.app ⟨T⟩).toFunctor.map
                    (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                      (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                        mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm))))
                hnat.symm).trans (Category.assoc _ _ _)))
        _ = (V.left.v.app ⟨T⟩).toFunctor.map
              ((eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                  mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                  ψ.hom_inv_id).symm))) ≫
                (⟨congrArg (ψ.inv.hom.app T) hptψ⟩ :
                  (ULift.up (Discrete.mk
                    (ψ.inv.hom.app T
                      (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ⟶
                    (ULift.up (Discrete.mk
                      (ψ.inv.hom.app T
                        ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))))) ≫
            (m.hom.as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))) ≫
            (Z.left.v.app ⟨T⟩).toFunctor.map
              ((⟨congrArg (θ.hom.app T) hptψ.symm⟩ :
                  (ULift.up (Discrete.mk
                    (θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ⟶
                    (ULift.up (Discrete.mk
                      (θ.hom.app T
                        (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))))) ≫
                (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                    mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm)))) := by
          show (V.left.v.app ⟨T⟩).toFunctor.map
                (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                    mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                    ψ.hom_inv_id).symm))) ≫
              (V.left.v.app ⟨T⟩).toFunctor.map
                (⟨congrArg (ψ.inv.hom.app T) hptψ⟩ :
                  (ULift.up (Discrete.mk
                    (ψ.inv.hom.app T
                      (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ⟶
                    (ULift.up (Discrete.mk
                      (ψ.inv.hom.app T
                        ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))))) ≫
              (m.hom.as.app ⟨T⟩).toNatTrans.app
                (ULift.up (Discrete.mk ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))) ≫
              (Z.left.v.app ⟨T⟩).toFunctor.map
                (⟨congrArg (θ.hom.app T) hptψ.symm⟩ :
                  (ULift.up (Discrete.mk
                    (θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ⟶
                    (ULift.up (Discrete.mk
                      (θ.hom.app T
                        (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))))) ≫
              (Z.left.v.app ⟨T⟩).toFunctor.map
                (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                    mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm))) = _
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (fun f => f ≫
                (m.hom.as.app ⟨T⟩).toNatTrans.app
                  (ULift.up (Discrete.mk ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))) ≫
                (Z.left.v.app ⟨T⟩).toFunctor.map
                  (⟨congrArg (θ.hom.app T) hptψ.symm⟩ :
                    (ULift.up (Discrete.mk
                      (θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ⟶
                      (ULift.up (Discrete.mk
                        (θ.hom.app T
                          (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))))) ≫
                (Z.left.v.app ⟨T⟩).toFunctor.map
                  (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                    (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                      mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm))))
              ((CategoryTheory.Functor.map_comp _ _ _).symm :
                (V.left.v.app ⟨T⟩).toFunctor.map
                    (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                      ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                        mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                        ψ.hom_inv_id).symm))) ≫
                  (V.left.v.app ⟨T⟩).toFunctor.map
                    (⟨congrArg (ψ.inv.hom.app T) hptψ⟩ :
                      (ULift.up (Discrete.mk
                        (ψ.inv.hom.app T
                          (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ⟶
                        (ULift.up (Discrete.mk
                          (ψ.inv.hom.app T
                            ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))))) =
                  (V.left.v.app ⟨T⟩).toFunctor.map
                    ((eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                      ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                        mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                        ψ.hom_inv_id).symm))) ≫
                      (⟨congrArg (ψ.inv.hom.app T) hptψ⟩ :
                        (ULift.up (Discrete.mk
                          (ψ.inv.hom.app T
                            (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ⟶
                          (ULift.up (Discrete.mk
                            (ψ.inv.hom.app T
                              ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))))))).trans
            (congrArg (fun f => (V.left.v.app ⟨T⟩).toFunctor.map
                ((eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                    mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                    ψ.hom_inv_id).symm))) ≫
                  (⟨congrArg (ψ.inv.hom.app T) hptψ⟩ :
                    (ULift.up (Discrete.mk
                      (ψ.inv.hom.app T
                        (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ⟶
                      (ULift.up (Discrete.mk
                        (ψ.inv.hom.app T
                          ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))))) ≫
              (m.hom.as.app ⟨T⟩).toNatTrans.app
                (ULift.up (Discrete.mk ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))) ≫ f)
              ((CategoryTheory.Functor.map_comp _ _ _).symm :
                (Z.left.v.app ⟨T⟩).toFunctor.map
                    (⟨congrArg (θ.hom.app T) hptψ.symm⟩ :
                      (ULift.up (Discrete.mk
                        (θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ⟶
                        (ULift.up (Discrete.mk
                          (θ.hom.app T
                            (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))))) ≫
                  (Z.left.v.app ⟨T⟩).toFunctor.map
                    (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                      (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                        mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm))) =
                  (Z.left.v.app ⟨T⟩).toFunctor.map
                    ((⟨congrArg (θ.hom.app T) hptψ.symm⟩ :
                        (ULift.up (Discrete.mk
                          (θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ⟶
                          (ULift.up (Discrete.mk
                            (θ.hom.app T
                              (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))))) ≫
                      (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                        (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                          mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm)))))))
    have e1 : ∀ {S : X.toSchPseudofunctor.obj ⟨T⟩}
        (g : (V.left.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk
              ((EtaleSiteHom.φ (ι k).left).hom.app T
                ((e k).inv.hom.app T ((e k).hom.hom.app T x))))) ⟶ S),
        ((ι k).left.α T x).hom ≫
            (V.left.v.app ⟨T⟩).toFunctor.map
              ((eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                  mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                  ψ.hom_inv_id).symm))) ≫
                (⟨congrArg (ψ.inv.hom.app T) hptψ⟩ :
                  (ULift.up (Discrete.mk
                    (ψ.inv.hom.app T
                      (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ⟶
                    (ULift.up (Discrete.mk
                      (ψ.inv.hom.app T
                        ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))))) ≫
            (V.left.v.app ⟨T⟩).toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpt1')) ≫ g =
          ((W' k).left.v.app ⟨T⟩).toFunctor.map
              (⟨hptinv.symm⟩ :
                (ULift.up (Discrete.mk x)) ⟶
                  (ULift.up (Discrete.mk
                    ((e k).inv.hom.app T ((e k).hom.hom.app T x))))) ≫
            ((ι k).left.α T ((e k).inv.hom.app T ((e k).hom.hom.app T x))).hom ≫ g := by
      intro S g
      have e1bin : (((ι k).left.α T x).hom ≫
              (V.left.v.app ⟨T⟩).toFunctor.map
                ((eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                    mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                    ψ.hom_inv_id).symm))) ≫
                  (⟨congrArg (ψ.inv.hom.app T) hptψ⟩ :
                    (ULift.up (Discrete.mk
                      (ψ.inv.hom.app T
                        (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ⟶
                      (ULift.up (Discrete.mk
                        (ψ.inv.hom.app T
                          ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))))))) ≫
            (V.left.v.app ⟨T⟩).toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpt1')) =
          ((W' k).left.v.app ⟨T⟩).toFunctor.map
              (⟨hptinv.symm⟩ :
                (ULift.up (Discrete.mk x)) ⟶
                  (ULift.up (Discrete.mk
                    ((e k).inv.hom.app T ((e k).hom.hom.app T x))))) ≫
            ((ι k).left.α T ((e k).inv.hom.app T ((e k).hom.hom.app T x))).hom := by
        calc (((ι k).left.α T x).hom ≫
              (V.left.v.app ⟨T⟩).toFunctor.map
                ((eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                    mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                    ψ.hom_inv_id).symm))) ≫
                  (⟨congrArg (ψ.inv.hom.app T) hptψ⟩ :
                    (ULift.up (Discrete.mk
                      (ψ.inv.hom.app T
                        (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ⟶
                      (ULift.up (Discrete.mk
                        (ψ.inv.hom.app T
                          ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k))))))) ≫
            (V.left.v.app ⟨T⟩).toFunctor.map
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpt1'))
        _ = ((ι k).left.α T x).hom ≫
              (V.left.v.app ⟨T⟩).toFunctor.map
                (⟨congrArg ((EtaleSiteHom.φ (ι k).left).hom.app T) hptinv.symm⟩ :
                  (ULift.up (Discrete.mk
                    ((EtaleSiteHom.φ (ι k).left).hom.app T x))) ⟶
                    (ULift.up (Discrete.mk
                      ((EtaleSiteHom.φ (ι k).left).hom.app T
                        ((e k).inv.hom.app T ((e k).hom.hom.app T x)))))) := by
          exact (Category.assoc _ _ _).trans (congrArg (fun f => ((ι k).left.α T x).hom ≫ f)
            ((CategoryTheory.Functor.map_comp _ _ _).symm.trans (congrArg _ Discrete.hom_eq)))
        _ = ((W' k).left.v.app ⟨T⟩).toFunctor.map
              (⟨hptinv.symm⟩ :
                (ULift.up (Discrete.mk x)) ⟶
                  (ULift.up (Discrete.mk
                    ((e k).inv.hom.app T ((e k).hom.hom.app T x))))) ≫
            ((ι k).left.α T ((e k).inv.hom.app T ((e k).hom.hom.app T x))).hom :=
          (αcongr (ι k).left T hptinv.symm).symm
      conv_lhs => rw [← Category.assoc, ← Category.assoc]
      rw [e1bin, Category.assoc]
    have e2 : ∀ {S : X.toSchPseudofunctor.obj ⟨T⟩}
        (g : (Z.left.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk
              (θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ⟶ S),
        ((W' k).left.v.app ⟨T⟩).toFunctor.map
            (⟨hptinv.symm⟩ :
              (ULift.up (Discrete.mk x)) ⟶
                (ULift.up (Discrete.mk
                  ((e k).inv.hom.app T ((e k).hom.hom.app T x))))) ≫
          ((f k).left.α T ((e k).inv.hom.app T ((e k).hom.hom.app T x))).hom ≫
          (Z.left.v.app ⟨T⟩).toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpt2'.symm)) ≫ g =
        ((f k).left.α T x).hom ≫
          (Z.left.v.app ⟨T⟩).toFunctor.map
            (⟨congrArg ((EtaleSiteHom.φ (f k).left).hom.app T) hptinv.symm⟩ :
              (ULift.up (Discrete.mk ((EtaleSiteHom.φ (f k).left).hom.app T x))) ⟶
                (ULift.up (Discrete.mk
                  ((EtaleSiteHom.φ (f k).left).hom.app T
                    ((e k).inv.hom.app T ((e k).hom.hom.app T x)))))) ≫
          (Z.left.v.app ⟨T⟩).toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpt2'.symm)) ≫ g := by
      intro S g
      conv_lhs => rw [← Category.assoc, ← Category.assoc]
      rw [αcongr (f k).left T hptinv.symm]
      simp only [Category.assoc]
    refine HEq.trans ?_ (hcast eobj ((f k).left.α T x).hom)
    apply heq_of_eq
    rw [compα, hα T ((EtaleSiteHom.φ (ι k).left).hom.app T x)]
    simp only [Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id,
      Category.assoc]
    have hinside : (𝟙 _ ≫ eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
          ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
            mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
            ψ.hom_inv_id).symm)) ≫ 𝟙 _) =
        eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
          ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
            mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
            ψ.hom_inv_id).symm)) := by
      simp only [Category.id_comp, Category.comp_id]
      rfl
    refine Eq.trans (b := ((ι k).left.α T x).hom ≫
        (V.left.v.app ⟨T⟩).toFunctor.map
          (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
            ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
              mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
              ψ.hom_inv_id).symm))) ≫
        (m.hom.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk
            (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ≫
        (Z.left.v.app ⟨T⟩).toFunctor.map (𝟙 _) ≫
        (Z.left.v.app ⟨T⟩).toFunctor.map
          (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
            (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
              mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm)))) ?_ ?_
    · exact congrArg (fun f => ((ι k).left.α T x).hom ≫
          (V.left.v.app ⟨T⟩).toFunctor.map f ≫
          (m.hom.as.app ⟨T⟩).toNatTrans.app
            (ULift.up (Discrete.mk
              (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ≫
          (Z.left.v.app ⟨T⟩).toFunctor.map (𝟙 _) ≫
          (Z.left.v.app ⟨T⟩).toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
              (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm)))) hinside
    refine Eq.trans (b := ((ι k).left.α T x).hom ≫
        (V.left.v.app ⟨T⟩).toFunctor.map
          (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
            ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
              mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
              ψ.hom_inv_id).symm))) ≫
        (m.hom.as.app ⟨T⟩).toNatTrans.app
          (ULift.up (Discrete.mk
            (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ≫
        (Z.left.v.app ⟨T⟩).toFunctor.map
          (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
            (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
              mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm)))) ?_ ?_
    · exact congrArg (fun f => ((ι k).left.α T x).hom ≫
          (V.left.v.app ⟨T⟩).toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
              ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
                mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
                ψ.hom_inv_id).symm))) ≫
          (m.hom.as.app ⟨T⟩).toNatTrans.app
            (ULift.up (Discrete.mk
              (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))) ≫ f)
        ((congrArg (· ≫ (Z.left.v.app ⟨T⟩).toFunctor.map
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
              (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm))))
          (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))
    rw [stepA]
    show ((ι k).left.α T x).hom ≫
        (V.left.v.app ⟨T⟩).toFunctor.map
          ((eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
            ((congrArg (fun mm : V.left.V ⟶ V.left.V =>
              mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))
              ψ.hom_inv_id).symm))) ≫
            (⟨congrArg (ψ.inv.hom.app T) hptψ⟩ :
              (ULift.up (Discrete.mk
                (ψ.inv.hom.app T
                  (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x))))) ⟶
                (ULift.up (Discrete.mk
                  (ψ.inv.hom.app T
                    ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))))) ≫
        (m.hom.as.app ⟨T⟩).toNatTrans.app
          (((schemeStackMap (Limits.Sigma.ι A k)).app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((e k).hom.hom.app T x)))) ≫
        (Z.left.v.app ⟨T⟩).toFunctor.map
          ((⟨congrArg (θ.hom.app T) hptψ.symm⟩ :
              (ULift.up (Discrete.mk
                (θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ⟶
                (ULift.up (Discrete.mk
                  (θ.hom.app T
                    (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))))) ≫
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
              (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm)))) =
      ((f k).left.α T x).hom ≫ eqToHom eobj
    rw [hleft] at hmp
    rw [hmp]
    rw [Iso.trans_hom, hvcomp, Iso.trans_hom, Iso.symm_hom, hvcomp]
    have hCD : (((@Bicategory.associator SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (schemeStack (∐ A)).toSchPseudofunctor
        (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor
        (schemeStackMap (Limits.Sigma.ι A k))
        (CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) Z.left.v).symm ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map (Limits.Sigma.ι A k))
          θ.hom).symm Z.left.v ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre2 k))) Z.left.v ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp (e k).inv.hom
          (EtaleSiteHom.φ (f k).left).hom) Z.left.v ≪≫
      @Bicategory.associator SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor
        (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor
        (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom)
        (CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (f k).left).hom)
        Z.left.v ≪≫
      @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor
        X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) _ _
        (EtaleSiteHom.iso (f k).left).symm).inv.as.app
        ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk ((e k).hom.hom.app T x))) = ((@Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map (Limits.Sigma.ι A k))
          θ.hom).symm Z.left.v ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap (hpre2 k))) Z.left.v ≪≫
      @Bicategory.whiskerRightIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace Z.left.V).toSchPseudofunctor
        X.toSchPseudofunctor _ _
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp (e k).inv.hom
          (EtaleSiteHom.φ (f k).left).hom) Z.left.v ≪≫
      @Bicategory.associator SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor
        (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor
        (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom)
        (CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ (f k).left).hom)
        Z.left.v ≪≫
      @Bicategory.whiskerLeftIso SchPseudofunctor.{u} _
        (schemeStack (A k)).toSchPseudofunctor (ofAlgSpace (W' k).left.V).toSchPseudofunctor
        X.toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) _ _
        (EtaleSiteHom.iso (f k).left).symm).inv.as.app
        ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk ((e k).hom.hom.app T x))) ≫ (((@Bicategory.associator SchPseudofunctor.{u} _
      (schemeStack (A k)).toSchPseudofunctor (schemeStack (∐ A)).toSchPseudofunctor
      (ofAlgSpace Z.left.V).toSchPseudofunctor X.toSchPseudofunctor
      (schemeStackMap (Limits.Sigma.ι A k))
      (CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) Z.left.v).hom.as.app
      ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk ((e k).hom.hom.app T x)))) :=
      (congrArg (fun Γ : Pseudofunctor.StrongTrans.Hom (Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap (e k).inv.hom) (W' k).left.v) (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A k)) (Pseudofunctor.StrongTrans.vcomp (CategoryTheory.Pseudofunctor.ofPresheafMap θ.hom) Z.left.v)) => (Γ.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk ((e k).hom.hom.app T x)))) (Iso.trans_inv _ _)).trans
        (hvcomp _ _ _)
    refine Eq.trans (congrArg₂ (· ≫ ·) (Eq.refl _) (congrArg₂ (· ≫ ·) (Eq.refl _)
      (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·) (congrArg₂ (· ≫ ·)
        (leg_hA X U K W' A e V ι ψ Z f θ hpre1 hpre2 k T ((e k).hom.hom.app T x))
        (leg_hB X U K W' A e V ι ψ Z f θ hpre1 hpre2 k T ((e k).hom.hom.app T x)))
        (leg_hC X U K W' A e V ι ψ Z f θ hpre1 hpre2 k T ((e k).hom.hom.app T x) hpt2'))
        (Eq.refl _)))) ?_
    exact ((congrArg₂ (· ≫ ·) (Eq.refl _) (congrArg₂ (· ≫ ·) (Eq.refl _) (Category.assoc _ _ _))).trans ((congrArg₂ (· ≫ ·) (Eq.refl _) (congrArg₂ (· ≫ ·) (Eq.refl _) (Category.assoc _ _ _))).trans ((congrArg₂ (· ≫ ·) (Eq.refl _) (congrArg₂ (· ≫ ·) (Eq.refl _) (Category.id_comp _))).trans ((congrArg₂ (· ≫ ·) (Eq.refl _) (congrArg₂ (· ≫ ·) (Eq.refl _) (Category.assoc _ _ _))).trans ((congrArg₂ (· ≫ ·) (Eq.refl _) (congrArg₂ (· ≫ ·) (Eq.refl _) (congrArg₂ (· ≫ ·) (Eq.refl _) (congrArg₂ (· ≫ ·) (Eq.refl _) (Category.assoc _ _ _))))).trans ((e1 _).trans ((congrArg₂ (· ≫ ·) (Eq.refl _) (Iso.hom_inv_id_assoc _ _)).trans ((e2 _).trans (congrArg₂ (· ≫ ·) (Eq.refl _) (((congrArg₂ (· ≫ ·) (Eq.refl _) (CategoryTheory.Functor.map_comp _ _ _).symm).trans (CategoryTheory.Functor.map_comp _ _ _).symm).trans ((congrArg ((Z.left.v.app ⟨T⟩).toFunctor.map) (show ((⟨congrArg ((EtaleSiteHom.φ (f k).left).hom.app T) hptinv.symm⟩ :
              (ULift.up (Discrete.mk ((EtaleSiteHom.φ (f k).left).hom.app T x))) ⟶
                (ULift.up (Discrete.mk
                  ((EtaleSiteHom.φ (f k).left).hom.app T
                    ((e k).inv.hom.app T ((e k).hom.hom.app T x)))))) ≫
            (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpt2'.symm)) ≫
            ((⟨congrArg (θ.hom.app T) hptψ.symm⟩ :
                (ULift.up (Discrete.mk
                  (θ.hom.app T ((e k).hom.hom.app T x ≫ Limits.Sigma.ι A k)))) ⟶
                  (ULift.up (Discrete.mk
                    (θ.hom.app T
                      (ψ.hom.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)))))) ≫
              (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                (congrArg (fun mm : V.left.V ⟶ Z.left.V =>
                  mm.hom.app T ((EtaleSiteHom.φ (ι k).left).hom.app T x)) hφ.symm))))) =
          eqToHom (congrArg (fun z => ULift.up (Discrete.mk z)) hpth.symm) from Discrete.hom_eq)).trans (CategoryTheory.eqToHom_map _ _))))))))))))

end HodgeAtoms.Stack
