module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The pullback square of representing spaces over a base change
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.instBicategory

/-- Let `z : Z ⟶ S` be a morphism of scheme stacks, `v : S₁ ⟶ S` and `t : A ⟶ Z` with
`v ∘ a = z ∘ t` for a morphism `a : A ⟶ S₁`. A representing space of the base change of
`f : X ⟶ S` along `z`, over `t`, is the pullback along `a` of a representing space of `f` over `v`,
compatibly with the projections to `X`. -/
theorem exists_isPullback_spaceRep_snd
    {X : StackInGroupoids.{u}} {S0 Z0 S1 A : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S0))
    (z : StackInGroupoids.Hom (schemeStack Z0) (schemeStack S0))
    (v : StackInGroupoids.Hom (schemeStack S1) (schemeStack S0))
    (t : StackInGroupoids.Hom (schemeStack A) (schemeStack Z0))
    (a : A ⟶ S1)
    (heq : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor) (G := (schemeStack S0).toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.schemeStackMap a) v)
      (Pseudofunctor.StrongTrans.vcomp t z))
    (R : SpaceRep f v)
    (R' : SpaceRep (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f z) t) :
    ∃ g : R'.space ⟶ R.space, IsPullback g R'.toBase R.toBase (yoneda.map a) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space)
          (G := X.toSchPseudofunctor))
        ((HodgeAtoms.Stack.ofPresheafHom g).vcomp
          (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v)))
        ((R'.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f z) t)).vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f z))) := by
  let p := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f z
  let q := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f z
  let r := R'.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t
  let tb := CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} R'.toBase
  let hq : r ≫ q ≅ tb ≫ t :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso R'.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} q t) ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso R'.bicategoricalEquivalenceToBase t
  let cell : (r ≫ p) ≫ f ≅ (tb ≫ HodgeAtoms.schemeStackMap a) ≫ v :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso r (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f z) ≪≫
      (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso hq z ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) tb heq.symm ≪≫ (α_ _ _ _).symm
  let Ψ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f v (r ≫ p)
    (tb ≫ HodgeAtoms.schemeStackMap a) cell
  let g : R'.space ⟶ R.space := homOfStrongTrans (X := R'.space) (Y := R.space)
    (Ψ ≫ R.bicategoricalEquivalence.inv)
  have hgmap : CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} g =
      Ψ ≫ R.bicategoricalEquivalence.inv :=
    rcspbOfPresheafMapHomOfStrongTrans (A := ⟨R'.space, R'.isAlgebraicSpace⟩)
      (B := ⟨R.space, R.isAlgebraicSpace⟩) _
  let Φ : ∀ (b : Scheme.{u}ᵒᵖ), R'.space.obj b →
      CategoricalPullback (f.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor := fun b y =>
    (Ψ.app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (R'.space.obj b)) from ⟨⟨y⟩⟩)
  have hpt : ∀ (b : Scheme.{u}ᵒᵖ) (y : R'.space.obj b), g.app b y = R.pointOf (Φ b y) :=
    fun _ _ => rfl
  have hg : ∀ (b : Scheme.{u}ᵒᵖ) (y : R'.space.obj b),
      Nonempty (R.objOf (g.app b y) ≅ Φ b y) := fun b y => by
    rw [hpt]
    exact R.objOf_pointOf_iso (Φ b y)
  have hΦfst : ∀ (b : Scheme.{u}ᵒᵖ) (y : R'.space.obj b), (Φ b y).fst = (R'.objOf y).fst.fst :=
    fun _ _ => rfl
  have hΦsnd : ∀ (b : Scheme.{u}ᵒᵖ) (y : R'.space.obj b),
      (Φ b y).snd = (⟨⟨R'.toBase.app b y ≫ a⟩⟩ :
        (schemeStack S1).toSchPseudofunctor.obj ⟨b⟩) := fun _ _ => rfl
  have hbase : ∀ (b : Scheme.{u}ᵒᵖ) (y : R'.space.obj b),
      R.toBase.app b (g.app b y) = R'.toBase.app b y ≫ a := fun b y => by
    obtain ⟨i⟩ := hg b y
    have h := (eq_of_hom_schemeFibre (T := S1) i.hom.snd).trans (hΦsnd b y)
    rw [R.toBase_app, h]
    rfl
  have hS : ∀ (b : Scheme.{u}ᵒᵖ) (x x' : (schemeStack S0).toSchPseudofunctor.obj ⟨b⟩)
      (m m' : x ⟶ x'), m = m' := fun _ _ _ _ _ => Discrete.hom_eq
  have hZ : ∀ (b : Scheme.{u}ᵒᵖ) (x x' : (schemeStack Z0).toSchPseudofunctor.obj ⟨b⟩)
      (m m' : x ⟶ x'), m = m' := fun _ _ _ _ _ => Discrete.hom_eq
  refine ⟨g, ?_, ⟨?_⟩⟩
  swap
  · exact Bicategory.whiskerRightIso (eqToIso hgmap) (R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso Ψ ((α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso R.bicategoricalEquivalence.counit
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) ≪≫ λ_ _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f v _ _ cell
  refine IsPullback.of_forall_isPullback_app fun b => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext y
    exact hbase b y
  · rintro y y' ⟨h₁, h₂⟩
    obtain ⟨j⟩ := (R.pointOf_eq_iff).1 ((hpt b y).symm.trans (h₁.trans (hpt b y')))
    have hsnd : (R'.objOf y).snd = (R'.objOf y').snd := by
      change (⟨⟨(R'.objOf y).snd.down.as⟩⟩ : (schemeStack A).toSchPseudofunctor.obj ⟨b⟩) =
        ⟨⟨(R'.objOf y').snd.down.as⟩⟩
      have h₃ : (R'.objOf y).snd.down.as = (R'.objOf y').snd.down.as :=
        (R'.toBase_app b y).symm.trans (h₂.trans (R'.toBase_app b y'))
      rw [h₃]
    have jfst : (R'.objOf y).fst.fst ≅ (R'.objOf y').fst.fst :=
      (CategoricalPullback.π₁ (f.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor).mapIso j
    have k : (R'.objOf y).fst ≅ (R'.objOf y').fst :=
      CategoricalPullback.mkIso jfst
        ((R'.objOf y).iso ≪≫ (t.app ⟨b⟩).toFunctor.mapIso (eqToIso hsnd) ≪≫
          (R'.objOf y').iso.symm) (hS b _ _ _ _)
    have l : R'.objOf y ≅ R'.objOf y' :=
      CategoricalPullback.mkIso k (eqToIso hsnd) (hZ b _ _ _ _)
    have := R'.isEquivalence b
    let l' := (R'.equiv b).preimageIso
      (X := (show ULift.{u + 1} (Discrete (R'.space.obj b)) from ⟨⟨y⟩⟩))
      (Y := (show ULift.{u + 1} (Discrete (R'.space.obj b)) from ⟨⟨y'⟩⟩)) l
    exact Discrete.eq_of_hom l'.hom
  · intro w α hw
    change R.toBase.app b w = α ≫ a at hw
    let β : (schemeStack A).toSchPseudofunctor.obj ⟨b⟩ := ⟨⟨α⟩⟩
    have hsnd : (R.objOf w).snd =
        ((HodgeAtoms.schemeStackMap a).app ⟨b⟩).toFunctor.obj β := by
      change (⟨⟨(R.objOf w).snd.down.as⟩⟩ : (schemeStack S1).toSchPseudofunctor.obj ⟨b⟩) =
        ⟨⟨α ≫ a⟩⟩
      have h₃ : (R.objOf w).snd.down.as = α ≫ a := (R.toBase_app b w).symm.trans hw
      rw [h₃]
    let e : (z.app ⟨b⟩).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj β) ≅
        (v.app ⟨b⟩).toFunctor.obj (((HodgeAtoms.schemeStackMap a).app ⟨b⟩).toFunctor.obj β) :=
      eqToIso (eq_of_hom_schemeFibre (T := S0)
        ((heq.inv.as.app ⟨b⟩).toNatTrans.app β))
    let pz : CategoricalPullback (f.app ⟨b⟩).toFunctor (z.app ⟨b⟩).toFunctor :=
      { fst := (R.objOf w).fst
        snd := (t.app ⟨b⟩).toFunctor.obj β
        iso := (R.objOf w).iso ≪≫ (v.app ⟨b⟩).toFunctor.mapIso (eqToIso hsnd) ≪≫ e.symm }
    let c : CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      { fst := pz, snd := β, iso := Iso.refl _ }
    obtain ⟨i⟩ := R'.objOf_pointOf_iso c
    have hα : (R'.objOf (R'.pointOf c)).snd = β :=
      eq_of_hom_schemeFibre (T := A) i.hom.snd
    have hb : R'.toBase.app b (R'.pointOf c) = α := by
      rw [R'.toBase_app, hα]
      rfl
    refine ⟨R'.pointOf c, ?_, hb⟩
    change g.app b (R'.pointOf c) = w
    have i₁ : (R'.objOf (R'.pointOf c)).fst.fst ≅ (R.objOf w).fst :=
      (CategoricalPullback.π₁ (f.app ⟨b⟩).toFunctor (z.app ⟨b⟩).toFunctor).mapIso
        ((CategoricalPullback.π₁ (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).mapIso i)
    have i₂ : (Φ b (R'.pointOf c)).snd ≅ (R.objOf w).snd := eqToIso (by
      rw [hΦsnd, hb, hsnd]
      rfl)
    have i₃ : Φ b (R'.pointOf c) ≅ R.objOf w :=
      CategoricalPullback.mkIso i₁ i₂ (hS b _ _ _ _)
    exact ((hpt b _).trans ((R.pointOf_eq_iff).2 ⟨i₃⟩)).trans (R.pointOf_objOf w)

end HodgeAtoms.Stack
