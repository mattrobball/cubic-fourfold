module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.postcomp_space_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.postcomp_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.postcomp_pullback_fiber_groupoid
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_diagonal.postcomp_pullback_class_iso_space
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.space_rep_from_iso_classes
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- The base change of `f` to a scheme over its target can be represented using the
representations of the base changes of `g` and `f ≫ g` to the composite scheme map. -/
@[blueprint "space_rep_of_postcomp"]
theorem spaceRep_of_postcomp {F G H : SchPseudofunctor.{u}}
    (f : F.StrongTrans G) (g : G.StrongTrans H) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (S : SpaceRep g (t.vcomp g)) (R : SpaceRep (f.vcomp g) (t.vcomp g)) :
    Nonempty (SpaceRep f t) := by
  classical
  obtain ⟨q, hq⟩ := exists_spaceRep_postcomp_map f g t S R
  have hfiber := postcomp_pullback_fiber_equiv f g t S R q hq
  let cT : CategoricalPullback (g.app ⟨op T⟩).toFunctor
      ((t.vcomp g).app ⟨op T⟩).toFunctor :=
    ⟨(t.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩),
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩), Iso.refl _⟩
  let k : yoneda.obj T ⟶ S.space := (CategoryTheory.yonedaEquiv).symm (S.pointOf cT)
  have hk : ∀ (b : Scheme.{u}ᵒᵖ) (y : (yoneda.obj T).obj b),
      k.app b y = S.pointOf
        (⟨(t.app ⟨b⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨y⟩⟩),
          (show ULift.{u + 1} (Discrete (b.unop ⟶ T)) from ⟨⟨y⟩⟩),
          Iso.refl _⟩) := by
    intro b y
    change S.space.map (Quiver.Hom.op y) (S.pointOf cT) = _
    rw [← S.pointOf_restrict (Quiver.Hom.op y) cT]
    apply (S.pointOf_eq_iff).2
    let v : op T ⟶ b := Quiver.Hom.op y
    let xT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ :=
      show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩
    have hcompNatHom :
        ((t.vcomp g).naturality v.toLoc).hom.toNatTrans.app xT =
          (g.app ⟨b⟩).toFunctor.map ((t.naturality v.toLoc).hom.toNatTrans.app xT) ≫
            (g.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj xT) := by
      change 𝟙 _ ≫ (g.app ⟨b⟩).toFunctor.map ((t.naturality v.toLoc).hom.toNatTrans.app xT) ≫
          𝟙 _ ≫ (g.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj xT) ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
    have hcompNatInv :
        ((t.vcomp g).naturality v.toLoc).inv.toNatTrans.app xT =
          (g.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj xT) ≫
            (g.app ⟨b⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app xT) := by
      have hi : IsIso (((t.vcomp g).naturality v.toLoc).hom.toNatTrans.app xT) :=
        ⟨((t.vcomp g).naturality v.toLoc).inv.toNatTrans.app xT,
          Cat.Hom.hom_inv_id_toNatTrans_app _ _, Cat.Hom.inv_hom_id_toNatTrans_app _ _⟩
      apply (cancel_mono (((t.vcomp g).naturality v.toLoc).hom.toNatTrans.app xT)).1
      have h1 := Cat.Hom.inv_hom_id_toNatTrans_app ((t.vcomp g).naturality v.toLoc) xT
      have h2 := Cat.Hom.inv_hom_id_toNatTrans_app (g.naturality v.toLoc)
        ((t.app ⟨op T⟩).toFunctor.obj xT)
      have h3 : (g.naturality v.toLoc).inv.toNatTrans.app
            ((t.app ⟨op T⟩).toFunctor.obj xT) ≫
          (g.naturality v.toLoc).hom.toNatTrans.app
            ((t.app ⟨op T⟩).toFunctor.obj xT) =
        ((g.naturality v.toLoc).inv.toNatTrans.app
            ((t.app ⟨op T⟩).toFunctor.obj xT) ≫
          (g.app ⟨b⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app xT)) ≫
          ((t.vcomp g).naturality v.toLoc).hom.toNatTrans.app xT := by
        rw [hcompNatHom]
        erw [Category.assoc, ← Category.assoc ((g.app ⟨b⟩).toFunctor.map _),
          ← CategoryTheory.Functor.map_comp,
          Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality v.toLoc) xT,
          CategoryTheory.Functor.map_id, Category.id_comp]
        rfl
      exact h1.trans (h2.symm.trans h3)
    refine ⟨CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (t.naturality v.toLoc)).app xT).symm (Iso.refl _) ?_⟩
    have hs : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g (t.vcomp g) v).obj cT).iso.hom = _ :=
      twoFibreProduct_map_obj_iso_hom.{u, u + 1} g (t.vcomp g) v cT
    rw [hs, hcompNatInv]
    change (g.app ⟨b⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app xT) ≫
        𝟙 _ =
      ((g.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj xT) ≫
        (H.map v.toLoc).toFunctor.map (𝟙 _) ≫
        (g.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨op T⟩).toFunctor.obj xT) ≫
        (g.app ⟨b⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app xT)) ≫
        ((t.vcomp g).app ⟨b⟩).toFunctor.map (𝟙 _)
    have hgi : (g.naturality v.toLoc).hom.toNatTrans.app
          ((t.app ⟨op T⟩).toFunctor.obj xT) ≫
        (g.naturality v.toLoc).inv.toNatTrans.app
          ((t.app ⟨op T⟩).toFunctor.obj xT) = 𝟙 _ :=
      Cat.Hom.hom_inv_id_toNatTrans_app (g.naturality v.toLoc)
        ((t.app ⟨op T⟩).toFunctor.obj xT)
    simp [Category.assoc, hgi]
    exact (Category.comp_id
      ((g.app ⟨b⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app xT))).symm
  let P : SchemePresheaf.{u} := pullback q k
  have hP : IsAlgebraicSpace P :=
    isAlgebraicSpace_pullback q k R.isAlgebraicSpace
      (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj T) S.isAlgebraicSpace
  let D : Scheme.{u}ᵒᵖ → Type (u + 1) := fun b =>
    CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let M : ∀ {b b' : Scheme.{u}ᵒᵖ}, (b ⟶ b') → D b ⥤ D b' :=
    fun v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v
  let mId : ∀ b : Scheme.{u}ᵒᵖ, M (𝟙 b) ≅ 𝟭 (D b) :=
    fun b => twoFibreProductMapId.{u, u + 1} f t b
  let mComp : ∀ {b₀ b₁ b₂ : Scheme.{u}ᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂),
      M (v ≫ w) ≅ M v ⋙ M w :=
    fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl
  have hsmall : ∀ b : Scheme.{u}ᵒᵖ,
      Small.{u} (Quotient (isIsomorphicSetoid (D b))) := by
    intro b
    obtain ⟨e⟩ := hfiber b
    exact small_of_surjective e.surjective
  letI : ∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid (D b))) := hsmall
  have hUpper (b : Scheme.{u}ᵒᵖ) :
      IsGroupoid (CategoricalPullback
        (((f.vcomp g).app ⟨b⟩).toFunctor)
        (((t.vcomp g).app ⟨b⟩).toFunctor)) ∧
      (∀ c d : CategoricalPullback
        (((f.vcomp g).app ⟨b⟩).toFunctor)
        (((t.vcomp g).app ⟨b⟩).toFunctor), Subsingleton (c ⟶ d)) := by
    haveI : IsGroupoid ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) :=
      HodgeAtoms.Stack.isGroupoid (F := R.space) b.unop
    letI : (R.equiv b).IsEquivalence := R.isEquivalence b
    exact ⟨isGroupoid_of_reflects_iso ((R.equiv b).inv), R.subsingleton_hom b⟩
  have hgroupsAt (b : Scheme.{u}ᵒᵖ) :=
    postcomp_pullback_fiber_groupoid
      ((f.app ⟨b⟩).toFunctor) ((g.app ⟨b⟩).toFunctor) ((t.app ⟨b⟩).toFunctor)
      (hUpper b).1 (hUpper b).2
  have hgroups :=
    (show (∀ b : Scheme.{u}ᵒᵖ,
        IsGroupoid (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) ∧
      (∀ b : Scheme.{u}ᵒᵖ, ∀ c d :
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor,
        Subsingleton (c ⟶ d)) from
      ⟨fun b => (hgroupsAt b).1, fun b c d => (hgroupsAt b).2 c d⟩)
  obtain ⟨e⟩ := postcomp_pullback_class_iso_space f g t S R q hq
  have hclasses : IsAlgebraicSpace (isoClassPresheaf D M mId mComp) :=
    TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_iso e.symm hP
  exact spaceRep_from_isoClasses f t hclasses hgroups.1 hgroups.2

end HodgeAtoms.Stack
