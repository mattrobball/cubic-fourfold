module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Two isomorphisms between the same two objects of an algebraic stack over a scheme `D` of the
big site `B` have a locus of agreement: a monomorphism `E ⟶ D` with `E` in `B`, through which a
morphism `t : M ⟶ D` factors exactly when the pullbacks of the two isomorphisms along `t` are equal. -/
@[blueprint "atlas_ident_agree_locus"]
theorem atlasIdent_agreeLocus
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {Sbase : Scheme.{u}} (𝒳 : StackOver Sbase) (h𝒳 : IsAlgebraicStack 𝒳.X)
    {D : Scheme.{u}} (hD : B.Contains D)
    {a b : 𝒳.X.toSchPseudofunctor.obj ⟨op D⟩} (e₁ e₂ : a ≅ b) :
    ∃ (E : Scheme.{u}) (ι : E ⟶ D), B.Contains E ∧ Mono ι ∧
      ∀ (M : Scheme.{u}) (t : M ⟶ D),
        (∃ r : M ⟶ E, r ≫ ι = t) ↔
          (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₁.hom =
            (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₂.hom := by
  set α : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
        (TauCeti.AlgebraicGeometry.StackInGroupoids.ofScheme D) 𝒳.X :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv D 𝒳.X).inverse.obj a
    with hαdef
  set β : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
        (TauCeti.AlgebraicGeometry.StackInGroupoids.ofScheme D) 𝒳.X :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv D 𝒳.X).inverse.obj b
    with hβdef
  have τa : (α.app ⟨op D⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) ≅ a :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv D 𝒳.X).counitIso.app a
  have τb : (β.app ⟨op D⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) ≅ b :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv D 𝒳.X).counitIso.app b
  obtain ⟨-, -, hrep⟩ := h𝒳.diagonal D α
  obtain ⟨R, -⟩ := hrep D β
  set e₁' : (α.app ⟨op D⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) ≅
      (β.app ⟨op D⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) :=
    τa ≪≫ e₁ ≪≫ τb.symm with he₁'def
  set e₂' : (α.app ⟨op D⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) ≅
      (β.app ⟨op D⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) :=
    τa ≪≫ e₂ ≪≫ τb.symm with he₂'def
  have he₁'hom : e₁'.hom = τa.hom ≫ e₁.hom ≫ τb.inv := by
    rw [he₁'def]; simp [Iso.trans_hom]
  have he₂'hom : e₂'.hom = τa.hom ≫ e₂.hom ≫ τb.inv := by
    rw [he₂'def]; simp [Iso.trans_hom]
  set c₁ : CategoricalPullback (α.app ⟨op D⟩).toFunctor (β.app ⟨op D⟩).toFunctor :=
    ⟨show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩,
     show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩, e₁'⟩ with hc₁def
  set c₂ : CategoricalPullback (α.app ⟨op D⟩).toFunctor (β.app ⟨op D⟩).toFunctor :=
    ⟨show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩,
     show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩, e₂'⟩ with hc₂def
  set σ₁ : R.space.obj (op D) := R.pointOf c₁ with hσ₁def
  set σ₂ : R.space.obj (op D) := R.pointOf c₂ with hσ₂def
  have key : ∀ {M : Scheme.{u}} (t : M ⟶ D),
      R.space.map t.op σ₁ = R.space.map t.op σ₂ ↔
        (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₁.hom =
          (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₂.hom := by
    intro M t
    have hres1 : R.space.map t.op σ₁ =
        R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₁) :=
      (R.pointOf_restrict t.op c₁).symm
    have hres2 : R.space.map t.op σ₂ =
        R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₂) :=
      (R.pointOf_restrict t.op c₂).symm
    haveI : IsIso ((𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map τa.hom) :=
      inferInstance
    haveI : IsIso ((𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map τb.inv) :=
      inferInstance
    rw [hres1, hres2]
    constructor
    · intro hp
      haveI := R.isEquivalence (op M)
      obtain ⟨w⟩ : Nonempty (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₁) ≅
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₂)) :=
        ⟨(R.equiv (op M)).inv.preimageIso ⟨homOfEq R.space hp,
          homOfEq R.space hp.symm, Discrete.hom_eq, Discrete.hom_eq⟩⟩
      have hw := w.hom.w
      have hfst : w.hom.fst = 𝟙 _ :=
        @Subsingleton.elim _ (inferInstanceAs (Subsingleton
          ((show ULift.{u + 1} (Discrete (M ⟶ D)) from ⟨⟨t ≫ 𝟙 D⟩⟩) ⟶
           (show ULift.{u + 1} (Discrete (M ⟶ D)) from ⟨⟨t ≫ 𝟙 D⟩⟩)))) _ _
      have hsnd : w.hom.snd = 𝟙 _ :=
        @Subsingleton.elim _ (inferInstanceAs (Subsingleton
          ((show ULift.{u + 1} (Discrete (M ⟶ D)) from ⟨⟨t ≫ 𝟙 D⟩⟩) ⟶
           (show ULift.{u + 1} (Discrete (M ⟶ D)) from ⟨⟨t ≫ 𝟙 D⟩⟩)))) _ _
      rw [hfst, hsnd] at hw
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id] at hw
      have hw' : (α.naturality t.op.toLoc).hom.toNatTrans.app
            (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) ≫
            (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₂'.hom ≫
            (β.naturality t.op.toLoc).inv.toNatTrans.app
            (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) =
          (α.naturality t.op.toLoc).hom.toNatTrans.app
            (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) ≫
            (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₁'.hom ≫
            (β.naturality t.op.toLoc).inv.toNatTrans.app
            (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) := hw
      have hw2 : (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₂'.hom =
          (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₁'.hom :=
        (cancel_mono _).mp ((cancel_epi _).mp hw')
      rw [he₁'hom, he₂'hom, Functor.map_comp, Functor.map_comp, Functor.map_comp,
        Functor.map_comp] at hw2
      apply (cancel_epi
        ((𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map τa.hom)).mp
      apply (cancel_mono
        ((𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map τb.inv)).mp
      simpa [Category.assoc] using hw2.symm
    · intro h
      have h2 : (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₁'.hom =
          (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₂'.hom := by
        rw [he₁'hom, he₂'hom, Functor.map_comp, Functor.map_comp, Functor.map_comp,
          Functor.map_comp, h]
      haveI := R.isEquivalence (op M)
      refine hom_eq R.space (T := M) ((R.equiv (op M)).inv.map
        (Iso.mk
          (⟨𝟙 _, 𝟙 _, ?_⟩ :
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₁) ⟶
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₂))
          (⟨𝟙 _, 𝟙 _, ?_⟩ :
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₂) ⟶
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₁)) ?_ ?_).hom)
      · change (α.app ⟨op M⟩).toFunctor.map
              (𝟙 (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₂).fst)) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₂).iso.hom =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₁).iso.hom ≫
              (β.app ⟨op M⟩).toFunctor.map
                (𝟙 (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₂).snd))
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        change (α.naturality t.op.toLoc).hom.toNatTrans.app
              (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) ≫
              (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₂'.hom ≫
              (β.naturality t.op.toLoc).inv.toNatTrans.app
              (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) =
            (α.naturality t.op.toLoc).hom.toNatTrans.app
              (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) ≫
              (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₁'.hom ≫
              (β.naturality t.op.toLoc).inv.toNatTrans.app
              (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩)
        rw [h2]
      · change (α.app ⟨op M⟩).toFunctor.map
              (𝟙 (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₁).fst)) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₁).iso.hom =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₂).iso.hom ≫
              (β.app ⟨op M⟩).toFunctor.map
                (𝟙 (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} α β t.op).obj c₁).snd))
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        change (α.naturality t.op.toLoc).hom.toNatTrans.app
              (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) ≫
              (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₁'.hom ≫
              (β.naturality t.op.toLoc).inv.toNatTrans.app
              (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) =
            (α.naturality t.op.toLoc).hom.toNatTrans.app
              (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩) ≫
              (𝒳.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map e₂'.hom ≫
              (β.naturality t.op.toLoc).inv.toNatTrans.app
              (show ULift.{u + 1} (Discrete (D ⟶ D)) from ⟨⟨𝟙 D⟩⟩)
        rw [h2]
      · apply CategoryTheory.Limits.CategoricalPullback.Hom.ext <;> exact Category.id_comp _
      · apply CategoryTheory.Limits.CategoricalPullback.Hom.ext <;> exact Category.id_comp _
  set s₁ : yoneda.obj D ⟶ R.space := CategoryTheory.yonedaEquiv.symm σ₁ with hs₁def
  set s₂ : yoneda.obj D ⟶ R.space := CategoryTheory.yonedaEquiv.symm σ₂ with hs₂def
  set hdiag : CategoryTheory.Functor.relativelyRepresentable yoneda
      (Limits.diag R.space) :=
    representableDiagonal_iff_diag.mp R.isAlgebraicSpace.representableDiagonal
    with hhdiagdef
  set pair : yoneda.obj D ⟶ R.space ⨯ R.space := Limits.prod.lift s₁ s₂ with hpairdef
  set E : Scheme.{u} := hdiag.pullback pair with hEdef
  set ι : E ⟶ D := hdiag.snd pair with hιdef
  haveI : Mono ι :=
    R.isAlgebraicSpace.representableDiagonal.monomorphisms_diag.property_snd pair
  have hPB := hdiag.isPullback pair
  have hι1 : yoneda.map ι ≫ s₁ = hdiag.fst pair := by
    have hw := congrArg (· ≫ Limits.prod.fst) hPB.w
    simpa [hpairdef] using hw.symm
  have hι2 : yoneda.map ι ≫ s₂ = hdiag.fst pair := by
    have hw := congrArg (· ≫ Limits.prod.snd) hPB.w
    simpa [hpairdef] using hw.symm
  refine ⟨E, ι, B.contains_of_mono ι hD, inferInstance, ?_⟩
  intro M t
  have hagree : (∃ r : M ⟶ E, r ≫ ι = t) ↔ yoneda.map t ≫ s₁ = yoneda.map t ≫ s₂ := by
    constructor
    · rintro ⟨r, hr⟩
      have h1 : yoneda.map t ≫ s₁ = yoneda.map r ≫ hdiag.fst pair := by
        rw [← hr, Functor.map_comp, Category.assoc, hι1]
      have h2 : yoneda.map t ≫ s₂ = yoneda.map r ≫ hdiag.fst pair := by
        rw [← hr, Functor.map_comp, Category.assoc, hι2]
      rw [h1, h2]
    · intro h
      have hw : (yoneda.map t ≫ s₁) ≫ Limits.diag R.space = yoneda.map t ≫ pair := by
        apply Limits.prod.hom_ext <;> simp [hpairdef, Category.assoc, h]
      set lift := hPB.lift (yoneda.map t ≫ s₁) (yoneda.map t) hw with hliftdef
      have hliftsnd : lift ≫ yoneda.map ι = yoneda.map t := hPB.lift_snd _ _ _
      refine ⟨CategoryTheory.yonedaEquiv lift, ?_⟩
      have hmaplift : yoneda.map (CategoryTheory.yonedaEquiv lift) = lift := by
        apply CategoryTheory.yonedaEquiv.injective
        simp only [CategoryTheory.yonedaEquiv_yoneda_map]
      have h2 : yoneda.map (CategoryTheory.yonedaEquiv lift ≫ ι) = yoneda.map t := by
        rw [Functor.map_comp, hmaplift]; exact hliftsnd
      have h3 := congrArg CategoryTheory.yonedaEquiv h2
      simpa only [CategoryTheory.yonedaEquiv_yoneda_map] using h3
  rw [hagree]
  constructor
  · intro h
    apply (key t).mp
    have h2 := congrArg (fun φ : yoneda.obj M ⟶ R.space =>
      φ.app (op M) (𝟙 M)) h
    simp only [NatTrans.comp_app] at h2
    simpa [hs₁def, hs₂def, CategoryTheory.yonedaEquiv_symm_app_apply] using h2
  · intro h
    have h2 := (key t).mpr h
    apply CategoryTheory.yonedaEquiv.injective
    rw [CategoryTheory.yonedaEquiv_comp, CategoryTheory.yonedaEquiv_comp,
      CategoryTheory.yonedaEquiv_yoneda_map, hs₁def, hs₂def]
    change R.space.map t.op σ₁ = R.space.map t.op σ₂
    exact h2

end HodgeAtoms.Stack.IntegralSubstack
