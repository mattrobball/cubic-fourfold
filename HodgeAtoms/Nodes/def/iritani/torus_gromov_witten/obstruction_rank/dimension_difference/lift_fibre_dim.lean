module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Topology.KrullDimension.Local
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_dimension_any_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_dimension_etale_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.space_rep_iso_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.yoneda_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fibre_dimension_helpers
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import TauCeti.CategoryTheory.Category.Cat
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula
import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsBigFppfRepresentable
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

attribute [local instance] CategoryTheory.uliftCategory

private theorem ofPresheaf_hom_eq {F : SchemePresheaf.{u}} {W : LocallyDiscrete Scheme.{u}ᵒᵖ}
    {a b : (Pseudofunctor.ofPresheaf.{u + 1} F).obj W} (f g : a ⟶ b) : f = g :=
  Subsingleton.elim f g

set_option backward.isDefEq.respectTransparency false in
/-- Given a 2-cartesian self-fibre product `P` of `q : Y ⟶ Q` with diagonal `δ` and an
identification of `q` with `r : U ⟶ Q'` along `eY : Y ≅ h_U` and `eQ : Q ≌ Q'`, the space
dimension of the fibre of `P.fst` over `ξ : Spec K ⟶ Y` at the diagonal point equals the space
dimension of the fibre of `r` over `u₀ ≫ r` at the diagonal point `(u₀, id, refl)`. -/
theorem hasSpaceDimensionAt_spaceRep_of_twoCartesianSquare_self
    {Y : AlgSpace.{u}} {U : Scheme.{u}}
    (eY : Y.obj ≅ yoneda.obj U)
    {Q Q' : SchPseudofunctor.{u}}
    (q : Pseudofunctor.ofPresheaf.{u + 1} Y.obj ⟶ Q)
    (eQ : Bicategory.Equivalence Q Q')
    (r : (schemeStack U).toSchPseudofunctor ⟶ Q')
    (iso_qr : HodgeAtoms.Stack.ofPresheafHom eY.inv ≫ q ≫ eQ.hom ≅ r)
    (P : TwoCartesianSquare q q)
    (δ : Pseudofunctor.ofPresheaf.{u + 1} Y.obj ⟶ P.apex)
    (l : δ ≫ P.fst ≅ 𝟙 (Pseudofunctor.ofPresheaf.{u + 1} Y.obj))
    (rDiag : δ ≫ P.snd ≅ 𝟙 (Pseudofunctor.ofPresheaf.{u + 1} Y.obj))
    (hcoh : Bicategory.associator δ P.fst q ≪≫ Bicategory.whiskerLeftIso δ P.comm ≪≫
      (Bicategory.associator δ P.snd q).symm =
        Bicategory.whiskerRightIso l q ≪≫ (Bicategory.whiskerRightIso rDiag q).symm)
    {K : Type u} [Field K] [IsAlgClosed K]
    (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ Y)
    (R₁ : SpaceRep P.fst (HodgeAtoms.Stack.ofPresheafHom ξ.hom))
    (R₂ : SpaceRep r
      (SchemeMap (eY.hom.app (op (Spec (CommRingCat.of K)))
        (ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _))) ≫ r))
    {b : ℕ}
    (pt₁ : CategoricalPullback
      (P.fst.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
      ((HodgeAtoms.Stack.ofPresheafHom ξ.hom).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor)
    (hpt₁_fst : pt₁.fst =
      (δ.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        ⟨⟨ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)⟩⟩)
    (hpt₁_snd : pt₁.snd = ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩)
    (h₁ : HasSpaceDimensionAt R₁.space
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), R₁.pointOf pt₁⟩) b) :
    HasSpaceDimensionAt R₂.space
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
        R₂.pointOf ⟨⟨⟨eY.hom.app (op (Spec (CommRingCat.of K)))
          (ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _))⟩⟩,
          ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩,
          Iso.refl _⟩⟩) b := by
  classical
  let u₀ : Spec (CommRingCat.of K) ⟶ U :=
    eY.hom.app (op (Spec (CommRingCat.of K))) (ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _))
  have hξ_eq : ξ.hom = yoneda.map u₀ ≫ eY.inv := by
    ext T s
    have h1 : ξ.hom.app T s = Y.obj.map s.op (ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)) := by
      have hn := ConcreteCategory.congr_hom (ξ.hom.naturality s.op) (𝟙 (Spec (CommRingCat.of K)))
      change ξ.hom.app T (s ≫ 𝟙 _) = Y.obj.map s.op (ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)) at hn
      rwa [Category.comp_id] at hn
    have h2 : eY.hom.app T (ξ.hom.app T s) = s ≫ u₀ := by
      rw [h1]
      have hn := ConcreteCategory.congr_hom (eY.hom.naturality s.op)
        (ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _))
      exact hn
    have h3 : eY.inv.app T (eY.hom.app T (ξ.hom.app T s)) = ξ.hom.app T s := by
      have := ConcreteCategory.congr_hom (congrArg (fun α : Y.obj ⟶ Y.obj => α.app T) eY.hom_inv_id)
        (ξ.hom.app T s)
      exact this
    change ξ.hom.app T s = eY.inv.app T (s ≫ u₀)
    rw [← h2, h3]
  -- Build the 2-isomorphism `eY_hi : ofPresheafHom eY.hom ≫ ofPresheafHom eY.inv ≅ 𝟙` and
  -- `iso_ξ : ofPresheafHom ξ.hom ≅ SchemeMap u₀ ≫ ofPresheafHom eY.inv`.
  let eY_hi : HodgeAtoms.Stack.ofPresheafHom eY.hom ≫ HodgeAtoms.Stack.ofPresheafHom eY.inv ≅
      𝟙 (Pseudofunctor.ofPresheaf.{u + 1} Y.obj) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun W => Cat.Hom.isoMk (@IsDiscrete.natIso _ _ _ _
        (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _) _ _ (fun y =>
          eqToIso (by
            apply ULift.ext; apply Discrete.ext
            exact ConcreteCategory.congr_hom
              (congrArg (fun α : Y.obj ⟶ Y.obj => α.app W.as) eY.hom_inv_id) y.down.as))))
      (fun {_ _} _ => by ext _; exact ofPresheaf_hom_eq _ _)
  let iso_ξ : HodgeAtoms.Stack.ofPresheafHom ξ.hom ≅
      SchemeMap u₀ ≫ HodgeAtoms.Stack.ofPresheafHom eY.inv :=
    Pseudofunctor.StrongTrans.isoMk
      (fun W => Cat.Hom.isoMk (@IsDiscrete.natIso _ _ _ _
        (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _) _ _ (fun s =>
          eqToIso (by
            apply ULift.ext; apply Discrete.ext
            exact ConcreteCategory.congr_hom
              (congrArg (fun α : yoneda.obj (Spec (CommRingCat.of K)) ⟶ Y.obj => α.app W.as) hξ_eq)
              s.down.as))))
      (fun {_ _} _ => by ext _; exact ofPresheaf_hom_eq _ _)
  -- Build the comparison `StrongTrans` `Φ : twoFiberProduct P.fst ξ ⟶ twoFiberProduct r (u₀ ≫ r)`.
  let fstP := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} P.fst
    (HodgeAtoms.Stack.ofPresheafHom ξ.hom)
  let sndP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} P.fst
    (HodgeAtoms.Stack.ofPresheafHom ξ.hom)
  let aM := fstP ≫ P.snd ≫ HodgeAtoms.Stack.ofPresheafHom eY.hom
  let bM := sndP
  let eΦ : aM ≫ r ≅ bM ≫ (SchemeMap u₀ ≫ r) :=
    Bicategory.associator fstP (P.snd ≫ HodgeAtoms.Stack.ofPresheafHom eY.hom) r ≪≫
    Bicategory.whiskerLeftIso fstP
      (Bicategory.associator P.snd (HodgeAtoms.Stack.ofPresheafHom eY.hom) r ≪≫
       Bicategory.whiskerLeftIso P.snd
         (Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom eY.hom) iso_qr.symm ≪≫
          (Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom eY.hom)
            (HodgeAtoms.Stack.ofPresheafHom eY.inv) (q ≫ eQ.hom)).symm ≪≫
          Bicategory.whiskerRightIso eY_hi (q ≫ eQ.hom) ≪≫
          Bicategory.leftUnitor (q ≫ eQ.hom)) ≪≫
       (Bicategory.associator P.snd q eQ.hom).symm ≪≫
       Bicategory.whiskerRightIso P.comm.symm eQ.hom ≪≫
       Bicategory.associator P.fst q eQ.hom) ≪≫
    (Bicategory.associator fstP P.fst (q ≫ eQ.hom)).symm ≪≫
    Bicategory.whiskerRightIso
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} P.fst (HodgeAtoms.Stack.ofPresheafHom ξ.hom))
      (q ≫ eQ.hom) ≪≫
    Bicategory.associator sndP (HodgeAtoms.Stack.ofPresheafHom ξ.hom) (q ≫ eQ.hom) ≪≫
    Bicategory.whiskerLeftIso sndP
      (Bicategory.whiskerRightIso iso_ξ (q ≫ eQ.hom) ≪≫
       Bicategory.associator (SchemeMap u₀) (HodgeAtoms.Stack.ofPresheafHom eY.inv) (q ≫ eQ.hom) ≪≫
       Bicategory.whiskerLeftIso (SchemeMap u₀) iso_qr)
  let Φ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} r (SchemeMap u₀ ≫ r) aM bM eΦ
  -- Show `Φ` is a pointwise equivalence.
  have hΦ : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ, (Φ.app W).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    let W : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨T⟩
    let G_P := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (q.app W).toFunctor (q.app W).toFunctor (P.apex.obj W)).obj
      { fst := (P.fst.app W).toFunctor
        snd := (P.snd.app W).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W) }
    have hGP : G_P.IsEquivalence := P.isEquivalence T
    have hEQ : (eQ.hom.app W).toFunctor.IsEquivalence := by
      refine Functor.IsEquivalence.mk' (eQ.inv.app W).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eQ.unit W))
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eQ.counit W))
    have hThinSrc : ∀ {x y : CategoricalPullback (P.fst.app W).toFunctor
        ((HodgeAtoms.Stack.ofPresheafHom ξ.hom).app W).toFunctor} (m₁ m₂ : x ⟶ y), m₁ = m₂ := by
      intro x y m₁ m₂
      have hfst : m₁.fst = m₂.fst := by
        apply G_P.map_injective
        apply CategoricalPullback.hom_ext <;> exact ofPresheaf_hom_eq _ _
      exact CategoricalPullback.hom_ext hfst (ofPresheaf_hom_eq _ _)
    have hThinTgt : ∀ {x y : CategoricalPullback (r.app W).toFunctor
        ((SchemeMap u₀ ≫ r).app W).toFunctor} (m₁ m₂ : x ⟶ y), m₁ = m₂ := fun m₁ m₂ =>
      CategoricalPullback.hom_ext (ofPresheaf_hom_eq _ _) (ofPresheaf_hom_eq _ _)
    have hIsoChar : ∀ (c : CategoricalPullback (P.fst.app W).toFunctor
        ((HodgeAtoms.Stack.ofPresheafHom ξ.hom).app W).toFunctor),
        ((Φ.app W).toFunctor.obj c).iso =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
            ((aM.app W).toFunctor.obj c)).symm ≪≫
          (eQ.hom.app W).toFunctor.mapIso ((q.app W).toFunctor.mapIso
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi W)).app
              ((P.snd.app W).toFunctor.obj c.fst))) ≪≫
          (eQ.hom.app W).toFunctor.mapIso
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app c.fst).symm) ≪≫
          (eQ.hom.app W).toFunctor.mapIso ((q.app W).toFunctor.mapIso c.iso) ≪≫
          (eQ.hom.app W).toFunctor.mapIso ((q.app W).toFunctor.mapIso
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ W)).app c.snd)) ≪≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
            (((SchemeMap u₀).app W).toFunctor.obj c.snd) := by
      intro c
      apply Iso.ext
      change (eΦ.hom.as.app W).toNatTrans.app c = _
      simp only [eΦ, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app,
        Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
        Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom, Cat.associator_inv, Cat.leftUnitor_hom,
        Cat.Hom₂.id_app,
        Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
        Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
        Functor.comp_obj, Functor.comp_map, Functor.mapIso_hom, Category.assoc]
      repeat erw [Category.id_comp]
      rfl
    have hFaithful : (Φ.app W).toFunctor.Faithful := ⟨fun _ => hThinSrc _ _⟩
    have hFull : (Φ.app W).toFunctor.Full := by
      refine Functor.Full.mk (fun {c₁ c₂} m => ?_)
      have hsnd : c₁.snd = c₂.snd := by
        apply ULift.ext; apply Discrete.ext
        exact Pseudofunctor.ofPresheaf.eq_of_hom m.snd
      have hP_snd : (P.snd.app W).toFunctor.obj c₁.fst = (P.snd.app W).toFunctor.obj c₂.fst := by
        have h_u : ((aM.app W).toFunctor.obj c₁).down.as = ((aM.app W).toFunctor.obj c₂).down.as :=
          Pseudofunctor.ofPresheaf.eq_of_hom m.fst
        have h_eY : eY.inv.app T (eY.hom.app T ((P.snd.app W).toFunctor.obj c₁.fst).down.as) =
            eY.inv.app T (eY.hom.app T ((P.snd.app W).toFunctor.obj c₂.fst).down.as) :=
          congrArg (eY.inv.app T) h_u
        have hi₁ := ConcreteCategory.congr_hom
          (congrArg (fun α : Y.obj ⟶ Y.obj => α.app T) eY.hom_inv_id)
          ((P.snd.app W).toFunctor.obj c₁.fst).down.as
        have hi₂ := ConcreteCategory.congr_hom
          (congrArg (fun α : Y.obj ⟶ Y.obj => α.app T) eY.hom_inv_id)
          ((P.snd.app W).toFunctor.obj c₂.fst).down.as
        apply ULift.ext; apply Discrete.ext
        exact hi₁.symm.trans (h_eY.trans hi₂)
      have hP_fst : (P.fst.app W).toFunctor.obj c₁.fst = (P.fst.app W).toFunctor.obj c₂.fst := by
        have h1 := Pseudofunctor.ofPresheaf.eq_of_hom c₁.iso.hom
        have h2 := Pseudofunctor.ofPresheaf.eq_of_hom c₂.iso.hom
        have h3 : (((HodgeAtoms.Stack.ofPresheafHom ξ.hom).app W).toFunctor.obj c₁.snd).down.as =
            (((HodgeAtoms.Stack.ofPresheafHom ξ.hom).app W).toFunctor.obj c₂.snd).down.as := by
          rw [hsnd]
        apply ULift.ext; apply Discrete.ext
        exact h1.trans (h3.trans h2.symm)
      -- From `m.w`, deduce that `P.comm c₁.fst` and `P.comm c₂.fst` agree after `eqToIso`, so
      -- `G_P.obj c₁.fst ≅ G_P.obj c₂.fst`, hence `c₁.fst ≅ c₂.fst`.
      have hcomm_eq :
          (q.app W).toFunctor.map (eqToIso hP_fst).hom ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app c₂.fst).hom =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app c₁.fst).hom ≫
              (q.app W).toFunctor.map (eqToIso hP_snd).hom := by
        have h_iso_eq : ((Φ.app W).toFunctor.obj c₁).iso.hom =
            (r.app W).toFunctor.map m.fst ≫ ((Φ.app W).toFunctor.obj c₂).iso.hom ≫
              ((SchemeMap u₀ ≫ r).app W).toFunctor.map (inv m.snd) := by
          have hw := m.w
          have hinv : ((SchemeMap u₀ ≫ r).app W).toFunctor.map m.snd ≫
              ((SchemeMap u₀ ≫ r).app W).toFunctor.map (inv m.snd) = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
          rw [← Category.comp_id ((Φ.app W).toFunctor.obj c₁).iso.hom, ← hinv,
            ← Category.assoc, ← hw, Category.assoc]
        -- Simplify `m.fst` and `m.snd` via `eqToHom` and cancel `iso_qr`, `eQ.hom`, `eY_hi`, `iso_ξ`.
        have hm_fst : m.fst = eqToHom (by
            change ((ofPresheafHom eY.hom).app W).toFunctor.obj ((P.snd.app W).toFunctor.obj c₁.fst) =
              ((ofPresheafHom eY.hom).app W).toFunctor.obj ((P.snd.app W).toFunctor.obj c₂.fst)
            rw [hP_snd]) := ofPresheaf_hom_eq _ _
        have hm_snd : inv m.snd = eqToHom hsnd.symm := ofPresheaf_hom_eq _ _
        apply (eQ.hom.app W).toFunctor.map_injective
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        -- Use `hIsoChar c₁` and `hIsoChar c₂` and `h_iso_eq`.
        have h1 := congrArg Iso.hom (hIsoChar c₁)
        have h2 := congrArg Iso.hom (hIsoChar c₂)
        rw [h1, h2] at h_iso_eq
        generalize hP_fst = hpf at *
        generalize hP_snd = hps at *
        generalize hsnd = hsn at *
        have hpf' : (P.fst.app W).toFunctor.obj c₁.fst = (P.fst.app W).toFunctor.obj c₂.fst := hpf
        have hps' : (P.snd.app W).toFunctor.obj c₁.fst = (P.snd.app W).toFunctor.obj c₂.fst := hps
        -- Direct cancellation using `hm_fst`, `hm_snd`, naturality of `iso_qr`.
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc] at h_iso_eq
        have hnat_u :
            (r.app W).toFunctor.map m.fst ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
                ((aM.app W).toFunctor.obj c₂)).inv =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
              ((aM.app W).toFunctor.obj c₁)).inv ≫
              (eQ.hom.app W).toFunctor.map ((q.app W).toFunctor.map
                (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map m.fst)) :=
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).inv.naturality m.fst
        have hnat_s := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).hom.naturality
          (((SchemeMap u₀).app W).toFunctor.map (inv m.snd)))
        rw [← Category.assoc ((r.app W).toFunctor.map m.fst), hnat_u] at h_iso_eq
        simp only [Category.assoc] at h_iso_eq
        have hnat_s' : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
              (((SchemeMap u₀).app W).toFunctor.obj c₂.snd)).hom ≫
            ((SchemeMap u₀ ≫ r).app W).toFunctor.map (inv m.snd) =
          (eQ.hom.app W).toFunctor.map ((q.app W).toFunctor.map
            (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map
              (((SchemeMap u₀).app W).toFunctor.map (inv m.snd)))) ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
              (((SchemeMap u₀).app W).toFunctor.obj c₁.snd)).hom := by
          exact hnat_s.symm
        rw [hnat_s'] at h_iso_eq
        have hmidL := (cancel_epi
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
            ((aM.app W).toFunctor.obj c₁)).inv)).mp
          (by simpa only [Category.assoc] using h_iso_eq)
        have hmid := (cancel_mono
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
            (((SchemeMap u₀).app W).toFunctor.obj c₁.snd)).hom)).mp
          (by simpa only [← Category.assoc] using hmidL)
        -- Now everything in `hmid` is in the image of `(eQ.hom.app W).toFunctor`!
        have hmid_inv :
            (eQ.hom.app W).toFunctor.map
              ((q.app W).toFunctor.map
                (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi W)).app
                  ((P.snd.app W).toFunctor.obj c₁.fst)).hom) ≫
               ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app c₁.fst).inv ≫
               (q.app W).toFunctor.map c₁.iso.hom ≫
               (q.app W).toFunctor.map
                (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ W)).app c₁.snd).hom)) =
            (eQ.hom.app W).toFunctor.map
              ((q.app W).toFunctor.map
                (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map m.fst) ≫
               (q.app W).toFunctor.map
                (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi W)).app
                  ((P.snd.app W).toFunctor.obj c₂.fst)).hom) ≫
               ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app c₂.fst).inv ≫
               (q.app W).toFunctor.map c₂.iso.hom ≫
               (q.app W).toFunctor.map
                (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ W)).app c₂.snd).hom) ≫
               (q.app W).toFunctor.map
                (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map
                  (((SchemeMap u₀).app W).toFunctor.map (inv m.snd)))) := by
          simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using hmid
        have hq_eq := (eQ.hom.app W).toFunctor.map_injective hmid_inv
        have hl_disc :
            (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map m.fst) ≫
              (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi W)).app
                ((P.snd.app W).toFunctor.obj c₂.fst)).hom) =
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi W)).app
              ((P.snd.app W).toFunctor.obj c₁.fst)).hom) ≫ (eqToIso hps).hom :=
          ofPresheaf_hom_eq _ _
        have hr_disc :
            c₂.iso.hom ≫
              (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ W)).app c₂.snd).hom) ≫
              (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map
                (((SchemeMap u₀).app W).toFunctor.map (inv m.snd))) =
            (eqToIso hpf).inv ≫ c₁.iso.hom ≫
              (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ W)).app c₁.snd).hom) :=
          ofPresheaf_hom_eq _ _
        have hq_eq' :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app c₁.fst).inv =
              (q.app W).toFunctor.map (eqToIso hps).hom ≫
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app c₂.fst).inv ≫
                (q.app W).toFunctor.map (eqToIso hpf).inv := by
          have hlq : (q.app W).toFunctor.map
                (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map m.fst) ≫
              (q.app W).toFunctor.map
                (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi W)).app
                  ((P.snd.app W).toFunctor.obj c₂.fst)).hom) =
              (q.app W).toFunctor.map
                (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi W)).app
                  ((P.snd.app W).toFunctor.obj c₁.fst)).hom) ≫
              (q.app W).toFunctor.map (eqToIso hps).hom := by
            rw [← CategoryTheory.Functor.map_comp, hl_disc, CategoryTheory.Functor.map_comp]
          have hrq : (q.app W).toFunctor.map c₂.iso.hom ≫
              (q.app W).toFunctor.map
                (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ W)).app c₂.snd).hom) ≫
              (q.app W).toFunctor.map
                (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map
                  (((SchemeMap u₀).app W).toFunctor.map (inv m.snd))) =
              (q.app W).toFunctor.map (eqToIso hpf).inv ≫
              (q.app W).toFunctor.map c₁.iso.hom ≫
              (q.app W).toFunctor.map
                (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ W)).app c₁.snd).hom) := by
            rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hr_disc,
              CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          rw [← Category.assoc ((q.app W).toFunctor.map
              (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map m.fst)), hlq] at hq_eq
          simp only [Category.assoc] at hq_eq
          rw [hrq] at hq_eq
          have h1 := (cancel_epi ((q.app W).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi W)).app
              ((P.snd.app W).toFunctor.obj c₁.fst)).hom))).mp
            (by simpa only [Category.assoc] using hq_eq)
          have h2 := (cancel_mono ((q.app W).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ W)).app c₁.snd).hom))).mp
            (by simpa only [← Category.assoc] using h1)
          have h3 := (cancel_mono ((q.app W).toFunctor.map c₁.iso.hom)).mp
            (by simpa only [← Category.assoc] using h2)
          simpa only [Category.assoc] using h3
        -- Invert both sides of `hq_eq'`!
        have hstep :
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app c₁.fst).hom ≫
              (q.app W).toFunctor.map (eqToIso hps).hom =
            (q.app W).toFunctor.map (eqToIso hpf).hom ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app c₂.fst).hom := by
          rw [← cancel_epi ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app c₁.fst).inv,
            ← Category.assoc, Iso.inv_hom_id, Category.id_comp, hq_eq', Category.assoc,
            Category.assoc]
          have hf_ih : (q.app W).toFunctor.map (eqToIso hpf).inv ≫
              (q.app W).toFunctor.map (eqToIso hpf).hom = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
          rw [← Category.assoc ((q.app W).toFunctor.map (eqToIso hpf).inv), hf_ih, Category.id_comp,
            Iso.inv_hom_id, Category.comp_id]
        simpa only [CategoryTheory.Functor.map_comp] using
          congrArg (eQ.hom.app W).toFunctor.map hstep.symm
      let gGP : G_P.obj c₁.fst ⟶ G_P.obj c₂.fst :=
        ⟨(eqToIso hP_fst).hom, (eqToIso hP_snd).hom, hcomm_eq⟩
      let m_fst : c₁.fst ⟶ c₂.fst := G_P.preimage gGP
      exact ⟨⟨m_fst, eqToHom hsnd, ofPresheaf_hom_eq _ _⟩, hThinTgt _ _⟩
    have hEss : (Φ.app W).toFunctor.EssSurj := by
      refine ⟨fun c' => ?_⟩
      let u := c'.fst
      let s := c'.snd
      let y₁ := ((HodgeAtoms.Stack.ofPresheafHom ξ.hom).app W).toFunctor.obj s
      let y₂ := ((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.obj u
      -- Transport `c'.iso.symm` back to `Q.obj W` via `eQ.hom` being an equivalence!
      let targetIso : (eQ.hom.app W).toFunctor.obj ((q.app W).toFunctor.obj y₁) ≅
          (eQ.hom.app W).toFunctor.obj ((q.app W).toFunctor.obj y₂) :=
        (eQ.hom.app W).toFunctor.mapIso ((q.app W).toFunctor.mapIso
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ W)).app s)) ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
          (((SchemeMap u₀).app W).toFunctor.obj s)) ≪≫
        c'.iso.symm ≪≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app u).symm
      let γq : (q.app W).toFunctor.obj y₁ ≅ (q.app W).toFunctor.obj y₂ :=
        (eQ.hom.app W).toFunctor.preimageIso targetIso
      let gpObj : CategoricalPullback (q.app W).toFunctor (q.app W).toFunctor :=
        ⟨y₁, y₂, γq⟩
      let w : P.apex.obj W := G_P.objPreimage gpObj
      let ew : G_P.obj w ≅ gpObj := G_P.objObjPreimageIso gpObj
      let c : CategoricalPullback (P.fst.app W).toFunctor
          ((HodgeAtoms.Stack.ofPresheafHom ξ.hom).app W).toFunctor :=
        ⟨w, s, ⟨ew.hom.fst, ew.inv.fst, congrArg (·.fst) ew.hom_inv_id,
          congrArg (·.fst) ew.inv_hom_id⟩⟩
      refine ⟨c, ⟨?_⟩⟩
      have h_fst_eq : ((aM.app W).toFunctor.obj c) = u := by
        have h1 : (P.snd.app W).toFunctor.obj w = y₂ := by
          apply ULift.ext; apply Discrete.ext
          exact Pseudofunctor.ofPresheaf.eq_of_hom ew.hom.snd
        have h2 : eY.hom.app T (eY.inv.app T u.down.as) = u.down.as :=
          ConcreteCategory.congr_hom
            (congrArg (fun α : yoneda.obj U ⟶ yoneda.obj U => α.app T) eY.inv_hom_id) u.down.as
        change ((HodgeAtoms.Stack.ofPresheafHom eY.hom).app W).toFunctor.obj
          ((P.snd.app W).toFunctor.obj w) = u
        rw [h1]
        apply ULift.ext; apply Discrete.ext
        exact h2
      refine CategoricalPullback.mkIso (eqToIso h_fst_eq) (Iso.refl s) ?_
      rw [hIsoChar c]
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.assoc]
      have hnat_u := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).inv.naturality
        (eqToIso h_fst_eq).hom)
      have hnat_u' : (r.app W).toFunctor.map (eqToIso h_fst_eq).hom ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app u).inv =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
            ((aM.app W).toFunctor.obj c)).inv ≫
            (eQ.hom.app W).toFunctor.map ((q.app W).toFunctor.map
              (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map
                (eqToIso h_fst_eq).hom)) :=
        hnat_u
      rw [← cancel_mono (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
          (((SchemeMap u₀).app W).toFunctor.obj s)).inv)]
      simp only [Category.assoc]
      have hdisc_snd :
          (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map (eqToIso h_fst_eq).hom) =
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi W)).app
            ((P.snd.app W).toFunctor.obj w)).hom) ≫ ew.hom.snd := ofPresheaf_hom_eq _ _
      have hew_w : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app w).inv ≫
            (q.app W).toFunctor.map ew.hom.fst =
          (q.app W).toFunctor.map ew.hom.snd ≫ γq.inv := by
        have hw := ew.hom.w
        have h1 : (q.app W).toFunctor.map ew.hom.fst ≫ γq.hom =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app w).hom ≫
              (q.app W).toFunctor.map ew.hom.snd := hw
        rw [← cancel_epi ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm W)).app w).hom,
          ← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc, ← h1,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hγq_inv : (eQ.hom.app W).toFunctor.map γq.inv = targetIso.inv := by
        change (eQ.hom.app W).toFunctor.map ((eQ.hom.app W).toFunctor.preimageIso targetIso).inv = _
        exact (eQ.hom.app W).toFunctor.map_preimage targetIso.inv
      -- Combine!
      calc (r.app W).toFunctor.map (eqToIso h_fst_eq).hom ≫ c'.iso.hom ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
              (((SchemeMap u₀).app W).toFunctor.obj s)).inv
          = (r.app W).toFunctor.map (eqToIso h_fst_eq).hom ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app u).inv ≫
            targetIso.inv ≫
            (eQ.hom.app W).toFunctor.map ((q.app W).toFunctor.map
              (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ W)).app s).hom)) := by
            simp only [targetIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc,
              Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
              CategoryTheory.Functor.map_id, Category.comp_id]
        _ = ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr W)).app
              ((aM.app W).toFunctor.obj c)).inv ≫
            (eQ.hom.app W).toFunctor.map
              ((q.app W).toFunctor.map
                (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app W).toFunctor.map
                  (eqToIso h_fst_eq).hom) ≫ γq.inv) ≫
            (eQ.hom.app W).toFunctor.map ((q.app W).toFunctor.map
              (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ W)).app s).hom)) := by
            rw [← Category.assoc, hnat_u', ← hγq_inv, Category.assoc,
              ← CategoryTheory.Functor.map_comp_assoc]
        _ = _ := by
            simp only [Functor.mapIso_hom, Iso.symm_hom]
            erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
            rw [hdisc_snd, CategoryTheory.Functor.map_comp (q.app W).toFunctor, Category.assoc,
              ← hew_w, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
              Category.assoc, Category.assoc]
    exact { faithful := hFaithful, full := hFull, essSurj := hEss }
  -- Extract the isomorphism `θ : R₁.space ≅ R₂.space` and match the marked points!
  obtain ⟨θ, hθ_iso, hθ_app⟩ := exists_spaceRep_iso_of_fibre_equiv Φ hΦ R₁ R₂
  have hdim₂ := hasSpaceDimensionAt_of_presheaf_iso (asIso θ) (R₁.pointOf pt₁) h₁
  let κ : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op (Spec (CommRingCat.of K))⟩
  let x₀ : (Pseudofunctor.ofPresheaf.{u + 1} Y.obj).obj κ :=
    ⟨⟨ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)⟩⟩
  let pt₂ : CategoricalPullback (r.app κ).toFunctor ((SchemeMap u₀ ≫ r).app κ).toFunctor :=
    ⟨⟨⟨u₀⟩⟩, ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩, Iso.refl _⟩
  have hθ_pt : (asIso θ).hom.app (op (Spec (CommRingCat.of K))) (R₁.pointOf pt₁) =
      R₂.pointOf pt₂ := by
    rw [asIso_hom, hθ_app]
    apply (R₂.pointOf_eq_iff).2
    obtain ⟨e₁⟩ := R₁.objOf_pointOf_iso pt₁
    refine ⟨(Φ.app κ).toFunctor.mapIso e₁ ≪≫ ?_⟩
    -- Show `(Φ.app κ).toFunctor.obj pt₁ ≅ pt₂` using `hcoh`!
    have h_l_eq : (P.snd.app κ).toFunctor.obj pt₁.fst = x₀ := by
      rw [hpt₁_fst]
      apply ULift.ext; apply Discrete.ext
      exact Pseudofunctor.ofPresheaf.eq_of_hom
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp rDiag κ)).app x₀).hom
    have h_aM : (aM.app κ).toFunctor.obj pt₁ = ⟨⟨u₀⟩⟩ := by
      change ((HodgeAtoms.Stack.ofPresheafHom eY.hom).app κ).toFunctor.obj
        ((P.snd.app κ).toFunctor.obj pt₁.fst) = ⟨⟨u₀⟩⟩
      rw [h_l_eq]
      rfl
    refine CategoricalPullback.mkIso (eqToIso h_aM) (eqToIso hpt₁_snd) ?_
    -- Compute `((Φ.app κ).toFunctor.obj pt₁).iso.hom` from `eΦ` and apply `hcoh`!
    have hcoh_app :
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm κ)).app
          ((δ.app κ).toFunctor.obj x₀)).hom =
        (q.app κ).toFunctor.map
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l κ)).app x₀).hom) ≫
        (q.app κ).toFunctor.map
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp rDiag κ)).app x₀).inv) := by
      have hc := congrArg (fun m => (m.hom.as.app κ).toNatTrans.app x₀) hcoh
      simp only [Iso.trans_hom, Iso.symm_hom,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app,
        Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom, Cat.associator_inv, Cat.Hom₂.id_app,
        Cat.Hom.comp_toFunctor, Functor.comp_obj] at hc
      erw [Category.id_comp, Category.comp_id] at hc
      simpa only [Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] using hc
    have hcomm_inv :
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm κ)).app
          ((δ.app κ).toFunctor.obj x₀)).inv =
        (q.app κ).toFunctor.map
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp rDiag κ)).app x₀).hom) ≫
        (q.app κ).toFunctor.map
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l κ)).app x₀).inv) := by
      apply Iso.inv_ext
      rw [hcoh_app, Category.assoc,
        ← CategoryTheory.Functor.map_comp_assoc (q.app κ).toFunctor
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp rDiag κ)).app x₀).inv),
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
        ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      rfl
    have hΦ_pt1 : ((Φ.app κ).toFunctor.obj pt₁).iso.hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr κ)).app
          ((aM.app κ).toFunctor.obj pt₁)).inv ≫
        (eQ.hom.app κ).toFunctor.map
          ((q.app κ).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi κ)).app
              ((P.snd.app κ).toFunctor.obj pt₁.fst)).hom) ≫
           ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp P.comm κ)).app pt₁.fst).inv ≫
           (q.app κ).toFunctor.map pt₁.iso.hom ≫
           (q.app κ).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ κ)).app pt₁.snd).hom)) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr κ)).app
          (((SchemeMap u₀).app κ).toFunctor.obj pt₁.snd)).hom := by
      change (eΦ.hom.as.app κ).toNatTrans.app pt₁ = _
      simp only [eΦ, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app,
        Pseudofunctor.StrongTrans.leftUnitor_hom_as_app,
        Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom, Cat.associator_inv, Cat.leftUnitor_hom,
        Cat.Hom₂.id_app,
        Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
        CategoryTheory.Functor.map_comp, Cat.Hom.comp_toFunctor, Functor.comp_obj,
        Category.assoc]
      repeat erw [Category.id_comp]
      rfl
    -- Now rewrite `pt₁.fst` and `pt₁.snd` and collapse the middle to an identity in `Y.obj`!
    rcases pt₁ with ⟨w₁, s₁, iso₁⟩
    dsimp only at hpt₁_fst hpt₁_snd h_l_eq h_aM hΦ_pt1 ⊢
    subst hpt₁_fst
    subst hpt₁_snd
    rw [hΦ_pt1, hcomm_inv]
    have hmid_y :
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi κ)).app
          ((P.snd.app κ).toFunctor.obj ((δ.app κ).toFunctor.obj x₀))).hom) ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp rDiag κ)).app x₀).hom) ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l κ)).app x₀).inv) ≫
        iso₁.hom ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ κ)).app ⟨⟨𝟙 _⟩⟩).hom) =
        ((HodgeAtoms.Stack.ofPresheafHom eY.inv).app κ).toFunctor.map (eqToIso h_aM).hom :=
      ofPresheaf_hom_eq _ _
    have hq_mid :
        (q.app κ).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eY_hi κ)).app
              ((P.snd.app κ).toFunctor.obj ((δ.app κ).toFunctor.obj x₀))).hom) ≫
          ((q.app κ).toFunctor.map
              (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp rDiag κ)).app x₀).hom) ≫
            (q.app κ).toFunctor.map
              (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l κ)).app x₀).inv)) ≫
          (q.app κ).toFunctor.map iso₁.hom ≫
          (q.app κ).toFunctor.map
            (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_ξ κ)).app ⟨⟨𝟙 _⟩⟩).hom) =
        (q.app κ).toFunctor.map
          (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app κ).toFunctor.map (eqToIso h_aM).hom) := by
      simp only [← CategoryTheory.Functor.map_comp, Category.assoc]
      exact congrArg (q.app κ).toFunctor.map hmid_y
    rw [hq_mid]
    have hnat := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr κ)).inv.naturality
      (eqToIso h_aM).hom)
    change (r.app κ).toFunctor.map (eqToIso h_aM).hom ≫ 𝟙 _ =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr κ)).app
          ((aM.app κ).toFunctor.obj _)).inv ≫
        (eQ.hom.app κ).toFunctor.map ((q.app κ).toFunctor.map
          (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app κ).toFunctor.map (eqToIso h_aM).hom)) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr κ)).app
          (((SchemeMap u₀).app κ).toFunctor.obj ⟨⟨𝟙 _⟩⟩)).hom) ≫
      ((SchemeMap u₀ ≫ r).app κ).toFunctor.map (𝟙 _)
    dsimp only
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
    have h_nat_rhs :
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr κ)).app
          ((aM.app κ).toFunctor.obj _)).inv ≫
        (eQ.hom.app κ).toFunctor.map ((q.app κ).toFunctor.map
          (((HodgeAtoms.Stack.ofPresheafHom eY.inv).app κ).toFunctor.map (eqToIso h_aM).hom)) =
        (r.app κ).toFunctor.map (eqToIso h_aM).hom ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_qr κ)).app ⟨⟨u₀⟩⟩).inv := hnat.symm
    rw [← Category.assoc, h_nat_rhs]
    erw [Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rwa [hθ_pt] at hdim₂

set_option backward.isDefEq.respectTransparency false in
private theorem pullback_toBase_iso_spaceRep
    {B : StackOver (Spec (CommRingCat.of ℂ))}
    (aS : SmoothAtlas (schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor)
    (aB : SmoothAtlas B.X.toSchPseudofunctor)
    (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack B.toBase aS.map))
    {V_K : Scheme.{0}}
    (t_VK : (schemeStack V_K).toSchPseudofunctor ⟶
      (twoFibreProductStack B.toBase aS.map).toSchPseudofunctor)
    {K : Type} [Field K] [IsAlgClosed K]
    (u₀ : Spec (CommRingCat.of K) ⟶ aB.U)
    (vK_pt : Spec (CommRingCat.of K) ⟶ V_K)
    (iso_tVK : SchemeMap vK_pt ≫ t_VK ≅ SchemeMap u₀ ≫ r)
    (F : SpaceRep r t_VK)
    (R_r : SpaceRep r (SchemeMap u₀ ≫ r)) :
    ∃ (θ : pullback F.toBase (yoneda.map vK_pt) ≅ R_r.space),
      ∀ (T : Scheme.{0}ᵒᵖ) (z : (pullback F.toBase (yoneda.map vK_pt)).obj T)
        (hs : (F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z)).snd =
          ⟨⟨((pullback.snd F.toBase (yoneda.map vK_pt)).app T z) ≫ vK_pt⟩⟩),
        θ.hom.app T z = R_r.pointOf
          ⟨(F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z)).fst,
            ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z⟩⟩,
            (F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z)).iso ≪≫
              eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj hs) ≪≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app
                ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z⟩⟩⟩ := by
  classical
  let PF := pullback F.toBase (yoneda.map vK_pt)
  have hPF_eq : ∀ (T : Scheme.{0}ᵒᵖ) (z : PF.obj T),
      F.toBase.app T ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z) =
        ((pullback.snd F.toBase (yoneda.map vK_pt)).app T z) ≫ vK_pt := fun T z =>
    ConcreteCategory.congr_hom
      (congrArg (fun α : PF ⟶ yoneda.obj V_K => α.app T)
        (pullback.condition (f := F.toBase) (g := yoneda.map vK_pt))) z
  let mapObj (T : Scheme.{0}ᵒᵖ) (z : PF.obj T) :
      CategoricalPullback (r.app ⟨T⟩).toFunctor ((SchemeMap u₀ ≫ r).app ⟨T⟩).toFunctor :=
    let c := F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z)
    let s : T.unop ⟶ Spec (CommRingCat.of K) := (pullback.snd F.toBase (yoneda.map vK_pt)).app T z
    let hs : c.snd = ⟨⟨s ≫ vK_pt⟩⟩ := by
      have h1 : c.snd.down.as = F.toBase.app T ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z) :=
        (F.toBase_app T _).symm
      apply ULift.ext; apply Discrete.ext
      exact h1.trans (hPF_eq T z)
    ⟨c.fst, ⟨⟨s⟩⟩,
      c.iso ≪≫ eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj hs) ≪≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app ⟨⟨s⟩⟩⟩
  let θ_PF : PF ⟶ R_r.space :=
    { app := fun T => TypeCat.ofHom fun z => R_r.pointOf (mapObj T z)
      naturality := fun T T' v => by
        apply ConcreteCategory.hom_ext
        intro z
        change R_r.pointOf (mapObj T' (PF.map v z)) =
          R_r.space.map v (R_r.pointOf (mapObj T z))
        rw [← R_r.pointOf_restrict v (mapObj T z)]
        apply (R_r.pointOf_eq_iff).2
        let x₁ := (pullback.fst F.toBase (yoneda.map vK_pt)).app T z
        let x₂ := (pullback.fst F.toBase (yoneda.map vK_pt)).app T' (PF.map v z)
        have hx : x₂ = F.space.map v x₁ :=
          ConcreteCategory.congr_hom
            ((pullback.fst F.toBase (yoneda.map vK_pt)).naturality v) z
        have hF_nat : Nonempty (F.objOf x₂ ≅
            (TauCeti.Stack.twoFiberProduct.map.{1, 0} r t_VK v).obj (F.objOf x₁)) := by
          rw [hx]
          apply (F.pointOf_eq_iff).1
          rw [F.pointOf_restrict, F.pointOf_objOf, F.pointOf_objOf]
        obtain ⟨eF⟩ := hF_nat
        let s₁ : T.unop ⟶ Spec (CommRingCat.of K) :=
          (pullback.snd F.toBase (yoneda.map vK_pt)).app T z
        let s₂ : T'.unop ⟶ Spec (CommRingCat.of K) :=
          (pullback.snd F.toBase (yoneda.map vK_pt)).app T' (PF.map v z)
        have hs : s₂ = v.unop ≫ s₁ :=
          ConcreteCategory.congr_hom
            ((pullback.snd F.toBase (yoneda.map vK_pt)).naturality v) z
        refine ⟨CategoricalPullback.mkIso
          ⟨eF.hom.fst, eF.inv.fst, congrArg (·.fst) eF.hom_inv_id, congrArg (·.fst) eF.inv_hom_id⟩
          (eqToIso (by exact congrArg (fun m => ULift.up (Discrete.mk m)) hs)) ?_⟩
        have hnat_tVK := congrArg (fun m => m.toNatTrans.app (⟨⟨s₁⟩⟩ :
            (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj ⟨T⟩))
          (iso_tVK.hom.as.naturality v.toLoc)
        have hnat_tVK' :
            (iso_tVK.hom.as.app ⟨T'⟩).toNatTrans.app ⟨⟨v.unop ≫ s₁⟩⟩ ≫
              ((SchemeMap u₀ ≫ r).naturality v.toLoc).hom.toNatTrans.app ⟨⟨s₁⟩⟩ =
            ((SchemeMap vK_pt ≫ t_VK).naturality v.toLoc).hom.toNatTrans.app ⟨⟨s₁⟩⟩ ≫
              ((twoFibreProductStack B.toBase aS.map).toSchPseudofunctor.map v.toLoc).toFunctor.map
                ((iso_tVK.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨s₁⟩⟩) := hnat_tVK
        have h_iso_app : ∀ (U₀ : Scheme.{0}ᵒᵖ)
            (s : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj ⟨U₀⟩),
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨U₀⟩)).app s).hom =
              (iso_tVK.hom.as.app ⟨U₀⟩).toNatTrans.app s := fun _ _ => by
          simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        have hmap_r :
            ((TauCeti.Stack.twoFiberProduct.map.{1, 0} r (SchemeMap u₀ ≫ r) v).obj
              (mapObj T z)).iso.hom =
            (r.naturality v.toLoc).hom.toNatTrans.app (mapObj T z).fst ≫
              ((twoFibreProductStack B.toBase aS.map).toSchPseudofunctor.map v.toLoc).toFunctor.map
                (mapObj T z).iso.hom ≫
              ((SchemeMap u₀ ≫ r).naturality v.toLoc).inv.toNatTrans.app (mapObj T z).snd := by
          rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
        have hmap_tVK :
            ((TauCeti.Stack.twoFiberProduct.map.{1, 0} r t_VK v).obj (F.objOf x₁)).iso.hom =
            (r.naturality v.toLoc).hom.toNatTrans.app (F.objOf x₁).fst ≫
              ((twoFibreProductStack B.toBase aS.map).toSchPseudofunctor.map v.toLoc).toFunctor.map
                (F.objOf x₁).iso.hom ≫
              (t_VK.naturality v.toLoc).inv.toNatTrans.app (F.objOf x₁).snd := by
          rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
        have h_eq1 : (F.objOf x₁).snd = ⟨⟨s₁ ≫ vK_pt⟩⟩ := by
          have h1 : (F.objOf x₁).snd.down.as = F.toBase.app T x₁ := (F.toBase_app T x₁).symm
          apply ULift.ext; apply Discrete.ext
          exact h1.trans (hPF_eq T z)
        have h_eq2 : (F.objOf x₂).snd = ⟨⟨s₂ ≫ vK_pt⟩⟩ := by
          have h1 : (F.objOf x₂).snd.down.as = F.toBase.app T' x₂ := (F.toBase_app T' x₂).symm
          apply ULift.ext; apply Discrete.ext
          exact h1.trans (hPF_eq T' (PF.map v z))
        have h_w_gen :
            ∀ (v₁ : (schemeStack V_K).toSchPseudofunctor.obj ⟨T⟩)
              (hv₁ : v₁ = ⟨⟨s₁ ≫ vK_pt⟩⟩)
              (v₂ : (schemeStack V_K).toSchPseudofunctor.obj ⟨T'⟩)
              (s₂' : T'.unop ⟶ Spec (CommRingCat.of K)) (hs' : s₂' = v.unop ≫ s₁)
              (hv₂' : v₂ = ⟨⟨s₂' ≫ vK_pt⟩⟩)
              (m_snd : v₂ ⟶ ((schemeStack V_K).toSchPseudofunctor.map v.toLoc).toFunctor.obj v₁),
              (t_VK.app ⟨T'⟩).toFunctor.map m_snd ≫
                (t_VK.naturality v.toLoc).hom.toNatTrans.app v₁ ≫
                ((twoFibreProductStack B.toBase aS.map).toSchPseudofunctor.map v.toLoc).toFunctor.map
                  ((eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj hv₁)).hom ≫
                    (iso_tVK.hom.as.app ⟨T⟩).toNatTrans.app ⟨⟨s₁⟩⟩) ≫
                ((SchemeMap u₀ ≫ r).naturality v.toLoc).inv.toNatTrans.app ⟨⟨s₁⟩⟩ =
              (eqToIso (congrArg (t_VK.app ⟨T'⟩).toFunctor.obj hv₂')).hom ≫
                (iso_tVK.hom.as.app ⟨T'⟩).toNatTrans.app ⟨⟨s₂'⟩⟩ ≫
                ((SchemeMap u₀ ≫ r).app ⟨T'⟩).toFunctor.map
                  (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hs')).hom := by
          rintro _ rfl _ _ rfl rfl m_snd
          have hm_nat : m_snd = ((SchemeMap vK_pt).naturality v.toLoc).hom.toNatTrans.app ⟨⟨s₁⟩⟩ :=
            ofPresheaf_hom_eq _ _
          have hcomp_nat :
              (t_VK.app ⟨T'⟩).toFunctor.map m_snd ≫
                  (t_VK.naturality v.toLoc).hom.toNatTrans.app ⟨⟨s₁ ≫ vK_pt⟩⟩ =
                ((SchemeMap vK_pt ≫ t_VK).naturality v.toLoc).hom.toNatTrans.app ⟨⟨s₁⟩⟩ := by
            rw [hm_nat]
            exact (Pseudofunctor.StrongTrans.comp_naturality_hom_app (SchemeMap vK_pt) t_VK
              v.toLoc ⟨⟨s₁⟩⟩).symm
          have h_r_hi : ((SchemeMap u₀ ≫ r).naturality v.toLoc).hom.toNatTrans.app ⟨⟨s₁⟩⟩ ≫
              ((SchemeMap u₀ ≫ r).naturality v.toLoc).inv.toNatTrans.app ⟨⟨s₁⟩⟩ = 𝟙 _ :=
            (Cat.Hom.toNatIso ((SchemeMap u₀ ≫ r).naturality v.toLoc)).hom_inv_id_app ⟨⟨s₁⟩⟩
          simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id,
            CategoryTheory.Functor.map_id]
          rw [← Category.assoc, ← Category.assoc, hcomp_nat, ← hnat_tVK']
          exact (Category.assoc _ _ _).trans (by rw [h_r_hi]; exact Category.comp_id _)
        have hw_eF := eF.hom.w
        change (r.app ⟨T'⟩).toFunctor.map eF.hom.fst ≫
            ((TauCeti.Stack.twoFiberProduct.map.{1, 0} r (SchemeMap u₀ ≫ r) v).obj
              (mapObj T z)).iso.hom =
          (mapObj T' (PF.map v z)).iso.hom ≫
            ((SchemeMap u₀ ≫ r).app ⟨T'⟩).toFunctor.map
              (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hs)).hom
        rw [hmap_r]
        change (r.app ⟨T'⟩).toFunctor.map eF.hom.fst ≫
            (r.naturality v.toLoc).hom.toNatTrans.app (F.objOf x₁).fst ≫
            ((twoFibreProductStack B.toBase aS.map).toSchPseudofunctor.map v.toLoc).toFunctor.map
              ((F.objOf x₁).iso.hom ≫
                (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj h_eq1)).hom ≫
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app ⟨⟨s₁⟩⟩).hom) ≫
            ((SchemeMap u₀ ≫ r).naturality v.toLoc).inv.toNatTrans.app ⟨⟨s₁⟩⟩ =
          ((F.objOf x₂).iso.hom ≫
            (eqToIso (congrArg (t_VK.app ⟨T'⟩).toFunctor.obj h_eq2)).hom ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T'⟩)).app ⟨⟨s₂⟩⟩).hom) ≫
            ((SchemeMap u₀ ≫ r).app ⟨T'⟩).toFunctor.map
              (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hs)).hom
        rw [h_iso_app, h_iso_app, CategoryTheory.Functor.map_comp]
        have hw_eF' : (r.app ⟨T'⟩).toFunctor.map eF.hom.fst ≫
            (r.naturality v.toLoc).hom.toNatTrans.app (F.objOf x₁).fst ≫
            ((twoFibreProductStack B.toBase aS.map).toSchPseudofunctor.map v.toLoc).toFunctor.map
              (F.objOf x₁).iso.hom =
          (F.objOf x₂).iso.hom ≫ (t_VK.app ⟨T'⟩).toFunctor.map eF.hom.snd ≫
            (t_VK.naturality v.toLoc).hom.toNatTrans.app (F.objOf x₁).snd := by
          have h1 : (r.app ⟨T'⟩).toFunctor.map eF.hom.fst ≫
              ((TauCeti.Stack.twoFiberProduct.map.{1, 0} r t_VK v).obj (F.objOf x₁)).iso.hom =
            (F.objOf x₂).iso.hom ≫ (t_VK.app ⟨T'⟩).toFunctor.map eF.hom.snd := hw_eF
          rw [hmap_tVK] at h1
          have h_ih : (t_VK.naturality v.toLoc).inv.toNatTrans.app (F.objOf x₁).snd ≫
              (t_VK.naturality v.toLoc).hom.toNatTrans.app (F.objOf x₁).snd = 𝟙 _ :=
            (Cat.Hom.toNatIso (t_VK.naturality v.toLoc)).inv_hom_id_app (F.objOf x₁).snd
          calc _ = ((r.app ⟨T'⟩).toFunctor.map eF.hom.fst ≫
                  (r.naturality v.toLoc).hom.toNatTrans.app (F.objOf x₁).fst ≫
                  ((twoFibreProductStack B.toBase aS.map).toSchPseudofunctor.map v.toLoc).toFunctor.map
                    (F.objOf x₁).iso.hom) ≫ 𝟙 _ := (Category.comp_id _).symm
            _ = (((r.app ⟨T'⟩).toFunctor.map eF.hom.fst ≫
                  (r.naturality v.toLoc).hom.toNatTrans.app (F.objOf x₁).fst ≫
                  ((twoFibreProductStack B.toBase aS.map).toSchPseudofunctor.map v.toLoc).toFunctor.map
                    (F.objOf x₁).iso.hom) ≫
                  (t_VK.naturality v.toLoc).inv.toNatTrans.app (F.objOf x₁).snd) ≫
                  (t_VK.naturality v.toLoc).hom.toNatTrans.app (F.objOf x₁).snd := by
                simp only [Category.assoc, h_ih]; rfl
            _ = _ := by
                rw [show ((r.app ⟨T'⟩).toFunctor.map eF.hom.fst ≫
                    (r.naturality v.toLoc).hom.toNatTrans.app (F.objOf x₁).fst ≫
                    ((twoFibreProductStack B.toBase aS.map).toSchPseudofunctor.map v.toLoc).toFunctor.map
                      (F.objOf x₁).iso.hom) ≫
                    (t_VK.naturality v.toLoc).inv.toNatTrans.app (F.objOf x₁).snd =
                    (F.objOf x₂).iso.hom ≫ (t_VK.app ⟨T'⟩).toFunctor.map eF.hom.snd by
                  simpa only [Category.assoc] using h1, Category.assoc]
        have h_step := h_w_gen (F.objOf x₁).snd h_eq1 (F.objOf x₂).snd s₂ hs h_eq2 eF.hom.snd
        simp only [← Category.assoc]
        rw [show ((r.app ⟨T'⟩).toFunctor.map eF.hom.fst ≫
            (r.naturality v.toLoc).hom.toNatTrans.app (F.objOf x₁).fst) ≫
            ((twoFibreProductStack B.toBase aS.map).toSchPseudofunctor.map v.toLoc).toFunctor.map
              (F.objOf x₁).iso.hom =
            (F.objOf x₂).iso.hom ≫ (t_VK.app ⟨T'⟩).toFunctor.map eF.hom.snd ≫
            (t_VK.naturality v.toLoc).hom.toNatTrans.app (F.objOf x₁).snd by
          simpa only [Category.assoc] using hw_eF']
        simp only [Category.assoc]
        rw [h_step] }
  have hθ_PF_iso : IsIso θ_PF := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro T
    rw [CategoryTheory.isIso_iff_bijective]
    have hpbT := (IsPullback.of_hasPullback F.toBase (yoneda.map vK_pt)).map
      ((evaluation Scheme.{0}ᵒᵖ (Type 0)).obj T)
    constructor
    · intro z₁ z₂ hz
      obtain ⟨e⟩ := (R_r.pointOf_eq_iff).1 hz
      have hs_eq : (pullback.snd F.toBase (yoneda.map vK_pt)).app T z₁ =
          (pullback.snd F.toBase (yoneda.map vK_pt)).app T z₂ :=
        Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
      have hx_eq : (pullback.fst F.toBase (yoneda.map vK_pt)).app T z₁ =
          (pullback.fst F.toBase (yoneda.map vK_pt)).app T z₂ := by
        rw [← F.pointOf_objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z₁),
            ← F.pointOf_objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z₂)]
        apply (F.pointOf_eq_iff).2
        let c₁ := F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z₁)
        let c₂ := F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z₂)
        have hc_snd : c₁.snd = c₂.snd := by
          have h1 : c₁.snd.down.as = (pullback.snd F.toBase (yoneda.map vK_pt)).app T z₁ ≫ vK_pt :=
            (F.toBase_app T _).symm.trans (hPF_eq T z₁)
          have h2 : c₂.snd.down.as = (pullback.snd F.toBase (yoneda.map vK_pt)).app T z₂ ≫ vK_pt :=
            (F.toBase_app T _).symm.trans (hPF_eq T z₂)
          apply ULift.ext; apply Discrete.ext
          exact h1.trans (by rw [hs_eq]; exact h2.symm)
        refine ⟨CategoricalPullback.mkIso
          ⟨e.hom.fst, e.inv.fst, congrArg (·.fst) e.hom_inv_id, congrArg (·.fst) e.inv_hom_id⟩
          (eqToIso hc_snd) ?_⟩
        have hw := e.hom.w
        have hs_u : (⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z₁⟩⟩ :
            (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj ⟨T⟩) =
            ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z₂⟩⟩ :=
          congrArg (fun m => ULift.up (Discrete.mk m)) hs_eq
        have h_ms : e.hom.snd = (eqToIso hs_u).hom := ofPresheaf_hom_eq _ _
        have hnat_s :
            ((SchemeMap vK_pt ≫ t_VK).app ⟨T⟩).toFunctor.map (eqToIso hs_u).hom ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app
                ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z₂⟩⟩).hom =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app
              ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z₁⟩⟩).hom ≫
              ((SchemeMap u₀ ≫ r).app ⟨T⟩).toFunctor.map (eqToIso hs_u).hom :=
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).hom.naturality
            (eqToIso hs_u).hom
        change (r.app ⟨T⟩).toFunctor.map e.hom.fst ≫
            (c₂.iso.hom ≫ (eqToIso _).hom ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app
                ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z₂⟩⟩).hom) =
          (c₁.iso.hom ≫ (eqToIso _).hom ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app
              ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z₁⟩⟩).hom) ≫
          ((SchemeMap u₀ ≫ r).app ⟨T⟩).toFunctor.map e.hom.snd at hw
        rw [h_ms, Category.assoc, Category.assoc, ← hnat_s] at hw
        have hcancel := (cancel_mono
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app
            ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z₂⟩⟩).hom)).mp
          (by simpa only [← Category.assoc] using hw)
        have h_eq_c1 : c₁.snd =
            ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z₁ ≫ vK_pt⟩⟩ := by
          apply ULift.ext; apply Discrete.ext
          exact (F.toBase_app T _).symm.trans (hPF_eq T z₁)
        have h_eq_c2 : c₂.snd =
            ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z₂ ≫ vK_pt⟩⟩ := by
          apply ULift.ext; apply Discrete.ext
          exact (F.toBase_app T _).symm.trans (hPF_eq T z₂)
        have h_t_disc :
            (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj h_eq_c1)).hom ≫
              ((SchemeMap vK_pt ≫ t_VK).app ⟨T⟩).toFunctor.map (eqToIso hs_u).hom =
            (t_VK.app ⟨T⟩).toFunctor.map (eqToIso hc_snd).hom ≫
              (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj h_eq_c2)).hom := by
          have h_eq_t : ∀ {A B C : (schemeStack V_K).toSchPseudofunctor.obj ⟨T⟩}
              (hAB : A = B) (hBC : B = C) (hAC : A = C),
              (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj hAB)).hom ≫
                (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj hBC)).hom =
              (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj hAC)).hom := by
            rintro _ _ _ rfl rfl _; simp
          have h_map_eq : ∀ {A B : (schemeStack V_K).toSchPseudofunctor.obj ⟨T⟩} (h : A = B),
              (t_VK.app ⟨T⟩).toFunctor.map (eqToIso h).hom =
                (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj h)).hom := by
            rintro _ _ rfl; exact (t_VK.app ⟨T⟩).toFunctor.map_id _
          have h1 : ((SchemeMap vK_pt).app ⟨T⟩).toFunctor.map (eqToIso hs_u).hom =
              (eqToIso (congrArg (fun m => (⟨⟨m ≫ vK_pt⟩⟩ :
                (schemeStack V_K).toSchPseudofunctor.obj ⟨T⟩)) hs_eq)).hom :=
            ofPresheaf_hom_eq _ _
          have h2 := h_map_eq hc_snd
          have h3 := h_map_eq (congrArg (fun m => (⟨⟨m ≫ vK_pt⟩⟩ :
            (schemeStack V_K).toSchPseudofunctor.obj ⟨T⟩)) hs_eq)
          change (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj h_eq_c1)).hom ≫
              (t_VK.app ⟨T⟩).toFunctor.map
                (((SchemeMap vK_pt).app ⟨T⟩).toFunctor.map (eqToIso hs_u).hom) = _
          rw [h1, h2, h3,
            h_eq_t h_eq_c1
              (congrArg (fun m => (⟨⟨m ≫ vK_pt⟩⟩ :
                (schemeStack V_K).toSchPseudofunctor.obj ⟨T⟩)) hs_eq)
              (hc_snd.trans h_eq_c2),
            h_eq_t hc_snd h_eq_c2 (hc_snd.trans h_eq_c2)]
        rw [Category.assoc, Category.assoc, h_t_disc] at hcancel
        exact (cancel_mono (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj h_eq_c2)).hom).mp
          (by simpa only [← Category.assoc] using hcancel)
      exact ((Types.isPullback_iff _ _ _ _).mp hpbT).2.1 z₁ z₂ ⟨hx_eq, hs_eq⟩
    · intro y
      let c := R_r.objOf y
      let s : T.unop ⟶ Spec (CommRingCat.of K) := c.snd.down.as
      let dF_c : CategoricalPullback (r.app ⟨T⟩).toFunctor (t_VK.app ⟨T⟩).toFunctor :=
        ⟨c.fst, ⟨⟨s ≫ vK_pt⟩⟩,
          c.iso ≪≫ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app c.snd).symm⟩
      let x := F.pointOf dF_c
      have hx_base : F.toBase.app T x = s ≫ vK_pt := by
        rw [F.toBase_app]
        obtain ⟨e⟩ := F.objOf_pointOf_iso dF_c
        exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
      obtain ⟨z, hz1, hz2⟩ := Types.exists_of_isPullback hpbT x s hx_base
      refine ⟨z, ?_⟩
      change R_r.pointOf (mapObj T z) = y
      rw [← R_r.pointOf_objOf y]
      apply (R_r.pointOf_eq_iff).2
      have hF_z : F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z) ≅ dF_c := by
        rw [show (pullback.fst F.toBase (yoneda.map vK_pt)).app T z = x from hz1]
        exact (F.objOf_pointOf_iso dF_c).some
      have hs_z : (⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z⟩⟩ :
          (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj ⟨T⟩) = c.snd := by
        apply ULift.ext; apply Discrete.ext
        exact hz2
      refine ⟨CategoricalPullback.mkIso
        ⟨hF_z.hom.fst, hF_z.inv.fst, congrArg (·.fst) hF_z.hom_inv_id,
          congrArg (·.fst) hF_z.inv_hom_id⟩
        (eqToIso hs_z) ?_⟩
      have hw := hF_z.hom.w
      change (r.app ⟨T⟩).toFunctor.map hF_z.hom.fst ≫ c.iso.hom =
        ((F.objOf _).iso.hom ≫ (eqToIso _).hom ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app _).hom) ≫
        ((SchemeMap u₀ ≫ r).app ⟨T⟩).toFunctor.map (eqToIso hs_z).hom
      have hnat :
          ((SchemeMap vK_pt ≫ t_VK).app ⟨T⟩).toFunctor.map (eqToIso hs_z).hom ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app c.snd).hom =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).app
            ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z⟩⟩).hom ≫
            ((SchemeMap u₀ ≫ r).app ⟨T⟩).toFunctor.map (eqToIso hs_z).hom :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK ⟨T⟩)).hom.naturality
          (eqToIso hs_z).hom
      rw [Category.assoc, Category.assoc, ← hnat]
      have h_eq_z :
          (F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z)).snd =
            ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app T z ≫ vK_pt⟩⟩ := by
        apply ULift.ext; apply Discrete.ext
        exact (F.toBase_app T _).symm.trans (hPF_eq T z)
      have h_mid : (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj h_eq_z)).hom ≫
          ((SchemeMap vK_pt ≫ t_VK).app ⟨T⟩).toFunctor.map (eqToIso hs_z).hom =
          (t_VK.app ⟨T⟩).toFunctor.map hF_z.hom.snd := by
        have h1 : hF_z.hom.snd =
            (eqToIso h_eq_z).hom ≫ ((SchemeMap vK_pt).app ⟨T⟩).toFunctor.map (eqToIso hs_z).hom :=
          ofPresheaf_hom_eq _ _
        change (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj h_eq_z)).hom ≫
            (t_VK.app ⟨T⟩).toFunctor.map
              (((SchemeMap vK_pt).app ⟨T⟩).toFunctor.map (eqToIso hs_z).hom) = _
        rw [h1, CategoryTheory.Functor.map_comp]
        have h2 : ∀ {A B : (schemeStack V_K).toSchPseudofunctor.obj ⟨T⟩} (hAB : A = B),
            (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj hAB)).hom =
            (t_VK.app ⟨T⟩).toFunctor.map (eqToIso hAB).hom := by
          rintro _ _ rfl; exact ((t_VK.app ⟨T⟩).toFunctor.map_id _).symm
        rw [h2]
      rw [← Category.assoc (eqToIso (congrArg (t_VK.app ⟨T⟩).toFunctor.obj h_eq_z)).hom,
        h_mid, ← Category.assoc, ← hw]
      simp only [dF_c, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨asIso θ_PF, fun T z hs => rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem dimAt_pullback_smooth_lift_fibre
    {B : StackOver (Spec (CommRingCat.of ℂ))}
    (aS : SmoothAtlas (schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor)
    (aB : SmoothAtlas B.X.toSchPseudofunctor)
    (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack B.toBase aS.map))
    {V_K : Scheme.{0}}
    (t_VK : (schemeStack V_K).toSchPseudofunctor ⟶
      (twoFibreProductStack B.toBase aS.map).toSchPseudofunctor)
    {K : Type} [Field K] [IsAlgClosed K]
    (u₀ : Spec (CommRingCat.of K) ⟶ aB.U)
    (vK_pt : Spec (CommRingCat.of K) ⟶ V_K)
    (iso_tVK : SchemeMap vK_pt ≫ t_VK ≅ SchemeMap u₀ ≫ r)
    (F : SpaceRep r t_VK)
    (π : EtalePresentation F.space)
    (fU : π.U ⟶ V_K) (hfU_yon : yoneda.map fU = π.a ≫ F.toBase)
    (d_F : CategoricalPullback
      (r.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
      (t_VK.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor)
    (hd_F : d_F = ⟨⟨⟨u₀⟩⟩, ⟨⟨vK_pt⟩⟩,
      eqToIso (by
        change (r.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨u₀⟩⟩ =
          (r.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨𝟙 _ ≫ u₀⟩⟩
        rw [Category.id_comp]) ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK
        ⟨op (Spec (CommRingCat.of K))⟩)).app ⟨⟨𝟙 _⟩⟩).symm ≪≫
      eqToIso (by
        change (t_VK.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨𝟙 _ ≫ vK_pt⟩⟩ =
          (t_VK.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨vK_pt⟩⟩
        rw [Category.id_comp])⟩)
    (w₀ : Spec (CommRingCat.of K) ⟶ π.U)
    (hw₀ : π.a.app (op (Spec (CommRingCat.of K))) w₀ = F.pointOf d_F)
    (hw₀_fU : w₀ ≫ fU = vK_pt)
    {r₂ : ℕ}
    (R_r : SpaceRep r (SchemeMap u₀ ≫ r))
    (hr₂ : HasSpaceDimensionAt R_r.space
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
        R_r.pointOf ⟨⟨⟨u₀⟩⟩, ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩, Iso.refl _⟩⟩) r₂) :
    TauCeti.topologicalKrullDimAt ↥(pullback fU vK_pt)
      ((pullback.lift w₀ (𝟙 (Spec (CommRingCat.of K))) (by simp [hw₀_fU]) :
        Spec (CommRingCat.of K) ⟶ pullback fU vK_pt) (IsLocalRing.closedPoint K)) =
      ((r₂ : ℕ∞) : WithBot ℕ∞) := by
  classical
  let κ : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec (CommRingCat.of K))⟩
  let ξ_F : F.space.obj (op (Spec (CommRingCat.of K))) := F.pointOf d_F
  let P_f : Scheme.{0} := pullback fU vK_pt
  let pt_f : Spec (CommRingCat.of K) ⟶ P_f := pullback.lift w₀ (𝟙 _) (by simp [hw₀_fU])
  let PF := pullback F.toBase (yoneda.map vK_pt)
  have hPF_eq : ∀ (T : Scheme.{0}ᵒᵖ) (z : PF.obj T),
      F.toBase.app T ((pullback.fst F.toBase (yoneda.map vK_pt)).app T z) =
        ((pullback.snd F.toBase (yoneda.map vK_pt)).app T z) ≫ vK_pt := fun T z =>
    ConcreteCategory.congr_hom
      (congrArg (fun α : PF ⟶ yoneda.obj V_K => α.app T)
        (pullback.condition (f := F.toBase) (g := yoneda.map vK_pt))) z
  obtain ⟨θ_iso, hθ_app⟩ := pullback_toBase_iso_spaceRep aS aB r t_VK u₀ vK_pt iso_tVK F R_r
  have hPF_space : IsAlgebraicSpace PF := R_r.isAlgebraicSpace.of_iso θ_iso.symm
  have hψ_cond : (yoneda.map (pullback.fst fU vK_pt) ≫ π.a) ≫ F.toBase =
      yoneda.map (pullback.snd fU vK_pt) ≫ yoneda.map vK_pt := by
    rw [Category.assoc, ← hfU_yon, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition]
  let ψ : yoneda.obj P_f ⟶ PF :=
    pullback.lift (yoneda.map (pullback.fst fU vK_pt) ≫ π.a)
      (yoneda.map (pullback.snd fU vK_pt)) hψ_cond
  have hψ_pb : IsPullback (yoneda.map (pullback.fst fU vK_pt)) ψ π.a
      (pullback.fst F.toBase (yoneda.map vK_pt)) := by
    refine IsPullback.of_bot ?_ (pullback.lift_fst _ _ hψ_cond).symm
      (IsPullback.of_hasPullback F.toBase (yoneda.map vK_pt))
    rw [pullback.lift_snd]
    have h_yon_pb : IsPullback (yoneda.map (pullback.fst fU vK_pt))
        (yoneda.map (pullback.snd fU vK_pt)) (yoneda.map fU) (yoneda.map vK_pt) :=
      (IsPullback.of_hasPullback fU vK_pt).map yoneda
    rwa [hfU_yon] at h_yon_pb
  have hψ_etale : MorphismProperty.presheaf @Etale ψ := by
    have hbc : (MorphismProperty.presheaf @Etale.{0}).IsStableUnderBaseChange := by
      unfold MorphismProperty.presheaf
      exact MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale
    exact MorphismProperty.of_isPullback hψ_pb π.isEtaleAtlas.etale
  have hdim_PF : HasSpaceDimensionAt PF
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
        ψ.app (op (Spec (CommRingCat.of K))) pt_f⟩) r₂ := by
    have h1 := hasSpaceDimensionAt_of_presheaf_iso θ_iso.symm _ hr₂
    have hpt_PF : θ_iso.symm.hom.app (op (Spec (CommRingCat.of K)))
          (R_r.pointOf ⟨⟨⟨u₀⟩⟩, ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩, Iso.refl _⟩) =
        ψ.app (op (Spec (CommRingCat.of K))) pt_f := by
      have h_inj : Function.Injective (θ_iso.hom.app (op (Spec (CommRingCat.of K)))) :=
        (CategoryTheory.isIso_iff_bijective _).mp
          ((NatTrans.isIso_iff_isIso_app θ_iso.hom).mp inferInstance _) |>.1
      apply h_inj
      have h_li : θ_iso.hom.app (op (Spec (CommRingCat.of K)))
          (θ_iso.symm.hom.app (op (Spec (CommRingCat.of K)))
            (R_r.pointOf ⟨⟨⟨u₀⟩⟩, ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩, Iso.refl _⟩)) =
          R_r.pointOf ⟨⟨⟨u₀⟩⟩, ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩, Iso.refl _⟩ :=
        θ_iso.inv_hom_id_app_apply _ _
      rw [h_li]
      have h_eq_pt :
          (F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app
            (op (Spec (CommRingCat.of K))) (ψ.app _ pt_f))).snd =
          ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app
            (op (Spec (CommRingCat.of K))) (ψ.app _ pt_f) ≫ vK_pt⟩⟩ := by
        apply ULift.ext; apply Discrete.ext
        exact (F.toBase_app _ _).symm.trans (hPF_eq _ _)
      rw [hθ_app (op (Spec (CommRingCat.of K))) (ψ.app _ pt_f) h_eq_pt]
      apply (R_r.pointOf_eq_iff).2
      have hf1 : (pullback.fst F.toBase (yoneda.map vK_pt)).app (op (Spec (CommRingCat.of K)))
          (ψ.app (op (Spec (CommRingCat.of K))) pt_f) = ξ_F := by
        have hlift := ConcreteCategory.congr_hom
          (congrArg (fun α : yoneda.obj P_f ⟶ F.space => α.app (op (Spec (CommRingCat.of K))))
            (pullback.lift_fst _ _ hψ_cond)) pt_f
        change (pullback.fst F.toBase (yoneda.map vK_pt)).app (op (Spec (CommRingCat.of K)))
            (ψ.app (op (Spec (CommRingCat.of K))) pt_f) =
          π.a.app (op (Spec (CommRingCat.of K))) (pt_f ≫ pullback.fst fU vK_pt) at hlift
        rw [hlift, pullback.lift_fst, hw₀]
      have hs1 : (pullback.snd F.toBase (yoneda.map vK_pt)).app (op (Spec (CommRingCat.of K)))
          (ψ.app (op (Spec (CommRingCat.of K))) pt_f) = 𝟙 (Spec (CommRingCat.of K)) := by
        have hlift := ConcreteCategory.congr_hom
          (congrArg (fun α : yoneda.obj P_f ⟶ yoneda.obj (Spec (CommRingCat.of K)) =>
              α.app (op (Spec (CommRingCat.of K))))
            (pullback.lift_snd _ _ hψ_cond)) pt_f
        change (pullback.snd F.toBase (yoneda.map vK_pt)).app (op (Spec (CommRingCat.of K)))
            (ψ.app (op (Spec (CommRingCat.of K))) pt_f) =
          pt_f ≫ pullback.snd fU vK_pt at hlift
        rw [hlift, pullback.lift_snd]
      have hF_iso : F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app
          (op (Spec (CommRingCat.of K))) (ψ.app _ pt_f)) ≅ d_F := by
        rw [hf1]
        exact (F.objOf_pointOf_iso d_F).some
      subst hd_F
      refine ⟨(CategoricalPullback.mkIso
        (F := (r.app κ).toFunctor) (G := ((SchemeMap u₀ ≫ r).app κ).toFunctor)
        (x := ⟨(F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app
            (op (Spec (CommRingCat.of K))) (ψ.app _ pt_f))).fst,
          ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app
            (op (Spec (CommRingCat.of K))) (ψ.app _ pt_f)⟩⟩,
          (F.objOf ((pullback.fst F.toBase (yoneda.map vK_pt)).app
            (op (Spec (CommRingCat.of K))) (ψ.app _ pt_f))).iso ≪≫
            eqToIso (congrArg (t_VK.app κ).toFunctor.obj h_eq_pt) ≪≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK κ)).app
              ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app
                (op (Spec (CommRingCat.of K))) (ψ.app _ pt_f)⟩⟩⟩)
        (y := ⟨⟨⟨u₀⟩⟩, ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩, Iso.refl _⟩)
        ⟨hF_iso.hom.fst, hF_iso.inv.fst, congrArg (·.fst) hF_iso.hom_inv_id,
          congrArg (·.fst) hF_iso.inv_hom_id⟩
        (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hs1)) ?_).symm⟩
      have hw := hF_iso.hom.w
      have h_vK_id : (⟨⟨vK_pt⟩⟩ : (schemeStack V_K).toSchPseudofunctor.obj κ) = ⟨⟨𝟙 _ ≫ vK_pt⟩⟩ := by
        apply ULift.ext; apply Discrete.ext; exact (Category.id_comp vK_pt).symm
      have h_m : (t_VK.app κ).toFunctor.map hF_iso.hom.snd ≫
          (eqToIso (congrArg (t_VK.app κ).toFunctor.obj h_vK_id)).hom =
          (eqToIso (congrArg (t_VK.app κ).toFunctor.obj h_eq_pt)).hom ≫
            ((SchemeMap vK_pt ≫ t_VK).app κ).toFunctor.map
              (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hs1)).hom := by
        have h_disc : hF_iso.hom.snd ≫ (eqToIso h_vK_id).hom =
          (eqToIso h_eq_pt).hom ≫ ((SchemeMap vK_pt).app κ).toFunctor.map
            (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hs1)).hom :=
          ofPresheaf_hom_eq _ _
        have h2 : ∀ {A B : (schemeStack V_K).toSchPseudofunctor.obj κ} (hAB : A = B),
            (eqToIso (congrArg (t_VK.app κ).toFunctor.obj hAB)).hom =
            (t_VK.app κ).toFunctor.map (eqToIso hAB).hom := by
          rintro _ _ rfl; exact ((t_VK.app κ).toFunctor.map_id _).symm
        change (t_VK.app κ).toFunctor.map hF_iso.hom.snd ≫
            (eqToIso (congrArg (t_VK.app κ).toFunctor.obj h_vK_id)).hom =
          (eqToIso (congrArg (t_VK.app κ).toFunctor.obj h_eq_pt)).hom ≫
            (t_VK.app κ).toFunctor.map (((SchemeMap vK_pt).app κ).toFunctor.map
              (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hs1)).hom)
        rw [h2 h_vK_id, h2 h_eq_pt, ← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp, h_disc]
      have hnat :
          ((SchemeMap vK_pt ≫ t_VK).app κ).toFunctor.map
              (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hs1)).hom ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK κ)).app
              ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩).hom =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK κ)).app
            ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app (op (Spec (CommRingCat.of K)))
              (ψ.app (op (Spec (CommRingCat.of K))) pt_f)⟩⟩).hom ≫
            ((SchemeMap u₀ ≫ r).app κ).toFunctor.map
              (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hs1)).hom :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK κ)).hom.naturality
          (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hs1)).hom
      change (r.app κ).toFunctor.map hF_iso.hom.fst ≫ 𝟙 _ =
        ((F.objOf _).iso.hom ≫ (eqToIso (congrArg (t_VK.app κ).toFunctor.obj h_eq_pt)).hom ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK κ)).app
            ⟨⟨(pullback.snd F.toBase (yoneda.map vK_pt)).app (op (Spec (CommRingCat.of K)))
              (ψ.app (op (Spec (CommRingCat.of K))) pt_f)⟩⟩).hom) ≫
        ((SchemeMap u₀ ≫ r).app κ).toFunctor.map
          (eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hs1)).hom
      rw [Category.assoc, Category.assoc, ← hnat,
        ← Category.assoc (eqToIso (congrArg (t_VK.app κ).toFunctor.obj h_eq_pt)).hom, ← h_m,
        ← Category.assoc (F.objOf _).iso.hom, ← Category.assoc (F.objOf _).iso.hom]
      have hw' : (F.objOf _).iso.hom ≫ (t_VK.app κ).toFunctor.map hF_iso.hom.snd =
          (r.app κ).toFunctor.map hF_iso.hom.fst ≫
            (eqToIso (by
              change (r.app κ).toFunctor.obj ⟨⟨u₀⟩⟩ = (r.app κ).toFunctor.obj ⟨⟨𝟙 _ ≫ u₀⟩⟩
              rw [Category.id_comp]) ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK κ)).app ⟨⟨𝟙 _⟩⟩).symm ≪≫
            eqToIso (by
              change (t_VK.app κ).toFunctor.obj ⟨⟨𝟙 _ ≫ vK_pt⟩⟩ = (t_VK.app κ).toFunctor.obj ⟨⟨vK_pt⟩⟩
              rw [Category.id_comp])).hom := hw.symm
      rw [hw']
      simp only [Category.assoc]
      have h_dF_cancel :
          (eqToIso (by
            change (r.app κ).toFunctor.obj ⟨⟨u₀⟩⟩ = (r.app κ).toFunctor.obj ⟨⟨𝟙 _ ≫ u₀⟩⟩
            rw [Category.id_comp]) ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK κ)).app ⟨⟨𝟙 _⟩⟩).symm ≪≫
          eqToIso (by
            change (t_VK.app κ).toFunctor.obj ⟨⟨𝟙 _ ≫ vK_pt⟩⟩ = (t_VK.app κ).toFunctor.obj ⟨⟨vK_pt⟩⟩
            rw [Category.id_comp])).hom ≫
          (eqToIso (congrArg (t_VK.app κ).toFunctor.obj h_vK_id)).hom ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK κ)).app ⟨⟨𝟙 _⟩⟩).hom =
          (eqToIso (by
            change (r.app κ).toFunctor.obj ⟨⟨u₀⟩⟩ = (r.app κ).toFunctor.obj ⟨⟨𝟙 _ ≫ u₀⟩⟩
            rw [Category.id_comp])).hom := by
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        have h_canc : (eqToIso (congrArg (t_VK.app κ).toFunctor.obj h_vK_id.symm)).hom ≫
            (eqToIso (congrArg (t_VK.app κ).toFunctor.obj h_vK_id)).hom = 𝟙 _ := by simp
        rw [← Category.assoc (eqToIso _).hom
            (eqToIso (congrArg (t_VK.app κ).toFunctor.obj h_vK_id)).hom, h_canc]
        erw [Category.id_comp (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK κ)).app
          ⟨⟨𝟙 _⟩⟩).hom), Iso.inv_hom_id, Category.comp_id]
      rw [h_dF_cancel]
      have h_r_id : (eqToIso (by
          change (r.app κ).toFunctor.obj ⟨⟨u₀⟩⟩ = (r.app κ).toFunctor.obj ⟨⟨𝟙 _ ≫ u₀⟩⟩
          rw [Category.id_comp])).hom = 𝟙 ((r.app κ).toFunctor.obj ⟨⟨u₀⟩⟩) := by
        change (eqToIso (rfl : (r.app κ).toFunctor.obj ⟨⟨u₀⟩⟩ = (r.app κ).toFunctor.obj ⟨⟨u₀⟩⟩)).hom = _
        simp
      rw [h_r_id]
    rwa [hpt_PF] at h1
  have hdim_yon : HasSpaceDimensionAt (yoneda.obj P_f)
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), pt_f⟩) r₂ := by
    refine hasSpaceDimensionAt_of_etale_map hPF_space ψ (fun Z t => ?_) pt_f hdim_PF
    have hrep := hψ_etale.rep
    refine ⟨yoneda.obj (hrep.pullback t), hrep.fst t, yoneda.map (hrep.snd t),
      hrep.isPullback t, ⟨⟨_, 𝟙 _, EtaleAtlas.of_isIso _⟩, ?_⟩⟩
    have hs : Etale (hrep.snd t) := hψ_etale.property t _ _ (hrep.isPullback t)
    change Etale (yoneda.preimage (𝟙 _ ≫ yoneda.map (hrep.snd t)))
    rw [Category.id_comp, yoneda.preimage_map]
    exact hs
  refine spaceDimensionAnyPresentation (IsAlgebraicSpace.yoneda_obj P_f) hdim_yon
    ⟨P_f, 𝟙 _, EtaleAtlas.of_isIso _⟩ _ ?_
  rw [pointsMap_id, points_mk_spec_eq_schemePoint]

set_option backward.isDefEq.respectTransparency false in
private theorem hasSpaceDimensionAt_base_fibre_of_smooth_lift_space
    {B : StackOver (Spec (CommRingCat.of ℂ))}
    (aS : SmoothAtlas (schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor)
    (aB : SmoothAtlas B.X.toSchPseudofunctor)
    (sV : aS.U ⟶ Spec (CommRingCat.of ℂ))
    (iso_aS : SchemeMap sV ≅ aS.map)
    (k : aB.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ B.toBase)
    (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack B.toBase aS.map))
    (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} B.toBase aS.map ≅ aB.map)
    (eS : r ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} B.toBase aS.map ≅ SchemeMap k)
    {K : Type} [Field K] [IsAlgClosed K]
    (u₀ : Spec (CommRingCat.of K) ⟶ aB.U)
    (e_VK : (SchemeMap (pullback.snd sV ((u₀ ≫ k) ≫ sV)) ≫ (SchemeMap u₀ ≫ aB.map)) ≫ B.toBase ≅
      SchemeMap (pullback.fst sV ((u₀ ≫ k) ≫ sV)) ≫ aS.map)
    (F : SpaceRep r (TauCeti.Stack.twoFiberProduct.lift.{1, 0} B.toBase aS.map
      (SchemeMap (pullback.snd sV ((u₀ ≫ k) ≫ sV)) ≫ (SchemeMap u₀ ≫ aB.map))
      (SchemeMap (pullback.fst sV ((u₀ ≫ k) ≫ sV))) e_VK))
    (d_F : CategoricalPullback
      (r.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
      ((TauCeti.Stack.twoFiberProduct.lift.{1, 0} B.toBase aS.map
        (SchemeMap (pullback.snd sV ((u₀ ≫ k) ≫ sV)) ≫ (SchemeMap u₀ ≫ aB.map))
        (SchemeMap (pullback.fst sV ((u₀ ≫ k) ≫ sV))) e_VK).app
        ⟨op (Spec (CommRingCat.of K))⟩).toFunctor)
    (hd_F_fst : d_F.fst = ⟨⟨u₀⟩⟩)
    (hd_F_snd : d_F.snd = ⟨⟨pullback.lift (u₀ ≫ k) (𝟙 (Spec (CommRingCat.of K))) rfl⟩⟩)
    {m : ℕ}
    (hdim_F : HasSpaceDimensionAt F.space
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), F.pointOf d_F⟩) m) :
    ∃ (φ : (aB.map.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨u₀⟩⟩ ≅
        ((SchemeMap u₀ ≫ aB.map).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩)
      (R_U : SpaceRep aB.map (SchemeMap u₀ ≫ aB.map))
      (ξ_U : R_U.space.obj (op (Spec (CommRingCat.of K)))),
      Nonempty (R_U.objOf ξ_U ≅ ⟨⟨⟨u₀⟩⟩, ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩, φ⟩) ∧
      HasSpaceDimensionAt R_U.space
        (Points.mk ⟨Spec (CommRingCat.of K),
          IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ_U⟩) m := by
  classical
  let x : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor :=
    SchemeMap u₀ ≫ aB.map
  let xS : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℂ) := (u₀ ≫ k) ≫ sV
  let V_K : Scheme.{0} := pullback sV xS
  let pV : V_K ⟶ aS.U := pullback.fst sV xS
  let pK : V_K ⟶ Spec (CommRingCat.of K) := pullback.snd sV xS
  let vK_pt : Spec (CommRingCat.of K) ⟶ V_K := pullback.lift (u₀ ≫ k) (𝟙 _) rfl
  have hvK_pK : vK_pt ≫ pK = 𝟙 (Spec (CommRingCat.of K)) := pullback.lift_snd _ _ _
  let t_VK : (schemeStack V_K).toSchPseudofunctor ⟶
      (twoFibreProductStack B.toBase aS.map).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{1, 0} B.toBase aS.map
      (SchemeMap pK ≫ x) (SchemeMap pV) e_VK
  let κ : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec (CommRingCat.of K))⟩
  let fstF := TauCeti.Stack.twoFiberProduct.fst.{1, 0} r t_VK
  let sndF := TauCeti.Stack.twoFiberProduct.snd.{1, 0} r t_VK
  let eRU : fstF ≫ aB.map ≅ (sndF ≫ SchemeMap pK) ≫ x :=
    Bicategory.whiskerLeftIso fstF eB.symm ≪≫
    (Bicategory.associator fstF r
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} B.toBase aS.map)).symm ≪≫
    Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{1, 0} r t_VK)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} B.toBase aS.map) ≪≫
    Bicategory.associator sndF t_VK
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} B.toBase aS.map) ≪≫
    Bicategory.whiskerLeftIso sndF
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} B.toBase aS.map
        (SchemeMap pK ≫ x) (SchemeMap pV) e_VK) ≪≫
    (Bicategory.associator sndF (SchemeMap pK) x).symm
  let Φ_RU := TauCeti.Stack.twoFiberProduct.lift.{1, 0} aB.map x fstF (sndF ≫ SchemeMap pK) eRU
  have hΦ_RU : ∀ W : LocallyDiscrete Scheme.{0}ᵒᵖ, (Φ_RU.app W).toFunctor.IsEquivalence := by
    rintro ⟨T⟩
    let W : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨T⟩
    have hIsoRU : ∀ c : CategoricalPullback (r.app W).toFunctor (t_VK.app W).toFunctor,
        ((Φ_RU.app W).toFunctor.obj c).iso.hom =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB W)).app c.fst).inv ≫
            c.iso.hom.fst := by
      intro c
      change (eRU.hom.as.app W).toNatTrans.app c = _
      have h_lcf :
          ((TauCeti.Stack.twoFiberProduct.liftCompFst B.toBase aS.map
              (SchemeMap pK ≫ x) (SchemeMap pV) e_VK).hom.as.app W).toNatTrans.app
            ((sndF.app W).toFunctor.obj c) = 𝟙 _ := rfl
      simp only [eRU, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
        Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        Pseudofunctor.StrongTrans.whiskerRight_as_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app,
        Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom, Cat.associator_inv, Cat.Hom₂.id_app,
        Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app, h_lcf,
        Cat.Hom.comp_toFunctor, Functor.comp_obj]
      repeat first | erw [Category.id_comp] | erw [Category.comp_id]
      rfl
    have hFaithful : (Φ_RU.app W).toFunctor.Faithful :=
      ⟨fun _ => CategoricalPullback.hom_ext (ofPresheaf_hom_eq _ _) (ofPresheaf_hom_eq _ _)⟩
    have hFull : (Φ_RU.app W).toFunctor.Full := by
      refine Functor.Full.mk (fun {c₁ c₂} m => ?_)
      have hf : c₁.fst = c₂.fst := by
        apply ULift.ext; apply Discrete.ext
        exact Pseudofunctor.ofPresheaf.eq_of_hom m.fst
      have hs : c₁.snd = c₂.snd := by
        have h_pK : c₁.snd.down.as ≫ pK = c₂.snd.down.as ≫ pK :=
          Pseudofunctor.ofPresheaf.eq_of_hom m.snd
        have h_pV : c₁.snd.down.as ≫ pV = c₂.snd.down.as ≫ pV := by
          have h1 : (r.app W).toFunctor.obj c₁.fst = (r.app W).toFunctor.obj c₂.fst := by rw [hf]
          have h1s : ((r.app W).toFunctor.obj c₁.fst).snd.down.as =
              ((t_VK.app W).toFunctor.obj c₁.snd).snd.down.as :=
            Pseudofunctor.ofPresheaf.eq_of_hom c₁.iso.hom.snd
          have h2s : ((r.app W).toFunctor.obj c₂.fst).snd.down.as =
              ((t_VK.app W).toFunctor.obj c₂.snd).snd.down.as :=
            Pseudofunctor.ofPresheaf.eq_of_hom c₂.iso.hom.snd
          exact h1s.symm.trans ((congrArg (fun z => z.snd.down.as) h1).trans h2s)
        apply ULift.ext; apply Discrete.ext
        exact pullback.hom_ext h_pV h_pK
      refine ⟨CategoricalPullback.mkIso (eqToIso hf) (eqToIso hs) ?_ |>.hom,
        CategoricalPullback.hom_ext (ofPresheaf_hom_eq _ _) (ofPresheaf_hom_eq _ _)⟩
      apply CategoricalPullback.hom_ext
      · have hw := m.w
        rw [hIsoRU c₁, hIsoRU c₂] at hw
        have hm_f : m.fst = (eqToIso hf).hom := ofPresheaf_hom_eq _ _
        have hm_s : m.snd = ((SchemeMap pK).app W).toFunctor.map (eqToIso hs).hom :=
          ofPresheaf_hom_eq _ _
        have hnat : (aB.map.app W).toFunctor.map (eqToIso hf).hom ≫
              ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB W)).app c₂.fst).inv =
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB W)).app c₁.fst).inv ≫
              ((r.app W).toFunctor.map (eqToIso hf).hom).fst :=
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB W)).inv.naturality (eqToIso hf).hom
        change (aB.map.app W).toFunctor.map m.fst ≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB W)).app c₂.fst).inv ≫
              c₂.iso.hom.fst =
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB W)).app c₁.fst).inv ≫
              c₁.iso.hom.fst) ≫
            (x.app W).toFunctor.map m.snd at hw
        rw [hm_f, hm_s, ← Category.assoc, hnat, Category.assoc, Category.assoc] at hw
        exact (cancel_epi
          (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB W)).app c₁.fst).inv)).mp hw
      · exact ofPresheaf_hom_eq _ _
    have hEss : (Φ_RU.app W).toFunctor.EssSurj := by
      refine ⟨fun c' => ?_⟩
      let a : T.unop ⟶ aB.U := c'.fst.down.as
      let s : T.unop ⟶ Spec (CommRingCat.of K) := c'.snd.down.as
      have h_eq : (a ≫ k) ≫ sV = s ≫ xS := by
        have h1 : ((B.toBase.app W).toFunctor.obj ((aB.map.app W).toFunctor.obj ⟨⟨a⟩⟩)) ≅
            ((B.toBase.app W).toFunctor.obj ((x.app W).toFunctor.obj ⟨⟨s⟩⟩)) :=
          (B.toBase.app W).toFunctor.mapIso c'.iso
        have h2 := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app ⟨⟨a⟩⟩) ≪≫ h1 ≪≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app ⟨⟨s ≫ u₀⟩⟩).symm
        have h3 := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_aS W)).app ⟨⟨a ≫ k⟩⟩) ≪≫
          h2 ≪≫ ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_aS W)).app ⟨⟨(s ≫ u₀) ≫ k⟩⟩).symm
        have heq := Pseudofunctor.ofPresheaf.eq_of_hom h3.hom
        change (a ≫ k) ≫ sV = ((s ≫ u₀) ≫ k) ≫ sV at heq
        simpa [xS, Category.assoc] using heq
      let w : T.unop ⟶ V_K := pullback.lift (a ≫ k) s h_eq
      let eB_a := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB W)).app ⟨⟨a⟩⟩
      let eS_a := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eS W)).app ⟨⟨a⟩⟩
      let c_iso : (r.app W).toFunctor.obj ⟨⟨a⟩⟩ ≅ (t_VK.app W).toFunctor.obj ⟨⟨w⟩⟩ :=
        CategoricalPullback.mkIso
          (eB_a ≪≫ c'.iso ≪≫ eqToIso (by
            change (x.app W).toFunctor.obj ⟨⟨s⟩⟩ = (x.app W).toFunctor.obj ⟨⟨w ≫ pK⟩⟩
            simp [w, pK]))
          (eS_a ≪≫ eqToIso (by
            change (⟨⟨a ≫ k⟩⟩ : (schemeStack aS.U).toSchPseudofunctor.obj W) = ⟨⟨w ≫ pV⟩⟩
            simp [w, pV]))
          (ofPresheaf_hom_eq _ _)
      let c : CategoricalPullback (r.app W).toFunctor (t_VK.app W).toFunctor :=
        ⟨⟨⟨a⟩⟩, ⟨⟨w⟩⟩, c_iso⟩
      have hwk : (⟨⟨w ≫ pK⟩⟩ : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj W) =
          ⟨⟨s⟩⟩ := by
        apply ULift.ext; apply Discrete.ext; exact pullback.lift_snd _ _ _
      refine ⟨c, ⟨CategoricalPullback.mkIso (Iso.refl _) (eqToIso hwk) ?_⟩⟩
      change (aB.map.app W).toFunctor.map (𝟙 _) ≫ c'.iso.hom =
        ((Φ_RU.app W).toFunctor.obj c).iso.hom ≫ (x.app W).toFunctor.map (eqToIso hwk).hom
      rw [hIsoRU c, CategoryTheory.Functor.map_id, Category.id_comp]
      change c'.iso.hom = (eB_a.inv ≫ eB_a.hom ≫ c'.iso.hom ≫
        (eqToIso (congrArg (x.app W).toFunctor.obj hwk.symm)).hom) ≫
        (x.app W).toFunctor.map (eqToIso hwk).hom
      rw [← Category.assoc eB_a.inv, Iso.inv_hom_id, Category.id_comp, Category.assoc]
      have h_x_canc : ∀ {A B : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj W}
          (h : A = B),
          (eqToIso (congrArg (x.app W).toFunctor.obj h.symm)).hom ≫
            (x.app W).toFunctor.map (eqToIso h).hom = 𝟙 _ := by
        rintro _ _ rfl; simp
      rw [h_x_canc hwk]
      exact (Category.comp_id _).symm
    exact { faithful := hFaithful, full := hFull, essSurj := hEss }
  obtain ⟨R_U, -⟩ := ((isRepresentableWith_iff _).mp aB.isSmooth).2.2 (Spec (CommRingCat.of K)) x
  obtain ⟨θ_U, hθ_U_iso, hθ_U_app⟩ := exists_spaceRep_iso_of_fibre_equiv Φ_RU hΦ_RU F R_U
  let d_U := (Φ_RU.app κ).toFunctor.obj d_F
  let ξ_U : R_U.space.obj (op (Spec (CommRingCat.of K))) := R_U.pointOf d_U
  have hd_U_fst : d_U.fst = ⟨⟨u₀⟩⟩ := hd_F_fst
  have hd_U_snd : d_U.snd = ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩ := by
    change ((SchemeMap pK).app κ).toFunctor.obj d_F.snd = _
    rw [hd_F_snd]
    change (⟨⟨vK_pt ≫ pK⟩⟩ : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj κ) = _
    rw [hvK_pK]
  let φ : (aB.map.app κ).toFunctor.obj ⟨⟨u₀⟩⟩ ≅
      (x.app κ).toFunctor.obj ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩ :=
    eqToIso (congrArg (aB.map.app κ).toFunctor.obj hd_U_fst.symm) ≪≫
      d_U.iso ≪≫ eqToIso (congrArg (x.app κ).toFunctor.obj hd_U_snd)
  refine ⟨φ, R_U, ξ_U, ?_, ?_⟩
  · obtain ⟨e⟩ := R_U.objOf_pointOf_iso d_U
    refine ⟨e ≪≫ CategoricalPullback.mkIso (eqToIso hd_U_fst) (eqToIso hd_U_snd) ?_⟩
    change (aB.map.app κ).toFunctor.map (eqToIso hd_U_fst).hom ≫ φ.hom =
      d_U.iso.hom ≫ (x.app κ).toFunctor.map (eqToIso hd_U_snd).hom
    have h_eq_aB : ∀ {A B : (schemeStack aB.U).toSchPseudofunctor.obj κ} (h : A = B),
        (aB.map.app κ).toFunctor.map (eqToIso h).hom ≫
          (eqToIso (congrArg (aB.map.app κ).toFunctor.obj h.symm)).hom = 𝟙 _ := by
      rintro _ _ rfl; simp
    have h_eq_map : ∀ {A B : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj κ}
        (h : A = B),
        (eqToIso (congrArg (x.app κ).toFunctor.obj h)).hom =
          (x.app κ).toFunctor.map (eqToIso h).hom := by
      rintro _ _ rfl; exact ((x.app κ).toFunctor.map_id _).symm
    simp only [φ, Iso.trans_hom, ← Category.assoc, h_eq_aB hd_U_fst, Category.id_comp]
    exact congrArg (d_U.iso.hom ≫ ·) (h_eq_map hd_U_snd)
  · have hdim_U := hasSpaceDimensionAt_of_presheaf_iso (asIso θ_U) (F.pointOf d_F) hdim_F
    have hpt_U : (asIso θ_U).hom.app (op (Spec (CommRingCat.of K))) (F.pointOf d_F) = ξ_U := by
      rw [asIso_hom, hθ_U_app]
      apply (R_U.pointOf_eq_iff).2
      obtain ⟨e⟩ := F.objOf_pointOf_iso d_F
      exact ⟨(Φ_RU.app κ).toFunctor.mapIso e⟩
    rwa [hpt_U] at hdim_U

set_option backward.isDefEq.respectTransparency false in
/-- Given a smooth atlas lift `r : aB.U ⟶ B ×_{Spec ℂ} aS.U`, if the base change
`V_K = aS.U ×_{Spec ℂ} Spec K` has local dimension `b` at `(u₀ ≫ k, id)` and the fibre of `r`
over `u₀ ≫ r` has space dimension `r₂` at `(u₀, id, refl)`, then the fibre of `aB.map` over
`u₀ ≫ aB.map` has space dimension `r₂ + b` at a lift of `u₀`. -/
theorem hasSpaceDimensionAt_atlas_fibre_of_smooth_lift
    {B : StackOver (Spec (CommRingCat.of ℂ))}
    (aS : SmoothAtlas (schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor)
    (aB : SmoothAtlas B.X.toSchPseudofunctor)
    (sV : aS.U ⟶ Spec (CommRingCat.of ℂ)) [Smooth sV]
    (iso_aS : SchemeMap sV ≅ aS.map)
    (k : aB.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ B.toBase)
    (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack B.toBase aS.map))
    (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} B.toBase aS.map ≅ aB.map)
    (eS : r ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} B.toBase aS.map ≅ SchemeMap k)
    (hrSm : IsRepresentableWith (HoldsViaSome @Smooth) r)
    {K : Type} [Field K] [IsAlgClosed K]
    (u₀ : Spec (CommRingCat.of K) ⟶ aB.U)
    {b r₂ : ℕ}
    (hVK : TauCeti.topologicalKrullDimAt ↥(pullback sV ((u₀ ≫ k) ≫ sV))
      ((pullback.lift (u₀ ≫ k) (𝟙 (Spec (CommRingCat.of K))) rfl :
        Spec (CommRingCat.of K) ⟶ pullback sV ((u₀ ≫ k) ≫ sV)) (IsLocalRing.closedPoint K)) =
      ((b : ℕ∞) : WithBot ℕ∞))
    (R_r : SpaceRep r (SchemeMap u₀ ≫ r))
    (hr₂ : HasSpaceDimensionAt R_r.space
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
        R_r.pointOf ⟨⟨⟨u₀⟩⟩, ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩, Iso.refl _⟩⟩) r₂) :
    ∃ (φ : (aB.map.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj ⟨⟨u₀⟩⟩ ≅
        ((SchemeMap u₀ ≫ aB.map).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩)
      (R_U : SpaceRep aB.map (SchemeMap u₀ ≫ aB.map))
      (ξ_U : R_U.space.obj (op (Spec (CommRingCat.of K)))),
      Nonempty (R_U.objOf ξ_U ≅ ⟨⟨⟨u₀⟩⟩, ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩, φ⟩) ∧
      HasSpaceDimensionAt R_U.space
        (Points.mk ⟨Spec (CommRingCat.of K),
          IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ_U⟩) (r₂ + b) := by
  classical
  let x : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor :=
    SchemeMap u₀ ≫ aB.map
  let xS : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of ℂ) := (u₀ ≫ k) ≫ sV
  let V_K : Scheme.{0} := pullback sV xS
  let pV : V_K ⟶ aS.U := pullback.fst sV xS
  let pK : V_K ⟶ Spec (CommRingCat.of K) := pullback.snd sV xS
  let vK_pt : Spec (CommRingCat.of K) ⟶ V_K := pullback.lift (u₀ ≫ k) (𝟙 _) rfl
  have hvK_pV : vK_pt ≫ pV = u₀ ≫ k := pullback.lift_fst _ _ _
  have hvK_pK : vK_pt ≫ pK = 𝟙 (Spec (CommRingCat.of K)) := pullback.lift_snd _ _ _
  -- Step 1: Build `t_VK : schemeStack V_K ⟶ twoFibreProductStack B.toBase aS.map`.
  let e_VK : (SchemeMap pK ≫ x) ≫ B.toBase ≅ SchemeMap pV ≫ aS.map := by
    refine strongTrans_iso_of_schemeStack_id _ _ ?_
    let W : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op V_K⟩
    let idV : (schemeStack V_K).toSchPseudofunctor.obj W := ⟨⟨𝟙 V_K⟩⟩
    have h1 : (((SchemeMap pK ≫ x) ≫ B.toBase).app W).toFunctor.obj idV ≅
        ((SchemeMap (pK ≫ u₀ ≫ k) ≫ aS.map).app W).toFunctor.obj idV := by
      let c1 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm W)).app
        ⟨⟨pK ≫ u₀⟩⟩
      refine eqToIso ?_ ≪≫ c1.symm ≪≫ eqToIso ?_
      · apply congrArg (B.toBase.app W).toFunctor.obj
        apply congrArg (aB.map.app W).toFunctor.obj
        apply ULift.ext; apply Discrete.ext
        change (𝟙 V_K ≫ pK) ≫ u₀ = pK ≫ u₀
        rw [Category.id_comp]
      · apply congrArg (aS.map.app W).toFunctor.obj
        apply ULift.ext; apply Discrete.ext
        change (pK ≫ u₀) ≫ k = 𝟙 V_K ≫ pK ≫ u₀ ≫ k
        rw [Category.id_comp, Category.assoc]
    have h2 : ((SchemeMap (pK ≫ u₀ ≫ k) ≫ aS.map).app W).toFunctor.obj idV ≅
        ((SchemeMap pV ≫ aS.map).app W).toFunctor.obj idV := by
      let i1 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_aS W)).app
        ⟨⟨𝟙 V_K ≫ pK ≫ u₀ ≫ k⟩⟩
      let i2 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_aS W)).app
        ⟨⟨𝟙 V_K ≫ pV⟩⟩
      refine i1.symm ≪≫ eqToIso ?_ ≪≫ i2
      apply ULift.ext; apply Discrete.ext
      change (𝟙 V_K ≫ pK ≫ u₀ ≫ k) ≫ sV = (𝟙 V_K ≫ pV) ≫ sV
      simp only [Category.id_comp, Category.assoc]
      exact (pullback.condition (f := sV) (g := xS)).symm
    exact h1 ≪≫ h2
  let t_VK : (schemeStack V_K).toSchPseudofunctor ⟶
      (twoFibreProductStack B.toBase aS.map).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{1, 0} B.toBase aS.map
      (SchemeMap pK ≫ x) (SchemeMap pV) e_VK
  -- Step 2: Build `iso_tVK : SchemeMap vK_pt ≫ t_VK ≅ SchemeMap u₀ ≫ r`.
  let κ : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec (CommRingCat.of K))⟩
  let iso_tVK : SchemeMap vK_pt ≫ t_VK ≅ SchemeMap u₀ ≫ r := by
    refine strongTrans_iso_of_schemeStack_id _ _ ?_
    let eB_u := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB κ)).app ⟨⟨𝟙 _ ≫ u₀⟩⟩
    let eS_u := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eS κ)).app ⟨⟨𝟙 _ ≫ u₀⟩⟩
    let fstIso : (((SchemeMap vK_pt ≫ t_VK).app κ).toFunctor.obj ⟨⟨𝟙 _⟩⟩).fst ≅
        (((SchemeMap u₀ ≫ r).app κ).toFunctor.obj ⟨⟨𝟙 _⟩⟩).fst :=
      eqToIso (by
        change (aB.map.app κ).toFunctor.obj ⟨⟨(𝟙 _ ≫ vK_pt) ≫ pK ≫ u₀⟩⟩ =
          (aB.map.app κ).toFunctor.obj ⟨⟨𝟙 _ ≫ u₀⟩⟩
        rw [Category.id_comp, Category.id_comp, ← Category.assoc, hvK_pK, Category.id_comp]) ≪≫
      eB_u.symm
    let sndIso : (((SchemeMap vK_pt ≫ t_VK).app κ).toFunctor.obj ⟨⟨𝟙 _⟩⟩).snd ≅
        (((SchemeMap u₀ ≫ r).app κ).toFunctor.obj ⟨⟨𝟙 _⟩⟩).snd :=
      eqToIso (by
        change (⟨⟨(𝟙 _ ≫ vK_pt) ≫ pV⟩⟩ : (schemeStack aS.U).toSchPseudofunctor.obj κ) =
          ⟨⟨(𝟙 _ ≫ u₀) ≫ k⟩⟩
        rw [Category.id_comp, Category.id_comp, hvK_pV]) ≪≫
      eS_u.symm
    exact CategoricalPullback.mkIso fstIso sndIso (ofPresheaf_hom_eq _ _)
  -- Step 3: Represent `r ×_{B ×_S aS.U} V_K` by `F` with smooth étale presentation `π`.
  obtain ⟨F, π, hπSm⟩ := ((isRepresentableWith_iff _).mp hrSm).2.2 V_K t_VK
  let fU : π.U ⟶ V_K := yoneda.preimage (π.a ≫ F.toBase)
  have hfU_yon : yoneda.map fU = π.a ≫ F.toBase := yoneda.map_preimage _
  have : Smooth fU := hπSm
  have : Smooth pK :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback sV xS) inferInstance
  have : LocallyOfFiniteType pK := inferInstance
  have : IsLocallyNoetherian V_K := LocallyOfFiniteType.isLocallyNoetherian pK
  have : LocallyOfFiniteType fU := inferInstance
  have : IsLocallyNoetherian π.U := LocallyOfFiniteType.isLocallyNoetherian fU
  let d_F : CategoricalPullback (r.app κ).toFunctor (t_VK.app κ).toFunctor :=
    ⟨⟨⟨u₀⟩⟩, ⟨⟨vK_pt⟩⟩,
      eqToIso (by
        change (r.app κ).toFunctor.obj ⟨⟨u₀⟩⟩ = (r.app κ).toFunctor.obj ⟨⟨𝟙 _ ≫ u₀⟩⟩
        rw [Category.id_comp]) ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iso_tVK κ)).app ⟨⟨𝟙 _⟩⟩).symm ≪≫
      eqToIso (by
        change (t_VK.app κ).toFunctor.obj ⟨⟨𝟙 _ ≫ vK_pt⟩⟩ = (t_VK.app κ).toFunctor.obj ⟨⟨vK_pt⟩⟩
        rw [Category.id_comp])⟩
  let ξ_F : F.space.obj (op (Spec (CommRingCat.of K))) := F.pointOf d_F
  obtain ⟨w₀, hw₀⟩ := algebraicallyClosedEtalePresentationPoint K π ξ_F
  have hw₀_fU : w₀ ≫ fU = vK_pt := by
    have h1 : (yoneda.map fU).app (op (Spec (CommRingCat.of K))) w₀ =
        F.toBase.app (op (Spec (CommRingCat.of K))) ξ_F := by
      rw [hfU_yon]
      change F.toBase.app _ (π.a.app _ w₀) = _
      erw [hw₀]
      rfl
    have h2 : F.toBase.app (op (Spec (CommRingCat.of K))) ξ_F = vK_pt := by
      rw [F.toBase_app]
      obtain ⟨e⟩ := F.objOf_pointOf_iso d_F
      exact Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
    exact h1.trans h2
  -- Step 4: Fibre dimension of `fU` at `vK_pt` is `r₂`.
  let P_f : Scheme.{0} := pullback fU vK_pt
  let pt_f : Spec (CommRingCat.of K) ⟶ P_f := pullback.lift w₀ (𝟙 _) (by simp [hw₀_fU])
  have hdim_Pf : TauCeti.topologicalKrullDimAt P_f (pt_f (IsLocalRing.closedPoint K)) =
      ((r₂ : ℕ∞) : WithBot ℕ∞) :=
    dimAt_pullback_smooth_lift_fibre aS aB r t_VK u₀ vK_pt iso_tVK F π fU hfU_yon
      d_F rfl w₀ hw₀ hw₀_fU R_r hr₂
  -- Step 5: Smooth dimension formula on `fU : π.U ⟶ V_K`.
  have hdim_πU : TauCeti.topologicalKrullDimAt π.U (w₀ (IsLocalRing.closedPoint K)) =
      (((r₂ + b : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    have hsm_dim : TauCeti.topologicalKrullDimAt π.U (w₀ (IsLocalRing.closedPoint K)) =
        TauCeti.topologicalKrullDimAt V_K (fU (w₀ (IsLocalRing.closedPoint K))) +
          TauCeti.topologicalKrullDimAt (fU.fiber (fU (w₀ (IsLocalRing.closedPoint K))))
            (fU.asFiber (w₀ (IsLocalRing.closedPoint K))) := by
      simp only [tauCeti_topologicalKrullDimAt_eq_stacks]
      exact Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_add_topologicalKrullDimAt_fiber_of_smooth
        fU (w₀ (IsLocalRing.closedPoint K))
    have h_img : fU (w₀ (IsLocalRing.closedPoint K)) = vK_pt (IsLocalRing.closedPoint K) := by
      change (w₀ ≫ fU) (IsLocalRing.closedPoint K) = _
      rw [hw₀_fU]
    have h_fib : TauCeti.topologicalKrullDimAt (fU.fiber (fU (w₀ (IsLocalRing.closedPoint K))))
          (fU.asFiber (w₀ (IsLocalRing.closedPoint K))) =
        TauCeti.topologicalKrullDimAt P_f (pt_f (IsLocalRing.closedPoint K)) := by
      simp only [tauCeti_topologicalKrullDimAt_eq_stacks]
      exact (HodgeAtoms.Stack.dimAt_pullback_eq_fibre fU vK_pt (w₀ (IsLocalRing.closedPoint K))
        (pt_f (IsLocalRing.closedPoint K)) (by
          change (pt_f ≫ pullback.fst fU vK_pt) (IsLocalRing.closedPoint K) = _
          simp [pt_f])).symm
    rw [hsm_dim, h_fib, h_img, hVK, hdim_Pf]
    push_cast
    rw [add_comm]
  have hdim_F : HasSpaceDimensionAt F.space
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ_F⟩) (r₂ + b) := by
    refine ⟨π, w₀ (IsLocalRing.closedPoint K), ?_, hdim_πU⟩
    have hsq : yoneda.map w₀ ≫ π.a =
        yoneda.map (𝟙 (Spec (CommRingCat.of K))) ≫ yonedaEquiv.symm ξ_F := by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
      exact hw₀
    exact points_map_schemePoint_of_square π.a ξ_F w₀ (𝟙 _) hsq (IsLocalRing.closedPoint K)
  -- Step 6: Transport space dimension from `F` to `R_U`.
  exact hasSpaceDimensionAt_base_fibre_of_smooth_lift_space aS aB sV iso_aS k comm
    r eB eS u₀ e_VK F d_F rfl rfl hdim_F

end HodgeAtoms.Stack
