module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.pullback_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import TauCeti.CategoryTheory.Sites.Descent.Discrete.TwoFiberProduct

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

universe u

private lemma discreteHom_eq_bc {α : Type u} {a b : ULift.{u + 1} (Discrete α)} (f g : a ⟶ b) :
    f = g := by
  cases f with | mk f => cases g with | mk g =>
  congr

private lemma discreteEq_of_hom_bc {α : Type u} {a b : ULift.{u + 1} (Discrete α)} (f : a ⟶ b) :
    a = b := by
  cases a with | up a => cases b with | up b =>
  cases a with | mk a => cases b with | mk b =>
  cases f with | mk f => cases f; rfl

/-- The comparison from `S ×_W h_U` pulled back along `u : V ⟶ U` (i.e. the 2-fibre product of
`R.toBase` and `h_u`) to `S ×_W h_V` for the composite leg, induced by `R`. -/
private noncomputable def schemeBaseChangeLift {S W : StackInGroupoids.{u}}
    (ν : StackInGroupoids.Hom S W) {U V : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep ν p) (u : V ⟶ U) :
    (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} R.toBase)
      (HodgeAtoms.schemeStackMap u)).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν
        ((HodgeAtoms.schemeStackMap u).vcomp p)) := by
  classical
  let hDfst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} R.toBase)
    (HodgeAtoms.schemeStackMap u)
  let hDsnd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} R.toBase)
    (HodgeAtoms.schemeStackMap u)
  let hPfst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν p
  let hPsnd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν p
  let hFirstProjection := hDfst ≫ (R.bicategoricalEquivalence.hom ≫ hPfst)
  let hPcomm := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} ν p
  let hDcomm := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
    (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} R.toBase)
    (HodgeAtoms.schemeStackMap u)
  let hCell : hFirstProjection ≫ ν ≅ hDsnd ≫ ((HodgeAtoms.schemeStackMap u).vcomp p) :=
    (α_ hDfst (R.bicategoricalEquivalence.hom ≫ hPfst) ν) ≪≫
      Bicategory.whiskerLeftIso hDfst (α_ R.bicategoricalEquivalence.hom hPfst ν) ≪≫
      Bicategory.whiskerLeftIso hDfst
        (Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom hPcomm) ≪≫
      Bicategory.whiskerLeftIso hDfst
        ((α_ R.bicategoricalEquivalence.hom hPsnd p).symm) ≪≫
      Bicategory.whiskerLeftIso hDfst
        (Bicategory.whiskerRightIso R.bicategoricalEquivalenceToBase p) ≪≫
      (α_ hDfst (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} R.toBase) p).symm ≪≫
      Bicategory.whiskerRightIso hDcomm p ≪≫
      α_ hDsnd (HodgeAtoms.schemeStackMap u) p
  exact TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ν
    ((HodgeAtoms.schemeStackMap u).vcomp p) hFirstProjection hDsnd hCell

private lemma schemeBaseChangeLift_iso_eq {S W : StackInGroupoids.{u}}
    (ν : StackInGroupoids.Hom S W) {U V : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep ν p) (u : V ⟶ U)
    (b : Scheme.{u}ᵒᵖ)
    (x : Limits.CategoricalPullback
      ((CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} R.toBase).app ⟨b⟩).toFunctor
      ((HodgeAtoms.schemeStackMap u).app ⟨b⟩).toFunctor)
    (hru : ((R.equiv b).obj x.fst).snd =
      ((HodgeAtoms.schemeStackMap u).app ⟨b⟩).toFunctor.obj x.snd) :
    (((schemeBaseChangeLift ν p R u).app ⟨b⟩).toFunctor.obj x).iso.hom =
      ((R.equiv b).obj x.fst).iso.hom ≫
        (p.app ⟨b⟩).toFunctor.map (eqToHom hru) := by
  dsimp only [schemeBaseChangeLift, TauCeti.Stack.twoFiberProduct.lift,
    TauCeti.Stack.twoFiberProduct.liftApp, TauCeti.Stack.twoFiberProduct.liftIso]
  change 𝟙 _ ≫ 𝟙 _ ≫ ((R.equiv b).obj x.fst).iso.hom ≫ 𝟙 _ ≫
      (p.app ⟨b⟩).toFunctor.map _ ≫ 𝟙 _ ≫ (p.app ⟨b⟩).toFunctor.map x.iso.hom ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]
  congr 1
  exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    (congrArg ((p.app ⟨b⟩).toFunctor.map) (discreteHom_eq_bc _ _))

private lemma schemeBaseChangeLift_full {S W : StackInGroupoids.{u}}
    (ν : StackInGroupoids.Hom S W) {U V : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep ν p) (u : V ⟶ U)
    (b : Scheme.{u}ᵒᵖ) :
    ((schemeBaseChangeLift ν p R u).app ⟨b⟩).toFunctor.Full := by
  refine ⟨fun {x y} m => ?_⟩
  have hsnd : x.snd = y.snd := discreteEq_of_hom_bc m.snd
  have hru_x : ((R.equiv b).obj x.fst).snd =
      ((HodgeAtoms.schemeStackMap u).app ⟨b⟩).toFunctor.obj x.snd := by
    apply ULift.ext; apply Discrete.ext
    exact (R.toBase_app b x.fst.down.as).symm.trans (hom_eq (yoneda.obj U) x.iso.hom)
  have hru_y : ((R.equiv b).obj y.fst).snd =
      ((HodgeAtoms.schemeStackMap u).app ⟨b⟩).toFunctor.obj y.snd := by
    apply ULift.ext; apply Discrete.ext
    exact (R.toBase_app b y.fst.down.as).symm.trans (hom_eq (yoneda.obj U) y.iso.hom)
  have hru_eq : ((R.equiv b).obj x.fst).snd = ((R.equiv b).obj y.fst).snd :=
    hru_x.trans ((congrArg ((HodgeAtoms.schemeStackMap u).app ⟨b⟩).toFunctor.obj
      hsnd).trans hru_y.symm)
  let k : (R.equiv b).obj x.fst ⟶ (R.equiv b).obj y.fst :=
    { fst := m.fst
      snd := eqToHom hru_eq
      w := by
        have hmw : (ν.app ⟨b⟩).toFunctor.map m.fst ≫
              (((schemeBaseChangeLift ν p R u).app ⟨b⟩).toFunctor.obj y).iso.hom =
            (((schemeBaseChangeLift ν p R u).app ⟨b⟩).toFunctor.obj x).iso.hom ≫
              (((HodgeAtoms.schemeStackMap u).vcomp p).app ⟨b⟩).toFunctor.map m.snd := m.w
        rw [schemeBaseChangeLift_iso_eq ν p R u b y hru_y,
          schemeBaseChangeLift_iso_eq ν p R u b x hru_x] at hmw
        have hm_comp : (p.app ⟨b⟩).toFunctor.map (eqToHom hru_x) ≫
              (p.app ⟨b⟩).toFunctor.map
                (((HodgeAtoms.schemeStackMap u).app ⟨b⟩).toFunctor.map m.snd) =
            (p.app ⟨b⟩).toFunctor.map (eqToHom hru_eq) ≫
              (p.app ⟨b⟩).toFunctor.map (eqToHom hru_y) := by
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          congr 1
          exact discreteHom_eq_bc _ _
        have hmw' : ((ν.app ⟨b⟩).toFunctor.map m.fst ≫ ((R.equiv b).obj y.fst).iso.hom) ≫
              (p.app ⟨b⟩).toFunctor.map (eqToHom hru_y) =
            (((R.equiv b).obj x.fst).iso.hom ≫
              (p.app ⟨b⟩).toFunctor.map (eqToHom hru_eq)) ≫
              (p.app ⟨b⟩).toFunctor.map (eqToHom hru_y) := by
          erw [Category.assoc, hmw, Category.assoc, hm_comp, ← Category.assoc]
          rfl
        exact (cancel_mono ((p.app ⟨b⟩).toFunctor.map (eqToHom hru_y))).mp hmw' }
  have _ : (R.equiv b).IsEquivalence := R.isEquivalence b
  let d : x.fst ⟶ y.fst := (R.equiv b).preimage k
  have hfst : x.fst = y.fst := discreteEq_of_hom_bc d
  let pre : x ⟶ y := ⟨eqToHom hfst, eqToHom hsnd, discreteHom_eq_bc _ _⟩
  refine ⟨pre, ?_⟩
  apply Limits.CategoricalPullback.hom_ext
  · have hkd : ((R.equiv b).map d).fst = m.fst :=
      congrArg Limits.CategoricalPullback.Hom.fst ((R.equiv b).map_preimage k)
    have hd_eq : d = pre.fst := discreteHom_eq_bc _ _
    change ((R.equiv b).map pre.fst).fst = m.fst
    rw [← hd_eq]
    exact hkd
  · exact discreteHom_eq_bc _ _

private lemma schemeBaseChangeLift_essSurj {S W : StackInGroupoids.{u}}
    (ν : StackInGroupoids.Hom S W) {U V : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep ν p) (u : V ⟶ U)
    (b : Scheme.{u}ᵒᵖ) :
    ((schemeBaseChangeLift ν p R u).app ⟨b⟩).toFunctor.EssSurj := by
  refine ⟨fun z => ?_⟩
  have _ : (R.equiv b).IsEquivalence := R.isEquivalence b
  let eR := (R.equiv b).asEquivalence
  let c : Limits.CategoricalPullback (ν.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor :=
    ⟨z.fst, ((HodgeAtoms.schemeStackMap u).app ⟨b⟩).toFunctor.obj z.snd, z.iso⟩
  let u0 : R.space.obj b := (eR.inverse.obj c).down.as
  let rc : (R.equiv b).obj ⟨⟨u0⟩⟩ ≅ c := eR.counitIso.app c
  have hu0_eq : R.toBase.app b u0 = z.snd.down.as ≫ u :=
    (R.toBase_app b u0).trans (hom_eq (yoneda.obj U) rc.hom.snd)
  let x : Limits.CategoricalPullback
      ((CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} R.toBase).app ⟨b⟩).toFunctor
      ((HodgeAtoms.schemeStackMap u).app ⟨b⟩).toFunctor :=
    ⟨⟨⟨u0⟩⟩, z.snd, eqToIso (by
      apply ULift.ext; apply Discrete.ext; exact hu0_eq)⟩
  have hru_x : ((R.equiv b).obj x.fst).snd =
      ((HodgeAtoms.schemeStackMap u).app ⟨b⟩).toFunctor.obj x.snd := by
    apply ULift.ext; apply Discrete.ext
    exact (R.toBase_app b u0).symm.trans hu0_eq
  let eObj : (R.equiv b).obj ⟨⟨u0⟩⟩ ≅ c := rc
  refine ⟨x, ⟨Limits.CategoricalPullback.mkIso
    (Iso.mk eObj.hom.fst eObj.inv.fst
      (congrArg Limits.CategoricalPullback.Hom.fst eObj.hom_inv_id)
      (congrArg Limits.CategoricalPullback.Hom.fst eObj.inv_hom_id))
    (Iso.refl z.snd) ?_⟩⟩
  rw [schemeBaseChangeLift_iso_eq ν p R u b x hru_x]
  dsimp only [Iso.refl_hom]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hw := eObj.hom.w
  change (ν.app ⟨b⟩).toFunctor.map eObj.hom.fst ≫ z.iso.hom =
      ((R.equiv b).obj ⟨⟨u0⟩⟩).iso.hom ≫ (p.app ⟨b⟩).toFunctor.map eObj.hom.snd at hw
  exact hw.trans (congrArg (_ ≫ ·)
    (congrArg ((p.app ⟨b⟩).toFunctor.map) (discreteHom_eq_bc _ _)))

/-- Base change of an algebraic-space representation along a morphism of schemes: if `R`
represents `S ×_W h_U` over `h_U` and `u : V ⟶ U`, then `S ×_W h_V` (for `p ∘ u`) is represented
by the pullback of `R.toBase` along `h_u`, over `h_V` (pasting of 2-fibre products). -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_scheme_base_change"]
theorem exists_spaceRep_schemeStackMap_vcomp {S W : StackInGroupoids.{u}}
    (ν : StackInGroupoids.Hom S W) {U V : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W) (R : SpaceRep ν p) (u : V ⟶ U) :
    ∃ R' : SpaceRep ν ((HodgeAtoms.schemeStackMap u).vcomp p),
      Nonempty (Over.mk R'.toBase ≅ Over.mk (pullback.snd R.toBase (yoneda.map u))) := by
  classical
  let P : SchemePresheaf.{u} := pullback R.toBase (yoneda.map u)
  let e' : Iso (C := CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
      ((CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (pullback.fst R.toBase (yoneda.map u))).vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} R.toBase))
      ((CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (pullback.snd R.toBase (yoneda.map u))).vcomp
        (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map u))) :=
    CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq pullback.condition
  let E1 := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} R.toBase)
    (HodgeAtoms.schemeStackMap u)
    (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1}
      (pullback.fst R.toBase (yoneda.map u)))
    (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1}
      (pullback.snd R.toBase (yoneda.map u))) e'
  let E2 := schemeBaseChangeLift ν p R u
  let E := E1.vcomp E2
  have hE1 : ∀ b : Scheme.{u}ᵒᵖ, ((E1.app ⟨b⟩).toFunctor).IsEquivalence := fun b =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_lift_ofPresheafMap_app e'
      (IsPullback.of_hasPullback R.toBase (yoneda.map u)) ⟨b⟩
  have hE2 : ∀ b : Scheme.{u}ᵒᵖ, ((E2.app ⟨b⟩).toFunctor).IsEquivalence := fun b =>
    { faithful := ⟨fun {x y} f g _ => Limits.CategoricalPullback.hom_ext
        (discreteHom_eq_bc _ _) (discreteHom_eq_bc _ _)⟩
      full := schemeBaseChangeLift_full ν p R u b
      essSurj := schemeBaseChangeLift_essSurj ν p R u b }
  let R' : SpaceRep ν ((HodgeAtoms.schemeStackMap u).vcomp p) :=
    { space := P
      isAlgebraicSpace := pullback_is_algebraic_space R.isAlgebraicSpace
        (IsAlgebraicSpace.yoneda_obj U) R.toBase V (yoneda.map u)
      equiv := fun b => (E.app ⟨b⟩).toFunctor
      isEquivalence := fun b => by
        have h1 := hE1 b
        have h2 := hE2 b
        change ((E1.app ⟨b⟩).toFunctor ⋙ (E2.app ⟨b⟩).toFunctor).IsEquivalence
        infer_instance
      naturality := fun {b b'} w => Cat.Hom.toNatIso (E.naturality w.toLoc) }
  have htoBase : R'.toBase = pullback.snd R.toBase (yoneda.map u) := by
    ext b x
    rfl
  refine ⟨R', ⟨Over.isoMk (Iso.refl _) ?_⟩⟩
  rw [Iso.refl_hom, Category.id_comp, htoBase]

end HodgeAtoms.Stack
