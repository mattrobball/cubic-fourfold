module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma discreteHom_eq_compare {α : Type u} {a b : ULift.{u + 1} (Discrete α)} (f g : a ⟶ b) :
    f = g := by
  cases f with | mk f => cases g with | mk g =>
  congr

private lemma discreteEq_of_hom_compare {α : Type u} {a b : ULift.{u + 1} (Discrete α)} (f : a ⟶ b) :
    a = b := by
  cases a with | up a => cases b with | up b =>
  cases a with | mk a => cases b with | mk b =>
  cases f with | mk f => cases f; rfl

private noncomputable def finitePointFiberDegreeBaseChangeRepCompareLift
    {U V : Scheme.{u}}
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (φ : V ⟶ U)
    (r : StackInGroupoids.Hom (schemeStack U) X)
    (R : SpaceRep p r) (T : Scheme.{u}) (eT : yoneda.obj T ≅ R.space)
    (g : T ⟶ U)
    (hg : yoneda.map g = eT.hom ≫ R.toBase) :
    StackInGroupoids.Hom
      (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.{u}
        (HodgeAtoms.schemeStackMap g) (HodgeAtoms.schemeStackMap φ))
      (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.{u}
        p ((HodgeAtoms.schemeStackMap φ).vcomp r)) := by
  classical
  let hRepresentingEquivalences := R.isEquivalence
  let hTtoR := HodgeAtoms.Stack.ofPresheafHom eT.hom
  let hRtoF := HodgeAtoms.Stack.ofPresheafHom R.toBase
  let hTbaseCompare : hTtoR ≫ hRtoF ≅ HodgeAtoms.schemeStackMap g :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} eT.hom R.toBase).symm ≪≫
      eqToIso (congrArg (fun α => CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} α) hg.symm) ≪≫
      eqToIso (HodgeAtoms.schemeStackMap_def g).symm
  let hRepresentationEquivalence := R.bicategoricalEquivalence
  let hRepresentationBase := R.bicategoricalEquivalenceToBase
  let hTtoP := hTtoR ≫ hRepresentationEquivalence.hom
  let hTtoPBaseCompare :
      hTtoP ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p r ≅ HodgeAtoms.schemeStackMap g :=
    (α_ hTtoR hRepresentationEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p r)) ≪≫
      Bicategory.whiskerLeftIso hTtoR hRepresentationBase ≪≫ hTbaseCompare
  let hDfst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (HodgeAtoms.schemeStackMap g) (HodgeAtoms.schemeStackMap φ)
  let hDsnd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    (HodgeAtoms.schemeStackMap g) (HodgeAtoms.schemeStackMap φ)
  let hPfst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p r
  let hPsnd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p r
  let hFirstProjection := hDfst ≫ (hTtoP ≫ hPfst)
  let hPcomm := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p r
  let hDcomm := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
    (HodgeAtoms.schemeStackMap g) (HodgeAtoms.schemeStackMap φ)
  let hCell : hFirstProjection ≫ p ≅ hDsnd ≫ ((HodgeAtoms.schemeStackMap φ).vcomp r) :=
    (α_ hDfst (hTtoP ≫ hPfst) p) ≪≫
      Bicategory.whiskerLeftIso hDfst (α_ hTtoP hPfst p) ≪≫
      Bicategory.whiskerLeftIso hDfst (Bicategory.whiskerLeftIso hTtoP hPcomm) ≪≫
      Bicategory.whiskerLeftIso hDfst ((α_ hTtoP hPsnd r).symm) ≪≫
      Bicategory.whiskerLeftIso hDfst (Bicategory.whiskerRightIso hTtoPBaseCompare r) ≪≫
      (α_ hDfst (HodgeAtoms.schemeStackMap g) r).symm ≪≫
      Bicategory.whiskerRightIso hDcomm r ≪≫
      α_ hDsnd (HodgeAtoms.schemeStackMap φ) r
  exact TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p
    ((HodgeAtoms.schemeStackMap φ).vcomp r) hFirstProjection hDsnd hCell

@[blueprint "finite_point_fiber_degree_base_change_rep_compare_lift_faithful"]
private theorem finitePointFiberDegreeBaseChangeRepCompareLift_faithful
    {C D E Z : Type*} [Category C] [Category D] [Category E] [Category Z]
    [Quiver.IsThin C] [Quiver.IsThin D]
    (F : C ⥤ E) (G : D ⥤ E)
    (H : CategoryTheory.Limits.CategoricalPullback F G ⥤ Z) : H.Faithful := by
  refine ⟨fun {x y} f g _ => ?_⟩
  apply CategoryTheory.Limits.CategoricalPullback.hom_ext
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

private lemma compareLift_iso_eq {U V : Scheme.{u}}
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (φ : V ⟶ U) (r : StackInGroupoids.Hom (schemeStack U) X)
    (R : SpaceRep p r) (T : Scheme.{u}) (eT : yoneda.obj T ≅ R.space)
    (g : T ⟶ U) (hg : yoneda.map g = eT.hom ≫ R.toBase) (b : Scheme.{u}ᵒᵖ)
    (x : Limits.CategoricalPullback ((HodgeAtoms.schemeStackMap g).app ⟨b⟩).toFunctor
      ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor)
    (hru : ((R.equiv b).obj ⟨⟨eT.hom.app b x.fst.down.as⟩⟩).snd =
      ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.obj x.snd) :
    (((finitePointFiberDegreeBaseChangeRepCompareLift p φ r R T eT g hg).app ⟨b⟩).toFunctor.obj x).iso.hom =
      ((R.equiv b).obj ⟨⟨eT.hom.app b x.fst.down.as⟩⟩).iso.hom ≫
        (r.app ⟨b⟩).toFunctor.map (eqToHom hru) := by
  dsimp only [finitePointFiberDegreeBaseChangeRepCompareLift,
    TauCeti.Stack.twoFiberProduct.lift, TauCeti.Stack.twoFiberProduct.liftApp,
    TauCeti.Stack.twoFiberProduct.liftIso]
  change 𝟙 _ ≫ 𝟙 _ ≫ ((R.equiv b).obj ⟨⟨eT.hom.app b x.fst.down.as⟩⟩).iso.hom ≫ 𝟙 _ ≫
      (r.app ⟨b⟩).toFunctor.map _ ≫ 𝟙 _ ≫ (r.app ⟨b⟩).toFunctor.map x.iso.hom ≫ 𝟙 _ = _
  simp only [Category.id_comp, Category.comp_id]
  congr 1
  exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    (congrArg ((r.app ⟨b⟩).toFunctor.map) (discreteHom_eq_compare _ _))

@[blueprint "finite_point_fiber_degree_base_change_rep_compare_lift_full"]
private theorem finitePointFiberDegreeBaseChangeRepCompareLift_full
    {U V : Scheme.{u}}
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (φ : V ⟶ U)
    (r : StackInGroupoids.Hom (schemeStack U) X)
    (R : SpaceRep p r) (T : Scheme.{u}) (eT : yoneda.obj T ≅ R.space)
    (g : T ⟶ U)
    (hg : yoneda.map g = eT.hom ≫ R.toBase) (b : Scheme.{u}ᵒᵖ) :
    ((finitePointFiberDegreeBaseChangeRepCompareLift p φ r R T eT g hg).app ⟨b⟩).toFunctor.Full := by
  refine ⟨fun {x y} m => ?_⟩
  have hsnd : x.snd = y.snd := discreteEq_of_hom_compare m.snd
  let ux : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
    ⟨⟨eT.hom.app b x.fst.down.as⟩⟩
  let uy : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
    ⟨⟨eT.hom.app b y.fst.down.as⟩⟩
  have hru_x : ((R.equiv b).obj ux).snd =
      ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.obj x.snd := by
    have h1 : R.toBase.app b (eT.hom.app b x.fst.down.as) = x.fst.down.as ≫ g :=
      (congrArg (fun τ => τ.app b x.fst.down.as) hg).symm
    have h2 : x.fst.down.as ≫ g = x.snd.down.as ≫ φ := hom_eq (yoneda.obj U) x.iso.hom
    apply ULift.ext; apply Discrete.ext
    exact h1.trans h2
  have hru_y : ((R.equiv b).obj uy).snd =
      ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.obj y.snd := by
    have h1 : R.toBase.app b (eT.hom.app b y.fst.down.as) = y.fst.down.as ≫ g :=
      (congrArg (fun τ => τ.app b y.fst.down.as) hg).symm
    have h2 : y.fst.down.as ≫ g = y.snd.down.as ≫ φ := hom_eq (yoneda.obj U) y.iso.hom
    apply ULift.ext; apply Discrete.ext
    exact h1.trans h2
  have hru_eq : ((R.equiv b).obj ux).snd = ((R.equiv b).obj uy).snd :=
    hru_x.trans ((congrArg ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.obj hsnd).trans hru_y.symm)
  let k : (R.equiv b).obj ux ⟶ (R.equiv b).obj uy :=
    { fst := m.fst
      snd := eqToHom hru_eq
      w := by
        have hmw : (p.app ⟨b⟩).toFunctor.map m.fst ≫
              (((finitePointFiberDegreeBaseChangeRepCompareLift p φ r R T eT g hg).app ⟨b⟩).toFunctor.obj y).iso.hom =
            (((finitePointFiberDegreeBaseChangeRepCompareLift p φ r R T eT g hg).app ⟨b⟩).toFunctor.obj x).iso.hom ≫
              (((HodgeAtoms.schemeStackMap φ).vcomp r).app ⟨b⟩).toFunctor.map m.snd := m.w
        rw [compareLift_iso_eq p φ r R T eT g hg b y hru_y,
          compareLift_iso_eq p φ r R T eT g hg b x hru_x] at hmw
        have hm_comp : (r.app ⟨b⟩).toFunctor.map (eqToHom hru_x) ≫
              (r.app ⟨b⟩).toFunctor.map (((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.map m.snd) =
            (r.app ⟨b⟩).toFunctor.map (eqToHom hru_eq) ≫ (r.app ⟨b⟩).toFunctor.map (eqToHom hru_y) := by
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          congr 1
          exact discreteHom_eq_compare _ _
        have hmw' : ((p.app ⟨b⟩).toFunctor.map m.fst ≫ ((R.equiv b).obj uy).iso.hom) ≫
              (r.app ⟨b⟩).toFunctor.map (eqToHom hru_y) =
            (((R.equiv b).obj ux).iso.hom ≫ (r.app ⟨b⟩).toFunctor.map (eqToHom hru_eq)) ≫
              (r.app ⟨b⟩).toFunctor.map (eqToHom hru_y) := by
          erw [Category.assoc, hmw, Category.assoc, hm_comp, ← Category.assoc]
          rfl
        exact (cancel_mono ((r.app ⟨b⟩).toFunctor.map (eqToHom hru_y))).mp hmw' }
  have _ : (R.equiv b).IsEquivalence := R.isEquivalence b
  let d : ux ⟶ uy := (R.equiv b).preimage k
  have huxy : ux = uy := discreteEq_of_hom_compare d
  have hfst : x.fst = y.fst := by
    apply ULift.ext; apply Discrete.ext
    have h1 : eT.hom.app b x.fst.down.as = eT.hom.app b y.fst.down.as :=
      congrArg (fun z => z.down.as) huxy
    have h2 := congrArg (eT.inv.app b) h1
    have hinv : ∀ f : b.unop ⟶ T, eT.inv.app b (eT.hom.app b f) = f := fun f =>
      congrArg (fun τ : yoneda.obj T ⟶ yoneda.obj T => τ.app b f) eT.hom_inv_id
    rwa [hinv, hinv] at h2
  let pre : x ⟶ y := ⟨eqToHom hfst, eqToHom hsnd, discreteHom_eq_compare _ _⟩
  refine ⟨pre, ?_⟩
  apply Limits.CategoricalPullback.hom_ext
  · have hkd : ((R.equiv b).map d).fst = m.fst :=
      congrArg Limits.CategoricalPullback.Hom.fst ((R.equiv b).map_preimage k)
    have hd_eq : (CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} eT.hom |>.app ⟨b⟩).toFunctor.map pre.fst = d :=
      discreteHom_eq_compare _ _
    change ((R.equiv b).map ((CategoryTheory.Pseudofunctor.ofPresheafMap.{u + 1} eT.hom |>.app ⟨b⟩).toFunctor.map pre.fst)).fst = m.fst
    rw [hd_eq]
    exact hkd
  · exact discreteHom_eq_compare _ _

@[blueprint "finite_point_fiber_degree_base_change_rep_compare_lift_ess_surjective"]
private theorem finitePointFiberDegreeBaseChangeRepCompareLift_essSurj
    {U V : Scheme.{u}}
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (φ : V ⟶ U)
    (r : StackInGroupoids.Hom (schemeStack U) X)
    (R : SpaceRep p r) (T : Scheme.{u}) (eT : yoneda.obj T ≅ R.space)
    (g : T ⟶ U)
    (hg : yoneda.map g = eT.hom ≫ R.toBase) (b : Scheme.{u}ᵒᵖ) :
    ((finitePointFiberDegreeBaseChangeRepCompareLift p φ r R T eT g hg).app ⟨b⟩).toFunctor.EssSurj := by
  refine ⟨fun z => ?_⟩
  have _ : (R.equiv b).IsEquivalence := R.isEquivalence b
  let eR := (R.equiv b).asEquivalence
  let c : Limits.CategoricalPullback (p.app ⟨b⟩).toFunctor (r.app ⟨b⟩).toFunctor :=
    ⟨z.fst, ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.obj z.snd, z.iso⟩
  let u0 : R.space.obj b := (eR.inverse.obj c).down.as
  let rc : (R.equiv b).obj ⟨⟨u0⟩⟩ ≅ c := eR.counitIso.app c
  let t0 : b.unop ⟶ T := eT.inv.app b u0
  have hu0_eq : eT.hom.app b t0 = u0 :=
    congrArg (fun τ : R.space ⟶ R.space => τ.app b u0) eT.inv_hom_id
  have ht0_comm : t0 ≫ g = z.snd.down.as ≫ φ := by
    have h1 : t0 ≫ g = R.toBase.app b (eT.hom.app b t0) :=
      congrArg (fun τ => τ.app b t0) hg
    have h2 : R.toBase.app b u0 = z.snd.down.as ≫ φ := hom_eq (yoneda.obj U) rc.hom.snd
    exact h1.trans ((congrArg (R.toBase.app b) hu0_eq).trans h2)
  let x : Limits.CategoricalPullback ((HodgeAtoms.schemeStackMap g).app ⟨b⟩).toFunctor
      ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor :=
    ⟨⟨⟨t0⟩⟩, z.snd, eqToIso (by apply ULift.ext; apply Discrete.ext; exact ht0_comm)⟩
  have hru_x : ((R.equiv b).obj ⟨⟨eT.hom.app b x.fst.down.as⟩⟩).snd =
      ((HodgeAtoms.schemeStackMap φ).app ⟨b⟩).toFunctor.obj x.snd := by
    apply ULift.ext; apply Discrete.ext
    exact (congrArg (R.toBase.app b) hu0_eq).trans (hom_eq (yoneda.obj U) rc.hom.snd)
  have hux_eq : (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ from
      ⟨⟨eT.hom.app b x.fst.down.as⟩⟩) = ⟨⟨u0⟩⟩ := by
    apply ULift.ext; apply Discrete.ext; exact hu0_eq
  let eObj : (R.equiv b).obj ⟨⟨eT.hom.app b x.fst.down.as⟩⟩ ≅ c :=
    (R.equiv b).mapIso (eqToIso hux_eq) ≪≫ rc
  refine ⟨x, ⟨Limits.CategoricalPullback.mkIso
    (Iso.mk eObj.hom.fst eObj.inv.fst
      (congrArg Limits.CategoricalPullback.Hom.fst eObj.hom_inv_id)
      (congrArg Limits.CategoricalPullback.Hom.fst eObj.inv_hom_id))
    (Iso.refl z.snd) ?_⟩⟩
  rw [compareLift_iso_eq p φ r R T eT g hg b x hru_x]
  dsimp only [Iso.refl_hom]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hw := eObj.hom.w
  change (p.app ⟨b⟩).toFunctor.map eObj.hom.fst ≫ z.iso.hom =
      ((R.equiv b).obj ⟨⟨eT.hom.app b x.fst.down.as⟩⟩).iso.hom ≫ (r.app ⟨b⟩).toFunctor.map eObj.hom.snd at hw
  exact hw.trans (congrArg (_ ≫ ·)
    (congrArg ((r.app ⟨b⟩).toFunctor.map) (discreteHom_eq_compare _ _)))

/-- A represented fibre product remains represented after base change of its point, and the
comparison preserves the projection to the new point. -/
@[blueprint "finite_point_fiber_degree_base_change_rep_compare"]
theorem finitePointFiberDegreeBaseChangeRepCompare
    {U V : Scheme.{u}}
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (φ : V ⟶ U)
    (r : StackInGroupoids.Hom (schemeStack U) X)
    (R : SpaceRep p r) (T : Scheme.{u}) (eT : yoneda.obj T ≅ R.space)
    (g : T ⟶ U)
    (hg : yoneda.map g = eT.hom ≫ R.toBase) :
    ∃ (E : StackInGroupoids.Hom
      (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.{u}
        (HodgeAtoms.schemeStackMap g) (HodgeAtoms.schemeStackMap φ))
      (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.{u} p
        ((HodgeAtoms.schemeStackMap φ).vcomp r))),
      (∀ b : Scheme.{u}ᵒᵖ, ((E.app ⟨b⟩).toFunctor).IsEquivalence) ∧
        (∀ (b : Scheme.{u}ᵒᵖ)
            (x : (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct.{u}
              (HodgeAtoms.schemeStackMap g) (HodgeAtoms.schemeStackMap φ)).toSchPseudofunctor.obj ⟨b⟩),
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
            ((HodgeAtoms.schemeStackMap φ).vcomp r)).app ⟨b⟩).toFunctor.obj
              ((E.app ⟨b⟩).toFunctor.obj x) =
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              (HodgeAtoms.schemeStackMap g) (HodgeAtoms.schemeStackMap φ)).app ⟨b⟩).toFunctor.obj x) := by
  classical
  refine ⟨finitePointFiberDegreeBaseChangeRepCompareLift p φ r R T eT g hg, ?_, ?_⟩
  · intro b
    exact {
      faithful := by
        letI : IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨b⟩) := by
          change IsDiscrete ((CategoryTheory.Pseudofunctor.ofPresheaf (yoneda.obj T)).obj ⟨b⟩)
          infer_instance
        letI : IsDiscrete ((schemeStack V).toSchPseudofunctor.obj ⟨b⟩) := by
          change IsDiscrete
            ((CategoryTheory.Pseudofunctor.ofPresheaf (yoneda.obj V)).obj ⟨b⟩)
          infer_instance
        exact finitePointFiberDegreeBaseChangeRepCompareLift_faithful _ _ _
      full := finitePointFiberDegreeBaseChangeRepCompareLift_full p φ r R T eT g hg b
      essSurj := finitePointFiberDegreeBaseChangeRepCompareLift_essSurj p φ r R T eT g hg b }
  · intro b x
    rfl

end HodgeAtoms.Stack
