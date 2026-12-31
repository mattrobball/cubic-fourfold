module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift_comm_of_iso
public import HodgeAtoms.Nodes.def.stack_layer.object_property_saturated_image
public import HodgeAtoms.Nodes.def.stack_layer.object_property_inverse_image
import HodgeAtoms.Nodes.def.stack_layer.object_property_saturated_image.api
import HodgeAtoms.Nodes.def.stack_layer.object_property_inverse_image.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

universe v w v₁ u₁

/-- The saturated image of the second projection of a 2-fibre product is the inverse image of
the saturated image of the first leg. -/
@[blueprint "HodgeAtoms.Stack.saturatedImage_twoFiberProduct_snd"]
lemma saturatedImage_twoFiberProduct_snd
    {C : Type u₁} [Category.{v₁} C]
    {R NW NW' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
    (i : R ⟶ NW) (ρ : NW' ⟶ NW) :
    inverseImage ρ (saturatedImage i) =
      saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{w, v} i ρ) := by
  have hprop : (inverseImage ρ (saturatedImage i)).prop =
      (saturatedImage (TauCeti.Stack.twoFiberProduct.snd.{w, v} i ρ)).prop := by
    funext b
    funext x
    apply propext
    rw [inverseImage_prop_iff, saturatedImage_prop_iff, saturatedImage_prop_iff]
    constructor
    · rintro ⟨r, ⟨e⟩⟩
      let t : TauCeti.Stack.twoFiberProduct.Fiber i ρ b.as := ⟨r, x, e⟩
      exact ⟨t, ⟨Iso.refl x⟩⟩
    · rintro ⟨t, ⟨e⟩⟩
      exact ⟨t.fst, ⟨t.iso ≪≫ (ρ.app b).toFunctor.mapIso e⟩⟩
  exact congrArg Pseudofunctor.ObjectProperty.mk hprop


/-- The two-stage fibre product description of a base change of a 2-fibre product. -/
@[blueprint "HodgeAtoms.Stack.twoFiberProduct_refinement"]
theorem twoFiberProduct_refinement
    {C : Type u₁} [Category.{v₁} C]
    {Q NU NW NW' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
    (j : Q ⟶ NU) (α : NW ⟶ NU) (α' : NW' ⟶ NU) (ρ : NW' ⟶ NW)
    (pasting : ρ ≫ α ≅ α') :
    let R := TauCeti.Stack.twoFiberProduct.{w, v} j α
    let R' := TauCeti.Stack.twoFiberProduct.{w, v} j α'
    let T := TauCeti.Stack.twoFiberProduct.{w, v}
      (TauCeti.Stack.twoFiberProduct.snd.{w, v} j α) ρ
    let q := TauCeti.Stack.twoFiberProduct.fst.{w, v} j α
    let i := TauCeti.Stack.twoFiberProduct.snd.{w, v} j α
    let q' := TauCeti.Stack.twoFiberProduct.fst.{w, v} j α'
    let i' := TauCeti.Stack.twoFiberProduct.snd.{w, v} j α'
    let first := TauCeti.Stack.twoFiberProduct.fst.{w, v} i ρ
    let second := TauCeti.Stack.twoFiberProduct.snd.{w, v} i ρ
    ∃ (e : Bicategory.Equivalence R' T)
      (chartProj : (e.hom ≫ first) ≫ q ≅ q')
      (normalProj : e.hom ≫ second ≅ i'),
      whiskerRightIso chartProj j ≪≫ twoFibreProductComm j α' =
        associator (e.hom ≫ first) q j ≪≫
          whiskerLeftIso (e.hom ≫ first) (twoFibreProductComm j α) ≪≫
          (associator (e.hom ≫ first) i α).symm ≪≫
          whiskerRightIso (associator e.hom first i) α ≪≫
          whiskerRightIso (whiskerLeftIso e.hom (twoFibreProductComm i ρ)) α ≪≫
          whiskerRightIso (associator e.hom second ρ).symm α ≪≫
          associator (e.hom ≫ second) ρ α ≪≫
          whiskerLeftIso (e.hom ≫ second) pasting ≪≫
          whiskerRightIso normalProj α' := by
  intro R R' T q i q' i' first second
  let rest : (i' ≫ α') ≅ (i' ≫ ρ) ≫ α :=
    whiskerLeftIso i' pasting.symm ≪≫ (α_ i' ρ α).symm
  let cellA : q' ≫ j ≅ (i' ≫ ρ) ≫ α := twoFibreProductComm j α' ≪≫ rest
  let a : R' ⟶ R := twoFibreProductLift j α q' (i' ≫ ρ) cellA
  let cellB : a ≫ i ≅ i' ≫ ρ := twoFibreProductLift_sndIso j α q' (i' ≫ ρ) cellA
  let eHom : R' ⟶ T := twoFibreProductLift i ρ a i' cellB
  have he : ∀ b : LocallyDiscrete Cᵒᵖ, (eHom.app b).toFunctor.IsEquivalence := by
    intro b
    let pastIso : ∀ y : NW'.obj b, (α.app b).toFunctor.obj ((ρ.app b).toFunctor.obj y) ≅
        (α'.app b).toFunctor.obj y := fun y =>
      ⟨(pasting.hom.as.app b).toNatTrans.app y, (pasting.inv.as.app b).toNatTrans.app y,
        congrArg (fun m ↦ (m.as.app b).toNatTrans.app y) pasting.hom_inv_id,
        congrArg (fun m ↦ (m.as.app b).toNatTrans.app y) pasting.inv_hom_id⟩
    have hpastnat : ∀ {y y' : NW'.obj b} (ψ : y ⟶ y'),
        (α.app b).toFunctor.map ((ρ.app b).toFunctor.map ψ) ≫ (pastIso y').hom =
          (pastIso y).hom ≫ (α'.app b).toFunctor.map ψ := by
      intro y y' ψ
      exact (pasting.hom.as.app b).toNatTrans.naturality ψ
    have hi'snd : ∀ x : R'.obj b, (i'.app b).toFunctor.obj x = x.snd := fun x ↦ rfl
    have hAiso : ∀ x : R'.obj b,
        ((a.app b).toFunctor.obj x).iso.hom = x.iso.hom ≫ (pastIso x.snd).inv := by
      intro x
      have h1 : ((a.app b).toFunctor.obj x).iso.hom =
          (cellA.hom.as.app b).toNatTrans.app x := rfl
      have h2 : (cellA.hom.as.app b).toNatTrans.app x =
          x.iso.hom ≫ (pasting.inv.as.app b).toNatTrans.app x.snd := by
        have hc : ((twoFibreProductComm j α').hom.as.app b).toNatTrans.app x =
            x.iso.hom := rfl
        have hr : (rest.hom.as.app b).toNatTrans.app x =
            (pasting.inv.as.app b).toNatTrans.app x.snd := by
          change (pasting.inv.as.app b).toNatTrans.app x.snd ≫ 𝟙 _ = _
          rw [Category.comp_id]
        change ((twoFibreProductComm j α').hom.as.app b).toNatTrans.app x ≫
            (rest.hom.as.app b).toNatTrans.app x =
          x.iso.hom ≫ (pasting.inv.as.app b).toNatTrans.app x.snd
        exact (congrArg (· ≫ (rest.hom.as.app b).toNatTrans.app x) hc).trans
          (congrArg (x.iso.hom ≫ ·) hr)
      exact h1.trans h2
    have hEiso : ∀ x : R'.obj b,
        ((eHom.app b).toFunctor.obj x).iso.hom = 𝟙 _ := by
      intro x
      have h1 : ((eHom.app b).toFunctor.obj x).iso.hom =
          (cellB.hom.as.app b).toNatTrans.app x := rfl
      have h2 : (cellB.hom.as.app b).toNatTrans.app x = 𝟙 _ :=
        twoFibreProductLift_sndIso_hom_app j α q' (i' ≫ ρ) cellA b x
      exact h1.trans h2
    have hEfstiso : ∀ x : R'.obj b,
        (((eHom.app b).toFunctor.obj x).fst).iso.hom =
          ((a.app b).toFunctor.obj x).iso.hom := fun x ↦ rfl
    have hEmapfstfst : ∀ {x y : R'.obj b} (φ : x ⟶ y),
        (((eHom.app b).toFunctor.map φ).fst).fst = φ.fst := fun φ ↦ rfl
    have hEmapfstsnd : ∀ {x y : R'.obj b} (φ : x ⟶ y),
        (((eHom.app b).toFunctor.map φ).fst).snd =
          (ρ.app b).toFunctor.map φ.snd := fun φ ↦ rfl
    have hEmapsnd : ∀ {x y : R'.obj b} (φ : x ⟶ y),
        ((eHom.app b).toFunctor.map φ).snd = φ.snd := fun φ ↦ rfl
    refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
    · intro X Y φ ψ h
      have h2 : φ.snd = ψ.snd := by
        have hh := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd h
        rwa [hEmapsnd, hEmapsnd] at hh
      have h3 : φ.fst = ψ.fst := by
        have hh := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst h
        have hh2 := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst hh
        rwa [hEmapfstfst, hEmapfstfst] at hh2
      exact CategoryTheory.Limits.CategoricalPullback.hom_ext h3 h2
    · intro X Y ψ
      have hρ : ψ.fst.snd = (ρ.app b).toFunctor.map ψ.snd := by
        have hw : ψ.fst.snd ≫ ((eHom.app b).toFunctor.obj Y).iso.hom =
            ((eHom.app b).toFunctor.obj X).iso.hom ≫
              (ρ.app b).toFunctor.map ψ.snd := ψ.w
        rw [hEiso, hEiso] at hw
        exact (Category.comp_id _).symm.trans (hw.trans (Category.id_comp _))
      have hcompat : (j.app b).toFunctor.map ψ.fst.fst ≫ Y.iso.hom =
          X.iso.hom ≫ (α'.app b).toFunctor.map ψ.snd := by
        have hw : (j.app b).toFunctor.map ψ.fst.fst ≫
            ((a.app b).toFunctor.obj Y).iso.hom =
            ((a.app b).toFunctor.obj X).iso.hom ≫
              (α.app b).toFunctor.map ψ.fst.snd := ψ.fst.w
        rw [hAiso, hAiso, hρ] at hw
        have hnat : (α'.app b).toFunctor.map ψ.snd ≫ (pastIso Y.snd).inv =
            (pastIso X.snd).inv ≫
              (α.app b).toFunctor.map ((ρ.app b).toFunctor.map ψ.snd) := by
          refine (Iso.eq_inv_comp (pastIso X.snd)).2 ?_
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (pastIso Y.snd).inv) (hpastnat ψ.snd).symm).trans
              ((Category.assoc _ _ _).trans
                ((congrArg ((α.app b).toFunctor.map ((ρ.app b).toFunctor.map ψ.snd) ≫ ·)
                  (Iso.hom_inv_id (pastIso Y.snd))).trans (Category.comp_id _))))
        haveI : Mono (pastIso Y.snd).inv :=
          inferInstanceAs (Mono ((pastIso Y.snd).symm.hom))
        apply (cancel_mono (pastIso Y.snd).inv).mp
        exact (Category.assoc _ _ _).trans (hw.trans ((Category.assoc _ _ _).trans
          ((congrArg (X.iso.hom ≫ ·) hnat.symm).trans (Category.assoc _ _ _).symm)))
      refine ⟨⟨ψ.fst.fst, ψ.snd, hcompat⟩,
        CategoryTheory.Limits.CategoricalPullback.hom_ext ?_ (hEmapsnd _)⟩
      apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · exact hEmapfstfst _
      · exact (hEmapfstsnd _).trans hρ.symm
    · intro z
      let X : R'.obj b := ⟨z.fst.fst, z.snd,
        z.fst.iso ≪≫ (α.app b).toFunctor.mapIso z.iso ≪≫ pastIso z.snd⟩
      have hXsnd : X.snd = z.snd := rfl
      have hXiso : X.iso.hom = z.fst.iso.hom ≫
          (α.app b).toFunctor.map z.iso.hom ≫ (pastIso z.snd).hom := rfl
      have h1 : (((eHom.app b).toFunctor.obj X).fst).iso.hom =
          z.fst.iso.hom ≫ (α.app b).toFunctor.map z.iso.hom := by
        rw [hEfstiso, hAiso, hXiso]
        have hcancel : (pastIso z.snd).hom ≫ (pastIso X.snd).inv = 𝟙 _ :=
          Iso.hom_inv_id _
        simp only [Category.assoc, hcancel, Category.comp_id]
        rfl
      let innerIso : ((eHom.app b).toFunctor.obj X).fst ≅ z.fst :=
        CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) z.iso.symm (by
          rw [h1]
          have hmap : (α.app b).toFunctor.map z.iso.hom ≫
              (α.app b).toFunctor.map z.iso.inv = 𝟙 _ := by
            rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
              CategoryTheory.Functor.map_id]
          exact ((congrArg (· ≫ z.fst.iso.hom) (CategoryTheory.Functor.map_id _ _)).trans
              (Category.id_comp _)).trans
            (((Category.assoc _ _ _).trans (congrArg (z.fst.iso.hom ≫ ·) hmap)).trans
              (Category.comp_id _)).symm)
      refine ⟨X, ⟨CategoryTheory.Limits.CategoricalPullback.mkIso innerIso
        (Iso.refl _) ?_⟩⟩
      have hi : (i.app b).toFunctor.map innerIso.hom = z.iso.inv := rfl
      rw [hi, hEiso]
      refine (Iso.inv_hom_id _).trans ?_
      exact ((Category.id_comp ((ρ.app b).toFunctor.map (𝟙 ((eHom.app b).toFunctor.obj X).snd))).trans
        (CategoryTheory.Functor.map_id (ρ.app b).toFunctor
          ((eHom.app b).toFunctor.obj X).snd)).symm
  haveI := he
  let e : Bicategory.Equivalence R' T := eHom.equivalenceOfIsEquivalence
  let eFirst : eHom ≫ first ≅ a := twoFibreProductLift_fstIso i ρ a i' cellB
  let eSecond : eHom ≫ second ≅ i' := twoFibreProductLift_sndIso i ρ a i' cellB
  let aFst : a ≫ q ≅ q' := twoFibreProductLift_fstIso j α q' (i' ≫ ρ) cellA
  let aSnd : a ≫ i ≅ i' ≫ ρ := twoFibreProductLift_sndIso j α q' (i' ≫ ρ) cellA
  let chartProj0 : (eHom ≫ first) ≫ q ≅ q' := whiskerRightIso eFirst q ≪≫ aFst
  have hA := twoFibreProductLift_comm j α q' (i' ≫ ρ) cellA
  have hE := twoFibreProductLift_comm i ρ a i' cellB
  have hA' : (aFst.hom ▷ j) ≫ (twoFibreProductComm j α').hom
      = ((α_ a q j).hom ≫ a ◁ (twoFibreProductComm j α).hom ≫
          (α_ a i α).inv ≫ cellB.hom ▷ α) ≫ rest.inv := by
    have h1 : (aFst.hom ▷ j) ≫ (twoFibreProductComm j α').hom
        = ((aFst.hom ▷ j) ≫ cellA.hom) ≫ rest.inv := by
      rw [show cellA.hom = (twoFibreProductComm j α').hom ≫ rest.hom from rfl]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h1, hA]
  have key :
      (chartProj0.hom ▷ j) ≫ (twoFibreProductComm j α').hom
      = (α_ (eHom ≫ first) q j).hom ≫
          (eHom ≫ first) ◁ (twoFibreProductComm j α).hom ≫
          (α_ (eHom ≫ first) i α).inv ≫
          (((eFirst.hom ▷ i) ≫ cellB.hom) ▷ α) ≫
          (α_ i' ρ α).hom ≫ i' ◁ pasting.hom := by
    have h2 : (chartProj0.hom ▷ j) ≫ (twoFibreProductComm j α').hom
        = (eFirst.hom ▷ q ▷ j) ≫ ((aFst.hom ▷ j) ≫
            (twoFibreProductComm j α').hom) := by
      simp only [chartProj0, Iso.trans_hom, Bicategory.whiskerRightIso_hom,
        Bicategory.comp_whiskerRight, Category.assoc]
    rw [h2, hA']
    whisker_simps (config := { zetaDelta := false })
    rw [Bicategory.associator_naturality_left_assoc]
    apply (cancel_epi _).mpr
    have hwe := congrArg (fun Z => Z ≫ ((α_ a i α).inv ≫ cellB.hom ▷ α ≫ rest.inv))
      (Bicategory.whisker_exchange eFirst.hom (twoFibreProductComm j α).hom).symm
    simp only [Category.assoc] at hwe
    rw [hwe]
    rw [Bicategory.associator_inv_naturality_left_assoc]
    have hcl := congrArg (fun Z => Z ≫ ((α_ (eHom ≫ first) i α).inv ≫
      eFirst.hom ▷ i ▷ α ≫ cellB.hom ▷ α ≫ rest.inv))
      (Bicategory.comp_whiskerLeft eHom first (twoFibreProductComm j α).hom)
    simp only [Category.assoc] at hcl
    rw [hcl]
    simp [rest]
    rfl
  have hE' : (eFirst.hom ▷ i) ≫ cellB.hom =
      (α_ eHom first i).hom ≫ eHom ◁ (twoFibreProductComm i ρ).hom ≫
        (α_ eHom second ρ).inv ≫ eSecond.hom ▷ ρ := hE
  have hEq :
      whiskerRightIso chartProj0 j ≪≫ twoFibreProductComm j α' =
        associator (eHom ≫ first) q j ≪≫
          whiskerLeftIso (eHom ≫ first) (twoFibreProductComm j α) ≪≫
          (associator (eHom ≫ first) i α).symm ≪≫
          whiskerRightIso (associator eHom first i) α ≪≫
          whiskerRightIso (whiskerLeftIso eHom (twoFibreProductComm i ρ)) α ≪≫
          whiskerRightIso (associator eHom second ρ).symm α ≪≫
          associator (eHom ≫ second) ρ α ≪≫
          whiskerLeftIso (eHom ≫ second) pasting ≪≫
          whiskerRightIso eSecond α' := by
    apply Iso.ext
    change (chartProj0.hom ▷ j) ≫ (twoFibreProductComm j α').hom = _
    rw [key, hE']
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Iso.symm_hom]
    whisker_simps (config := { zetaDelta := false })
    simp only [q, i, first, second]
    repeat apply (cancel_epi _).mpr
    rw [Bicategory.associator_naturality_left_assoc]
    apply (cancel_epi _).mpr
    have hcl2 := congrArg (fun Z => Z ≫ eSecond.hom ▷ α')
      (Bicategory.comp_whiskerLeft eHom second pasting.hom)
    simp only [Category.assoc] at hcl2
    rw [← hcl2]
    exact (Bicategory.whisker_exchange eSecond.hom pasting.hom).symm
  exact ⟨e, chartProj0, eSecond, hEq⟩


@[blueprint "HodgeAtoms.Stack.coneNormalOver_iso_hom"]
theorem coneNormalOver_iso_hom
    {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (π : StackInGroupoids.Hom N X)
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r)
    (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (z : (twoFibreProductStack π (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w)).toSchPseudofunctor.obj T) :
    (((coneNormalOver π (restrictConeChartLift b r hr)).app T).toFunctor.obj z).iso.hom =
      z.iso.hom ≫ ((restrictConeChartLift b r hr).overSource.inv.as.app T).toNatTrans.app z.snd := by
  let w' : (schemeStack W').toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w
  let b' := restrictConeChartLift b r hr
  let α' := coneNormalOver π b'
  change ((α'.app T).toFunctor.obj z).iso.hom = _
  have h1 : ((α'.app T).toFunctor.obj z).iso.hom =
      ((twoFibreProductComm π w' ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd π w')
          b'.overSource.symm ≪≫
        (α_ (TauCeti.Stack.twoFiberProduct.snd π w') (schemeStackMap (r ≫ b.map))
          b.chart.toSource).symm).hom.as.app T).toNatTrans.app z := rfl
  rw [h1]
  change z.iso.hom ≫ (b'.overSource.inv.as.app T).toNatTrans.app z.snd ≫ 𝟙 _ = _
  rw [Category.comp_id]

@[blueprint "HodgeAtoms.Stack.normalFibreRestriction_iso_hom"]
theorem normalFibreRestriction_iso_hom
    {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (π : StackInGroupoids.Hom N X)
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r)
    (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (z : (twoFibreProductStack π (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w)).toSchPseudofunctor.obj T) :
    (((normalFibreRestriction π w (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w) r (Iso.refl _)).app T).toFunctor.obj z).iso.hom =
      z.iso.hom := by
  let w' : (schemeStack W').toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w
  let ρ := normalFibreRestriction π w w' r (Iso.refl _)
  change ((ρ.app T).toFunctor.obj z).iso.hom = _
  have h1 : ((ρ.app T).toFunctor.obj z).iso.hom =
      ((twoFibreProductComm π w' ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd π w')
          (Iso.refl _).symm ≪≫
        (α_ (TauCeti.Stack.twoFiberProduct.snd π w') (schemeStackMap r) w).symm).hom.as.app T).toNatTrans.app z := rfl
  rw [h1]
  change z.iso.hom ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.comp_id, Category.id_comp]

@[blueprint "HodgeAtoms.Stack.coneNormalOver_comp_iso_hom"]
theorem coneNormalOver_comp_iso_hom
    {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (π : StackInGroupoids.Hom N X)
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r)
    (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (z : (twoFibreProductStack π (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w)).toSchPseudofunctor.obj T) :
    (((coneNormalOver π b).app T).toFunctor.obj
        (((normalFibreRestriction π w (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w) r (Iso.refl _)).app T).toFunctor.obj z)).iso.hom =
      (((normalFibreRestriction π w (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w) r (Iso.refl _)).app T).toFunctor.obj z).iso.hom ≫
        (b.overSource.inv.as.app T).toNatTrans.app
          (((normalFibreRestriction π w (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w) r (Iso.refl _)).app T).toFunctor.obj z).snd := by
  let ρ := normalFibreRestriction π w (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w) r (Iso.refl _)
  let α := coneNormalOver π b
  change ((α.app T).toFunctor.obj ((ρ.app T).toFunctor.obj z)).iso.hom = _
  have h1 : ((α.app T).toFunctor.obj ((ρ.app T).toFunctor.obj z)).iso.hom =
      ((twoFibreProductComm π w ≪≫
        Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd π w)
          b.overSource.symm ≪≫
        (α_ (TauCeti.Stack.twoFiberProduct.snd π w) (schemeStackMap b.map)
          b.chart.toSource).symm).hom.as.app T).toNatTrans.app
        ((ρ.app T).toFunctor.obj z) := rfl
  rw [h1]
  change ((ρ.app T).toFunctor.obj z).iso.hom ≫
      (b.overSource.inv.as.app T).toNatTrans.app
        (((schemeStackMap r).app T).toFunctor.obj z.snd) ≫ 𝟙 _ = _
  exact ((congrArg (((ρ.app T).toFunctor.obj z).iso.hom ≫ ·) (Category.comp_id _)).trans rfl)

@[blueprint "HodgeAtoms.Stack.overSource_inv_app_of_restrict"]
theorem overSource_inv_app_of_restrict
    {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (π : StackInGroupoids.Hom N X)
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r)
    (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (z : (twoFibreProductStack π (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w)).toSchPseudofunctor.obj T) :
    ((restrictConeChartLift b r hr).overSource.inv.as.app T).toNatTrans.app z.snd =
      (b.overSource.inv.as.app T).toNatTrans.app (((schemeStackMap r).app T).toFunctor.obj z.snd) ≫
        (b.chart.toSource.app T).toFunctor.map
          (((coneSchemeMapComp r b.map).inv.as.app T).toNatTrans.app z.snd) := by
  simp only [restrictConeChartLift, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv,
    Cat.whiskerRight_app, Category.comp_id, Category.id_comp]
  exact (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans
    ((congrArg (· ≫ _) (CategoryTheory.Cat.Hom₂.comp_app _ _ _)).trans
      (by
        simp only [Pseudofunctor.StrongTrans.whiskerLeft_as_app, Bicategory.whiskerLeftIso_hom,
          Iso.symm_hom, Pseudofunctor.StrongTrans.associator_inv_as_app,
          CategoryTheory.Cat.associator_inv_app, CategoryTheory.eqToHom_refl,
          CategoryTheory.Cat.whiskerLeft_app, CategoryTheory.Cat.whiskerRight_app,
          Category.comp_id, Category.id_comp]
        exact congrArg (· ≫ (b.chart.toSource.app T).toFunctor.map
          (((coneSchemeMapComp r b.map).inv.as.app T).toNatTrans.app z.snd)) (Category.comp_id _)))

/-- Restriction of the normal fibre over a chart lift along an etale map is the normal fibre
of the restricted lift. -/
@[blueprint "HodgeAtoms.Stack.coneNormalOver_restrict_aux"]
noncomputable def coneNormalOver_restrict_aux
    {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (π : StackInGroupoids.Hom N X)
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r) :
    normalFibreRestriction π w (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w) r
        (Iso.refl _) ≫ coneNormalOver π b ≅
      coneNormalOver π (restrictConeChartLift b r hr) := by
  let w' : (schemeStack W').toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w
  let b' := restrictConeChartLift b r hr
  let ρ := normalFibreRestriction π w w' r (Iso.refl _)
  let α : (twoFibreProductStack π w).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct π b.chart.toSource :=
    coneNormalOver π b
  let α' : (twoFibreProductStack π w').toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct π b.chart.toSource :=
    coneNormalOver π b'
  let hfα : α ≫ TauCeti.Stack.twoFiberProduct.fst π b.chart.toSource ≅
      TauCeti.Stack.twoFiberProduct.fst π w :=
    twoFibreProductLift_fstIso π b.chart.toSource _ _ _
  let hfρ : ρ ≫ TauCeti.Stack.twoFiberProduct.fst π w ≅
      TauCeti.Stack.twoFiberProduct.fst π w' :=
    twoFibreProductLift_fstIso π w _ _ _
  let hfα' : α' ≫ TauCeti.Stack.twoFiberProduct.fst π b.chart.toSource ≅
      TauCeti.Stack.twoFiberProduct.fst π w' :=
    twoFibreProductLift_fstIso π b.chart.toSource _ _ _
  let hsα : α ≫ TauCeti.Stack.twoFiberProduct.snd π b.chart.toSource ≅
      TauCeti.Stack.twoFiberProduct.snd π w ≫ schemeStackMap b.map :=
    twoFibreProductLift_sndIso π b.chart.toSource _ _ _
  let hsρ : ρ ≫ TauCeti.Stack.twoFiberProduct.snd π w ≅
      TauCeti.Stack.twoFiberProduct.snd π w' ≫ schemeStackMap r :=
    twoFibreProductLift_sndIso π w _ _ _
  let hsα' : α' ≫ TauCeti.Stack.twoFiberProduct.snd π b.chart.toSource ≅
      TauCeti.Stack.twoFiberProduct.snd π w' ≫ schemeStackMap (r ≫ b.map) :=
    twoFibreProductLift_sndIso π b.chart.toSource _ _ _
  have hfα'inv : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (twoFibreProductStack π w').toSchPseudofunctor.obj T),
      (hfα'.inv.as.app T).toNatTrans.app z = 𝟙 _ := by
    intro T z
    have h1 : (hfα'.hom.as.app T).toNatTrans.app z = 𝟙 _ :=
      twoFibreProductLift_fstIso_hom_app π b.chart.toSource _ _ _ T z
    have h := congrArg (fun m ↦ (m.as.app T).toNatTrans.app z) hfα'.hom_inv_id
    change (hfα'.hom.as.app T).toNatTrans.app z ≫ (hfα'.inv.as.app T).toNatTrans.app z =
      𝟙 _ at h
    rw [h1] at h
    exact (Category.id_comp _).symm.trans h
  have hsα'inv : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (twoFibreProductStack π w').toSchPseudofunctor.obj T),
      (hsα'.inv.as.app T).toNatTrans.app z = 𝟙 _ := by
    intro T z
    have h1 : (hsα'.hom.as.app T).toNatTrans.app z = 𝟙 _ :=
      twoFibreProductLift_sndIso_hom_app π b.chart.toSource _ _ _ T z
    have h := congrArg (fun m ↦ (m.as.app T).toNatTrans.app z) hsα'.hom_inv_id
    change (hsα'.hom.as.app T).toNatTrans.app z ≫ (hsα'.inv.as.app T).toNatTrans.app z =
      𝟙 _ at h
    rw [h1] at h
    exact (Category.id_comp _).symm.trans h
  let e₁ :=
    (α_ ρ α _) ≪≫ Bicategory.whiskerLeftIso ρ hfα ≪≫ hfρ ≪≫ hfα'.symm
  let e₂ :=
    (α_ ρ α _) ≪≫ Bicategory.whiskerLeftIso ρ hsα ≪≫
      (α_ ρ (TauCeti.Stack.twoFiberProduct.snd π w) (schemeStackMap b.map)).symm ≪≫
      Bicategory.whiskerRightIso hsρ _ ≪≫
      (α_ (TauCeti.Stack.twoFiberProduct.snd π w') (schemeStackMap r)
        (schemeStackMap b.map)) ≪≫
      Bicategory.whiskerLeftIso _ (coneSchemeMapComp r b.map).symm ≪≫
      hsα'.symm
  exact TauCeti.Stack.twoFiberProduct.isoMk π b.chart.toSource e₁ e₂
    (by
      ext T z
      change (π.app T).toFunctor.map ((e₁.hom.as.app T).toNatTrans.app z) ≫ 𝟙 _ ≫
          ((α'.app T).toFunctor.obj z).iso.hom ≫ 𝟙 _ =
        𝟙 _ ≫ (((ρ ≫ α).app T).toFunctor.obj z).iso.hom ≫ 𝟙 _ ≫
          (b.chart.toSource.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app z)
      have hsnd' : ((TauCeti.Stack.twoFiberProduct.snd π w').app T).toFunctor.obj z = z.snd :=
        rfl
      have he₁ : (e₁.hom.as.app T).toNatTrans.app z =
          𝟙 (((α' ≫ TauCeti.Stack.twoFiberProduct.fst π b.chart.toSource).app T).toFunctor.obj z) := by
        have hα : (hfα.hom.as.app T).toNatTrans.app ((ρ.app T).toFunctor.obj z) = 𝟙 _ :=
          twoFibreProductLift_fstIso_hom_app π b.chart.toSource _ _ _ T _
        have hρ : (hfρ.hom.as.app T).toNatTrans.app z = 𝟙 _ :=
          twoFibreProductLift_fstIso_hom_app π w _ _ _ T z
        simp [e₁, hfα'inv, hα, hρ]
        exact (CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans
          ((congrArg (· ≫ _) ((congrArg (fun η ↦ (η.as.app T).toNatTrans.app z)
              (Bicategory.whiskerLeftIso_hom ρ hfα)).trans
            ((congrArg (fun η ↦ η.toNatTrans.app z)
              (Pseudofunctor.StrongTrans.whiskerLeft_as_app _ _ ρ _ _ hfα.hom T)).trans
              ((CategoryTheory.Cat.whiskerLeft_app _ _ _).trans hα)))).trans
            ((congrArg (𝟙 _ ≫ ·) ((congrArg (fun η ↦ (η.as.app T).toNatTrans.app z)
                (Iso.trans_hom hfρ hfα'.symm)).trans
              ((CategoryTheory.Cat.Hom₂.comp_app _ _ _).trans
                ((congrArg (· ≫ _) hρ).trans
                  ((congrArg (𝟙 _ ≫ ·) (hfα'inv T z)).trans (Category.id_comp _)))))).trans
              (Category.id_comp _)))
      have he₂ : (e₂.hom.as.app T).toNatTrans.app z =
          ((coneSchemeMapComp r b.map).inv.as.app T).toNatTrans.app z.snd := by
        change (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
            ((schemeStackMap b.map).app T).toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫
            ((coneSchemeMapComp r b.map).inv.as.app T).toNatTrans.app z.snd ≫ 𝟙 _) = _
        simp only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
        exact Category.comp_id _
      have hα'iso : ((α'.app T).toFunctor.obj z).iso.hom =
          z.iso.hom ≫ (b'.overSource.inv.as.app T).toNatTrans.app z.snd :=
        coneNormalOver_iso_hom π b r hr T z
      have hφiso : (((ρ ≫ α).app T).toFunctor.obj z).iso.hom =
          z.iso.hom ≫ (b.overSource.inv.as.app T).toNatTrans.app (((schemeStackMap r).app T).toFunctor.obj z.snd) := by
        have hρiso : ((ρ.app T).toFunctor.obj z).iso.hom = z.iso.hom :=
          normalFibreRestriction_iso_hom π b r hr T z
        have hsndα : ((TauCeti.Stack.twoFiberProduct.snd π w).app T).toFunctor.obj
            ((ρ.app T).toFunctor.obj z) = ((ρ.app T).toFunctor.obj z).snd := rfl
        have hαiso : ((α.app T).toFunctor.obj ((ρ.app T).toFunctor.obj z)).iso.hom =
            ((ρ.app T).toFunctor.obj z).iso.hom ≫
              (b.overSource.inv.as.app T).toNatTrans.app ((ρ.app T).toFunctor.obj z).snd :=
          coneNormalOver_comp_iso_hom π b r hr T z
        have hcomp : (((ρ ≫ α).app T).toFunctor.obj z).iso.hom =
            ((α.app T).toFunctor.obj ((ρ.app T).toFunctor.obj z)).iso.hom := rfl
        have hsndρ : ((ρ.app T).toFunctor.obj z).snd =
            ((schemeStackMap r).app T).toFunctor.obj z.snd := rfl
        rw [hcomp, hαiso, hρiso]
        rfl
      have hb' : (b'.overSource.inv.as.app T).toNatTrans.app z.snd =
          (b.overSource.inv.as.app T).toNatTrans.app (((schemeStackMap r).app T).toFunctor.obj z.snd) ≫
            (b.chart.toSource.app T).toFunctor.map
              (((coneSchemeMapComp r b.map).inv.as.app T).toNatTrans.app z.snd) :=
        overSource_inv_app_of_restrict π b r hr T z
      rw [he₁, hα'iso, hφiso, he₂, hb']
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
        Category.comp_id]
      erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Category.assoc]
      rfl)

/-- Restriction of the normal fibre over a chart lift along an etale map is the normal fibre
of the restricted lift. -/
@[blueprint "HodgeAtoms.Stack.coneNormalOver_restrict"]
noncomputable def coneNormalOver_restrict
    {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (π : StackInGroupoids.Hom N X)
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r) :
    normalFibreRestriction π w (Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w) r
        (Iso.refl _) ≫ coneNormalOver π b ≅
      coneNormalOver π (restrictConeChartLift b r hr) :=
  coneNormalOver_restrict_aux π b r hr

set_option backward.isDefEq.respectTransparency false in
/-- The refinement data of a relative-cone chart lift along an etale map, from the
normal-fibre restriction comparison. -/
@[blueprint "HodgeAtoms.Stack.coneRefinementData_of_pasting"]
theorem coneRefinementData_of_pasting
    {X S N : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (π : StackInGroupoids.Hom N X)
    (Q : (c : RelativeConeEmbeddingChart p) → StackOver c.U)
    (j : ∀ c, StackInGroupoids.Hom (Q c).X (twoFibreProductStack π c.toSource))
    {W W' : Scheme.{0}} {w : StackInGroupoids.Hom (schemeStack W) X}
    (b : RelativeConeChartLift (p := p) w) (r : W' ⟶ W) (hr : Etale r) :
    coneRefinementData π Q j b r hr := by
  let w' := Pseudofunctor.StrongTrans.vcomp (schemeStackMap r) w
  let b' := restrictConeChartLift b r hr
  have hpasting : normalFibreRestriction π w w' r (Iso.refl _) ≫ coneNormalOver π b ≅
      coneNormalOver π b' := coneNormalOver_restrict π b r hr
  have h := twoFiberProduct_refinement (j b.chart) (coneNormalOver π b)
    (coneNormalOver π b') (normalFibreRestriction π w w' r (Iso.refl _)) hpasting
  dsimp only at h
  obtain ⟨e, chartProj, normalProj, hEq⟩ := h
  rw [coneRefinementData_iff]
  dsimp only
  refine ⟨⟨e, chartProj, normalProj, hpasting, hEq⟩, ?_⟩
  rw [saturatedImage_twoFiberProduct_snd]
  let σ := TauCeti.Stack.twoFiberProduct.snd
    (TauCeti.Stack.twoFiberProduct.snd (j b.chart) (coneNormalOver π b))
    (normalFibreRestriction π w w' r (Iso.refl _))
  let σ' := TauCeti.Stack.twoFiberProduct.snd (j b.chart) (coneNormalOver π b')
  have hsatProp : (saturatedImage (e.hom ≫ σ)).prop = (saturatedImage σ).prop := by
    funext b
    funext x
    apply propext
    rw [saturatedImage_prop, saturatedImage_prop]
    have hEquiv : ((e.hom.app b).toFunctor).IsEquivalence := e.isEquivalence_hom_app b
    haveI : (((Pseudofunctor.StrongTrans.toOplax e.hom).toOplax.app b).toFunctor).EssSurj :=
      hEquiv.essSurj
    exact Functor.essImage_comp_apply_of_essSurj
  have hsat := congrArg Pseudofunctor.ObjectProperty.mk hsatProp
  have hnormProp : (saturatedImage (e.hom ≫ σ)).prop = (saturatedImage σ').prop := by
    funext b
    funext x
    apply propext
    rw [saturatedImage_prop, saturatedImage_prop]
    have hEq := congrFun (Functor.essImage_eq_of_natIso
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp normalProj b))) x
    exact Iff.of_eq hEq
  have hnorm := congrArg Pseudofunctor.ObjectProperty.mk hnormProp
  exact hsat.symm.trans hnorm

end HodgeAtoms.Stack
