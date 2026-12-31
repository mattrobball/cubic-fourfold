module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible.api
public import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.structure_presheaf_is_sheaf

/-!
# Lifting point arrows and 2-cells through a morphism of stacks

Three helpers for the proof that a normal cone embedding induced by a conormal surjection
satisfies the strengthened chart clause:

* whiskering right by a morphism of stacks commutes with evaluation of a 2-cell from a
  scheme stack;
* an isomorphism between `f >> w` and `g >> w` from a scheme stack lifts along `w` when
  `w` is fully faithful on every fibre;
* an arrow of test points over a scheme morphism `φ` determines an isomorphism between
  `j` and `schemeStackMap φ >> j'` whose evaluation followed by the evaluation arrow is the
  given arrow.
-/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Whiskering right by a morphism of stacks commutes with evaluation of a 2-cell from a
scheme stack. -/
theorem yonedaEvaluation_whiskerRight_iso {C : Scheme.{u}} {X Y : StackInGroupoids.{u}}
    (w : StackInGroupoids.Hom X Y)
    {f g : StackInGroupoids.Hom (schemeStack C) X}
    (τ : @Iso ((schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory f g) :
    (Pseudofunctor.yonedaEvaluation Y.toSchPseudofunctor C).mapIso
        (Bicategory.whiskerRightIso τ w) =
      (w.app ⟨op C⟩).toFunctor.mapIso
        ((Pseudofunctor.yonedaEvaluation X.toSchPseudofunctor C).mapIso τ) := by
  apply Iso.ext
  simp only [Functor.mapIso_hom, Pseudofunctor.yonedaEvaluation_map]
  rw [CategoryTheory.Bicategory.whiskerRightIso_hom]
  rw [Pseudofunctor.StrongTrans.whiskerRight_as_app]
  rw [CategoryTheory.Cat.whiskerRight_app]

/-- An isomorphism between `f >> w` and `g >> w` from a scheme stack lifts along a morphism
`w` that is fully faithful on every fibre. -/
theorem exists_iso_of_whiskerRight_iso_schemeStack {C : Scheme.{u}}
    {X Y : StackInGroupoids.{u}} (w : StackInGroupoids.Hom X Y)
    (hw : ∀ S : Scheme.{u}, (w.app ⟨op S⟩).toFunctor.Faithful ∧ (w.app ⟨op S⟩).toFunctor.Full)
    {f g : StackInGroupoids.Hom (schemeStack C) X}
    (η : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.vcomp w) (g.vcomp w)) :
    ∃ τ : @Iso ((schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory f g,
      @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        X.toSchPseudofunctor Y.toSchPseudofunctor f g τ w = η := by
  let eX := TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv C X
  let eY := TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv C Y
  let hX := CategoryTheory.Equivalence.fullyFaithfulFunctor eX
  let hY := CategoryTheory.Equivalence.fullyFaithfulFunctor eY
  let Wf := (w.app ⟨op C⟩).toFunctor
  have hFaith : Wf.Faithful := (hw C).1
  have hFull : Wf.Full := (hw C).2
  let hW : Wf.FullyFaithful :=
    @CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _ _ _ _ Wf hFull hFaith
  let ηE : eY.functor.obj (f.vcomp w) ≅ eY.functor.obj (g.vcomp w) := eY.functor.mapIso η
  let ηE' : Wf.obj (eX.functor.obj f) ≅ Wf.obj (eX.functor.obj g) := ηE
  let lift : eX.functor.obj f ≅ eX.functor.obj g := hW.preimageIso ηE'
  let τ : @Iso ((schemeStack C).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory f g := hX.preimageIso lift
  refine ⟨τ, ?_⟩
  apply Iso.ext
  have hτ_eval : eX.functor.map τ.hom = lift.hom := by
    rw [show τ.hom = hX.preimage lift.hom from hX.preimageIso_hom lift]
    exact hX.map_preimage lift.hom
  have hlift_eval : Wf.map lift.hom = ηE.hom := by
    rw [show lift.hom = hW.preimage ηE'.hom from hW.preimageIso_hom ηE']
    exact hW.map_preimage ηE'.hom
  have h1 := congrArg Iso.hom
    (yonedaEvaluation_whiskerRight_iso (X := X) (Y := Y) w τ)
  change eY.functor.map
      (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        X.toSchPseudofunctor Y.toSchPseudofunctor f g τ w).hom =
    Wf.map ((Pseudofunctor.yonedaEvaluation X.toSchPseudofunctor C).mapIso τ).hom at h1
  have h2 : (Pseudofunctor.yonedaEvaluation X.toSchPseudofunctor C).mapIso τ =
      eX.functor.mapIso τ := rfl
  rw [h2] at h1
  simp only [Functor.mapIso_hom] at h1
  have hmap : eY.functor.map
      (@Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
        X.toSchPseudofunctor Y.toSchPseudofunctor f g τ w).hom =
      eY.functor.map η.hom := by
    rw [h1, hτ_eval, hlift_eval]
    rfl
  have hinj := congrArg hY.preimage hmap
  simpa [hY.preimage_map] using hinj

/-- An arrow of test points over a scheme morphism `φ` determines an isomorphism between `j`
and `schemeStackMap φ >> j'` whose evaluation followed by the evaluation arrow is the given
arrow. -/
theorem exists_iso_pointArrow_eval {P U : Scheme.{u}} {D : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom (schemeStack P) D)
    (j' : StackInGroupoids.Hom (schemeStack U) D)
    (f : schemePointObject j ⟶ schemePointObject j') (φ : P ⟶ U) (hφ : f.base = φ) :
    ∃ e : @Iso ((schemeStack P).toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory j ((schemeStackMap φ).vcomp j'),
      (coGrothendieckMapIso e).hom.app
          (⟨P, show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩⟩ :
            (schemeStack P).toSchPseudofunctor.CoGrothendieck) ≫
        evalArrow j' φ = f := by
  let pJ : D.toSchPseudofunctor.CoGrothendieck := schemePointObject j
  let pJ' : D.toSchPseudofunctor.CoGrothendieck :=
    schemePointObject ((schemeStackMap φ).vcomp j')
  let ev := evalArrow j' φ
  have hev_base : ev.base = φ := evalArrow_base j' φ
  obtain ⟨b, hb_base, hb_comp⟩ := StackBigFlatSite.factor_over D.toSchPseudofunctor D.isGroupoid
    (W := pJ) (Y := pJ') (Z := schemePointObject j') (a := f) (g := ev) (f := 𝟙 P)
    (by rw [hev_base]; exact (Category.id_comp φ).trans hφ.symm)
  obtain ⟨b', hb'⟩ := exists_ι_map_of_base_eq_id (X := D.toSchPseudofunctor) (V := P) b hb_base
  let eEq := TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv P D
  have : IsGroupoid (D.toSchPseudofunctor.obj ⟨op P⟩) := D.isGroupoid P
  let bIso : eEq.functor.obj j ≅ eEq.functor.obj ((schemeStackMap φ).vcomp j') := asIso b'
  let hff := CategoryTheory.Equivalence.fullyFaithfulFunctor eEq
  have hmap_j : eEq.functor.obj j = pJ.fiber := rfl
  have hmap_j' : eEq.functor.obj ((schemeStackMap φ).vcomp j') = pJ'.fiber := rfl
  let bIso' : eEq.functor.obj j ≅ eEq.functor.obj ((schemeStackMap φ).vcomp j') :=
    eqToIso hmap_j.symm ≪≫ bIso ≪≫ eqToIso hmap_j'
  let e : @Iso ((schemeStack P).toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory j ((schemeStackMap φ).vcomp j') :=
    hff.preimageIso bIso'
  refine ⟨e, ?_⟩
  have he_hom : e.hom = hff.preimage bIso'.hom := hff.preimageIso_hom bIso'
  have heval : eEq.functor.map e.hom = bIso'.hom := by
    rw [he_hom]
    exact hff.map_preimage bIso'.hom
  have hco : (coGrothendieckMapIso e).hom.app
      (⟨P, show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩⟩ :
        (schemeStack P).toSchPseudofunctor.CoGrothendieck) = b := by
    rw [coGrothendieckMapIso_hom_app]
    have hfib : (e.hom.as.app ⟨op P⟩).toNatTrans.app
        (show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩) = bIso'.hom := heval
    rw [hfib]
    change (Pseudofunctor.CoGrothendieck.ι D.toSchPseudofunctor P).map bIso'.hom = b
    have hbIso : bIso'.hom = b' := by
      simp [bIso', bIso]
    rw [hbIso, hb']
  rw [hco]
  exact hb_comp

/-- The chart compatibility equation can always be solved for the chart 2-cell `τ` when the
comparison through `w` is lifted from a scheme stack and `w` is fully faithful on every fibre. -/
theorem exists_chartClauseEquation_of_schemeStack_lift
    {Z W Dtot D0 : StackInGroupoids.{u}}
    {w : StackInGroupoids.Hom W Z} {p : StackInGroupoids.Hom Dtot Z}
    {inc : StackInGroupoids.Hom D0 Dtot} {zp : StackInGroupoids.Hom D0 W}
    (hcomm : @Iso (D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from zp.vcomp w)
      (show D0.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from inc.vcomp p))
    (B : ClosedBaseChangeChart w)
    (j : StackInGroupoids.Hom (schemeStack B.u.base) W)
    (s : (Over.mk B.immersion.normalConeToBase).left ⟶
      (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left)
    (dB : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left) Dtot)
    (cB : StackInGroupoids.Hom (schemeStack (Over.mk B.immersion.normalConeToBase).left) D0)
    (hsg : s ≫ ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫
        (𝔸(PUnit.{u + 1}; B.T) ↘ B.T)) =
      (Over.mk B.immersion.normalConeToBase).hom ≫ B.immersion)
    (chartComparison : @Iso ((schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        (schemeStackMap B.immersion).vcomp B.t)
      (show (schemeStack B.u.base).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from j.vcomp w))
    (σ : @Iso ((schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from dB.vcomp p)
        (show (schemeStack (Scheme.IdealSheafData.deformationSpace B.immersion.ker).left).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
          (schemeStackMap ((Scheme.IdealSheafData.deformationSpace B.immersion.ker).hom ≫ (𝔸(PUnit.{u + 1}; B.T) ↘ B.T))).vcomp B.t))
    (θ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from cB.vcomp inc)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ Dtot.toSchPseudofunctor from
          (schemeStackMap s).vcomp dB))
    (hw : ∀ S : Scheme.{u}, (w.app ⟨op S⟩).toFunctor.Faithful ∧ (w.app ⟨op S⟩).toFunctor.Full) :
    ∃ τ : @Iso ((schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from cB.vcomp zp)
        (show (schemeStack (Over.mk B.immersion.normalConeToBase).left).toSchPseudofunctor ⟶ W.toSchPseudofunctor from
          (schemeStackMap (Over.mk B.immersion.normalConeToBase).hom).vcomp j),
      ChartClauseEquation hcomm B j s dB cB hsg chartComparison σ θ τ := by
  let C := (Over.mk B.immersion.normalConeToBase).left
  let Chom : C ⟶ B.u.base := (Over.mk B.immersion.normalConeToBase).hom
  let L := chartClauseLeftIso hcomm B j s dB cB hsg chartComparison σ θ
  let b2 := chartClauseAssocIso B j
  let η : @Iso ((schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        (cB.vcomp zp).vcomp w)
      (show (schemeStack C).toSchPseudofunctor ⟶ Z.toSchPseudofunctor from
        ((schemeStackMap Chom).vcomp j).vcomp w) := L ≪≫ b2.symm
  obtain ⟨τ, hτ⟩ := exists_iso_of_whiskerRight_iso_schemeStack w hw η
  refine ⟨τ, ?_⟩
  rw [chartClauseEquation_iff_leftIso]
  rw [show @Bicategory.whiskerRightIso SchPseudofunctor _ (schemeStack C).toSchPseudofunctor
      W.toSchPseudofunctor Z.toSchPseudofunctor
      (cB.vcomp zp) ((schemeStackMap Chom).vcomp j) τ w = η from hτ]
  simp [η, b2, L]

end HodgeAtoms.Stack
