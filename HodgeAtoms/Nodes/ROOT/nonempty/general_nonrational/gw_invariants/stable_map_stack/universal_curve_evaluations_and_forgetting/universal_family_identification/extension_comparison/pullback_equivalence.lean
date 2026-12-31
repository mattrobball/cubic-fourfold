module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.lift_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.slice_summand_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.coherent_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.pullback_strict_base_change

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import TauCeti.CategoryTheory.Comma.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.schemeStackHom_eq
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open Limits Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The second component of an object of the extended 2-pullback lies over the structure
map determined by its first component: `SliceExtension.g y.snd` equals
`absoluteArrow y.fst ≫ S.hom`. -/
private theorem pullbackEquivalence_g_snd_eq
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift
    let absolute := fun S : Scheme.{0} =>
      (schemeStack S).toSchPseudofunctor.comp catULift.{1}
    let absolutePoint := fun {R S : Scheme.{0}} (b : R ⟶ S) =>
      (show (absolute S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let absoluteArrow := fun {R S : Scheme.{0}} (x : (absolute S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
        (represent : ∀ S : B,
          (sliceExtension (h S)).StrongTrans (absolute S.left))
        (representEquiv : ∀ (S : B) (R : Scheme.{0}),
          ((represent S).app ⟨op R⟩).toFunctor.IsEquivalence)
        (representAt : ∀ (S : B) (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ))
            (p : (h S).obj ⟨op (Over.mk g)⟩),
          ((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
            absolutePoint (arrow p).left)
        (projection : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (classify : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
          (absolute S.left).StrongTrans (sliceExtension M))
        (strictU : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (strictUeq : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)),
          ((inclFibre (F := U.1) R g) ⋙ (strictU.app ⟨op R⟩).toFunctor) =
            (((U.2.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := M) R g)))
        (strictUiso : Nonempty (@Iso _
            (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension U.1)
              (G := sliceExtension M)) strictU projection))
        (strictS : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
          (sliceExtension (h S)).StrongTrans (sliceExtension M))
        (strictSObj : ∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
            (g : R ⟶ Spec (.of ℂ)) (p : (h S).obj ⟨op (Over.mk g)⟩),
          ((strictS S ξ).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
            SliceExtension.mk g (((cl S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj p))
        (strictSiso : ∀ (S : B) (ξ : M.obj ⟨op S⟩), Nonempty (@Iso _
            (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension (h S))
              (G := sliceExtension M)) ((represent S).vcomp (classify S ξ)) (strictS S ξ)))
        (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
        (y : (TauCeti.Stack.twoFiberProduct.{0, 1} (classify S ξ) projection).obj ⟨op R⟩),
      SliceExtension.g y.snd = absoluteArrow y.fst ≫ S.hom := by
  intro B M U h absolute absolutePoint absoluteArrow point arrow
    cl represent representEquiv representAt projection classify strictU strictUeq
    strictUiso strictS strictSObj strictSiso S ξ R y
  -- The comparison isomorphism of `y` identifies the two structure maps.
  have h1 : SliceExtension.g (((classify S ξ).app ⟨op R⟩).toFunctor.obj y.fst)
      = SliceExtension.g ((projection.app ⟨op R⟩).toFunctor.obj y.snd) :=
    HodgeAtoms.Stack.SliceExtension.g_eq_of_hom y.iso.hom
  -- A representative of `y.fst` under `represent`.
  haveI : ((represent S).app ⟨op R⟩).toFunctor.IsEquivalence := representEquiv S R
  set z := ((represent S).app ⟨op R⟩).toFunctor.objPreimage y.fst with hzdef
  have iz : ((represent S).app ⟨op R⟩).toFunctor.obj z ≅ y.fst :=
    ((represent S).app ⟨op R⟩).toFunctor.objObjPreimageIso y.fst
  set gz := SliceExtension.g z with hgzdef
  set pz := (SliceExtension.base_eq z).symm ▸ z.1.fiber with hpzdef
  have hz : SliceExtension.mk gz pz = z := SliceExtension.mk_eta' z rfl
  -- The structure map of `classify y.fst` is `gz`.
  have h3 : SliceExtension.g (((classify S ξ).app ⟨op R⟩).toFunctor.obj y.fst) = gz := by
    have e1 := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom
      (((classify S ξ).app ⟨op R⟩).toFunctor.mapIso iz).hom
    have e2 := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (Classical.choice (strictSiso S ξ)) ⟨op R⟩))).app z).hom
    have e3 : ((strictS S ξ).app ⟨op R⟩).toFunctor.obj z
        = SliceExtension.mk gz (((cl S ξ).app ⟨op (Over.mk gz)⟩).toFunctor.obj pz) :=
      (congrArg ((strictS S ξ).app ⟨op R⟩).toFunctor.obj hz.symm).trans
        (strictSObj S ξ R gz pz)
    have e4 : SliceExtension.g (((strictS S ξ).app ⟨op R⟩).toFunctor.obj z) = gz := by
      rw [e3]
      exact SliceExtension.mk_g _ _
    exact e1.symm.trans (e2.trans e4)
  -- The structure map of `projection y.snd` is `SliceExtension.g y.snd`.
  have h4 : SliceExtension.g ((projection.app ⟨op R⟩).toFunctor.obj y.snd)
      = SliceExtension.g y.snd := by
    have τ := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (Classical.choice strictUiso) ⟨op R⟩))).app y.snd
    have e1 := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom τ.hom
    set uy := (SliceExtension.base_eq y.snd).symm ▸ y.snd.1.fiber with huydef
    have hy : SliceExtension.mk (SliceExtension.g y.snd) uy = y.snd :=
      SliceExtension.mk_eta' y.snd rfl
    have eU0 : ((strictU.app ⟨op R⟩).toFunctor.obj
          (SliceExtension.mk (SliceExtension.g y.snd) uy))
        = SliceExtension.mk (SliceExtension.g y.snd)
            (((U.2.app ⟨op (Over.mk (SliceExtension.g y.snd))⟩).toFunctor).obj uy) :=
      congrArg (fun F => F.obj uy) (strictUeq R (SliceExtension.g y.snd))
    have eU : ((strictU.app ⟨op R⟩).toFunctor.obj y.snd)
        = SliceExtension.mk (SliceExtension.g y.snd)
            (((U.2.app ⟨op (Over.mk (SliceExtension.g y.snd))⟩).toFunctor).obj uy) :=
      (congrArg ((strictU.app ⟨op R⟩).toFunctor.obj) hy.symm).trans eU0
    have e2 : SliceExtension.g (((strictU.app ⟨op R⟩).toFunctor.obj y.snd))
        = SliceExtension.g y.snd := by
      rw [eU]
      exact SliceExtension.mk_g _ _
    exact e1.symm.trans e2
  -- `gz` is the structure map determined by `y.fst`.
  have h5 : gz = absoluteArrow y.fst ≫ S.hom := by
    have hrepz : (((represent S).app ⟨op R⟩).toFunctor.obj z)
        = absolutePoint (arrow pz).left :=
      (congrArg ((represent S).app ⟨op R⟩).toFunctor.obj hz.symm).trans
        (representAt S R gz pz)
    have harrow : (arrow pz).left = absoluteArrow y.fst := by
      have h1' : absoluteArrow (((represent S).app ⟨op R⟩).toFunctor.obj z)
          = absoluteArrow y.fst :=
        HodgeAtoms.Stack.schemeStackHom_eq (ULiftHom.down.map iz.hom)
      rw [hrepz] at h1'
      exact h1'
    have hw := Over.w (arrow pz)
    rw [harrow] at hw
    exact hw.symm
  exact (h4.symm.trans h1.symm).trans (h3.trans h5)

set_option backward.isDefEq.respectTransparency false in
/-- Every object of the extended 2-pullback is isomorphic to a lift of a slice pullback
object: given `y` in `Q_xi(R)` lying over `g = absoluteArrow y.fst ≫ S.hom` (the hypothesis
`hg`) and a point `p` of `h_S` over `Over.mk g` with `(arrow p).left = absoluteArrow y.fst`,
the conjugate of `y.iso` in the `g`-summand of `sliceExtension(M)` lifts through
`inclFibre` to an isomorphism in the summand, giving `x` in the slice 2-pullback at
`Over.mk g` whose lift is isomorphic to `y` in `Q_xi(R)`. -/
private theorem pullbackEquivalence_exists_lift_iso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift
    let absolute := fun S : Scheme.{0} =>
      (schemeStack S).toSchPseudofunctor.comp catULift.{1}
    let absolutePoint := fun {R S : Scheme.{0}} (b : R ⟶ S) =>
      (show (absolute S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let absoluteArrow := fun {R S : Scheme.{0}} (x : (absolute S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
        (represent : ∀ S : B,
          (sliceExtension (h S)).StrongTrans (absolute S.left))
        (representAt : ∀ (S : B) (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ))
            (p : (h S).obj ⟨op (Over.mk g)⟩),
          ((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
            absolutePoint (arrow p).left)
        (projection : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (classify : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
          (absolute S.left).StrongTrans (sliceExtension M))
        (strictU : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (strictUeq : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)),
          ((inclFibre (F := U.1) R g) ⋙ (strictU.app ⟨op R⟩).toFunctor) =
            (((U.2.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := M) R g)))
        (strictUiso : Nonempty (@Iso _
            (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension U.1)
              (G := sliceExtension M)) strictU projection))
        (strictS : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
          (sliceExtension (h S)).StrongTrans (sliceExtension M))
        (strictSObj : ∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
            (g : R ⟶ Spec (.of ℂ)) (p : (h S).obj ⟨op (Over.mk g)⟩),
          ((strictS S ξ).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
            SliceExtension.mk g (((cl S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj p))
        (strictSiso : ∀ (S : B) (ξ : M.obj ⟨op S⟩), Nonempty (@Iso _
            (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension (h S))
              (G := sliceExtension M)) ((represent S).vcomp (classify S ξ)) (strictS S ξ)))
        (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
        (y : (TauCeti.Stack.twoFiberProduct.{0, 1} (classify S ξ) projection).obj ⟨op R⟩)
        (hg : SliceExtension.g y.snd = absoluteArrow y.fst ≫ S.hom)
        (p : (h S).obj ⟨op (Over.mk (absoluteArrow y.fst ≫ S.hom))⟩)
        (hp : (arrow p).left = absoluteArrow y.fst),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) =>
        TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let Q := fun (S : B) (ξ : M.obj ⟨op S⟩) =>
        TauCeti.Stack.twoFiberProduct.{0, 1} (classify S ξ) projection
      let lift := fun (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
          (g : R ⟶ Spec (.of ℂ)) (x : (P S ξ).obj ⟨op (Over.mk g)⟩) =>
        (show (Q S ξ).obj ⟨op R⟩ from
          ⟨((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g x.fst),
            SliceExtension.mk g x.snd,
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (Classical.choice (strictSiso S ξ)) ⟨op R⟩)).app
              (SliceExtension.mk g x.fst) ≪≫
              eqToIso (strictSObj S ξ R g x.fst) ≪≫
              (inclFibre (F := M) R g).mapIso x.iso ≪≫
              (eqToIso (congrArg (fun F => F.obj x.snd) (strictUeq R g))).symm ≪≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (Classical.choice strictUiso) ⟨op R⟩)).app
                (SliceExtension.mk g x.snd)⟩)
      ∃ x : (P S ξ).obj ⟨op (Over.mk (absoluteArrow y.fst ≫ S.hom))⟩,
        Nonempty (lift S ξ R (absoluteArrow y.fst ≫ S.hom) x ≅ y) := by
  intro B M U h absolute absolutePoint absoluteArrow point arrow
    cl represent representAt projection classify strictU strictUeq strictUiso
    strictS strictSObj strictSiso S ξ R y hg p hp P Q lift
  have hfst : ((represent S).app ⟨op R⟩).toFunctor.obj
        (SliceExtension.mk (absoluteArrow y.fst ≫ S.hom) p) = y.fst :=
    (representAt S R _ p).trans (congrArg absolutePoint hp)
  let ag : R ⟶ Spec (.of ℂ) := absoluteArrow y.fst ≫ S.hom
  set uy := hg ▸ ((SliceExtension.base_eq y.snd).symm ▸ y.snd.1.fiber) with huydef
  have hy2 : SliceExtension.mk ag uy = y.snd := SliceExtension.mk_eta' y.snd hg
  have hUeq : ((strictU.app ⟨op R⟩).toFunctor.obj y.snd)
      = SliceExtension.mk ag (((U.2.app ⟨op (Over.mk ag)⟩).toFunctor).obj uy) :=
    (congrArg ((strictU.app ⟨op R⟩).toFunctor.obj) hy2.symm).trans
      (congrArg (fun F => F.obj uy) (strictUeq R ag))
  set σp := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (Classical.choice (strictSiso S ξ)) ⟨op R⟩))).app (SliceExtension.mk ag p) with hσpdef
  set τy := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (Classical.choice strictUiso) ⟨op R⟩))).app y.snd with hτydef
  set τm := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (Classical.choice strictUiso) ⟨op R⟩))).app (SliceExtension.mk ag uy) with hτmdef
  set hα : (((classify S ξ).app ⟨op R⟩).toFunctor.obj y.fst) ≅
        (inclFibre (F := M) R ag).obj (((cl S ξ).app ⟨op (Over.mk ag)⟩).toFunctor.obj p) :=
    (eqToIso (congrArg ((classify S ξ).app ⟨op R⟩).toFunctor.obj hfst)).symm ≪≫
      σp ≪≫ eqToIso (strictSObj S ξ R ag p) with hαdef
  set hβ : ((projection.app ⟨op R⟩).toFunctor.obj y.snd) ≅
        (inclFibre (F := M) R ag).obj (((U.2.app ⟨op (Over.mk ag)⟩).toFunctor).obj uy) :=
    τy.symm ≪≫ eqToIso hUeq with hβdef
  set e := hα.symm ≪≫ y.iso ≪≫ hβ with hedef
  set xiso := (inclFibre (F := M) R ag).preimageIso e with hxisodef
  have hxiso : (inclFibre (F := M) R ag).mapIso xiso = e := by
    rw [hxisodef]
    ext <;> simp
  have hxhom : (inclFibre (F := M) R ag).map xiso.hom = e.hom :=
    congrArg Iso.hom hxiso
  refine ⟨⟨p, uy, xiso⟩, ⟨?_⟩⟩
  have hexp : (lift S ξ R ag ⟨p, uy, xiso⟩).iso.hom
      = σp.hom ≫ eqToHom (strictSObj S ξ R ag p) ≫
        (inclFibre (F := M) R ag).map xiso.hom ≫
        eqToHom (congrArg (fun F => F.obj uy) (strictUeq R ag)).symm ≫ τm.hom := by
    show ((σp ≪≫ eqToIso (strictSObj S ξ R ag p) ≪≫
      (inclFibre (F := M) R ag).mapIso xiso ≪≫
      (eqToIso (congrArg (fun F => F.obj uy) (strictUeq R ag))).symm ≪≫ τm).hom) = _
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, Functor.mapIso_hom]
  refine CategoricalPullback.mkIso (eqToIso hfst) (eqToIso hy2) ?_
  have hnat : ((strictU.app ⟨op R⟩).toFunctor).map (eqToHom hy2.symm) ≫ τm.hom
      = τy.hom ≫ ((projection.app ⟨op R⟩).toFunctor).map (eqToHom hy2.symm) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (Classical.choice strictUiso) ⟨op R⟩)).hom.naturality (eqToHom hy2.symm)
  have hseg : eqToHom (hUeq.trans (congrArg (fun F => F.obj uy) (strictUeq R ag)).symm)
      = ((strictU.app ⟨op R⟩).toFunctor).map (eqToHom hy2.symm) := by
    rw [eqToHom_map]
  have hseg2 : τy.inv ≫
        eqToHom (hUeq.trans (congrArg (fun F => F.obj uy) (strictUeq R ag)).symm) ≫
        τm.hom ≫
        eqToHom (congrArg ((projection.app ⟨op R⟩).toFunctor.obj) hy2) = 𝟙 _ := by
    calc τy.inv ≫
          eqToHom (hUeq.trans (congrArg (fun F => F.obj uy) (strictUeq R ag)).symm) ≫
          τm.hom ≫
          eqToHom (congrArg ((projection.app ⟨op R⟩).toFunctor.obj) hy2)
        = τy.inv ≫ (((strictU.app ⟨op R⟩).toFunctor).map (eqToHom hy2.symm) ≫ τm.hom) ≫
          eqToHom (congrArg ((projection.app ⟨op R⟩).toFunctor.obj) hy2) := by
          rw [hseg]
          simp only [Category.assoc]
      _ = τy.inv ≫ (τy.hom ≫ ((projection.app ⟨op R⟩).toFunctor).map (eqToHom hy2.symm)) ≫
          eqToHom (congrArg ((projection.app ⟨op R⟩).toFunctor.obj) hy2) := by
          rw [hnat]
      _ = 𝟙 _ := by
          have hcancel2 : eqToHom (hy2.symm.trans hy2)
              = 𝟙 y.snd := by
            rw [show hy2.symm.trans hy2 = rfl from Subsingleton.elim _ _]
            exact eqToHom_refl _ _
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]
          rw [← eqToHom_map ((projection.app ⟨op R⟩).toFunctor) hy2, ← Functor.map_comp,
            eqToHom_trans, hcancel2, CategoryTheory.Functor.map_id]
  have hcancel : ∀ {X : (sliceExtension M).obj ⟨op R⟩} (hh : X = X),
      eqToHom hh = 𝟙 X := by
    intro X hh
    rw [show hh = rfl from Subsingleton.elim _ _]
    exact eqToHom_refl _ _
  rw [hexp, hxhom, hedef]
  simp only [hαdef, hβdef, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    eqToIso.hom, eqToIso.inv, Functor.mapIso_hom, eqToHom_trans_assoc, hcancel,
    Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp, eqToHom_map,
    Category.assoc]
  rw [hseg2]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The functor between categorical pullbacks induced by fully faithful component functors
and natural isomorphisms identifying the two squares over a faithful functor `I`: it sends
`(x, y, e)` to `(FA x, GB y, α ≪≫ I(e) ≪≫ β.symm)`, and it is fully faithful. -/
private theorem pullbackEquivalence_categoricalPullback_map
    {A A' B B' C0 C1 : Type*} [Category A] [Category A'] [Category B] [Category B']
    [Category C0] [Category C1]
    (F : A ⥤ C0) (G : B ⥤ C0) (F' : A' ⥤ C1) (G' : B' ⥤ C1)
    (FA : A ⥤ A') (GB : B ⥤ B') (I : C0 ⥤ C1)
    [FA.Full] [FA.Faithful] [GB.Full] [GB.Faithful] [I.Faithful]
    (α : FA ⋙ F' ≅ F ⋙ I) (β : GB ⋙ G' ≅ G ⋙ I) :
    ∃ L : CategoricalPullback F G ⥤ CategoricalPullback F' G',
      (∀ x, L.obj x =
        ⟨FA.obj x.fst, GB.obj x.snd, α.app x.fst ≪≫ I.mapIso x.iso ≪≫ β.symm.app x.snd⟩) ∧
      Nonempty L.FullyFaithful := by
  have hw : ∀ {x y : CategoricalPullback F G} (φ : x ⟶ y),
      F'.map (FA.map φ.fst) ≫
        (α.app y.fst ≪≫ I.mapIso y.iso ≪≫ β.symm.app y.snd).hom =
      (α.app x.fst ≪≫ I.mapIso x.iso ≪≫ β.symm.app x.snd).hom ≫ G'.map (GB.map φ.snd) := by
    intro x y φ
    have hα := α.hom.naturality φ.fst
    have hβ := β.symm.hom.naturality φ.snd
    have hφ := φ.w
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Category.assoc] at hα hβ ⊢
    have hαapp : ∀ X, (α.app X).hom = α.hom.app X := fun X => rfl
    have hβapp : ∀ X, (β.symm.app X).hom = β.inv.app X := fun X => rfl
    simp only [hαapp, hβapp]
    have hmap : I.map (F.map φ.fst) ≫ I.map y.iso.hom =
        I.map (F.map φ.fst ≫ y.iso.hom) :=
      (Functor.map_comp I (F.map φ.fst) y.iso.hom).symm
    rw [reassoc_of% hα, reassoc_of% hmap, hφ,
      Functor.map_comp I x.iso.hom (G.map φ.snd)]
    simp only [Category.assoc]
    rw [hβ]
  let L : CategoricalPullback F G ⥤ CategoricalPullback F' G' :=
    { obj := fun x =>
        ⟨FA.obj x.fst, GB.obj x.snd, α.app x.fst ≪≫ I.mapIso x.iso ≪≫ β.symm.app x.snd⟩
      map := fun {x y} φ => ⟨FA.map φ.fst, GB.map φ.snd, hw φ⟩
      map_id := fun x => by ext <;> simp
      map_comp := fun {x y z} φ ψ => by ext <;> simp }
  have hobj : ∀ x, L.obj x =
      ⟨FA.obj x.fst, GB.obj x.snd, α.app x.fst ≪≫ I.mapIso x.iso ≪≫ β.symm.app x.snd⟩ :=
    fun x => rfl
  have hFaith : L.Faithful := by
    constructor
    intro x y φ ψ h
    apply CategoricalPullback.hom_ext
    · apply FA.map_injective
      exact congrArg CategoricalPullback.Hom.fst h
    · apply GB.map_injective
      exact congrArg CategoricalPullback.Hom.snd h
  have hFull : L.Full := by
    constructor
    intro x y θ
    obtain ⟨φf, hφf⟩ := FA.map_surjective θ.fst
    obtain ⟨φs, hφs⟩ := GB.map_surjective θ.snd
    have hw' : F.map φf ≫ y.iso.hom = x.iso.hom ≫ G.map φs := by
      have hθ := θ.w
      have hisox : (L.obj x).iso =
          α.app x.fst ≪≫ I.mapIso x.iso ≪≫ β.symm.app x.snd := rfl
      have hisoy : (L.obj y).iso =
          α.app y.fst ≪≫ I.mapIso y.iso ≪≫ β.symm.app y.snd := rfl
      rw [hisox, hisoy] at hθ
      simp only [← hφf, ← hφs] at hθ
      have hα := α.hom.naturality φf
      have hβ := β.symm.hom.naturality φs
      have hαapp : ∀ X, (α.app X).hom = α.hom.app X := fun X => rfl
      have hβapp : ∀ X, (β.symm.app X).hom = β.inv.app X := fun X => rfl
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
        Category.assoc, hαapp, hβapp] at hθ hα hβ
      rw [reassoc_of% hα, ← hβ] at hθ
      have hmid : I.map (F.map φf) ≫ I.map y.iso.hom =
          I.map x.iso.hom ≫ I.map (G.map φs) := by
        apply (cancel_mono (β.inv.app y.snd)).1
        apply (cancel_epi (α.hom.app x.fst)).1
        simpa only [Category.assoc] using hθ
      apply I.map_injective
      rw [Functor.map_comp, Functor.map_comp]
      exact hmid
    exact ⟨⟨φf, φs, hw'⟩, CategoricalPullback.hom_ext hφf hφs⟩
  haveI := hFaith
  haveI := hFull
  exact ⟨L, hobj, ⟨CategoryTheory.Functor.FullyFaithful.ofFullyFaithful L⟩⟩

private theorem pullbackEquivalence_map_components
    {A A' B B' C0 C1 : Type*} [Category A] [Category A'] [Category B] [Category B']
    [Category C0] [Category C1]
    (F : A ⥤ C0) (G : B ⥤ C0) (F' : A' ⥤ C1) (G' : B' ⥤ C1)
    {Z : Type*} [Category Z]
    (K : A ⥤ Z) (V : Z ⥤ A') (GB : B ⥤ B') (I : C0 ⥤ C1)
    [K.Full] [K.Faithful] [V.IsEquivalence] [GB.Full] [GB.Faithful] [I.Faithful]
    (a : A → C1) (b : B → C1)
    (l : ∀ x, F'.obj ((K ⋙ V).obj x) ≅ a x) (r : ∀ y, b y ≅ G'.obj (GB.obj y))
    (hl : ∀ x, a x = I.obj (F.obj x)) (hr : ∀ y, b y = I.obj (G.obj y))
    (nl : ∀ x y (f : x ⟶ y), F'.map ((K ⋙ V).map f) ≫ (l y ≪≫ eqToIso (hl y)).hom =
      (l x ≪≫ eqToIso (hl x)).hom ≫ I.map (F.map f))
    (nr : ∀ x y (f : x ⟶ y), G'.map (GB.map f) ≫ ((r y).symm ≪≫ eqToIso (hr y)).hom =
      ((r x).symm ≪≫ eqToIso (hr x)).hom ≫ I.map (G.map f)) :
    ∃ L : CategoricalPullback F G ⥤ CategoricalPullback F' G',
      (∀ x, L.obj x = ⟨(K ⋙ V).obj x.fst, GB.obj x.snd,
        l x.fst ≪≫ eqToIso (hl x.fst) ≪≫ I.mapIso x.iso ≪≫
          (eqToIso (hr x.snd)).symm ≪≫ r x.snd⟩) ∧ Nonempty L.FullyFaithful := by
  let α : (K ⋙ V) ⋙ F' ≅ F ⋙ I :=
    NatIso.ofComponents (fun x => l x ≪≫ eqToIso (hl x)) (fun {x y} f => nl x y f)
  let β : GB ⋙ G' ≅ G ⋙ I :=
    NatIso.ofComponents (fun y => (r y).symm ≪≫ eqToIso (hr y)) (fun {x y} f => nr x y f)
  obtain ⟨L, hL, hff⟩ := pullbackEquivalence_categoricalPullback_map F G F' G' (K ⋙ V) GB I α β
  refine ⟨L, ?_, hff⟩
  intro x
  refine (hL x).trans (congrArg (fun i => CategoricalPullback.mk
    (F := F') (G := G') ((K ⋙ V).obj x.fst) (GB.obj x.snd) i) (Iso.ext ?_))
  exact Category.assoc (l x.fst).hom (eqToIso (hl x.fst)).hom _

/-- Sealed: `inclFibre` sends `x` to the strict fibre object `SliceExtension.mk g x`. -/
private theorem pullbackEquivalence_inclFibre_obj_eq_mk
    {C : Type*} [Category C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat}
    (T : C) (g : T ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩) :
    (inclFibre (F := F) T g).obj x = SliceExtension.mk g x :=
  rfl

/-- Sealed FF lift: same conclusion shape as `map_components`, with the object formula written
so a GW caller can `exact` it after naming component functors (no further whnf through lets). -/
private theorem pullbackEquivalence_map_components_liftFF
    {A A' B B' C0 C1 : Type*} [Category A] [Category A'] [Category B] [Category B']
    [Category C0] [Category C1]
    (F : A ⥤ C0) (G : B ⥤ C0) (F' : A' ⥤ C1) (G' : B' ⥤ C1)
    {Z : Type*} [Category Z]
    (K : A ⥤ Z) (V : Z ⥤ A') (GB : B ⥤ B') (I : C0 ⥤ C1)
    [K.Full] [K.Faithful] [V.IsEquivalence] [GB.Full] [GB.Faithful] [I.Faithful]
    (a : A → C1) (b : B → C1)
    (l : ∀ x, F'.obj ((K ⋙ V).obj x) ≅ a x) (r : ∀ y, b y ≅ G'.obj (GB.obj y))
    (hl : ∀ x, a x = I.obj (F.obj x)) (hr : ∀ y, b y = I.obj (G.obj y))
    (nl : ∀ x y (f : x ⟶ y), F'.map ((K ⋙ V).map f) ≫ (l y ≪≫ eqToIso (hl y)).hom =
      (l x ≪≫ eqToIso (hl x)).hom ≫ I.map (F.map f))
    (nr : ∀ x y (f : x ⟶ y), G'.map (GB.map f) ≫ ((r y).symm ≪≫ eqToIso (hr y)).hom =
      ((r x).symm ≪≫ eqToIso (hr x)).hom ≫ I.map (G.map f))
    (liftObj : CategoricalPullback F G → CategoricalPullback F' G')
    (hobj : ∀ x, liftObj x =
      ⟨(K ⋙ V).obj x.fst, GB.obj x.snd,
        l x.fst ≪≫ eqToIso (hl x.fst) ≪≫ I.mapIso x.iso ≪≫
          (eqToIso (hr x.snd)).symm ≪≫ r x.snd⟩) :
    ∃ L : CategoricalPullback F G ⥤ CategoricalPullback F' G',
      (∀ x, L.obj x = liftObj x) ∧ Nonempty L.FullyFaithful := by
  obtain ⟨L, hL, hff⟩ :=
    pullbackEquivalence_map_components F G F' G' K V GB I a b l r hl hr nl nr
  exact ⟨L, fun x => (hL x).trans (hobj x).symm, hff⟩

/-- Commuting square for the five-fold comparison iso from NatIso naturality. -/
private theorem pullbackEquivalence_catPullback_component_w
    {A A' B B' C0 C1 : Type*} [Category A] [Category A'] [Category B] [Category B']
    [Category C0] [Category C1]
    (F : A ⥤ C0) (G : B ⥤ C0) (F' : A' ⥤ C1) (G' : B' ⥤ C1)
    (FA : A ⥤ A') (GB : B ⥤ B') (I : C0 ⥤ C1)
    (α : FA ⋙ F' ≅ F ⋙ I) (β : GB ⋙ G' ≅ G ⋙ I)
    {x y : CategoricalPullback F G} (φ : x ⟶ y) :
    F'.map (FA.map φ.fst) ≫
      (α.app y.fst ≪≫ I.mapIso y.iso ≪≫ β.symm.app y.snd).hom =
    (α.app x.fst ≪≫ I.mapIso x.iso ≪≫ β.symm.app x.snd).hom ≫
      G'.map (GB.map φ.snd) := by
  have hα := α.hom.naturality φ.fst
  have hβ := β.symm.hom.naturality φ.snd
  have hφ := φ.w
  simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Category.assoc] at hα hβ ⊢
  have hαapp : ∀ X, (α.app X).hom = α.hom.app X := fun X => rfl
  have hβapp : ∀ X, (β.symm.app X).hom = β.inv.app X := fun X => rfl
  simp only [hαapp, hβapp]
  have hmap : I.map (F.map φ.fst) ≫ I.map y.iso.hom =
      I.map (F.map φ.fst ≫ y.iso.hom) :=
    (Functor.map_comp I (F.map φ.fst) y.iso.hom).symm
  rw [reassoc_of% hα, reassoc_of% hmap, hφ,
    Functor.map_comp I x.iso.hom (G.map φ.snd)]
  simp only [Category.assoc]
  rw [hβ]

/-- Fully faithfulness of a componentwise categorical-pullback map. -/
private theorem pullbackEquivalence_catPullback_component_ff
    {A A' B B' C0 C1 : Type*} [Category A] [Category A'] [Category B] [Category B']
    [Category C0] [Category C1]
    (F : A ⥤ C0) (G : B ⥤ C0) (F' : A' ⥤ C1) (G' : B' ⥤ C1)
    (FA : A ⥤ A') (GB : B ⥤ B') (I : C0 ⥤ C1)
    [FA.Full] [FA.Faithful] [GB.Full] [GB.Faithful] [I.Faithful]
    (α : FA ⋙ F' ≅ F ⋙ I) (β : GB ⋙ G' ≅ G ⋙ I) :
    ∃ L : CategoricalPullback F G ⥤ CategoricalPullback F' G',
      (∀ x, L.obj x =
        ⟨FA.obj x.fst, GB.obj x.snd, α.app x.fst ≪≫ I.mapIso x.iso ≪≫ β.symm.app x.snd⟩) ∧
      Nonempty L.FullyFaithful :=
  pullbackEquivalence_categoricalPullback_map F G F' G' FA GB I α β

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the first comparison isomorphism for the lift functor on the `g`-summand:
for a morphism `φ` in the representable fibre (a discrete category, so `φ` is determined by
an equality of its endpoints), the classifying map applied to the represented inclusion of
`φ`, followed by the strictS comparison at the target, equals the strictS comparison at the
source followed by the summand inclusion of the classifying morphism. -/
private theorem pullbackEquivalence_alpha_naturality
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift
    let absolute := fun S : Scheme.{0} =>
      (schemeStack S).toSchPseudofunctor.comp catULift.{1}
    let absolutePoint := fun {R S : Scheme.{0}} (b : R ⟶ S) =>
      (show (absolute S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let absoluteArrow := fun {R S : Scheme.{0}} (x : (absolute S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
        (represent : ∀ S : B,
          (sliceExtension (h S)).StrongTrans (absolute S.left))
        (classify : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
          (absolute S.left).StrongTrans (sliceExtension M))
        (strictS : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
          (sliceExtension (h S)).StrongTrans (sliceExtension M))
        (strictSObj : ∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
            (g : R ⟶ Spec (.of ℂ)) (p : (h S).obj ⟨op (Over.mk g)⟩),
          ((strictS S ξ).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
            SliceExtension.mk g (((cl S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj p))
        (strictSiso : ∀ (S : B) (ξ : M.obj ⟨op S⟩), Nonempty (@Iso _
            (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension (h S))
              (G := sliceExtension M)) ((represent S).vcomp (classify S ξ)) (strictS S ξ)))
        (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ))
        (p p' : (h S).obj ⟨op (Over.mk g)⟩) (φ : p ⟶ p'),
      ((classify S ξ).app ⟨op R⟩).toFunctor.map
          (((represent S).app ⟨op R⟩).toFunctor.map ((inclFibre (F := h S) R g).map φ)) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (Classical.choice (strictSiso S ξ)) ⟨op R⟩)).app
            (SliceExtension.mk g p') ≪≫
          eqToIso (strictSObj S ξ R g p')).hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (Classical.choice (strictSiso S ξ)) ⟨op R⟩)).app
            (SliceExtension.mk g p) ≪≫
          eqToIso (strictSObj S ξ R g p)).hom ≫
        (inclFibre (F := M) R g).map
          (((cl S ξ).app ⟨op (Over.mk g)⟩).toFunctor.map φ) := by
  intro B M U h absolute absolutePoint absoluteArrow point arrow
    cl represent classify strictS strictSObj strictSiso S ξ R g p p' φ
  -- The fibre of `ofPresheaf` is discrete; `h S` is that fibre with homs universe-lifted.
  haveI :=
    CategoryTheory.Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj S) ⟨op (Over.mk g)⟩
  have hpp : p = p' :=
    IsDiscrete.eq_of_hom
      (C := ↑((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj ⟨op (Over.mk g)⟩))
      φ.down
  subst hpp
  have hφ : φ = 𝟙 p := by
    cases φ with
    | up φ0 =>
      have h0 : φ0 = 𝟙 _ := Subsingleton.elim _ _
      subst h0
      rfl
  rw [hφ]
  have hid₁ := (inclFibre (F := h S) R g).map_id p
  have hid₂ := (((cl S ξ).app ⟨op (Over.mk g)⟩).toFunctor).map_id p
  simp [hid₁, hid₂, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.trans_hom, eqToIso.hom]
  congr 1
  exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the second comparison isomorphism for the lift functor on the `g`-summand:
for a morphism `ψ` in the tautological fibre, the projection applied to the summand
inclusion of `ψ`, followed by the inverse strictU comparison at the target, equals the
inverse strictU comparison at the source followed by the summand inclusion of the
projected morphism. -/
private theorem pullbackEquivalence_beta_naturality
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift
    let absolute := fun S : Scheme.{0} =>
      (schemeStack S).toSchPseudofunctor.comp catULift.{1}
    let absolutePoint := fun {R S : Scheme.{0}} (b : R ⟶ S) =>
      (show (absolute S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let absoluteArrow := fun {R S : Scheme.{0}} (x : (absolute S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    ∀ (projection : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (strictU : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (strictUeq : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)),
          ((inclFibre (F := U.1) R g) ⋙ (strictU.app ⟨op R⟩).toFunctor) =
            (((U.2.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := M) R g)))
        (strictUiso : Nonempty (@Iso _
            (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension U.1)
              (G := sliceExtension M)) strictU projection))
        (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ))
        (u u' : U.1.obj ⟨op (Over.mk g)⟩) (ψ : u ⟶ u'),
      ((projection.app ⟨op R⟩).toFunctor.map ((inclFibre (F := U.1) R g).map ψ)) ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (Classical.choice strictUiso) ⟨op R⟩)).app
            ((inclFibre (F := U.1) R g).obj u')).symm ≪≫
          eqToIso (congrArg (fun F => F.obj u') (strictUeq R g))).hom =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (Classical.choice strictUiso) ⟨op R⟩)).app
            ((inclFibre (F := U.1) R g).obj u)).symm ≪≫
          eqToIso (congrArg (fun F => F.obj u) (strictUeq R g))).hom ≫
        (inclFibre (F := M) R g).map (((U.2.app ⟨op (Over.mk g)⟩).toFunctor).map ψ) := by
  intro B M U h absolute absolutePoint absoluteArrow point arrow
    projection strictU strictUeq strictUiso R g u u' ψ
  have hnat := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
    (Classical.choice strictUiso) ⟨op R⟩)).inv.naturality
      ((inclFibre (F := U.1) R g).map ψ)
  have hmap := Functor.congr_hom (strictUeq R g) ψ
  simp only [Functor.comp_map] at hmap
  have hkey : ((strictU.app ⟨op R⟩).toFunctor.map ((inclFibre (F := U.1) R g).map ψ)) ≫
        eqToHom (congrArg (fun F => F.obj u') (strictUeq R g)) =
      eqToHom (congrArg (fun F => F.obj u) (strictUeq R g)) ≫
        (inclFibre (F := M) R g).map
          (((U.2.app ⟨op (Over.mk g)⟩).toFunctor).map ψ) := by
    have hobj : ∀ X, eqToHom (congrArg (fun F => F.obj X) (strictUeq R g)) =
        eqToHom (Functor.congr_obj (strictUeq R g) X) :=
      fun X => by congr 1
    rw [hobj u, hobj u', hmap]
    simp [Category.assoc, eqToHom_trans]
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.app_inv, Category.assoc] at hnat ⊢
  rw [reassoc_of% hnat, hkey]

set_option backward.isDefEq.respectTransparency false in
/-- Sealed NatIso for the second comparison leg of the lift (from beta_naturality). -/
private def pullbackEquivalence_liftFF_betaNatIso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    ∀ (projection : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (strictU : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (strictUeq : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)),
          ((inclFibre (F := U.1) R g) ⋙ (strictU.app ⟨op R⟩).toFunctor) =
            (((U.2.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := M) R g)))
        (strictUiso : Nonempty (@Iso _
            (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension U.1)
              (G := sliceExtension M)) strictU projection))
        (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)),
      let GB := inclFibre (F := U.1) R g
      let I := inclFibre (F := M) R g
      let G := ((U.2.app ⟨op (Over.mk g)⟩).toFunctor)
      let G' := ((projection.app ⟨op R⟩).toFunctor)
      GB ⋙ G' ≅ G ⋙ I :=
  letI := degreeStableMapProperty_isClosed Y n β
  let U := tautologicalCurve Y n β
  fun projection strictU strictUeq strictUiso R g =>
    NatIso.ofComponents
      (fun u =>
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (Classical.choice strictUiso) ⟨op R⟩)).app ((inclFibre (F := U.1) R g).obj u)).symm ≪≫
          eqToIso (Functor.congr_obj (strictUeq R g) u))
      (fun {u u'} f =>
        pullbackEquivalence_beta_naturality.{1} Y n β projection strictU strictUeq
          strictUiso R g u u' f)

set_option backward.isDefEq.respectTransparency false in
/-- Every extended pullback object admits a lift over the structure map of its first
projection. The first projection itself supplies the required relative point. -/
private theorem pullbackEquivalence_lift_surjective
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift
    let absolute := fun S : Scheme.{0} =>
      (schemeStack S).toSchPseudofunctor.comp catULift.{1}
    let absolutePoint := fun {R S : Scheme.{0}} (b : R ⟶ S) =>
      (show (absolute S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let absoluteArrow := fun {R S : Scheme.{0}} (x : (absolute S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
        (represent : ∀ S : B,
          (sliceExtension (h S)).StrongTrans (absolute S.left))
        (representEquiv : ∀ (S : B) (R : Scheme.{0}),
          ((represent S).app ⟨op R⟩).toFunctor.IsEquivalence)
        (representAt : ∀ (S : B) (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ))
            (p : (h S).obj ⟨op (Over.mk g)⟩),
          ((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
            absolutePoint (arrow p).left)
        (projection : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (classify : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
          (absolute S.left).StrongTrans (sliceExtension M))
        (strictU : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (strictUeq : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)),
          ((inclFibre (F := U.1) R g) ⋙ (strictU.app ⟨op R⟩).toFunctor) =
            (((U.2.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := M) R g)))
        (strictUiso : Nonempty (@Iso _
            (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension U.1)
              (G := sliceExtension M)) strictU projection))
        (strictS : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
          (sliceExtension (h S)).StrongTrans (sliceExtension M))
        (strictSObj : ∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
            (g : R ⟶ Spec (.of ℂ)) (p : (h S).obj ⟨op (Over.mk g)⟩),
          ((strictS S ξ).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
            SliceExtension.mk g (((cl S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj p))
        (strictSiso : ∀ (S : B) (ξ : M.obj ⟨op S⟩), Nonempty (@Iso _
            (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension (h S))
              (G := sliceExtension M)) ((represent S).vcomp (classify S ξ)) (strictS S ξ)))
        (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
        (y : (TauCeti.Stack.twoFiberProduct.{0, 1} (classify S ξ) projection).obj ⟨op R⟩),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) =>
        TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let Q := fun (S : B) (ξ : M.obj ⟨op S⟩) =>
        TauCeti.Stack.twoFiberProduct.{0, 1} (classify S ξ) projection
      let lift := fun (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
          (g : R ⟶ Spec (.of ℂ)) (x : (P S ξ).obj ⟨op (Over.mk g)⟩) =>
        (show (Q S ξ).obj ⟨op R⟩ from
          ⟨((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g x.fst),
            SliceExtension.mk g x.snd,
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (Classical.choice (strictSiso S ξ)) ⟨op R⟩)).app
              (SliceExtension.mk g x.fst) ≪≫
              eqToIso (strictSObj S ξ R g x.fst) ≪≫
              (inclFibre (F := M) R g).mapIso x.iso ≪≫
              (eqToIso (congrArg (fun F => F.obj x.snd) (strictUeq R g))).symm ≪≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (Classical.choice strictUiso) ⟨op R⟩)).app
                (SliceExtension.mk g x.snd)⟩)
      ∃ x : (P S ξ).obj ⟨op (Over.mk (absoluteArrow y.fst ≫ S.hom))⟩,
        Nonempty (lift S ξ R (absoluteArrow y.fst ≫ S.hom) x ≅ y) := by
  intro B M U h absolute absolutePoint absoluteArrow point arrow
    cl represent representEquiv representAt projection classify strictU strictUeq
    strictUiso strictS strictSObj strictSiso S ξ R y
  let g := absoluteArrow y.fst ≫ S.hom
  have hg : SliceExtension.g y.snd = g :=
    pullbackEquivalence_g_snd_eq Y n β cl represent representEquiv representAt
      projection classify strictU strictUeq strictUiso strictS strictSObj strictSiso S ξ R y
  let b : Over.mk g ⟶ S := Over.homMk (absoluteArrow y.fst) rfl
  have hb : b.left = absoluteArrow y.fst :=
    Over.homMk_left (U := Over.mk g) (V := S) (absoluteArrow y.fst) rfl
  exact pullbackEquivalence_exists_lift_iso Y n β cl represent representAt
    projection classify strictU strictUeq strictUiso strictS strictSObj strictSiso S ξ R y
    hg (point b) hb

/-- If the points of a lift agree with a triangle over the curve, the triangle also
commutes at any pair of points reached by morphisms in the two scheme fibres. -/
private theorem pullbackEquivalence_over_curve
    {R C S : Scheme.{0}} (π : C ⟶ S) (c : R ⟶ C) (s : R ⟶ S) (over : c ≫ π = s) :
    let fibre := fun T : Scheme.{0} =>
      ((schemeStack T).toSchPseudofunctor.comp catULift.{1}).obj ⟨op R⟩
    let point := fun {T : Scheme.{0}} (a : R ⟶ T) =>
      (show fibre T from ULiftHom.objUp.{1, 0} ⟨⟨a⟩⟩)
    let arrow := fun {T : Scheme.{0}} (x : fibre T) =>
      pt (yoneda.obj T) (T := R) (ULiftHom.objDown.{1, 0} x)
    ∀ (u u' : fibre C) (v v' : fibre S),
      u = point c → v = point s → (u ⟶ u') → (v ⟶ v') → arrow u' ≫ π = arrow v' := by
  intro fibre point arrow u u' v v' hu hv f g
  have hc : c = arrow u' :=
    (congrArg arrow hu).symm.trans (schemeStackHom_eq (ULiftHom.down.map f))
  have hs : s = arrow v' :=
    (congrArg arrow hv).symm.trans (schemeStackHom_eq (ULiftHom.down.map g))
  exact (congrArg (fun b => b ≫ π) hc.symm).trans (over.trans hs)

set_option backward.isDefEq.respectTransparency false in
/-- Abstract form of `pullbackEquivalence_liftFF` over arbitrary pseudofunctors, so `isDefEq`
never unfolds the GW pseudofunctor `let`-bindings when matching the 2-fiber product and
component functor composites. -/
private theorem pullbackEquivalence_liftFF_gen
    {H M U1 : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {A : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (cl : H.StrongTrans M)
    (u2 : U1.StrongTrans M)
    (rep : (sliceExtension H).StrongTrans A)
    (proj : (sliceExtension U1).StrongTrans (sliceExtension M))
    (cls : A.StrongTrans (sliceExtension M))
    (strictU : (sliceExtension U1).StrongTrans (sliceExtension M))
    (strictUiso : Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension U1) (G := sliceExtension M))
      strictU proj))
    (strictS : (sliceExtension H).StrongTrans (sliceExtension M))
    (strictSiso : Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension H) (G := sliceExtension M))
      (rep.vcomp cls) strictS))
    (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ))
    (repEquiv : ((rep.app ⟨op R⟩).toFunctor).IsEquivalence)
    (strictUeq : ((inclFibre (F := U1) R g) ⋙ (strictU.app ⟨op R⟩).toFunctor) =
      (((u2.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := M) R g)))
    (strictSObj : ∀ (p : H.obj ⟨op (Over.mk g)⟩),
      ((strictS.app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p)) =
        SliceExtension.mk g (((cl.app ⟨op (Over.mk g)⟩).toFunctor).obj p))
    (hH_sub : ∀ (p p' : H.obj ⟨op (Over.mk g)⟩) (φ : p ⟶ p'),
      ∃ e : p = p', φ = eqToHom e) :
    let P := TauCeti.Stack.twoFiberProduct.{0, 1} cl u2
    let Q := TauCeti.Stack.twoFiberProduct.{0, 1} cls proj
    ∃ L : P.obj ⟨op (Over.mk g)⟩ ⥤ Q.obj ⟨op R⟩,
      (∀ x, L.obj x =
        ⟨(rep.app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g x.fst),
          SliceExtension.mk g x.snd,
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (Classical.choice strictSiso) ⟨op R⟩)).app
            (SliceExtension.mk g x.fst) ≪≫
            eqToIso (strictSObj x.fst) ≪≫
            (inclFibre (F := M) R g).mapIso x.iso ≪≫
            (eqToIso (congrArg (fun F => F.obj x.snd) strictUeq)).symm ≪≫
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (Classical.choice strictUiso) ⟨op R⟩)).app
              (SliceExtension.mk g x.snd)⟩) ∧
      Nonempty L.FullyFaithful := by
  have halpha : ∀ (p p' : H.obj ⟨op (Over.mk g)⟩) (φ : p ⟶ p'),
      (cls.app ⟨op R⟩).toFunctor.map
          ((rep.app ⟨op R⟩).toFunctor.map ((inclFibre (F := H) R g).map φ)) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (Classical.choice strictSiso) ⟨op R⟩)).app
            (SliceExtension.mk g p') ≪≫
          eqToIso (strictSObj p')).hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (Classical.choice strictSiso) ⟨op R⟩)).app
            (SliceExtension.mk g p) ≪≫
          eqToIso (strictSObj p)).hom ≫
        (inclFibre (F := M) R g).map ((cl.app ⟨op (Over.mk g)⟩).toFunctor.map φ) := by
    intro p p' φ
    rcases hH_sub p p' φ with ⟨rfl, rfl⟩
    have hid₁ := (inclFibre (F := H) R g).map_id p
    have hid₂ := ((cl.app ⟨op (Over.mk g)⟩).toFunctor).map_id p
    rw [eqToHom_refl]
    simp [hid₁, hid₂, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.trans_hom, eqToIso.hom]
    congr 1
    exact (Category.comp_id _).symm
  have hbeta : ∀ (u u' : U1.obj ⟨op (Over.mk g)⟩) (ψ : u ⟶ u'),
      ((proj.app ⟨op R⟩).toFunctor.map ((inclFibre (F := U1) R g).map ψ)) ≫
        (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (Classical.choice strictUiso) ⟨op R⟩)).app
            ((inclFibre (F := U1) R g).obj u')).symm ≪≫
          eqToIso (congrArg (fun F => F.obj u') strictUeq)).hom =
      (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
              (Classical.choice strictUiso) ⟨op R⟩)).app
            ((inclFibre (F := U1) R g).obj u)).symm ≪≫
          eqToIso (congrArg (fun F => F.obj u) strictUeq)).hom ≫
        (inclFibre (F := M) R g).map (((u2.app ⟨op (Over.mk g)⟩).toFunctor).map ψ) := by
    intro u u' ψ
    have hnat := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (Classical.choice strictUiso) ⟨op R⟩)).inv.naturality
        ((inclFibre (F := U1) R g).map ψ)
    have hmap := Functor.congr_hom strictUeq ψ
    simp only [Functor.comp_map] at hmap
    have hkey : ((strictU.app ⟨op R⟩).toFunctor.map ((inclFibre (F := U1) R g).map ψ)) ≫
          eqToHom (congrArg (fun F => F.obj u') strictUeq) =
        eqToHom (congrArg (fun F => F.obj u) strictUeq) ≫
          (inclFibre (F := M) R g).map (((u2.app ⟨op (Over.mk g)⟩).toFunctor).map ψ) := by
      have hobj : ∀ X, eqToHom (congrArg (fun F => F.obj X) strictUeq) =
          eqToHom (Functor.congr_obj strictUeq X) :=
        fun X => by congr 1
      rw [hobj u, hobj u', hmap]
      simp [Category.assoc, eqToHom_trans]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.app_inv, Category.assoc] at hnat ⊢
    rw [reassoc_of% hnat, hkey]
  have := repEquiv
  have : (inclFibre (F := H) R g).Full := inclFibre_full R g
  have : (inclFibre (F := H) R g).Faithful := inclFibre_faithful R g
  have : (inclFibre (F := U1) R g).Full := inclFibre_full R g
  have : (inclFibre (F := U1) R g).Faithful := inclFibre_faithful R g
  have : (inclFibre (F := M) R g).Faithful := inclFibre_faithful R g
  exact @pullbackEquivalence_map_components _ _ _ _ _ _ _ _ _ _ _ _
    (cl.app ⟨op (Over.mk g)⟩).toFunctor
    (u2.app ⟨op (Over.mk g)⟩).toFunctor
    (cls.app ⟨op R⟩).toFunctor
    (proj.app ⟨op R⟩).toFunctor
    _ _
    (inclFibre (F := H) R g)
    (rep.app ⟨op R⟩).toFunctor
    (inclFibre (F := U1) R g)
    (inclFibre (F := M) R g)
    (inclFibre_full R g) (inclFibre_faithful R g) repEquiv
    (inclFibre_full R g) (inclFibre_faithful R g) (inclFibre_faithful R g)
    (fun p => (strictS.app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p))
    (fun u => (strictU.app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g u))
    (fun p => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (Classical.choice strictSiso) ⟨op R⟩)).app (SliceExtension.mk g p))
    (fun u => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (Classical.choice strictUiso) ⟨op R⟩)).app (SliceExtension.mk g u))
    strictSObj
    (fun u => congrArg (fun F => F.obj u) strictUeq)
    halpha hbeta

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackEquivalence_liftFF
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift
    let absolute := fun S : Scheme.{0} =>
      (schemeStack S).toSchPseudofunctor.comp catULift.{1}
    let absolutePoint := fun {R S : Scheme.{0}} (b : R ⟶ S) =>
      (show (absolute S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let absoluteArrow := fun {R S : Scheme.{0}} (x : (absolute S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M)
        (represent : ∀ S : B,
          (sliceExtension (h S)).StrongTrans (absolute S.left))
        (representEquiv : ∀ (S : B) (R : Scheme.{0}),
          ((represent S).app ⟨op R⟩).toFunctor.IsEquivalence)
        (projection : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (classify : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
          (absolute S.left).StrongTrans (sliceExtension M))
        (strictU : (sliceExtension U.1).StrongTrans (sliceExtension M))
        (strictUeq : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)),
          ((inclFibre (F := U.1) R g) ⋙ (strictU.app ⟨op R⟩).toFunctor) =
            (((U.2.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := M) R g)))
        (strictUiso : Nonempty (@Iso _
            (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension U.1)
              (G := sliceExtension M)) strictU projection))
        (strictS : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
          (sliceExtension (h S)).StrongTrans (sliceExtension M))
        (strictSObj : ∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
            (g : R ⟶ Spec (.of ℂ)) (p : (h S).obj ⟨op (Over.mk g)⟩),
          ((strictS S ξ).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
            SliceExtension.mk g (((cl S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj p))
        (strictSiso : ∀ (S : B) (ξ : M.obj ⟨op S⟩), Nonempty (@Iso _
            (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension (h S))
              (G := sliceExtension M)) ((represent S).vcomp (classify S ξ)) (strictS S ξ)))
        (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
        (g : R ⟶ Spec (.of ℂ)),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) =>
        TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      let Q := fun (S : B) (ξ : M.obj ⟨op S⟩) =>
        TauCeti.Stack.twoFiberProduct.{0, 1} (classify S ξ) projection
      let lift := fun (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
          (g : R ⟶ Spec (.of ℂ)) (x : (P S ξ).obj ⟨op (Over.mk g)⟩) =>
        (show (Q S ξ).obj ⟨op R⟩ from
          ⟨((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g x.fst),
            SliceExtension.mk g x.snd,
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (Classical.choice (strictSiso S ξ)) ⟨op R⟩)).app
              (SliceExtension.mk g x.fst) ≪≫
              eqToIso (strictSObj S ξ R g x.fst) ≪≫
              (inclFibre (F := M) R g).mapIso x.iso ≪≫
              (eqToIso (congrArg (fun F => F.obj x.snd) (strictUeq R g))).symm ≪≫
              (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                (Classical.choice strictUiso) ⟨op R⟩)).app
                (SliceExtension.mk g x.snd)⟩)
      ∃ L : (P S ξ).obj ⟨op (Over.mk g)⟩ ⥤ (Q S ξ).obj ⟨op R⟩,
        (∀ x, L.obj x = lift S ξ R g x) ∧ Nonempty L.FullyFaithful := by
  intro B M U h absolute absolutePoint absoluteArrow point arrow
    cl represent representEquiv projection classify strictU strictUeq
    strictUiso strictS strictSObj strictSiso S ξ R g P Q lift
  have hH_sub : ∀ (p p' : (h S).obj ⟨op (Over.mk g)⟩) (φ : p ⟶ p'),
      ∃ e : p = p', φ = eqToHom e := by
    intro p p' φ
    have : IsDiscrete
        ↑((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj ⟨op (Over.mk g)⟩) :=
      CategoryTheory.Pseudofunctor.isDiscrete_ofPresheaf_obj (yoneda.obj S) ⟨op (Over.mk g)⟩
    have hpp : p = p' :=
      IsDiscrete.eq_of_hom
        (C := ↑((CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj ⟨op (Over.mk g)⟩))
        φ.down
    subst hpp
    refine ⟨rfl, ?_⟩
    cases φ with
    | up φ0 =>
      have h0 : φ0 = 𝟙 _ := Subsingleton.elim _ _
      subst h0
      rfl
  exact @pullbackEquivalence_liftFF_gen (h S) M U.1 (absolute S.left)
    (cl S ξ) U.2 (represent S) projection (classify S ξ)
    strictU strictUiso (strictS S ξ) (strictSiso S ξ) R g
    (representEquiv S R) (strictUeq R g) (strictSObj S ξ R g) hH_sub

set_option backward.isDefEq.respectTransparency false in
/-- An equivalence of the slice pullbacks extends to the pullback of the extended maps: the
extended projection and classifying maps agree with the slice maps on objects and morphisms
of each summand, coherently as an invertible modification to a transformation strict on
summands. The strict models are those furnished by `universalFamilyExtensionSummandStrict`
(including base-change coherence `SummandStrictBaseChange` on summands); the caller obtains
them from that construction rather than from an arbitrary fibrewise twist. The representable
identification sends `(g, p)` to the underlying morphism, the constructed equivalence is
fibrewise an equivalence lying over the curve projection, every object of the extended
2-pullback is isomorphic to a lift of a slice pullback object, and applying the constructed
equivalence to a lift agrees with the slice equivalence followed by the representable
identification of the total curve. -/
@[blueprint "universal_family_extension_pullback_equivalence"]
theorem universalFamilyExtensionPullbackEquivalence
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let B := Over (Spec (.of ℂ))
    let M := (degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})
    let U := tautologicalCurve Y n β
    let h := fun S : B => (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).comp catULift
    let absolute := fun S : Scheme.{0} =>
      (schemeStack S).toSchPseudofunctor.comp catULift.{1}
    let absolutePoint := fun {R S : Scheme.{0}} (b : R ⟶ S) =>
      (show (absolute S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let absoluteArrow := fun {R S : Scheme.{0}} (x : (absolute S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    let point := fun {R S : B} (b : R ⟶ S) =>
      (show (h S).obj ⟨op R⟩ from ULiftHom.objUp.{1, 0} ⟨⟨b⟩⟩)
    let arrow := fun {R S : B} (x : (h S).obj ⟨op R⟩) =>
      pt (yoneda.obj S) (T := R) (ULiftHom.objDown.{1, 0} x)
    let curve := fun {S : B} (ξ : M.obj ⟨op S⟩) => ξ.obj.of.obj.curve
    let C := fun {S : B} (ξ : M.obj ⟨op S⟩) => Over.mk ((curve ξ).toBase ≫ S.hom)
    ∀ (cl : ∀ (S : B), M.obj ⟨op S⟩ → (h S).StrongTrans M),
      let P := fun (S : B) (ξ : M.obj ⟨op S⟩) => TauCeti.Stack.twoFiberProduct.{0, 1} (cl S ξ) U.2
      ∀ (e : ∀ (S : B) (ξ : M.obj ⟨op S⟩), (P S ξ).StrongTrans (h (C ξ))),
        let value := fun {R S : B} {ξ : M.obj ⟨op S⟩} (x : (P S ξ).obj ⟨op R⟩) =>
          arrow (((e S ξ).app ⟨op R⟩).toFunctor.obj x)
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩), ((e S ξ).app ⟨op R⟩).toFunctor.IsEquivalence) →
        (∀ (S R : B) (ξ : M.obj ⟨op S⟩) (x : (P S ξ).obj ⟨op R⟩),
          (value x).left ≫ (curve ξ).toBase = (arrow x.fst).left) →
        ∀ (represent : ∀ S : B,
            (sliceExtension (h S)).StrongTrans (absolute S.left))
          (representEquiv : ∀ (S : B) (R : Scheme.{0}),
            ((represent S).app ⟨op R⟩).toFunctor.IsEquivalence)
          (representAt : ∀ (S : B) (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ))
              (p : (h S).obj ⟨op (Over.mk g)⟩),
            ((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
              absolutePoint (arrow p).left)
          (projection : (sliceExtension U.1).StrongTrans (sliceExtension M))
          (classify : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
            (absolute S.left).StrongTrans (sliceExtension M))
          (strictU : (sliceExtension U.1).StrongTrans (sliceExtension M))
          (strictUeq : ∀ (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)),
            ((inclFibre (F := U.1) R g) ⋙ (strictU.app ⟨op R⟩).toFunctor) =
              (((U.2.app ⟨op (Over.mk g)⟩).toFunctor) ⋙ (inclFibre (F := M) R g)))
          (hUBC : pullbackEquivalence_projectionBaseChange Y n β strictU strictUeq)
          (strictUiso : Nonempty (@Iso _
              (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension U.1)
                (G := sliceExtension M)) strictU projection))
          (strictS : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
            (sliceExtension (h S)).StrongTrans (sliceExtension M))
          (strictSObj : ∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
              (g : R ⟶ Spec (.of ℂ)) (p : (h S).obj ⟨op (Over.mk g)⟩),
            ((strictS S ξ).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g p) =
              SliceExtension.mk g (((cl S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj p))
          (hSBC : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
            CoherentSummands (cl S ξ) (strictS S ξ) (strictSObj S ξ))
          (strictSiso : ∀ (S : B) (ξ : M.obj ⟨op S⟩), Nonempty (@Iso _
              (Pseudofunctor.StrongTrans.homCategory (F := sliceExtension (h S))
                (G := sliceExtension M)) ((represent S).vcomp (classify S ξ)) (strictS S ξ))),
          let Q := fun (S : B) (ξ : M.obj ⟨op S⟩) =>
            TauCeti.Stack.twoFiberProduct.{0, 1} (classify S ξ) projection
          ∃ (equiv : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
              (Q S ξ).StrongTrans (absolute (C ξ).left)),
            let lift := fun (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
                (g : R ⟶ Spec (.of ℂ)) (x : (P S ξ).obj ⟨op (Over.mk g)⟩) =>
              (show (Q S ξ).obj ⟨op R⟩ from
                ⟨((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g x.fst),
                  SliceExtension.mk g x.snd,
                  (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                      (Classical.choice (strictSiso S ξ)) ⟨op R⟩)).app
                    (SliceExtension.mk g x.fst) ≪≫
                    eqToIso (strictSObj S ξ R g x.fst) ≪≫
                    (inclFibre (F := M) R g).mapIso x.iso ≪≫
                    (eqToIso (congrArg (fun F => F.obj x.snd) (strictUeq R g))).symm ≪≫
                    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
                      (Classical.choice strictUiso) ⟨op R⟩)).app
                      (SliceExtension.mk g x.snd)⟩)
            (∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0}),
              ((equiv S ξ).app ⟨op R⟩).toFunctor.IsEquivalence) ∧
            (∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
                (x : (Q S ξ).obj ⟨op R⟩),
              absoluteArrow (((equiv S ξ).app ⟨op R⟩).toFunctor.obj x) ≫
                (curve ξ).toBase = absoluteArrow x.fst) ∧
            (∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
                (y : (Q S ξ).obj ⟨op R⟩),
              let g := absoluteArrow y.fst ≫ S.hom
              ∃ x : (P S ξ).obj ⟨op (Over.mk g)⟩, Nonempty (lift S ξ R g x ≅ y)) ∧
            (∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
                (g : R ⟶ Spec (.of ℂ)) (x : (P S ξ).obj ⟨op (Over.mk g)⟩),
              ((equiv S ξ).app ⟨op R⟩).toFunctor.obj (lift S ξ R g x) =
                ((represent (C ξ)).app ⟨op R⟩).toFunctor.obj
                  (SliceExtension.mk g (((e S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj x))) := by
  intro B M U h absolute absolutePoint absoluteArrow point arrow curve C
    cl P e value hEquiv hOver represent representEquiv representAt projection classify
    strictU strictUeq hUBC strictUiso strictS strictSObj hSBC strictSiso Q
  have surj := pullbackEquivalence_lift_surjective Y n β cl represent representEquiv
    representAt projection classify strictU strictUeq strictUiso strictS strictSObj strictSiso
  let lift := fun (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
      (g : R ⟶ Spec (.of ℂ)) (x : (P S ξ).obj ⟨op (Over.mk g)⟩) =>
    (show (Q S ξ).obj ⟨op R⟩ from
      ⟨((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g x.fst),
        SliceExtension.mk g x.snd,
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (Classical.choice (strictSiso S ξ)) ⟨op R⟩)).app
          (SliceExtension.mk g x.fst) ≪≫
          eqToIso (strictSObj S ξ R g x.fst) ≪≫
          (inclFibre (F := M) R g).mapIso x.iso ≪≫
          (eqToIso (congrArg (fun F => F.obj x.snd) (strictUeq R g))).symm ≪≫
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
            (Classical.choice strictUiso) ⟨op R⟩)).app
            (SliceExtension.mk g x.snd)⟩)
  -- The remaining construction needs compatibility with base change on both summands.
  suffices hComparison : ∃ (equiv : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
      (Q S ξ).StrongTrans (absolute (C ξ).left)),
    (∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0}),
      ((equiv S ξ).app ⟨op R⟩).toFunctor.IsEquivalence) ∧
    (∀ (S : B) (ξ : M.obj ⟨op S⟩) (R : Scheme.{0})
        (g : R ⟶ Spec (.of ℂ)) (x : (P S ξ).obj ⟨op (Over.mk g)⟩),
      ((equiv S ξ).app ⟨op R⟩).toFunctor.obj (lift S ξ R g x) =
        ((represent (C ξ)).app ⟨op R⟩).toFunctor.obj
          (SliceExtension.mk g (((e S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj x))) by
    obtain ⟨equiv, hequiv, agree⟩ := hComparison
    refine ⟨equiv, hequiv, ?_, surj, agree⟩
    intro S ξ R y
    let g := absoluteArrow y.fst ≫ S.hom
    obtain ⟨x, ⟨i⟩⟩ := surj S ξ R y
    exact pullbackEquivalence_over_curve (curve ξ).toBase (value x).left (arrow x.fst).left
      (hOver S (Over.mk g) ξ x)
      (((equiv S ξ).app ⟨op R⟩).toFunctor.obj (lift S ξ R g x))
      (((equiv S ξ).app ⟨op R⟩).toFunctor.obj y)
      (((represent S).app ⟨op R⟩).toFunctor.obj (SliceExtension.mk g x.fst)) y.fst
      ((agree S ξ R g x).trans (representAt (C ξ) R g _)) (representAt S R g x.fst)
      (((equiv S ξ).app ⟨op R⟩).toFunctor.map i.hom) i.hom.fst
  have hτ := (pullbackEquivalence_projectionBaseChange_iff Y n β strictU strictUeq).mp hUBC
  let hobj := fun (R : Scheme.{0}) (g : R ⟶ Spec (.of ℂ)) (x : U.1.obj ⟨op (Over.mk g)⟩) =>
    Functor.congr_obj (strictUeq R g) x
  have hcoh : CoherentSummands U.2 strictU hobj :=
    (coherentSummands_iff U.2 strictU hobj).2 ⟨strictUeq, hτ⟩
  have one : ∀ (S : B) (ξ : M.obj ⟨op S⟩),
      ∃ E : (Q S ξ).StrongTrans (absolute (C ξ).left),
        (∀ R, (E.app ⟨op R⟩).toFunctor.IsEquivalence) ∧
        ∀ R g x, (E.app ⟨op R⟩).toFunctor.obj (lift S ξ R g x) =
          ((represent (C ξ)).app ⟨op R⟩).toFunctor.obj
            (SliceExtension.mk g (((e S ξ).app ⟨op (Over.mk g)⟩).toFunctor.obj x)) := by
    intro S ξ
    refine sliceSummandDescent (P := P S ξ) (H := h (C ξ)) (Q := Q S ξ)
      (D := absolute (C ξ).left) (e S ξ) (fun R => hEquiv S R ξ)
      (represent (C ξ)) (representEquiv (C ξ)) ?_ ?_ (lift S ξ) ?_ ?_ ?_ ?_
    · intro R x y f
      exact ULift.ext (Discrete.ext (schemeStackHom_eq (ULiftHom.down.map f)))
    · intro R x y f g
      apply ULift.ext
      exact Discrete.hom_eq
    · intro R g
      exact pullbackEquivalence_liftFF Y n β cl represent representEquiv projection
        classify strictU strictUeq strictUiso strictS strictSObj strictSiso S ξ R g
    · intro R g k x y f
      exact (SliceExtension.mk_g g x.snd).symm.trans
        ((HodgeAtoms.Stack.SliceExtension.g_eq_of_hom f.snd).trans (SliceExtension.mk_g k y.snd))
    · intro R y
      exact ⟨absoluteArrow y.fst ≫ S.hom, surj S ξ R y⟩
    · intro T R f g x
      exact summandLiftBaseChange (cl S ξ) U.2 (represent S) (classify S ξ) projection
        (strictS S ξ) strictU (strictSObj S ξ) hobj (hSBC S ξ) hcoh
        (Classical.choice (strictSiso S ξ)) (Classical.choice strictUiso) f g x
  choose E hE hAgree using one
  exact ⟨E, hE, hAgree⟩

end HodgeAtoms.Stack
