module

public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.torus.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.point_cell
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.compare_point
import all TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section
open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Choose the comparison with the invariant forgetful map so that acting on
a compared object gives the comparison of its pointwise postcomposition. -/
theorem postcompSlicePointTransport
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let P := degreeStableMapProperty Y n β
    let M₀ := P.fullsubcategory
    let B₀ := prestableCurveStack n S
    let C := universalPrestableCurve.{0} n
    let C₀ := C.over S
    let q₀ := C.projectionOver S
    let pLarge := degreeForgetfulMorphism Y n β
    let qLarge := liftStrongTrans.{1} q₀ ≫ markedCurveStackLiftToFamilies n S
    let U₀ := tautologicalCurve Y n β
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let Babs : SchPseudofunctor.{0} := sliceExtension B₀
    let Cabs : SchPseudofunctor.{0} := sliceExtension C₀
    ∀ (p₀ : M₀ ⟶ B₀)
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ pLarge),
    ∀ (iM : M₀ ⟶ abs.comp Mabs)
      (iB : B₀ ⟶ abs.comp Babs)
      (iC : C₀ ⟶ abs.comp Cabs)
      (p : Mabs ⟶ Babs)
      (q : Cabs ⟶ Babs)
      (ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB)
      (iq : iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB),
    IsSliceInclusion.{1, 0, 0, 1} M₀ iM →
    IsSliceInclusion.{1, 0, 0, 1} B₀ iB →
    let U := TauCeti.Stack.twoFiberProduct p q
    let π := TauCeti.Stack.twoFiberProduct.fst p q
    let p' := TauCeti.Stack.twoFiberProduct.snd p q
    let comm := twoFibreProductComm p q
    let π₀ : U₀.1 ⟶ M₀.comp catULift.{1} := U₀.2
    let p₀' : U₀.1 ⟶ C₀.comp catULift.{1} := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
    let U₀abs := sliceExtension U₀.1
    ∀ (iU : U₀.1 ⟶ abs.comp U₀abs)
      (eAbs : U₀abs ⟶ U.comp catULift.{1}),
      let leftπ := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)
      let rightπ := π₀ ≫ liftStrongTrans.{1} iM
      let leftp' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} p')
      let rightp' := p₀' ≫ liftStrongTrans.{1} iC
      ∀ (eπ : ∀ T, leftπ.app T ≅ rightπ.app T)
        (ep' : ∀ T, leftp'.app T ≅ rightp'.app T),
    let cell :=
      ∀ (T : Over S) (x : U₀.1.obj ⟨op T⟩),
        let t := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let b := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let y : U.obj b := (eAbs.app b).toFunctor.obj ((iU.app t).toFunctor.obj x)
        ∃ m : (p₀.app t).toFunctor.obj x.fst ≅ (q₀.app t).toFunctor.obj x.snd,
          ((markedCurveStackLiftToFamilies n S).app t).toFunctor.map (ULiftHom.up.map m.hom) =
            (mp.hom.as.app t).toNatTrans.app x.fst ≫ x.iso.hom ∧
          (comm.hom.as.app b).toNatTrans.app y ≫
              (q.app b).toFunctor.map ((ep' t).hom.toNatTrans.app x).down ≫
              (iq.hom.as.app t).toNatTrans.app x.snd =
            (p.app b).toFunctor.map ((eπ t).hom.toNatTrans.app x).down ≫
              (ip.hom.as.app t).toNatTrans.app x.fst ≫ (iB.app t).toFunctor.map m.hom
    cell →
    let R := sliceExtensionMap (stableMapExplicitForgetfulSlice Y n β)
    ∃ ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Mabs) (G := Babs)) p R,
      ∀ (W : Scheme.{0}) (k : W ⟶ S) (g : Over.mk k ⟶ T.X),
        let a := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let t := (⟨op W⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let A : U₀.1.obj a → U.obj t :=
          fun x => (eAbs.app t).toFunctor.obj ((iU.app a).toFunctor.obj x)
        ∀ (x : U₀.1.obj a) (v : Mabs.obj t) (w : U.obj t),
          let I := (iM.app a).toFunctor
          let H := (R.app t).toFunctor
          let y := (degreeStableMapAct Y T hT n β (Over.mk k) g).obj x.fst
          (∀ i : (A x).fst ≅ I.obj x.fst, ∃ j : v ≅ I.obj y, HEq (H.map j.hom) (H.map i.hom)) →
          w.fst = v → w.snd = (A x).snd →
          ∀ h : (R.app t).toFunctor.obj v = (R.app t).toFunctor.obj (A x).fst,
          HEq w.iso.hom ((ψ.hom.as.app t).toNatTrans.app v ≫ eqToHom h ≫
            (ψ.inv.as.app t).toNatTrans.app (A x).fst ≫ (A x).iso.hom) →
          Nonempty (w ≅ A ⟨(degreeStableMapAct Y T hT n β (Over.mk k) g).obj x.fst, x.snd, x.iso⟩) := by
  intro S P M₀ B₀ C C₀ q₀ pLarge qLarge U₀ abs Mabs Babs Cabs p₀ mp
    iM iB iC p q ip iq hM hB U π p' comm π₀ p₀' U₀abs iU eAbs leftπ rightπ leftp'
    rightp' eπ ep' cell hc R
  let := degreeStableMapProperty_isClosed Y n β
  obtain ⟨ψ, hψ⟩ := postcompPointCell Y T hT n β p₀ mp iM iB p ip hM hB
  refine ⟨ψ, ?_⟩
  intro W k g a t A x v w I H y₀ lift hw hs h hgl
  let y : U₀.1.obj a := ⟨(degreeStableMapAct Y T hT n β (Over.mk k) g).obj x.fst, x.snd, x.iso⟩
  obtain ⟨m, hm, hx⟩ := hc (Over.mk k) x
  obtain ⟨m', hm', hy⟩ := hc (Over.mk k) y
  obtain ⟨rx, ry, hu, hxy, px, py⟩ := hψ W k g x.fst x.iso.hom m m' hm hm'
  let lhs := fun u => (ULiftHom.down (C := Mabs.obj t)).mapIso ((Cat.Hom.toNatIso (eπ a)).app u)
  let rhs := fun u => (ULiftHom.down (C := Cabs.obj t)).mapIso ((Cat.Hom.toNatIso (ep' a)).app u)
  obtain ⟨l, hl'⟩ := lift (lhs x)
  let jψ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ψ t)
  let ji := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iq a)).app x.snd
  exact postcompComparedPullbackPoint (Q := (q.app t).toFunctor) jψ (A x) (A y) w
    (lhs x) (lhs y) (rhs x) (rhs y) ji rx ry
    (hx.trans (congrArg (_ ≫ ·) px)) (hy.trans (congrArg (_ ≫ ·) py))
    v hw hs l h hu hl' hxy hgl

end HodgeAtoms.Stack
