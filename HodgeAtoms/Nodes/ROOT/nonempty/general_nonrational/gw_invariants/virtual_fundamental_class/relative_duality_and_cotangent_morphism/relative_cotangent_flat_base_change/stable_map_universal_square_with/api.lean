module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for `stableMapUniversalSquareWith`. -/
theorem stableMapUniversalSquareWith_eq
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (extra : Option (∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      StackInGroupoids.Hom C B → Prop))
    (extraOnComparison : Option (∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B),
      StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))) →
      ((tautologicalCurve Y n β).1 ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (tautologicalCurve Y n β).1)) →
      (sliceExtension (tautologicalCurve Y n β).1 ⟶
        (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}) →
      Prop))
    (extraOnSlice : Option (
      let S := Spec (.of ℂ)
      letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      let B₀ := prestableCurveStack n S
      let C₀ := (universalPrestableCurve.{0} n).over S
      let q₀ := (universalPrestableCurve.{0} n).projectionOver S
      let abs := (Over.forget S).op.toPseudofunctor
      ∀ (_hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩))
        (_hBS : B₀.IsStack (Scheme.fppfTopology.over S))
        (_hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C₀.obj ⟨T⟩))
        (_hCS : C₀.IsStack (Scheme.fppfTopology.over S))
        (p : sliceExtension M₀ ⟶ sliceExtension B₀)
        (q : sliceExtension C₀ ⟶ sliceExtension B₀)
        (iM : M₀ ⟶ abs.comp (sliceExtension M₀))
        (iB : B₀ ⟶ abs.comp (sliceExtension B₀))
        (iC : C₀ ⟶ abs.comp (sliceExtension C₀))
        (p₀ : M₀ ⟶ B₀)
        (_mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅
          degreeForgetfulMorphism Y n β),
        (iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB) →
        (iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB) → Prop)) :
    stableMapUniversalSquareWith Y n β extra extraOnComparison extraOnSlice = (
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
    let M := (stableMapDMRealization Y n β).X
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let Babs : SchPseudofunctor.{0} := sliceExtension B₀
    let Cabs : SchPseudofunctor.{0} := sliceExtension C₀
    ∃ (p₀ : M₀ ⟶ B₀)
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ pLarge),
      ∃ (hBG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (B₀.obj ⟨T⟩))
        (hBS : B₀.IsStack (Scheme.fppfTopology.over S))
        (hCG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (C₀.obj ⟨T⟩))
        (hCS : C₀.IsStack (Scheme.fppfTopology.over S)),
        let B := (StackOver.ofSlice B₀ hBG hBS).X
        let C' := (StackOver.ofSlice C₀ hCG hCS).X
        ∃ (iM : M₀ ⟶ abs.comp Mabs)
          (iB : B₀ ⟶ abs.comp Babs)
          (iC : C₀ ⟶ abs.comp Cabs)
          (p : Mabs ⟶ Babs)
          (q : Cabs ⟶ Babs)
          (bCurve : Babs ⟶ markedCurveStack n)
          (ib : iB ≫ abs.whiskerLeft bCurve ≅ 𝟙 B₀)
          (ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB)
          (iq : iC ≫ abs.whiskerLeft q ≅ q₀ ≫ iB),
          IsSliceInclusion.{1, 0, 0, 1} M₀ iM ∧
          IsSliceInclusion.{1, 0, 0, 1} B₀ iB ∧
          IsSliceInclusion.{1, 0, 0, 1} C₀ iC ∧
          IsDeligneMumford M ∧ IsAlgebraicStack B ∧ IsAlgebraicStack C' ∧
          (∀ T : Scheme.{0}, (p.app ⟨op T⟩).toFunctor.Faithful) ∧
          IsRepresentableWith (fun _ _ _ => True) p ∧
          IsRepresentableWith (HoldsViaSome @Flat) q ∧
          (∀ (T : Scheme.{0}) (t : (schemeStack T).toSchPseudofunctor ⟶ Babs),
            let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
            let baseFamily := (t.app ⟨op T⟩).toFunctor.obj idT
            let g := SliceExtension.g baseFamily
            let tCurve := t ≫ bCurve
            let D := MarkedCurveSections.familyOf ((tCurve.app ⟨op T⟩).toFunctor.obj idT)
            let tests := Over.post (X := T) (yoneda : Scheme.{0} ⥤ SchemePresheaf.{0})
            let d := D.space.hom.hom
            let domains := tests ⋙ Over.pullback d ⋙ Over.map (d ≫ yoneda.map g)
            let target := Over.mk (yoneda.map Y.structureMap)
            ∃ (R : SpaceRep p t) (H : Over (yoneda.obj T)) (j : R.space ⟶ H.left),
              IsAlgebraicSpace H.left ∧ (@IsOpenImmersion).presheaf j ∧
              ∃ (hj : j ≫ H.hom = R.toBase)
                (homRepresentation : tests.op ⋙ yoneda.obj H ≅ domains.op ⋙ yoneda.obj target),
                let stableMapFiber := tests.op ⋙ yoneda.obj (Over.mk R.toBase)
                let inclusion : stableMapFiber ⟶ domains.op ⋙ yoneda.obj target :=
                  Functor.whiskerLeft tests.op (yoneda.map (Over.homMk j hj)) ≫
                    homRepresentation.hom
                ∀ (V : Over T) (x : stableMapFiber.obj (op V)),
                  let f := x.left.app (op V.left) (𝟙 V.left)
                  let a := (⟨op V.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
                  let z := (R.equiv (op V.left)).obj ⟨⟨f⟩⟩
                  let mapToHom := inclusion.app (op V) x
                  let v := V.hom.op.toLoc
                  ∃ (k : V.left ⟶ S)
                    (u : M₀.obj ⟨op (Over.mk k)⟩)
                    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst)
                    (h : ((schemeStack T).toSchPseudofunctor.map v).toFunctor.obj idT = z.snd),
                    let s := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
                    let F := u.obj.of.obj
                    let forgotten := (p₀.app s).toFunctor.obj u
                    let toModel :=
                      (tCurve.naturality v).inv.toNatTrans.app idT ≫
                        (tCurve.app a).toFunctor.map (eqToHom h) ≫
                        (bCurve.app a).toFunctor.map
                          (z.iso.inv ≫ (p.app a).toFunctor.map e.inv ≫
                            (ip.hom.as.app s).toNatTrans.app u) ≫
                        (ib.hom.as.app s).toNatTrans.app forgotten
                    let toScheme := ((mp.hom.as.app s).toNatTrans.app u).hom.iso.hom
                    mapToHom.left = (pullbackSymmetry (yoneda.map V.hom) d).hom ≫
                      (MarkedCurveSections.familyHom toModel).left.hom ≫ toScheme.1.left.hom ≫
                      yoneda.map (F.map ≫ pullback.fst Y.structureMap k)) ∧
          let hM_eq : Mabs = M.toSchPseudofunctor := congrArg sliceExtension rfl
          let pM : StackInGroupoids.Hom M B :=
            Eq.rec (motive := fun X _ => X ⟶ B.toSchPseudofunctor)
              (p : Mabs ⟶ B.toSchPseudofunctor) hM_eq
          let qC : StackInGroupoids.Hom C' B := q
          let comparison :=
            let U := TauCeti.Stack.twoFiberProduct p q
            let π := TauCeti.Stack.twoFiberProduct.fst p q
            let p' := TauCeti.Stack.twoFiberProduct.snd p q
            let comm := twoFibreProductComm p q
            let π₀ : U₀.1 ⟶ M₀.comp catULift.{1} := U₀.2
            let p₀' : U₀.1 ⟶ C₀.comp catULift.{1} := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} pLarge qLarge
            ∃ (hUG : IsGroupoidValued U) (hUS : U.IsStack Scheme.fppfTopology),
              IsDeligneMumford ⟨U, hUG, hUS⟩ ∧
              IsRepresentableWith (fun _ _ _ => True) π ∧
              (∀ T : Scheme.{0},
                let t := (⟨op T⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
                let square : CategoricalPullback.CatCommSqOver
                    (p.app t).toFunctor (q.app t).toFunctor (U.obj t) :=
                  { fst := (π.app t).toFunctor
                    snd := (p'.app t).toFunctor
                    iso := Cat.Hom.toNatIso
                      { hom := comm.hom.as.app t
                        inv := comm.inv.as.app t
                        hom_inv_id := congrArg (fun m => m.as.app t) comm.hom_inv_id
                        inv_hom_id := congrArg (fun m => m.as.app t) comm.inv_hom_id } }
                ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
                  _ _ _).obj square).IsEquivalence) ∧
              let U₀abs := sliceExtension U₀.1
              ∃ (iU : U₀.1 ⟶ abs.comp U₀abs)
                (eAbs : U₀abs ⟶ U.comp catULift.{1}),
                let leftπ := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} π)
                let rightπ := π₀ ≫ liftStrongTrans.{1} iM
                let leftp' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} p')
                let rightp' := p₀' ≫ liftStrongTrans.{1} iC
                ∃ (eπ : ∀ T, leftπ.app T ≅ rightπ.app T)
                  (ep' : ∀ T, leftp'.app T ≅ rightp'.app T),
                  (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
                    U₀.1.map f ◁ (eπ b).hom ≫ (rightπ.naturality f).hom =
                      (leftπ.naturality f).hom ≫
                        (eπ a).hom ▷ ((abs.comp Mabs).comp catULift.{1}).map f) ∧
                  (∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
                    U₀.1.map f ◁ (ep' b).hom ≫ (rightp'.naturality f).hom =
                      (leftp'.naturality f).hom ≫
                        (ep' a).hom ▷ ((abs.comp Cabs).comp catULift.{1}).map f) ∧
                  IsSliceInclusion.{1, 0, 1, 1} U₀.1 iU ∧
                  (∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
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
                  match extraOnComparison with
                  | none => cell
                  | some property =>
                      let hU : U = TauCeti.Stack.twoFiberProduct pM qC :=
                        (fun {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : SchPseudofunctor.{0}}
                            (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
                            (_p₁ : X₁ ⟶ Y₁) (_q₁ : Z₁ ⟶ Y₁) => by
                          cases hX; cases hY; cases hZ; rfl) hM_eq rfl rfl p q
                      let eAbsM : sliceExtension U₀.1 ⟶
                          (TauCeti.Stack.twoFiberProduct pM qC).comp catULift.{1} :=
                        cast (congrArg (fun V : SchPseudofunctor.{0} =>
                          sliceExtension U₀.1 ⟶ V.comp catULift.{1}) hU) eAbs
                      cell ∧
                        property (B := B) (C := C') pM qC (StackOver.ofSlice C₀ hCG hCS).toBase iU
                          eAbsM
          let withComparison : Prop :=
            match extra with
            | none => comparison
            | some property => comparison ∧ property (B := B) (C := C') pM qC
          match extraOnSlice with
          | none => withComparison
          | some property =>
            withComparison ∧ property hBG hBS hCG hCS p q iM iB iC p₀ mp ip iq) := by
  rfl

/-- A witness obtained on a realizing comparison square can be retained together with that
very square and its new extra property. -/
theorem stableMapUniversalSquareWith_exists_extra_of_imp
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {α : Sort*}
    {P : ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B → StackInGroupoids.Hom C B → Prop}
    {Q : α → ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B → StackInGroupoids.Hom C B → Prop}
    (h : stableMapUniversalSquareWith Y n β (some P))
    (hPQ : ∀ {B C : StackInGroupoids.{0}}
      (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q : StackInGroupoids.Hom C B), P p q → ∃ x, Q x p q) :
    ∃ x : α, stableMapUniversalSquareWith Y n β (some (Q x)) := by
  rw [stableMapUniversalSquareWith_eq] at h
  rcases h with ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq, hData⟩
  rcases hData with ⟨hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp, hP⟩
  obtain ⟨x, hx⟩ := hPQ _ _ hP
  refine ⟨x, ?_⟩
  rw [stableMapUniversalSquareWith_eq]
  exact ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq,
    hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp, hx⟩

end HodgeAtoms.Stack
