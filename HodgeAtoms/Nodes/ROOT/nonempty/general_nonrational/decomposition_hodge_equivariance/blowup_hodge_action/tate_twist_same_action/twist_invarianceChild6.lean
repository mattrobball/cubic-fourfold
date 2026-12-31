module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group
public import Mathlib.CategoryTheory.Subobject.Lattice

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory MonObj TensorProduct
open HodgeAtoms.CircleAction HodgeAtoms.Offline

namespace HodgeAtoms

/-- A rational Hodge structure with trivial circle action has trivial Hodge group. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invariance.child6"]
lemma groupTrivialOfCircle {H : Type} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (h : circle_action D = 1) :
    (hodgeGroup H D).1 = ⊥ := by
  classical
  let n := Module.finrank ℚ H
  let b := Module.finBasis ℚ H
  let G := TauCeti.GeneralLinear.groupScheme ℚ n
  -- The trivial closed subgroup: the bottom subobject, provided it is a closed immersion.
  have hBot : TauCeti.closedSubgroupMorphismProperty (Spec (CommRingCat.of ℚ))
      (⊥ : Subobject G).arrow := by
    rw [TauCeti.closedSubgroupMorphismProperty_iff]
    have hw := (⊥ : Subobject G).arrow.hom.hom.w
    have hci : AlgebraicGeometry.IsClosedImmersion
        ((Subobject.underlying.obj (⊥ : Subobject G)).toMon.X).hom := by
      have hiso : CategoryTheory.IsIso
          ((Subobject.underlying.obj (⊥ : Subobject G)).toMon.X).hom := by
        have gen : ∀ {Y : Over (Spec (CommRingCat.of ℚ))},
            CategoryTheory.Iso Y (CategoryTheory.MonoidalCategoryStruct.tensorUnit
                (Over (Spec (CommRingCat.of ℚ)))) →
            CategoryTheory.IsIso Y.hom := by
          intro Y e
          have hleft : CategoryTheory.IsIso e.hom.left := by
            change CategoryTheory.IsIso
              ((CategoryTheory.Over.forget (Spec (CommRingCat.of ℚ))).map e.hom)
            exact CategoryTheory.Functor.map_isIso _ _
          haveI := hleft
          haveI : CategoryTheory.IsIso
              (CategoryTheory.MonoidalCategoryStruct.tensorUnit
                (Over (Spec (CommRingCat.of ℚ)))).hom := by
            simp only [CategoryTheory.Over.tensorUnit_hom]
            exact CategoryTheory.IsIso.id (Spec (CommRingCat.of ℚ))
          rw [← e.hom.w]
          infer_instance
        have hT0 : CategoryTheory.Limits.IsTerminal
            ((CategoryTheory.Limits.HasZeroObject.zero'
              (C := CategoryTheory.Grp (Over (Spec (CommRingCat.of ℚ))))).zero) :=
          (CategoryTheory.Limits.isZero_zero _).isTerminal
        have hT1 : CategoryTheory.Limits.IsTerminal
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit
              (CategoryTheory.Grp (Over (Spec (CommRingCat.of ℚ))))) := by
          change CategoryTheory.Limits.IsTerminal
            (CategoryTheory.Grp.trivial (Over (Spec (CommRingCat.of ℚ))))
          exact (CategoryTheory.Grp.isZero_trivial
            (Over (Spec (CommRingCat.of ℚ)))).isTerminal
        let e0 := CategoryTheory.Limits.IsTerminal.uniqueUpToIso hT0 hT1
        let e1 := (CategoryTheory.Grp.forget (Over (Spec (CommRingCat.of ℚ)))).mapIso e0
        have hY : (CategoryTheory.Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit
              (CategoryTheory.Grp (Over (Spec (CommRingCat.of ℚ))))) =
            (CategoryTheory.MonoidalCategoryStruct.tensorUnit
              (Over (Spec (CommRingCat.of ℚ)))) := by
          rw [CategoryTheory.Grp.forget_obj, CategoryTheory.Grp.tensorUnit_X]
        have h0iso := gen (Y :=
          (CategoryTheory.Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
            ((CategoryTheory.Limits.HasZeroObject.zero'
              (C := CategoryTheory.Grp (Over (Spec (CommRingCat.of ℚ))))).zero))
          (e1.trans (eqToIso hY))
        haveI := h0iso
        let e := Subobject.botCoeIsoZero (B := G)
        let eO := (CategoryTheory.Grp.forget (Over (Spec (CommRingCat.of ℚ)))).mapIso e
        have hw2 := eO.hom.w
        haveI : CategoryTheory.IsIso eO.hom.left := inferInstance
        show CategoryTheory.IsIso
          (((CategoryTheory.Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (⊥ : Subobject G))).hom)
        rw [← hw2]
        infer_instance
      haveI := hiso
      infer_instance
    haveI : AlgebraicGeometry.IsClosedImmersion
        ((⊥ : Subobject G).arrow.hom.hom.left ≫ (G.toMon.X).hom) := hw ▸ hci
    exact AlgebraicGeometry.IsClosedImmersion.of_comp
      (⊥ : Subobject G).arrow.hom.hom.left (G.toMon.X).hom
  let Q0 : TauCeti.ClosedSubgroupScheme G := ⟨⊥, hBot⟩
  -- The trivial subgroup contains the circle image when the action is trivial.
  have hContained : HodgeAtoms.Offline.circleImageContained H n b D Q0 := by
    intro c hc
    obtain ⟨z, rfl⟩ := hc
    have hz : circle_action D z = 1 := congrArg (fun f => f z) h
    let T := (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ))
    let Fgt := CategoryTheory.Grp.forget (Over (Spec (CommRingCat.of ℚ)))
    let eBot : Fgt.obj (Subobject.underlying.obj (⊥ : Subobject G)) ≅
        Fgt.obj ((CategoryTheory.Limits.HasZeroObject.zero'
          (C := CategoryTheory.Grp (Over (Spec (CommRingCat.of ℚ))))).zero) :=
      Fgt.mapIso (Subobject.botCoeIsoZero (B := G))
    let Z := (CategoryTheory.Limits.HasZeroObject.zero'
      (C := CategoryTheory.Grp (Over (Spec (CommRingCat.of ℚ))))).zero
    have hT0 : CategoryTheory.Limits.IsTerminal Z :=
      (CategoryTheory.Limits.isZero_zero _).isTerminal
    have hT1 : CategoryTheory.Limits.IsTerminal
        (CategoryTheory.MonoidalCategoryStruct.tensorUnit
          (CategoryTheory.Grp (Over (Spec (CommRingCat.of ℚ))))) := by
      change CategoryTheory.Limits.IsTerminal
        (CategoryTheory.Grp.trivial (Over (Spec (CommRingCat.of ℚ))))
      exact (CategoryTheory.Grp.isZero_trivial
        (Over (Spec (CommRingCat.of ℚ)))).isTerminal
    let eTriv := hT1.uniqueUpToIso (CategoryTheory.Grp.isZero_trivial
      (Over (Spec (CommRingCat.of ℚ)))).isTerminal
    let e0 := CategoryTheory.Limits.IsTerminal.uniqueUpToIso hT0 hT1
    let e1 := Fgt.mapIso e0
    have hY : Fgt.obj (CategoryTheory.MonoidalCategoryStruct.tensorUnit
        (CategoryTheory.Grp (Over (Spec (CommRingCat.of ℚ))))) =
        CategoryTheory.MonoidalCategoryStruct.tensorUnit
          (Over (Spec (CommRingCat.of ℚ))) := rfl
    have hX : Fgt.obj G = G.X := rfl
    let pUnit : T ⟶ CategoryTheory.MonoidalCategoryStruct.tensorUnit
        (Over (Spec (CommRingCat.of ℚ))) := CategoryTheory.Over.homMk T.hom
    let p0 := pUnit ≫ eqToHom hY.symm ≫ Fgt.map e0.inv
    have hPoint : HodgeAtoms.Offline.circleActionRealSchemePoint H n b D z =
        pUnit ≫ CategoryTheory.MonObj.one (X := G.X) := by
      have hUnit : pUnit ≫ CategoryTheory.MonObj.one (X := G.X) =
          (1 : T ⟶ G.X) := by
        rw [CategoryTheory.Hom.one_def]
        congr 1
      apply (TauCeti.GeneralLinear.schemePointsMulEquiv
        (R := ℚ) (n := n) (A := ℝ)).injective
      rw [hUnit]
      simp [HodgeAtoms.Offline.circleActionRealSchemePoint, hz, T]
    have hPointCast : pUnit ≫ CategoryTheory.MonObj.one (X := G.X) ≫ eqToHom hX.symm =
        HodgeAtoms.Offline.circleActionRealSchemePoint H n b D z ≫ eqToHom hX.symm :=
      congrArg (fun f : T ⟶ G.X => f ≫ eqToHom hX.symm) hPoint.symm
    let p := p0 ≫ eBot.inv
    have hp : p ≫ Fgt.map (Subobject.arrow (⊥ : Subobject G)) =
        HodgeAtoms.Offline.circleActionRealSchemePoint H n b D z := by
      change p ≫ Fgt.map (Subobject.arrow (⊥ : Subobject G)) =
        HodgeAtoms.Offline.circleActionRealSchemePoint H n b D z ≫ eqToHom hX.symm
      have hYcancel : eqToHom hY.symm ≫ eqToHom hY = 𝟙 _ := by
        rw [eqToHom_trans]
        have hh : hY.symm.trans hY = rfl := Subsingleton.elim _ _
        rw [hh, eqToHom_refl]
      have hUnique : e0.inv ≫ (Subobject.botCoeIsoZero (B := G)).inv ≫
          (⊥ : Subobject G).arrow =
            (0 : (CategoryTheory.MonoidalCategoryStruct.tensorUnit
              (CategoryTheory.Grp (Over (Spec (CommRingCat.of ℚ))))) ⟶ G) := by
        apply (cancel_epi eTriv.inv).1
        exact Subsingleton.elim _ _
      have hMap : Fgt.map (e0.inv ≫ (Subobject.botCoeIsoZero (B := G)).inv ≫
          (⊥ : Subobject G).arrow) =
          eqToHom hY ≫ CategoryTheory.MonObj.one (X := G.X) ≫ eqToHom hX.symm := by
        calc
          _ = Fgt.map (0 : (CategoryTheory.MonoidalCategoryStruct.tensorUnit
              (CategoryTheory.Grp (Over (Spec (CommRingCat.of ℚ))))) ⟶ G) :=
            congrArg Fgt.map hUnique
          _ = _ := by
            cases hY
            cases hX
            rfl
      dsimp [p, p0, eBot]
      simp only [← Fgt.map_comp, Category.assoc]
      rw [hMap]
      calc
        pUnit ≫ eqToHom hY.symm ≫ eqToHom hY ≫ CategoryTheory.MonObj.one (X := G.X) ≫
            eqToHom hX.symm =
            pUnit ≫ CategoryTheory.MonObj.one (X := G.X) ≫ eqToHom hX.symm := by
              simpa only [Category.assoc, Category.id_comp, Category.comp_id] using congrArg
                (fun f : CategoryTheory.MonoidalCategoryStruct.tensorUnit
                    (Over (Spec (CommRingCat.of ℚ))) ⟶
                    CategoryTheory.MonoidalCategoryStruct.tensorUnit
                      (Over (Spec (CommRingCat.of ℚ))) =>
                  pUnit ≫ f ≫ CategoryTheory.MonObj.one (X := G.X) ≫ eqToHom hX.symm)
                hYcancel
        _ = HodgeAtoms.Offline.circleActionRealSchemePoint H n b D z ≫ eqToHom hX.symm :=
          hPointCast
    exact ⟨p, hp⟩
  have hspec := (Classical.choose_spec
    (HodgeAtoms.exists_unique_smallest_rational_subgroup H D)).1
  have hLe : (hodgeGroup H D).1 ≤ Q0.1 := hspec.2 Q0 hContained
  have hQ0 : Q0.1 = ⊥ := rfl
  exact le_antisymm (hQ0 ▸ hLe) bot_le

end HodgeAtoms

end
