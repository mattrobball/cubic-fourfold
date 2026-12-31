module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.overMapDualTranspose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.overMapDualLinear
public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A commuting additive square transposing the two section pairings lifts
to a square of module duals with the pullback transpose on both vertices. -/
theorem overMapDualArrow
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    {U V : C} (j : V ⟶ U) (T : Sheaf J CommRingCat.{u+1})
    [HasWeakSheafify (J.over U) AddCommGrpCat.{u+1}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify (J.over V) AddCommGrpCat.{u+1}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    (a : Arrow (SheafOfModules.{u+1} (ringCatSheaf (T.over U))))
    (b : Arrow (SheafOfModules.{u+1} (ringCatSheaf (T.over V)))) :
    let O := SheafOfModules.overMap (ringCatSheaf T) j
    let A := Arrow.mk ((pre a.hom).app (𝟙_ _))
    let B := Arrow.mk ((pre b.hom).app (𝟙_ _))
    let W := SheafOfModules.toSheaf.{u+1} (ringCatSheaf (T.over V))
    let φ := sliceMapRingedMorphism T j
    let Φ := sliceMapRingedMorphism_modulePullbackIso T j
    let P := modulePullback (T.over U) (T.over V) φ
    letI : P.Monoidal := modulePullbackMonoidal _ _ φ
    ∀ (s : O.mapArrow.obj a ⟶ b)
      (l : W.obj B.left ⟶ W.obj (O.obj A.left)) (r : W.obj B.right ⟶ W.obj (O.obj A.right)),
      W.map B.hom ≫ r = l ≫ W.map (O.map A.hom) →
      (∀ (Z : Over V) (x : (SheafOfModules.dual b.right).val.obj (op Z))
        (z : a.right.val.obj (op ((Over.map j).obj Z))),
        evaluateSheafDualSection (T.over U) a.right ((Over.map j).obj Z) z (l.hom.app (op Z) x) =
          evaluateSheafDualSection (T.over V) b.right Z (s.right.val.app (op Z) z) x) →
      (∀ (Z : Over V) (x : (SheafOfModules.dual b.left).val.obj (op Z))
        (z : a.left.val.obj (op ((Over.map j).obj Z))),
        evaluateSheafDualSection (T.over U) a.left ((Over.map j).obj Z) z (r.hom.app (op Z) x) =
          evaluateSheafDualSection (T.over V) b.left Z (s.left.val.app (op Z) z) x) →
      ∃ t : B ⟶ O.mapArrow.obj A,
        W.map t.left = l ∧ W.map t.right = r ∧
        (t.left ≫ Φ.inv.app A.left) ≫ monoidalInternalDualComparison P a.right =
          (pre (Φ.hom.app a.right ≫ s.right)).app (𝟙_ _) ∧
        (t.right ≫ Φ.inv.app A.right) ≫ monoidalInternalDualComparison P a.left =
          (pre (Φ.hom.app a.left ≫ s.left)).app (𝟙_ _) := by
  intro O A B W φ Φ P s l r w hl hr
  obtain ⟨l', el⟩ := overMapDualLinear j T a.right b.right s.right l hl
  obtain ⟨r', er⟩ := overMapDualLinear j T a.left b.left s.left r hr
  subst l r
  have hw : l' ≫ O.map A.hom = B.hom ≫ r' := by
    apply W.map_injective
    rw [W.map_comp, W.map_comp]
    exact w.symm
  refine ⟨Arrow.homMk l' r' hw, rfl, rfl, ?_, ?_⟩
  · rw [Category.assoc]
    exact overMapDualTranspose j T a.right b.right s.right l' hl
  · rw [Category.assoc]
    exact overMapDualTranspose j T a.left b.left s.left r' hr

end HodgeAtoms.Stack
