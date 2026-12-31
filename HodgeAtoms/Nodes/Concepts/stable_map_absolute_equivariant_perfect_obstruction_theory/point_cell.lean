module

public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.torus.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.comparison_cell
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_gluing.api

public section
open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The absolute comparison with the strict forgetful map factors both
gluing arrows through the same map up to equality of the source objects. -/
theorem postcompPointCell
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let P := degreeStableMapProperty Y n β
    let M₀ := P.fullsubcategory
    let B₀ := prestableCurveStack n S
    let pLarge := degreeForgetfulMorphism Y n β
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let Babs : SchPseudofunctor.{0} := sliceExtension B₀
    ∀ (p₀ : M₀ ⟶ B₀)
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ pLarge),
    ∀ (iM : M₀ ⟶ abs.comp Mabs)
      (iB : B₀ ⟶ abs.comp Babs)
      (p : Mabs ⟶ Babs)
      (ip : iM ≫ abs.whiskerLeft p ≅ p₀ ≫ iB),
    IsSliceInclusion.{1, 0, 0, 1} M₀ iM →
    IsSliceInclusion.{1, 0, 0, 1} B₀ iB →
    let R : Mabs ⟶ Babs := sliceExtensionMap (stableMapExplicitForgetfulSlice Y n β)
    ∃ ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Mabs) (G := Babs)) p R,
        ∀ (W : Scheme.{0}) (k : W ⟶ S) (g : Over.mk k ⟶ T.X),
        let a := (⟨op (Over.mk k)⟩ : LocallyDiscrete (Over S)ᵒᵖ)
        let t := (⟨op W⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
        let I := (iM.app a).toFunctor
        let J := (iB.app a).toFunctor
        let L := ((markedCurveStackLiftToFamilies n S).app a).toFunctor
        let D := (p₀.app a).toFunctor
        let H := (R.app t).toFunctor
        let c := (ψ.hom.as.app t).toNatTrans
        let d := (ip.hom.as.app a).toNatTrans
        ∀ (x : M₀.obj a) {b : B₀.obj a}
          (u : (pLarge.app a).toFunctor.obj x ⟶ L.obj b),
          let y := (degreeStableMapAct Y T hT n β (Over.mk k) g).obj x
          ∀ (m : D.obj x ≅ b) (m' : D.obj y ≅ b),
            L.map (ULiftHom.up.map m.hom) = (mp.hom.as.app a).toNatTrans.app x ≫ u →
            L.map (ULiftHom.up.map m'.hom) = (mp.hom.as.app a).toNatTrans.app y ≫ u →
            ∃ (v : H.obj (I.obj x) ⟶ J.obj b) (v' : H.obj (I.obj y) ⟶ J.obj b),
              H.obj (I.obj y) = H.obj (I.obj x) ∧ HEq v' v ∧
              d.app x ≫ J.map m.hom = c.app (I.obj x) ≫ v ∧
              d.app y ≫ J.map m'.hom = c.app (I.obj y) ≫ v' := by
  intro S P M₀ B₀ pLarge abs Mabs Babs p₀ mp iM iB p ip hM hB R
  let := degreeStableMapProperty_isClosed Y n β
  obtain ⟨e, he⟩ := postcompSliceGluing Y T hT n β p₀ mp
  obtain ⟨ψ, hψ⟩ := postcompComparisonCell hM hB e p ip
  refine ⟨ψ, ?_⟩
  intro W k g a t I j L D H c d x b u y m m' hm hm'
  have hm₀ := he (Over.mk k) g x u m m' hm hm'
  obtain ⟨ex, px⟩ := hψ W k x
  obtain ⟨ey, py⟩ := hψ W k y
  let rx := (e.hom.as.app a).toNatTrans.app x ≫ m.hom
  let ry := (e.hom.as.app a).toNatTrans.app y ≫ m'.hom
  have hr := stableMapExplicitForgetful_postcomp_obj Y T hT n β (Over.mk k) g x
  have hu := ey.trans ((congrArg j.obj hr).trans ex.symm)
  have hxy : HEq (eqToHom ey ≫ j.map ry) (eqToHom ex ≫ j.map rx) := by
    have hm₁ : ry = eqToHom hr ≫ rx := hm₀
    rw [hm₁, j.map_comp, eqToHom_map, eqToHom_trans_assoc]
    exact (CategoryTheory.eqToHom_comp_heq _ _).trans (CategoryTheory.eqToHom_comp_heq _ _).symm
  exact ⟨_, _, hu, hxy, px m.hom, py m'.hom⟩

end HodgeAtoms.Stack
