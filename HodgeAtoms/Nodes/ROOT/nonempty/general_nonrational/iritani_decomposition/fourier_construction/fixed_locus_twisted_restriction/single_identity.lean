module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_maps
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell

public section
open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X

/-- Identity transport of a pulled curve is isomorphic to the identity over its base. -/
theorem bigJFixed_single_identity {Q D U : StackInGroupoids.{0}}
    (q : St Q ⟶ St D) (π : St U ⟶ St D) :
    let V := twoFibreProductStack q π
    let p : St V ⟶ St Q := TauCeti.Stack.twoFiberProduct.fst.{1,0} q π
    let ε := (λ_ q) ≪≫ (Iso.refl q).symm
    let k : St V ⟶ St V := pulledCurveBaseMap π (𝟙 (St Q)) ε
    let c := (ρ_ p).symm ≪≫ (pulledCurveBaseMap_over π (𝟙 (St Q)) ε).symm
    ∃ h : k ≅ 𝟙 (St V), c ≪≫ whiskerRightIso h p ≪≫ (λ_ p) = Iso.refl _ := by
  intro V p ε k c
  let l : St V ⟶ St U := TauCeti.Stack.twoFiberProduct.snd.{1,0} q π
  let m := twoFibreProductComm.{0,1} q π
  let θ := (α_ p (𝟙 (St Q)) q) ≪≫ whiskerLeftIso p ε ≪≫ m
  let a := pulledCurveBaseMap_over π (𝟙 (St Q)) ε
  let b := twoFibreProductLift_sndIso.{0,1} q π (p ≫ 𝟙 _) l θ
  let α := c.symm ≪≫ (λ_ p).symm
  let β := b ≪≫ (λ_ l).symm
  have sq : IsTwoCartesianWithCell (F' := V) q π p l m :=
    IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare q π) rfl HEq.rfl HEq.rfl HEq.rfl
  have t := exists_two_cell_of_withCell sq (v := k) (v' := 𝟙 (St V)) α.hom β.hom
  suffices ∃ h : k ≅ 𝟙 (St V), ∀ W x,
      (p.app W).toFunctor.map (cellAt h.hom W x) = cellAt α.hom W x ∧
      (l.app W).toFunctor.map (cellAt h.hom W x) = cellAt β.hom W x by
    obtain ⟨h, hh⟩ := this
    have he : whiskerRightIso h p = α := by
      apply Iso.ext
      ext W x
      exact (hh W x).1
    exact ⟨h, by rw [he]; simp [α]⟩
  apply t
  intro W x
  have e := congrArg (fun z => cellAt z W x) (twoFibreProductLift_comm.{0,1} q π (p ≫ 𝟙 _) l θ)
  change (q.app W).toFunctor.map (cellAt a.hom W x) ≫
      (𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ cellAt m.hom W x) =
    𝟙 _ ≫ cellAt m.hom W ((k.app W).toFunctor.obj x) ≫ 𝟙 _ ≫
      (π.app W).toFunctor.map (cellAt b.hom W x) at e
  change (q.app W).toFunctor.map ((cellAt a.hom W x ≫ 𝟙 _) ≫ 𝟙 _) ≫ cellAt m.hom W x =
    cellAt m.hom W ((k.app W).toFunctor.obj x) ≫
      (π.app W).toFunctor.map (cellAt b.hom W x ≫ 𝟙 _)
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp] at e
  erw [Category.comp_id, Category.comp_id, Category.comp_id]
  exact e

end HodgeAtoms.Stack
