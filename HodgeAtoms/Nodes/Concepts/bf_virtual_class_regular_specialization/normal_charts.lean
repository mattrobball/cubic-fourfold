module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.projection_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_pullback
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.embed_chart
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_normalCharts
    {S : Scheme.{u}} {Y' Y Z : StackOver S} {ι : StackOver.Hom Y' Y} {r : StackOver.Hom Z Y}
    {d : ℕ} {hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct r ι)}
    (G : RefinedGysinGeometry ι r d hW) (hi : IsClosedImmersion ι.left) :
    let e := G.embed.left
    let b := G.toOriginalCone.left
    let p := G.bundle.proj
    let π := G.baseDeformation.zeroProjection.left
    let t := (StackOver.twoFibreProductSnd r ι).left
    let i := ι.left
    let w := (StackOver.twoFibreProductFst r ι).left
    let g := r.left
    let u := (G.deformation.zero.inclusionOver G.deformation.total).left
    let v := (G.baseDeformation.zero.inclusionOver G.baseDeformation.total).left
    let f := G.deformationMap.left
    let a := G.deformation.projection.left
    let a₀ := G.baseDeformation.projection.left
    ∃ (A : map b ⋙ map π ≅ map p ⋙ map t)
      (E : map (e.vcomp b) ⋙ map v ≅ map u ⋙ map f)
      (M : map f ⋙ map a₀ ≅ map a ⋙ map g)
      (B : map w ⋙ map g ≅ map t ⋙ map i)
      (U : map u ⋙ map a ≅ map (e.vcomp p) ⋙ map w)
      (V : map π ⋙ map i ≅ map v ⋙ map a₀)
      (μ : map (e.vcomp p) ⋙ map t ⟶ map (e.vcomp p) ⋙ map t),
      (∀ x, (A.hom.app x).base = 𝟙 _) ∧ (∀ x, (E.hom.app x).base = 𝟙 _) ∧
      (∀ x, (M.hom.app x).base = 𝟙 _) ∧ (∀ x, (B.inv.app x).base = 𝟙 _) ∧
      (∀ x, (U.inv.app x).base = 𝟙 _) ∧ (∀ x, (V.hom.app x).base = 𝟙 _) ∧
      (∀ x, (μ.app x).base = 𝟙 _) ∧
      (∀ n j (c : (map p).obj n ⟶ j), Nonempty (IsTerminal (CostructuredArrow.mk c)) →
        Nonempty (IsTerminal (CostructuredArrow.mk (A.hom.app n ≫ (map t).map c) :
          CostructuredArrow (map π) ((map t).obj j)))) ∧
      ∀ x, (map i).map (A.hom.app ((map e).obj x) ≫ μ.app x) =
        V.hom.app ((map (e.vcomp b)).obj x) ≫ (map a₀).map (E.hom.app x) ≫
        M.hom.app ((map u).obj x) ≫ (map g).map (U.hom.app x) ≫
        B.hom.app ((map (e.vcomp p)).obj x) := by
  intro e b p π t i w g u v f a a₀
  obtain ⟨A,hA,term⟩ := regularSpecialization_terminalPullback G.normalIsPullback
  obtain ⟨E,hE⟩ := exists_iso_map_comp (e.vcomp b) v u f G.embedIsSpecialFibre.some
  obtain ⟨M,hM⟩ := exists_iso_map_comp f a₀ a g G.deformationProjection.some
  obtain ⟨cell,_⟩ := (stackTwoFibreProductCartesianCell_isTwoCartesian r.left ι.left).exists_lift_isEquivalence
  obtain ⟨B,hB⟩ := exists_iso_map_comp w g t i cell
  obtain ⟨U,hU⟩ := exists_iso_map_comp u a (e.vcomp p) w
    (G.deformation.zeroProjection_comm.some.symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) G.embedOverCentre.some.symm w)
  obtain ⟨V,hV⟩ := exists_iso_map_comp π i v a₀ G.baseDeformation.zeroProjection_comm.some
  obtain ⟨μ,hμ,cmp⟩ := regularSpecialization_projectionComparison e b p π t i hi w g u v f a a₀
    A hA E (fun x => congrArg (fun z => z.base) (hE x))
    M (fun x => congrArg (fun z => z.base) (hM x))
    B (fun x => congrArg (fun z => z.base) (hB x))
    U (fun x => congrArg (fun z => z.base) (hU x))
    V (fun x => congrArg (fun z => z.base) (hV x))
  refine ⟨A,E,M,B,U,V,μ,hA,(fun x => congrArg (fun z => z.base) (hE x)),
    (fun x => congrArg (fun z => z.base) (hM x)),?_,?_,
    (fun x => congrArg (fun z => z.base) (hV x)),hμ,term,cmp⟩
  · intro x
    have h : (B.hom.app x).base ≫ (B.inv.app x).base = 𝟙 _ :=
      congrArg (fun z => z.base) (B.hom_inv_id_app x)
    rw [hB] at h
    exact (Category.id_comp (show x.base ⟶ x.base from (B.inv.app x).base)).symm.trans h
  · intro x
    have h : (U.hom.app x).base ≫ (U.inv.app x).base = 𝟙 _ :=
      congrArg (fun z => z.base) (U.hom_inv_id_app x)
    rw [hU] at h
    exact (Category.id_comp (show x.base ⟶ x.base from (U.inv.app x).base)).symm.trans h
end HodgeAtoms.Stack
