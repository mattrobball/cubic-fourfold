module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_action_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_coefficient_of
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_naturality
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "I(" A ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor A)
local notation "transport(" p "," q "," η ")" =>
  pulledCurveBaseMap p I(q) η
local notation "over(" p "," r "," q "," η ")" =>
  (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) r).symm ≪≫ (pulledCurveBaseMap_over p I(q) η).symm


set_option cleanup.letToHave false

/-- A loop of the domain acts on the evaluation at a marked section
through the target coefficient at that point. -/
theorem bigJFixed_loop_value {S Y : Scheme.{0}} {J : Over S} {Q : StackOver S}
    {D C : StackInGroupoids.{0}} {q : StackInGroupoids.Hom Q.X D}
    {π : StackInGroupoids.Hom C D}
    (e : Cell(Q.X,D; I(Q.X).vcomp q,q)) (s : StackInGroupoids.Hom D C)
    (d : Cell(D,D; I(D),s.vcomp π)) (y : Y ⟶ S)
    (pt : Over.mk (𝟙 S) ⟶ J) (hQ : IsDeligneMumford Q.X)
    (hY : IsDeligneMumford (schemeStack Y)) (Z : D[schemeStack Y]) :
    let U := twoFibreProductStack q π
    let r : StackInGroupoids.Hom U Q.X := fst(q,π)
    let z := pulledCurveSection q s d
    let k := transport(π,Q.X,e)
    let c := over(π,r,Q.X,e)
    let X : StackOver S := ⟨schemeStack Y,schemeStackMap y⟩
    let W := (groupSchemeActionProduct J X).X
    let pr : StackInGroupoids.Hom W (schemeStack Y) := groupSchemeActionProjectionPseudofunctor J X
    let group := actFst (G := J) X.toBase
    let point := Q.toBase.vcomp (schemeStackMap pt.left)
    ∀ (hU : IsDeligneMumford U) (hW : IsDeligneMumford W)
      (act : StackInGroupoids.Hom W (schemeStack Y))
      (α : (dmStackDerivedPullback act hY hW).obj Z ⟶ (dmStackDerivedPullback pr hY hW).obj Z)
      (F G : StackInGroupoids.Hom U (schemeStack Y))
      (ε : Cell(U,schemeStack Y;k.vcomp F,G))
      (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶ (dmStackDerivedPullback F hY hU).obj Z)
      (i : StackInGroupoids.Hom U W)
      (u : Cell(U,schemeStack Y;i.vcomp pr,F)) (v : Cell(U,schemeStack Y;i.vcomp act,G))
      (_ : Cell(U,schemeStack J.left;i.vcomp group,r.vcomp point)),
      bigJFixed_target_coefficient hY hW hU pr act i u v Z α χ →
    ∀ (t : StackInGroupoids.Hom Q.X (schemeStack Y))
      (η : Cell(Q.X,schemeStack Y;z.vcomp F,t))
      (b : (dmStackDerivedPullback t hY hQ).obj Z ⟶ (dmStackDerivedPullback t hY hQ).obj Z),
      bigJFixed_node_action hQ hY hW pr act group point Z α t b →
    mapValue hQ hU hY r F z (pulledCurveSection_over q s d) η Z ≫ b =
      (mapRestriction hQ hU hU hY r F k c ε Z ≫ (R*(r,hQ,hU)).map χ) ≫
        mapValue hQ hU hY r F z (pulledCurveSection_over q s d) η Z := by
  intro U r z k c X W pr group point hU hW act α F G ε χ i u v hi hχ t η b hb
  obtain ⟨j,a,a',⟨hj⟩,hj'⟩ := (bigJFixed_node_action_iff ..).mp hb
  let hj₀ := hj ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) point).symm
  obtain ⟨l⟩ := bigJFixed_target_coordinates (Y := X) (Q := Q) pt r I(Q.X) z i j
    (pulledCurveSection_over q s d) hi hj₀ u a η
  obtain ⟨τ,hτ⟩ := bigJFixed_target_action_cell hY hW hU pr act i u v Z α χ hχ
    hQ z j l a a' b hj' η
  obtain ⟨n,hn⟩ := bigJFixed_loop_section e s d
  refine bigJFixed_section_naturality hQ hU hY r F z (pulledCurveSection_over q s d) η k c n hn ε Z χ b ?_
  rw [hτ]
  exact bigJFixed_section_coefficient_of hU hQ hY F k ε z n η Z χ τ

end HodgeAtoms.Stack
