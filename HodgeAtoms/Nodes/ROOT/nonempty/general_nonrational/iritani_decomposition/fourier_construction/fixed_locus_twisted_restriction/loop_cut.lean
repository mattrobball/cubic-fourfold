module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_squares.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_coefficient_of
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapRestrictionAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_mark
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

local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "I(" A ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor A)
local notation "evC(" F "," s "," hY "," hU "," hM "," e ")" =>
  (dmDerivedPullbackCompIso F s hY hU hM).symm ≪≫ dmEtaleDerivedTwoMorphism hY hM e

/-- The same loop gives both restriction squares, both evaluation squares
and the boundary square for the pulled normalization. -/
theorem bigJFixed_loop_cut {S D C A B : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {π : StackInGroupoids.Hom C D} {πL : StackInGroupoids.Hom A D} {πR : StackInGroupoids.Hom B D}
    (q : StackInGroupoids.Hom S D) (N : OneNodeFamily π πL πR) (hS : IsDeligneMumford S) :
    let U := twoFibreProductStack q π
    let L := twoFibreProductStack q πL
    let V := twoFibreProductStack q πR
    let π₀ : StackInGroupoids.Hom U S := fst(q,π)
    let π₁ : StackInGroupoids.Hom L S := fst(q,πL)
    let π₂ : StackInGroupoids.Hom V S := fst(q,πR)
    let r := pulledCurvePiece q N.l N.overL
    let r' := pulledCurvePiece q N.r N.overR
    let z := pulledCurveSection q N.s N.sectionL
    let z' := pulledCurveSection q N.t N.sectionR
    let hY := algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj Y)
    ∀ (hU : IsDeligneMumford U) (hL : IsDeligneMumford L) (hV : IsDeligneMumford V)
      (Z : D[schemeStack Y]) (f : StackInGroupoids.Hom U (schemeStack Y))
      (f₁ : StackInGroupoids.Hom L (schemeStack Y)) (f₂ : StackInGroupoids.Hom V (schemeStack Y))
      (t : StackInGroupoids.Hom S (schemeStack Y))
      (εL : Cell(L,schemeStack Y; r.vcomp f,f₁)) (εR : Cell(V,schemeStack Y; r'.vcomp f,f₂))
      (ηL : Cell(S,schemeStack Y; z.vcomp f₁,t)) (ηR : Cell(S,schemeStack Y; z'.vcomp f₂,t))
      (δ : (dmStackDerivedPullback t hY hS).obj Z ⟶
        ((R*(π₀,hS,hU)).obj ((dmStackDerivedPullback f hY hU).obj Z))⟦(1 : ℤ)⟧),
    let η := Bicategory.associator (B := SchPseudofunctor.{0}) z r f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z εL ≪≫ ηL
    (∀ (k₀ : StackInGroupoids.Hom U U) (c₀ : Cell(U,S; π₀,k₀.vcomp π₀))
        (n : Cell(S,U; z.vcomp r,(z.vcomp r).vcomp k₀)),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n π₀ ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) (z.vcomp r) k₀ π₀ =
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (z.vcomp r) c₀ →
      ∀ (kL : StackInGroupoids.Hom L L) (kR : StackInGroupoids.Hom V V)
        (_ : Cell(L,U; r.vcomp k₀,kL.vcomp r)) (_ : Cell(V,U; r'.vcomp k₀,kR.vcomp r'))
        {G₀ : StackInGroupoids.Hom U (schemeStack Y)} (ε : Cell(U,schemeStack Y; k₀.vcomp f,G₀))
        (χ : (dmStackDerivedPullback G₀ hY hU).obj Z ⟶ (dmStackDerivedPullback f hY hU).obj Z)
        (b : (dmStackDerivedPullback t hY hS).obj Z ⟶ (dmStackDerivedPullback t hY hS).obj Z),
      bigJFixed_section_coefficient hU hS hY f k₀ ε (z.vcomp r) n
        (Bicategory.associator (B := SchPseudofunctor.{0}) z r f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z εL ≪≫ ηL) Z χ b →
        δ ≫ (mapRestriction hS hU hU hY π₀ f k₀ c₀ ε Z ≫ (R*(π₀,hS,hU)).map χ)⟦(1 : ℤ)⟧' =
          b ≫ δ) →
    ∀ (e : Cell(S,D; I(S).vcomp q,q)),
    let k := pulledCurveBaseMap π I(S) e
    let k₁ := pulledCurveBaseMap πL I(S) e
    let k₂ := pulledCurveBaseMap πR I(S) e
    let c := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π₀).symm ≪≫ (pulledCurveBaseMap_over π I(S) e).symm
    let c₁ := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π₁).symm ≪≫ (pulledCurveBaseMap_over πL I(S) e).symm
    let c₂ := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π₂).symm ≪≫ (pulledCurveBaseMap_over πR I(S) e).symm
    ∀ {G : StackInGroupoids.Hom U (schemeStack Y)} {G₁ : StackInGroupoids.Hom L (schemeStack Y)}
      {G₂ : StackInGroupoids.Hom V (schemeStack Y)}
      (ε : Cell(U,schemeStack Y; k.vcomp f,G)) (ε₁ : Cell(L,schemeStack Y; k₁.vcomp f₁,G₁))
      (ε₂ : Cell(V,schemeStack Y; k₂.vcomp f₂,G₂))
      (θL : Cell(L,schemeStack Y; r.vcomp G,G₁)) (θR : Cell(V,schemeStack Y; r'.vcomp G,G₂))
      (τL : Cell(S,schemeStack Y; z.vcomp G₁,t)) (τR : Cell(S,schemeStack Y; z'.vcomp G₂,t))
      (τ : Cell(S,schemeStack Y; (z.vcomp r).vcomp G,t))
      (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶ (dmStackDerivedPullback f hY hU).obj Z)
      (χ₁ : (dmStackDerivedPullback G₁ hY hL).obj Z ⟶ (dmStackDerivedPullback f₁ hY hL).obj Z)
      (χ₂ : (dmStackDerivedPullback G₂ hY hV).obj Z ⟶ (dmStackDerivedPullback f₂ hY hV).obj Z)
      (b : (dmStackDerivedPullback t hY hS).obj Z ⟶ (dmStackDerivedPullback t hY hS).obj Z),
    χ₁ = (evC(G,r,hY,hU,hL,θL)).inv.app Z ≫ (dmStackDerivedPullback r hU hL).map χ ≫ (evC(f,r,hY,hU,hL,εL)).hom.app Z →
    χ₂ = (evC(G,r',hY,hU,hV,θR)).inv.app Z ≫ (dmStackDerivedPullback r' hU hV).map χ ≫ (evC(f,r',hY,hU,hV,εR)).hom.app Z →
    b = (evC(G₁,z,hY,hL,hS,τL)).inv.app Z ≫ (dmStackDerivedPullback z hL hS).map χ₁ ≫ (evC(f₁,z,hY,hL,hS,ηL)).hom.app Z →
    b = (evC(G₂,z',hY,hV,hS,τR)).inv.app Z ≫ (dmStackDerivedPullback z' hV hS).map χ₂ ≫ (evC(f₂,z',hY,hV,hS,ηR)).hom.app Z →
    b = (evC(G,z.vcomp r,hY,hU,hS,τ)).inv.app Z ≫ (dmStackDerivedPullback (z.vcomp r) hU hS).map χ ≫ (evC(f,z.vcomp r,hY,hU,hS,η)).hom.app Z →
    bigJFixed_cut_squares
      (mapRestriction hS hU hL hY π₀ f r (pulledCurvePiece_over q N.l N.overL) εL Z)
      (mapRestriction hS hU hV hY π₀ f r' (pulledCurvePiece_over q N.r N.overR) εR Z)
      (mapValue hS hL hY π₁ f₁ z (pulledCurveSection_over q N.s N.sectionL) ηL Z)
      (mapValue hS hV hY π₂ f₂ z' (pulledCurveSection_over q N.t N.sectionR) ηR Z) δ
      (mapRestriction hS hU hU hY π₀ f k c ε Z ≫ (R*(π₀,hS,hU)).map χ)
      (mapRestriction hS hL hL hY π₁ f₁ k₁ c₁ ε₁ Z ≫ (R*(π₁,hS,hL)).map χ₁)
      (mapRestriction hS hV hV hY π₂ f₂ k₂ c₂ ε₂ Z ≫ (R*(π₂,hS,hV)).map χ₂) b := by
  intro U L V π₀ π₁ π₂ r r' z z' hY hU hL hV Z f f₁ f₂ t εL εR ηL ηR δ η hact
    e k k₁ k₂ c c₁ c₂ G G₁ G₂ ε ε₁ ε₂ θL θR τL τR τ χ χ₁ χ₂ b h₁ h₂ hb₁ hb₂ hb
  obtain ⟨κ₁,hκ₁⟩ := bigJFixed_loop_piece e N.l N.overL
  obtain ⟨κ₂,hκ₂⟩ := bigJFixed_loop_piece e N.r N.overR
  obtain ⟨n₁,hn₁⟩ := bigJFixed_loop_section e N.s N.sectionL
  obtain ⟨n₂,hn₂⟩ := bigJFixed_loop_section e N.t N.sectionR
  obtain ⟨n,hn,_⟩ := bigJFixed_loop_composite π₀ π₁ r (pulledCurvePiece_over q N.l N.overL)
    k k₁ c c₁ κ₁ hκ₁ z n₁ hn₁
  refine (bigJFixed_cut_squares_iff ..).mpr ⟨?_,?_,?_,?_,?_⟩
  · exact bigJFixed_mapRestrictionAction hS hU hL hY π₀ f k c ε r (pulledCurvePiece_over q N.l N.overL) εL θL k₁ c₁ ε₁ κ₁ hκ₁
      (schemeStack_cell_eq _ _) Z χ χ₁ h₁
  · exact bigJFixed_mapRestrictionAction hS hU hV hY π₀ f k c ε r' (pulledCurvePiece_over q N.r N.overR) εR θR k₂ c₂ ε₂ κ₂ hκ₂
      (schemeStack_cell_eq _ _) Z χ χ₂ h₂
  · refine (bigJFixed_section_naturality hS hL hY π₁ f₁ z (pulledCurveSection_over q N.s N.sectionL) ηL k₁ c₁ n₁ hn₁ ε₁ Z χ₁ b ?_).symm
    rw [hb₁]
    exact bigJFixed_section_coefficient_of hL hS hY f₁ k₁ ε₁ z n₁ ηL Z χ₁ τL
  · refine (bigJFixed_section_naturality hS hV hY π₂ f₂ z' (pulledCurveSection_over q N.t N.sectionR) ηR k₂ c₂ n₂ hn₂ ε₂ Z χ₂ b ?_).symm
    rw [hb₂]
    exact bigJFixed_section_coefficient_of hV hS hY f₂ k₂ ε₂ z' n₂ ηR Z χ₂ τR
  · refine (hact k c n hn k₁ k₂ κ₁ κ₂ ε χ b ?_).symm
    rw [hb]
    exact bigJFixed_section_coefficient_of hU hS hY f k ε (z.vcomp r) n η Z χ τ

end HodgeAtoms.Stack
