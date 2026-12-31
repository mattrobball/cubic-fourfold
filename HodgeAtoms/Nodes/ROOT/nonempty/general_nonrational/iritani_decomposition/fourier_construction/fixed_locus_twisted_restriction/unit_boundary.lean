module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.unit_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.unit_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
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

/-- Equivariance of the normalization boundary for two closed pieces
and a common section preserved by the curve automorphism. -/
theorem bigJFixed_unit_boundary {U L R S Y : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hL : IsDeligneMumford L) (hR : IsDeligneMumford R) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom L U) (r : StackInGroupoids.Hom R U) (z : StackInGroupoids.Hom S U)
    (hl : HodgeAtoms.Stack.IsClosedImmersion l) (hr : HodgeAtoms.Stack.IsClosedImmersion r)
    (hz : HodgeAtoms.Stack.IsClosedImmersion z) (hg : FunctionsGlue hU hL hR hS l r z)
    {FL : StackInGroupoids.Hom L Y} {FR : StackInGroupoids.Hom R Y} {v : StackInGroupoids.Hom S Y}
    (εL : Cell(L, Y; l.vcomp F, FL)) (εR : Cell(R, Y; r.vcomp F, FR)) (θ : Cell(S, Y; z.vcomp F, v))
    {Z : D[Y]} (hZ : IsBundleComplex Z)
    (ζL : (R*(l,hU,hL)).obj ((dmStackDerivedPullback FL hY hL).obj Z) ⟶
      (R*(z,hU,hS)).obj ((dmStackDerivedPullback v hY hS).obj Z))
    (ζR : (R*(r,hU,hR)).obj ((dmStackDerivedPullback FR hY hR).obj Z) ⟶
      (R*(z,hU,hS)).obj ((dmStackDerivedPullback v hY hS).obj Z))
    (hζL : pieceUnit hU hL hY F l εL Z ≫ ζL = pieceUnit hU hS hY F z θ Z)
    (hζR : pieceUnit hU hR hY F r εR Z ≫ ζR = pieceUnit hU hS hY F z θ Z)
    {δ : (R*(z,hU,hS)).obj ((dmStackDerivedPullback v hY hS).obj Z) ⟶
      ((dmStackDerivedPullback F hY hU).obj Z)⟦(1 : ℤ)⟧}
    (h : Triangle.mk (biprod.lift (pieceUnit hU hL hY F l εL Z) (pieceUnit hU hR hY F r εR Z))
      (biprod.desc ζL (-ζR)) δ ∈ distTriang _)
    {C : Type*} [Category* C] [HasShift C ℤ]
    (H : D[U] ⥤ D[U]) [H.CommShift ℤ] [H.IsTriangulated] (P : D[U] ⥤ C) [P.CommShift ℤ]
    (e : H ⋙ P ≅ P) [NatTrans.CommShift e.hom ℤ] :
    let X := (dmStackDerivedPullback F hY hU).obj Z
    let B := (R*(l,hU,hL)).obj ((dmStackDerivedPullback FL hY hL).obj Z)
    let E := (R*(r,hU,hR)).obj ((dmStackDerivedPullback FR hY hR).obj Z)
    let W := (R*(z,hU,hS)).obj ((dmStackDerivedPullback v hY hS).obj Z)
    let a := pieceUnit hU hL hY F l εL Z
    let b := pieceUnit hU hR hY F r εR Z
    let c := pieceUnit hU hS hY F z θ Z
    ∀ (x : X ⟶ H.obj X) (y : B ⟶ H.obj B) (t : E ⟶ H.obj E) (w : W ⟶ H.obj W),
      a ≫ y = x ≫ H.map a → b ≫ t = x ≫ H.map b → c ≫ w = x ≫ H.map c →
      Nonempty (W ≅ H.obj W) →
      (P.map δ ≫ (P.commShiftIso 1).hom.app X) ≫ (P.map x ≫ e.hom.app X)⟦(1 : ℤ)⟧' =
        (P.map w ≫ e.hom.app W) ≫ P.map δ ≫ (P.commShiftIso 1).hom.app X := by
  intro X B E W a b c x y t w ha hb hc fixed
  obtain ⟨j⟩ := fixed
  obtain ⟨N, hN, ⟨i⟩⟩ := isBundleComplex_pullback hU hY F hZ
  obtain ⟨ea, eb, _⟩ := exists_unit_shortExact hU hL hR hS l r z hl hr hz hg N hN
  obtain ⟨jL, hjL⟩ := exists_pieceUnit_single hU hL hY F l hl εL Z N hN i.symm
  obtain ⟨jR, hjR⟩ := exists_pieceUnit_single hU hR hY F r hr εR Z N hN i.symm
  obtain ⟨jZ, hjZ⟩ := exists_pieceUnit_single hU hS hY F z hz θ Z N hN i.symm
  exact bigJFixed_boundary_pairing H P e h hζL hζR x y t w ha hb hc
    (bigJFixed_piece_cancel _ i.symm jL (jZ ≪≫ j) hjL)
    (bigJFixed_piece_cancel _ i.symm jR (jZ ≪≫ j) hjR)
    (bigJFixed_boundary_heart i.symm (jZ ≪≫ j))

end HodgeAtoms.Stack
