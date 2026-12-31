module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.push_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_push
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.piece_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.push_action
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

local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

/-- The pushed normalization boundary intertwines the restricted node
coefficient and the action by restriction along the curve self-map. -/
theorem bigJFixed_pushed_boundary {U L R S Y : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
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
    (π : StackInGroupoids.Hom U S)
    (κ : Cell(S,S; Pseudofunctor.StrongTrans.id S.toSchPseudofunctor,z.vcomp π))
    (k : StackInGroupoids.Hom U U) (c : Cell(U,S; π,k.vcomp π))
    (n : Cell(S,U; z,z.vcomp k))
    (hc : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n π ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) z k π =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z c)
    (kL : StackInGroupoids.Hom L L) (kR : StackInGroupoids.Hom R R)
    (nL : Cell(L,U; l.vcomp k,kL.vcomp l)) (nR : Cell(R,U; r.vcomp k,kR.vcomp r))
    {G : StackInGroupoids.Hom U Y} (ε : Cell(U,Y; k.vcomp F,G))
    (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶ (dmStackDerivedPullback F hY hU).obj Z)
    (b : (dmStackDerivedPullback v hY hS).obj Z ⟶ (dmStackDerivedPullback v hY hS).obj Z)
    (hb : bigJFixed_section_coefficient hU hS hY F k ε z n θ Z χ b) :
    letI := unboundedTotalDirectImageCommShift (inducedEtaleRingedToposMorphism π hS hU)
    let X := (dmStackDerivedPullback F hY hU).obj Z
    let W := (dmStackDerivedPullback v hY hS).obj Z
    let a := mapRestriction hS hU hU hY π F k c ε Z ≫ (R*(π,hS,hU)).map χ
    let d := (R*(π,hS,hU)).map δ ≫ ((R*(π,hS,hU)).commShiftIso 1).hom.app X
    ∀ j : (R*(π,hS,hU)).obj ((R*(z,hU,hS)).obj W) ≅ W, j.hom = sectionValue hS hU π z κ W →
      (j.inv ≫ d) ≫ a⟦(1 : ℤ)⟧' = b ≫ j.inv ≫ d := by
  intro X W a d j hj
  let A : dmStackDerivedPullback π hS hU ⊣ R*(π,hS,hU) := adj(π,hS,hU)
  let K : dmStackDerivedPullback k hU hU ⊣ R*(k,hU,hU) := adj(k,hU,hU)
  let B : dmStackDerivedPullback z hU hS ⊣ R*(z,hU,hS) := adj(z,hU,hS)
  let e := dmEtaleDerivedTwoMorphism hS hU c ≪≫ dmDerivedPullbackCompIso π k hS hU hU
  let s := dmEtaleDerivedTwoMorphism hU hS n ≪≫ dmDerivedPullbackCompIso k z hU hU hS
  let u := (dmDerivedPullbackIdentityIso S hS).symm ≪≫ dmEtaleDerivedTwoMorphism hS hS κ ≪≫
    dmDerivedPullbackCompIso π z hS hU hS
  let P := R*(π,hS,hU)
  let H := R*(k,hU,hU)
  let p := ((A.comp K).ofNatIsoLeft e.symm).rightAdjointUniq A
  let t := ((K.comp B).ofNatIsoLeft s.symm).rightAdjointUniq B
  let x := bigJFixed_piece_action hU hY F k ε Z χ
  let w := (R*(z,hU,hS)).map b ≫ t.inv.app W
  obtain ⟨yl,hyl⟩ := bigJFixed_piece_restriction hU hL hY F l εL k kL nL Z x
  obtain ⟨yr,hyr⟩ := bigJFixed_piece_restriction hU hR hY F r εR k kR nR Z x
  have hw : pieceUnit hU hS hY F z θ Z ≫ w = x ≫ H.map (pieceUnit hU hS hY F z θ Z) := by
    dsimp only [x]
    rw [pieceUnit_eq, bigJFixed_piece_action_eq]
    exact bigJFixed_section_intertwine K B s _ _ b
      ((bigJFixed_section_coefficient_iff ..).mp hb)
  let : P.CommShift ℤ := unboundedTotalDirectImageCommShift (inducedEtaleRingedToposMorphism π hS hU)
  let : H.CommShift ℤ := unboundedTotalDirectImageCommShift (inducedEtaleRingedToposMorphism k hU hU)
  have ht : H.IsTriangulated := by
    obtain ⟨hAdd, hDer, hTri⟩ := unboundedTotalDirectImage_isTriangulated
      (inducedEtaleRingedToposMorphism k hU hU)
    exact ⟨fun T hT => hTri.map_distinguished T hT⟩
  have hp : NatTrans.CommShift p.hom ℤ := bigJFixed_push_shift hS hU π k c
  have hδ := bigJFixed_unit_boundary hU hL hR hS hY F l r z hl hr hz hg εL εR θ hZ ζL ζR
    hζL hζR h H P p x yl yr w hyl hyr hw ⟨(t.app W).symm⟩
  have hX : P.map x ≫ p.hom.app X = a := bigJFixed_push_action hS hU hY π F k c ε Z χ
  have hW : (P.map w ≫ p.hom.app _) ≫ j.hom = j.hom ≫ b := by
    have he : j.hom = u.hom.app (P.obj ((R*(z,hU,hS)).obj W)) ≫
        (dmStackDerivedPullback z hU hS).map (A.counit.app ((R*(z,hU,hS)).obj W)) ≫
          B.counit.app W := by
      rw [hj,sectionValue_eq]
      exact (Category.assoc ((dmDerivedPullbackIdentityIso S hS).inv.app _)
        ((dmEtaleDerivedTwoMorphism hS hS κ ≪≫ dmDerivedPullbackCompIso π z hS hU hS).hom.app _)
        _).symm
    rw [he,Category.assoc]
    exact bigJFixed_section_push K B s A e u (bigJFixed_section_pasting hS hU π z k c n hc) b
  change d ≫ (P.map x ≫ p.hom.app X)⟦(1 : ℤ)⟧' = (P.map w ≫ p.hom.app _) ≫ d at hδ
  rw [hX] at hδ
  apply (cancel_epi j.hom).mp
  rw [← Category.assoc,j.hom_inv_id_assoc,← Category.assoc j.hom b,← hW,Category.assoc _ j.hom,j.hom_inv_id_assoc]
  exact hδ

end HodgeAtoms.Stack
