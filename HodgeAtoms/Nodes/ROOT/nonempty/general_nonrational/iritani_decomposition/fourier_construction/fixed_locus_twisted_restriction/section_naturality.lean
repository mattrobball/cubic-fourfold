module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_pasting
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

/-- Evaluation at a fixed section intertwines restriction on the curve
with the given action on the coefficient at that section. -/
theorem bigJFixed_section_naturality {S U Y : StackInGroupoids.{0}}
    (hS : IsDeligneMumford S) (hU : IsDeligneMumford U) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U S) (F : StackInGroupoids.Hom U Y)
    (z : StackInGroupoids.Hom S U)
    (κ : Cell(S,S; Pseudofunctor.StrongTrans.id S.toSchPseudofunctor,z.vcomp π))
    {v : StackInGroupoids.Hom S Y} (θ : Cell(S,Y; z.vcomp F,v))
    (k : StackInGroupoids.Hom U U) (c : Cell(U,S; π,k.vcomp π))
    (n : Cell(S,U; z,z.vcomp k))
    (hc : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n π ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) z k π =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z c)
    {G : StackInGroupoids.Hom U Y} (ε : Cell(U,Y; k.vcomp F,G))
    (Z : D[Y])
    (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶ (dmStackDerivedPullback F hY hU).obj Z)
    (b : (dmStackDerivedPullback v hY hS).obj Z ⟶ (dmStackDerivedPullback v hY hS).obj Z)
    (hb : bigJFixed_section_coefficient hU hS hY F k ε z n θ Z χ b) :
    mapValue hS hU hY π F z κ θ Z ≫ b =
      (mapRestriction hS hU hU hY π F k c ε Z ≫ (R*(π,hS,hU)).map χ) ≫
        mapValue hS hU hY π F z κ θ Z := by
  let a := dmStackDerivedPullback π hS hU
  let K := dmStackDerivedPullback k hU hU
  let L := dmStackDerivedPullback z hU hS
  let A : a ⊣ R*(π,hS,hU) := adj(π,hS,hU)
  let X := (dmStackDerivedPullback F hY hU).obj Z
  let l := (dmDerivedPullbackCompIso F z hY hU hS).inv.app Z ≫
    (dmEtaleDerivedTwoMorphism hY hS θ).hom.app Z
  let x := (dmDerivedPullbackCompIso F k hY hU hU).inv.app Z ≫
    (dmEtaleDerivedTwoMorphism hY hU ε).hom.app Z ≫ χ
  let e := dmEtaleDerivedTwoMorphism hS hU c ≪≫ dmDerivedPullbackCompIso π k hS hU hU
  let s := dmEtaleDerivedTwoMorphism hU hS n ≪≫ dmDerivedPullbackCompIso k z hU hU hS
  let u := (dmDerivedPullbackIdentityIso S hS).symm ≪≫ dmEtaleDerivedTwoMorphism hS hS κ ≪≫
    dmDerivedPullbackCompIso π z hS hU hS
  let d := mapRestriction hS hU hU hY π F k c ε Z ≫ (R*(π,hS,hU)).map χ
  have hd : a.map d ≫ A.counit.app X =
      e.hom.app _ ≫ K.map (A.counit.app X) ≫ x := by
    dsimp only [d]
    rw [mapRestriction_eq, mapEvaluation_eq]
    erw [← A.homEquiv_naturality_right]
    change (A.homEquiv _ _).symm (A.homEquiv _ _ _) = _
    rw [Equiv.symm_apply_apply]
    simp only [Category.assoc]
    rfl
  have hv : mapValue hS hU hY π F z κ θ Z =
      u.hom.app _ ≫ L.map (A.counit.app X) ≫ l := by
    rw [mapValue_eq, mapEvaluation_eq]
    simp only [u, l, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    rfl
  have hl : l ≫ b = s.hom.app X ≫ L.map x ≫ l := (bigJFixed_section_coefficient_iff ..).mp hb
  have hs : s.hom.app (a.obj ((R*(π,hS,hU)).obj X)) = L.map (e.hom.app _) :=
    bigJFixed_section_pasting hS hU π z k c n hc _
  rw [hv, Category.assoc, Category.assoc, hl]
  symm
  change d ≫ u.hom.app _ ≫ _ = _
  rw [← Category.assoc, ← Functor.id_map d, u.hom.naturality, Category.assoc]
  erw [Functor.comp_map, ← Category.assoc (L.map (a.map d)), ← L.map_comp, hd,
    L.map_comp, ← hs, L.map_comp, Category.assoc, Category.assoc,
    ← Functor.comp_map K L, ← s.hom.naturality_assoc]
  simp only [Category.assoc, Functor.id_obj, u, Iso.trans_hom, NatTrans.comp_app]
  rfl

end HodgeAtoms.Stack
