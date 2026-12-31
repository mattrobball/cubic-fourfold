module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "dtri(" hY "," hM "," hN "," t "," g "," ε ")" =>
  (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN ε

/-- **Base change of the dual of a direct image, and values at a section.** Let `π : U ⟶ W` be a proper
family of nodal curves with a section `s` and maps `F : U ⟶ Y`, pulled back along `g : Q ⟶ W` to
`π' : U' ⟶ Q` with the section `s'` and the maps `F'`. Then the dual of the derived direct image of
`F^* Z` pulls back to the dual of that of `F'^* Z`, and the dual of the value at `s` to that at `s'`. -/
theorem exists_dual_baseChange {Y : Scheme.{0}} {W Q U U' : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom U W} (hW : IsDeligneMumford W) (hQ : IsDeligneMumford Q)
    (hU : IsDeligneMumford U) (hU' : IsDeligneMumford U') (hπ : IsProperNodalFamily π)
    (F : StackInGroupoids.Hom U (schemeStack Y)) {g : StackInGroupoids.Hom Q W}
    {k : StackInGroupoids.Hom U' U} {π' : StackInGroupoids.Hom U' Q}
    (sq : TwoCartesianSquareAt (Y := U'.toSchPseudofunctor) π g k π')
    {a : Cell(U', W; π'.vcomp g, k.vcomp π)} (ha : (cartesianSquareCell sq).symm = a)
    {s : StackInGroupoids.Hom W U}
    (c : Cell(W, W; Pseudofunctor.StrongTrans.id W.toSchPseudofunctor, s.vcomp π))
    {s' : StackInGroupoids.Hom Q U'}
    (c' : Cell(Q, Q; Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor, s'.vcomp π'))
    (κ : Cell(Q, U; s'.vcomp k, g.vcomp s))
    (hκ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c' g ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s' π' g ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' a ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s' k π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm)
    {t : StackInGroupoids.Hom W (schemeStack Y)} (ε₀ : Cell(W, schemeStack Y; s.vcomp F, t))
    {F' : StackInGroupoids.Hom U' (schemeStack Y)} (εF : Cell(U', schemeStack Y; k.vcomp F, F'))
    {u : StackInGroupoids.Hom Q (schemeStack Y)} (ε : Cell(Q, schemeStack Y; g.vcomp t, u))
    {Z : D[schemeStack Y]} (hZ : IsBundleComplex Z) :
    ∃ (i : (dmStackDerivedPullback g hW hQ).obj (complexDual ((R*(π,hW,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj Z))) ≅
        complexDual ((R*(π',hQ,hU')).obj ((dmStackDerivedPullback F' (SDM Y) hU').obj Z)))
      (η : Cell(Q, schemeStack Y; s'.vcomp F', u)),
      (dmStackDerivedPullback g hW hQ).map
          (complexDualMap (mapValue hW hU (SDM Y) π F s c ε₀ Z)) ≫ i.hom =
        dualPullback hW hQ g _ ≫ complexDualMap ((dtri((SDM Y),hW,hQ,t,g,ε)).inv.app Z) ≫
          complexDualMap (mapValue hQ hU' (SDM Y) π' F' s' c' η Z) := by
  -- the value of the maps over `Q` at the section
  let η : Cell(Q, schemeStack Y; s'.vcomp F', u) :=
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s' εF).symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) s' k F).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) g s F ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g ε₀ ≪≫ ε
  obtain ⟨hb, hd⟩ := mapBaseChange_isIso hW hU hQ hU' hπ F sq εF hZ
  rw [ha] at hb
  have h₃ := mapValue_baseChange hW hU hQ hU' (SDM Y) π F k a εF s c s' c' κ hκ ε₀ η ε
    (Iso.self_symm_id_assoc _ _).symm Z
  generalize mapBaseChange hW hU hU' (SDM Y) π F k hQ a εF Z = b at hb h₃
  -- the dual of base change
  let β := (⟨complexDualMap (inv b), complexDualMap b,
    by rw [← complexDualMap_comp, IsIso.hom_inv_id, complexDualMap_id],
    by rw [← complexDualMap_comp, IsIso.inv_hom_id, complexDualMap_id]⟩ :
      complexDual ((dmStackDerivedPullback g hW hQ).obj _) ≅ complexDual _)
  refine ⟨@asIso _ _ _ _ (dualPullback hW hQ g _) hd ≪≫ β, η, ?_⟩
  have h₄ : inv b ≫ (dmStackDerivedPullback g hW hQ).map (mapValue hW hU (SDM Y) π F s c ε₀ Z) =
      mapValue hQ hU' (SDM Y) π' F' s' c' η Z ≫ (dtri((SDM Y),hW,hQ,t,g,ε)).inv.app Z := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, ← h₃, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  change _ ≫ dualPullback hW hQ g _ ≫ complexDualMap (inv b) = _
  rw [← complexDualMap_comp, ← h₄, complexDualMap_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ complexDualMap (inv b)) (dualPullback_naturality hW hQ g _)

end HodgeAtoms.Stack
