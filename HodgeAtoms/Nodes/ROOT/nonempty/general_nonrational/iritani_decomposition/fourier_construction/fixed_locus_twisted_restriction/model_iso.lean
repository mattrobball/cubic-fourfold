module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.descent_raised
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal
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
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

/-- Base change through the same universal curve identifies the two derived
direct images and all values taken at corresponding sections. -/
theorem bigJFixed_model_iso {M U N U₁ U₂ : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hN : IsDeligneMumford N)
    (h₁ : IsDeligneMumford U₁) (h₂ : IsDeligneMumford U₂)
    {π : StackInGroupoids.Hom U M} (hp : IsProperNodalFamily π)
    (F : StackInGroupoids.Hom U (schemeStack Y)) {g : StackInGroupoids.Hom N M}
    {π₁ : StackInGroupoids.Hom U₁ N} {π₂ : StackInGroupoids.Hom U₂ N}
    {k₁ : StackInGroupoids.Hom U₁ U} {k₂ : StackInGroupoids.Hom U₂ U}
    (sq₁ : TwoCartesianSquareAt (Y := U₁.toSchPseudofunctor) π g k₁ π₁)
    (sq₂ : TwoCartesianSquareAt (Y := U₂.toSchPseudofunctor) π g k₂ π₂)
    (Z : D[schemeStack Y]) (hZ : IsBundleComplex Z) :
    let a₁ := (cartesianSquareCell sq₁).symm
    let a₂ := (cartesianSquareCell sq₂).symm
    let F₁ := k₁.vcomp F
    let F₂ := k₂.vcomp F
    ∃ i : (R*(π₁,hN,h₁)).obj ((dmStackDerivedPullback F₁ (SDM Y) h₁).obj Z) ≅
      (R*(π₂,hN,h₂)).obj ((dmStackDerivedPullback F₂ (SDM Y) h₂).obj Z),
    ∀ (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
    (s₁ : StackInGroupoids.Hom N U₁)
    (c₁ : Cell(N, N; Pseudofunctor.StrongTrans.id N.toSchPseudofunctor, s₁.vcomp π₁))
    (κ₁ : Cell(N, U; s₁.vcomp k₁, g.vcomp s))
    (_hπ₁ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₁ g ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s₁ π₁ g ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s₁ a₁ ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s₁ k₁ π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₁ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm)
    (s₂ : StackInGroupoids.Hom N U₂)
    (c₂ : Cell(N, N; Pseudofunctor.StrongTrans.id N.toSchPseudofunctor, s₂.vcomp π₂))
    (κ₂ : Cell(N, U; s₂.vcomp k₂, g.vcomp s))
    (_hπ₂ : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c₂ g ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) s₂ π₂ g ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s₂ a₂ ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) s₂ k₂ π).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ₂ π =
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g s π).symm)
    {t : StackInGroupoids.Hom M (schemeStack Y)} (_η : Cell(M, schemeStack Y; s.vcomp F, t))
    {t' : StackInGroupoids.Hom N (schemeStack Y)} (_ζ : Cell(N, schemeStack Y; g.vcomp t, t'))
    (η₁ : Cell(N, schemeStack Y; s₁.vcomp F₁, t')) (η₂ : Cell(N, schemeStack Y; s₂.vcomp F₂, t')),
    mapValue hN h₁ (SDM Y) π₁ F₁ s₁ c₁ η₁ Z =
      i.hom ≫ mapValue hN h₂ (SDM Y) π₂ F₂ s₂ c₂ η₂ Z := by
  intro a₁ a₂ F₁ F₂
  have hbc₁ := (mapBaseChange_isIso hM hU hN h₁ hp F sq₁ (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory F₁) hZ).1
  have hbc₂ := (mapBaseChange_isIso hM hU hN h₂ hp F sq₂ (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory F₂) hZ).1
  let e₁ := @asIso _ _ _ _ _ hbc₁
  let e₂ := @asIso _ _ _ _ _ hbc₂
  refine ⟨e₁.symm ≪≫ e₂,?_⟩
  intro s c s₁ c₁ κ₁ hπ₁ s₂ c₂ κ₂ hπ₂ t η t' ζ η₁ η₂
  erw [Iso.trans_hom,Iso.symm_hom,Category.assoc, Iso.eq_inv_comp]
  exact (mapValue_baseChange hM hU hN h₁ (SDM Y) π F k₁ a₁ (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory F₁) s c s₁ c₁ κ₁ hπ₁
    η η₁ ζ (schemeStack_cell_eq _ _) Z).symm.trans
    (mapValue_baseChange hM hU hN h₂ (SDM Y) π F k₂ a₂ (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory F₂) s c s₂ c₂ κ₂ hπ₂
      η η₂ ζ (schemeStack_cell_eq _ _) Z)

end HodgeAtoms.Stack
