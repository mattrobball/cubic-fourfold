module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import TauCeti.CategoryTheory.Monoidal.Closed.Preadditive
public section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts in
/-- Taking the derived dual preserves differences. -/
theorem bigJFixed_dual_sub {M : StackInGroupoids.{0}} {P R : D[M]} (f g : P ⟶ R) :
    complexDualMap (f - g) = complexDualMap f - complexDualMap g := by
  let := derivedSheafMonoidalClosedData Ret[M]
  have hadd (X : D[M]) : (tensorLeft X).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  have h (X : D[M]) : (tensorRight X).Additive :=
    Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight X)
  change (MonoidalClosed.pre (f - g)).app (𝟙_ D[M]) =
    (MonoidalClosed.pre f).app (𝟙_ D[M]) - (MonoidalClosed.pre g).app (𝟙_ D[M])
  apply MonoidalClosed.uncurry_injective
  rw [TauCeti.uncurry_sub, MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre,
    MonoidalClosed.uncurry_pre, ← Preadditive.sub_comp]
  congr 1
  exact (tensorRight (complexDual R)).map_sub

/-- Dualizing the normal factorization gives the separating map on the
marked tangent fibre, with invariant projection to the fixed tangent. -/
theorem bigJFixed_dual_factor {X Q : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (hQ : IsDeligneMumford Q) (u : StackInGroupoids.Hom Q X)
    {P J : D[X]} (l : J ⟶ P) (m : P ⟶ J) (Φ : P ⟶ P)
    (hl : l ≫ Φ = l) (hn : ∃ C, 𝟙 P - m ≫ l = C ≫ (Φ - 𝟙 P)) :
    let H := dmStackDerivedPullback u hX hQ
    ∀ {W : D[Q]} (A : W ⟶ W) (change : W ⟶ H.obj (complexDual P)),
    A ≫ change = change ≫ H.map (complexDualMap Φ) →
    let out := change ≫ H.map (complexDualMap l)
    let inj := H.map (complexDualMap m)
    A ≫ out = out ∧ ∃ C, change - out ≫ inj = (A - 𝟙 W) ≫ C := by
  intro H W A change ha out inj
  have : H.Additive := dmStackDerivedPullback_additive u hX hQ
  obtain ⟨C,hC⟩ := hn
  have he := congrArg (fun f => H.map (complexDualMap f)) hC
  simp only [bigJFixed_dual_sub, complexDualMap_comp, complexDualMap_id,
    Functor.map_sub, Functor.map_comp, H.map_id] at he
  refine ⟨?_, change ≫ H.map (complexDualMap C), ?_⟩
  · unfold out
    rw [← Category.assoc, ha, Category.assoc, ← H.map_comp, ← complexDualMap_comp, hl]
  · have hh := congrArg (fun f => change ≫ f) he
    simpa only [out, inj, Preadditive.comp_sub, Preadditive.sub_comp, Category.comp_id,
      Category.id_comp, Category.assoc, reassoc_of% ha] using hh

end HodgeAtoms.Stack
