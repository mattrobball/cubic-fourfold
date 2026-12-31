module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_evaluation_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_tangent_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_evaluation_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf MonoidalCategory
open HodgeAtoms.Stack DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option quotPrecheck false
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm SC).isAlgebraicStack
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The centre evaluation on the final product with all its coordinates
given by the pulled marked maps of the centre. -/
theorem bigJFixed_centre_product_coordinates (Y : Over SC) [Smooth Y.hom] (n : ℕ)
    (P : RelativeDmCotangentPresentation (sm Y.hom))
    (L : RelativeDmCotangentPresentation (sm (schemePower Y n).hom))
    {W D : StackInGroupoids.{0}} (hW : IsDeligneMumford W) (hD : IsAlgebraicStack D)
    (k : St W ⟶ St D) (G : RelativePerfectObstructionTheory k hW hD)
    {B C : StackInGroupoids.{0}} {hB : IsDeligneMumford B} {hC : IsAlgebraicStack C}
    {p : St B ⟶ St C} {E : RelativePerfectObstructionTheory p hB hC}
    {π : St W ⟶ St B} (R : TheorySummand E G π)
    {d₀ : St C ⟶ rep SC}
    (t : St W ⟶ rep (schemePower Y n).left) (b : St D ⟶ rep SC)
    (e : t ≫ sm (schemePower Y n).hom ≅ k ≫ b)
    (ei : ∀ i : Fin n, (t ≫ sm pr(Y,n,i)) ≫ sm Y.hom ≅ k ≫ b)
    {K : D[schemeStack (schemePower Y n).left]}
    (φ : K ≅ L.cotangentObject (dm (schemePower Y n).left) bas)
    (hA : IsBundleComplex (P.cotangentObject (dm Y.left) bas))
    {V X : D[B]} (m : V ⟶ E.presentation.cotangentObject hB hC) (Θ : V ≅ complexDual X)
    (c : (dmStackDerivedPullback π hB hW).obj (complexDual X) ≅
      complexDual ((dmStackDerivedPullback π hB hW).obj X))
    (hc : c.hom = dualPullback hB hW π X)
    (β : R.base ≫ d₀ ≅ b)
    (u : Fin n → (St B ⟶ rep Y.left))
    (dt : ∀ i, u i ≫ sm Y.hom ≅ p ≫ d₀)
    (εc : ∀ i, π ≫ u i ≅ t ≫ sm pr(Y,n,i)) :
    let Z := schemePower Y n
    let ep := fun i : Fin n => (bigJFixed_cotan_cell pr(Y,n,i) Y.hom Z.hom
      (WidePullback.π_arrow _ _)).some
    let F := dmStackDerivedPullback t (dm Z.left) hW
    let A := P.cotangentObject (dm Y.left) bas
    let d := fun i : Fin n =>
      (RelativeDmCotangentDescent (dm Y.left) (dm Z.left) bas bas
        (sm Y.hom) (sm Z.hom) (sm pr(Y,n,i)) (𝟙 _) (ep i) P L).val
    ∀ pT : ∀ i : Fin n, complexDual K ⟶
        (dmStackDerivedPullback (sm pr(Y,n,i)) (dm Y.left) (dm Z.left)).obj (complexDual A),
    (∀ i, pT i ≫ dualPullback (dm Y.left) (dm Z.left) (sm pr(Y,n,i)) A =
      complexDualMap (d i ≫ φ.inv)) →
    ∀ a : ∀ i, X ⟶ (dmStackDerivedPullback (u i) (dm Y.left) hB).obj (complexDual A),
    (∀ i, pullbackToDual hB (dm Y.left) (u i) A ≫ complexDualMap (a i) ≫ Θ.inv ≫ m =
      (RelativeDmCotangentDescent (dm Y.left) hB bas hC (sm Y.hom) p (u i) d₀ (dt i) P E.presentation).val) →
    let H := dmStackDerivedPullback π hB hW
    let w := fun i => H.map (a i) ≫ ((dmDerivedPullbackCompIso (u i) π (dm Y.left) hB hW).symm ≪≫
      dmEtaleDerivedTwoMorphism (dm Y.left) hW (εc i)).hom.app (complexDual A)
    let ψ := (H.mapIso Θ ≪≫ c).inv ≫ H.map m ≫
      (RelativeDmCotangentDescent hB hW hC hD p k π R.base R.cell E.presentation G.presentation).val
    ∃ v : H.obj X ⟶ F.obj (complexDual K),
    (∀ i, v ≫ F.map (pT i) = w i ≫
      (dmDerivedPullbackCompIso (sm pr(Y,n,i)) t (dm Y.left) (dm Z.left) hW).hom.app (complexDual A)) ∧
    pullbackToDual hW (dm Z.left) t K ≫ complexDualMap v ≫ ψ =
      F.map φ.hom ≫ (RelativeDmCotangentDescent (dm Z.left) hW bas hD
        (sm Z.hom) k t b e L G.presentation).val := by
  intro Z ep F A d pT hp a ha H w ψ
  refine bigJFixed_power_evaluation_coordinates Y n P L hW hD k G.presentation t b e ei φ hA ψ pT hp w ?_
  intro i
  have hδ : Bicategory.whiskerRightIso (εc i) (sm Y.hom) ≪≫ ei i =
      (Bicategory.associator π (u i) (sm Y.hom) ≪≫ Bicategory.whiskerLeftIso π (dt i) ≪≫
        (Bicategory.associator π p d₀).symm ≪≫ Bicategory.whiskerRightIso R.cell d₀ ≪≫
        Bicategory.associator k R.base d₀) ≪≫ Bicategory.whiskerLeftIso k β := by
    apply Iso.ext
    ext q obj
    exact HodgeAtoms.schemeStack_hom_subsingleton (S := SC) q _ _
  let f := (dmDerivedPullbackCompIso (u i) π (dm Y.left) hB hW).symm ≪≫
    dmEtaleDerivedTwoMorphism (dm Y.left) hW (εc i)
  have hw : H.map (complexDualMap (a i)) ≫ c.hom =
      dualPullback hB hW π ((dmStackDerivedPullback (u i) (dm Y.left) hB).obj (complexDual A)) ≫
        complexDualMap (f.inv.app (complexDual A)) ≫ complexDualMap (w i) := by
    change _ = _ ≫ _ ≫ complexDualMap (H.map (a i) ≫ f.hom.app (complexDual A))
    rw [hc, dualPullback_naturality, complexDualMap_comp,
      ← Category.assoc (complexDualMap (f.inv.app _)), ← complexDualMap_comp,
      Iso.hom_inv_id_app, complexDualMap_id, Category.id_comp]
  have hv := bigJFixed_pull_evaluation_cell (dm Y.left) hB hW bas hC hD (dt i) R.cell P
    E.presentation G.presentation (Iso.refl A) m Θ (a i) (by
      erw [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp]
      exact ha i) (εc i) β (ei i) hδ c (w i) hw
  erw [Iso.refl_hom,CategoryTheory.Functor.map_id,Category.id_comp] at hv
  exact hv
end HodgeAtoms
