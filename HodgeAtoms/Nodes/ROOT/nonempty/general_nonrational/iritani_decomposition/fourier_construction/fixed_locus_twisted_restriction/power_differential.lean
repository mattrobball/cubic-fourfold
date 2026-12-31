module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coordinate_dual

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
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

/-- A prescribed evaluation into the tangent of a power gives the
differential of the full map if it does so after every coordinate projection. -/
theorem bigJFixed_power_differential (Y : Over SC) [Smooth Y.hom] (n : ℕ)
    (P : RelativeDmCotangentPresentation (sm Y.hom))
    (L : RelativeDmCotangentPresentation (sm (schemePower Y n).hom))
    {W D : StackInGroupoids.{0}} (hW : IsDeligneMumford W) (hD : IsAlgebraicStack D)
    (k : St W ⟶ St D) (N : RelativeDmCotangentPresentation k)
    (t : St W ⟶ rep (schemePower Y n).left) (b : St D ⟶ rep SC)
    (e : t ≫ sm (schemePower Y n).hom ≅ k ≫ b)
    (ei : ∀ i : Fin n, (t ≫ sm pr(Y,n,i)) ≫ sm Y.hom ≅ k ≫ b)
    {K : D[schemeStack (schemePower Y n).left]}
    (φ : K ≅ L.cotangentObject (dm (schemePower Y n).left) bas)
    {X : D[W]} (v : X ⟶ (dmStackDerivedPullback t (dm (schemePower Y n).left) hW).obj (complexDual K))
    (ψ : complexDual X ⟶ N.cotangentObject hW hD) :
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
    (∀ i, pullbackToDual hW (dm Y.left) (t ≫ sm pr(Y,n,i)) A ≫
        complexDualMap (v ≫ F.map (pT i) ≫
          (dmDerivedPullbackCompIso (sm pr(Y,n,i)) t (dm Y.left) (dm Z.left) hW).inv.app (complexDual A)) ≫ ψ =
      (RelativeDmCotangentDescent (dm Y.left) hW bas hD (sm Y.hom) k
        (t ≫ sm pr(Y,n,i)) b (ei i) P N).val) →
    pullbackToDual hW (dm Z.left) t K ≫ complexDualMap v ≫ ψ =
      F.map φ.hom ≫ (RelativeDmCotangentDescent (dm Z.left) hW bas hD
        (sm Z.hom) k t b e L N).val := by
  intro Z ep F A d pT hp hv
  obtain ⟨uniq,hcmp,_⟩ := bigJFixed_power_cotangent Y n P L hW hD k N t b e ei
  apply (cancel_epi (F.map φ.inv)).mp
  rw [Iso.inv_hom_id_map_assoc]
  refine (uniq _ _).unique ?_ hcmp
  intro i
  have ht := bigJFixed_coordinate_dual (dm Y.left) (dm Z.left) hW t (sm pr(Y,n,i))
    (d i ≫ φ.inv) (pT i) (hp i)
  dsimp only at ht
  rw [Functor.map_comp,Category.assoc] at ht
  rw [← hv i,complexDualMap_comp v,Category.assoc]
  dsimp only
  refine (Category.assoc _ _ _).trans ?_
  exact (reassoc_of% ht) (complexDualMap v ≫ ψ)
end HodgeAtoms
