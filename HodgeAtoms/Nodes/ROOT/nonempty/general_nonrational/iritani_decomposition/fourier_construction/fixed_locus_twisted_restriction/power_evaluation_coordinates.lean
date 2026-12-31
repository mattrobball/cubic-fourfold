module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_tangent_iso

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

/-- Assemble evaluation into a power from prescribed maps at the markings,
retaining the projection equations for a further base change. -/
theorem bigJFixed_power_evaluation_coordinates (Y : Over SC) [Smooth Y.hom] (n : ℕ)
    (P : RelativeDmCotangentPresentation (sm Y.hom))
    (L : RelativeDmCotangentPresentation (sm (schemePower Y n).hom))
    {W D : StackInGroupoids.{0}} (hW : IsDeligneMumford W) (hD : IsAlgebraicStack D)
    (k : St W ⟶ St D) (N : RelativeDmCotangentPresentation k)
    (t : St W ⟶ rep (schemePower Y n).left) (b : St D ⟶ rep SC)
    (e : t ≫ sm (schemePower Y n).hom ≅ k ≫ b)
    (ei : ∀ i : Fin n, (t ≫ sm pr(Y,n,i)) ≫ sm Y.hom ≅ k ≫ b)
    {K : D[schemeStack (schemePower Y n).left]}
    (φ : K ≅ L.cotangentObject (dm (schemePower Y n).left) bas)
    (hA : IsBundleComplex (P.cotangentObject (dm Y.left) bas))
    {X : D[W]}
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
    ∀ w : ∀ i : Fin n, X ⟶ (dmStackDerivedPullback (t ≫ sm pr(Y,n,i)) (dm Y.left) hW).obj (complexDual A),
    (∀ i, pullbackToDual hW (dm Y.left) (t ≫ sm pr(Y,n,i)) A ≫ complexDualMap (w i) ≫ ψ =
      (RelativeDmCotangentDescent (dm Y.left) hW bas hD (sm Y.hom) k
        (t ≫ sm pr(Y,n,i)) b (ei i) P N).val) →
    ∃ v : X ⟶ F.obj (complexDual K),
    (∀ i, v ≫ F.map (pT i) = w i ≫
      (dmDerivedPullbackCompIso (sm pr(Y,n,i)) t (dm Y.left) (dm Z.left) hW).hom.app (complexDual A)) ∧
    pullbackToDual hW (dm Z.left) t K ≫ complexDualMap v ≫ ψ =
      F.map φ.hom ≫ (RelativeDmCotangentDescent (dm Z.left) hW bas hD
        (sm Z.hom) k t b e L N).val := by
  intro Z ep F A d pT hp w hw
  let c := fun i : Fin n => dmDerivedPullbackCompIso (sm pr(Y,n,i)) t (dm Y.left) (dm Z.left) hW
  obtain ⟨v,hv,_⟩ := bigJFixed_power_tangent_iso Y n P L hA φ hW t pT hp X
    (fun i => w i ≫ (c i).hom.app (complexDual A))
  refine ⟨v,hv,bigJFixed_power_differential Y n P L hW hD k N t b e ei φ v ψ pT hp ?_⟩
  intro i
  have he : v ≫ F.map (pT i) ≫ (c i).inv.app (complexDual A) = w i := by
    erw [← Category.assoc,hv i,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
  erw [he]
  exact hw i
end HodgeAtoms
