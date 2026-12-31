module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import Other.AlgebraicTopology.Singular.Cap.Naturality
import HodgeAtoms.Nodes.def.concept.poincare_dual.cap_coefficient_comparison
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso.api
import Other.AlgebraicTopology.Singular.CochainCohomologyEquiv
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.CategoryTheory.Linear.Int

@[expose] public section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits MonoidalCategory Bundle

namespace HodgeAtoms

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

local notation "ZZ" => ModuleCat.of ℤ (ULift ℤ : Type)

/-- The degree-`n` homology map of the lifted cochain isomorphism over a commutative ring
`k` is the composite (chain transport first, value transport second) of the forward morphism
of the chain-coefficient isomorphism (cochain values `ModuleCat.of k (ULift.{0} k)`, chain
coefficients taken from `ULift.{0} k` to `k` along `e.symm`, where `e` is the module-lift
isomorphism `ModuleCat.of k (ULift.{0} k) ≅ ModuleCat.of k k` from `ULift.moduleEquiv`) in
degree `n`, followed by the degree-`n` homology map of the linear Yoneda object map on the
`k`-coefficient singular chain complex of `X` along `e.hom`. -/
theorem transBridge (k : Type) [CommRing k] (X : TopCat.{0}) (n : ℕ) :
    let e : ModuleCat.of k (ULift.{0} k) ≅ ModuleCat.of k k :=
      (ULift.moduleEquiv (R := k) (M := k)).toModuleIso
    (HomologicalComplex.homologyMapIso (singularCochainULiftIso k X).1 n).hom =
      (X.singularCohomologyChainCoefficientIso k (ModuleCat.of k (ULift.{0} k)) e.symm n).hom ≫
        HomologicalComplex.homologyMap
          (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).linearYonedaObjMap
            k e.hom) n := by
  intro e
  rw [TopCat.singularCohomologyChainCoefficientIso_hom]
  let BU := ModuleCat.of k (ULift.{0} k)
  let B := ModuleCat.of k k
  let K := TopCat.toSSet.obj X
  let ch : K.chainComplex B ≅ K.chainComplex BU :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} k)).mapIso e.symm).app K
  let pre : X.singularCochainComplex BU k BU ⟶ X.singularCochainComplex B k BU :=
    (TauCeti.ChainComplex.linearYonedaFunctor k BU).map ch.hom.op
  let post : X.singularCochainComplex B k BU ⟶ X.singularCochainComplex B k B :=
    (K.chainComplex B).linearYonedaObjMap k e.hom
  have h : (singularCochainULiftIso k X).1.hom = pre ≫ post := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    have hpre (a : (X.singularCochainComplex BU k BU).X n) :
        (pre.f n).hom a = ch.hom.f n ≫ a :=
      TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply
        (X := Opposite.op (K.chainComplex BU)) (X' := Opposite.op (K.chainComplex B))
        k BU ch.hom.op n a
    have hpost (a : (X.singularCochainComplex B k BU).X n) :
        (post.f n).hom a = a ≫ e.hom :=
      ChainComplex.linearYonedaObjMap_f_hom_apply k (K.chainComplex B) e.hom n a
    have hR : ((pre ≫ post).f n).hom f = (ch.hom.f n ≫ f) ≫ e.hom :=
      (hpost ((pre.f n).hom f)).trans (congrArg (· ≫ e.hom) (hpre f))
    refine Eq.trans ?_ hR.symm
    apply SSet.chainComplex_hom_ext
    intro σ
    have hι : SSet.ιChainComplex (R := B) K σ ≫ ch.hom.f n =
        e.inv ≫ SSet.ιChainComplex (R := BU) K σ := by
      simp [ch, SSet.chainComplexFunctor, SSet.ιChainComplex, BU]
    rw [← Category.assoc, ← Category.assoc, hι]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a • (1 : k) := by simp
    rw [ha, map_smul, map_smul]
    congr 1
    exact (singularCochainULiftIso k X).2 n f σ
  exact (congrArg (fun f : X.singularCochainComplex BU k BU ⟶
      X.singularCochainComplex B k B => HomologicalComplex.homologyMap f n) h).trans
    (HomologicalComplex.homologyMap_comp pre post n)

/-- Transporting a singular cohomology class along an equality of integer linear
structures on `ModuleCat ℤ` does not change the class. -/
theorem capStdEqToHomApply {L₁ L₂ : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)}
    (h : L₁ = L₂) {R M : ModuleCat.{0} ℤ} (X : TopCat.{0}) (p : ℕ)
    (a : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ R ℤ _ L₁ M X p) :
    (CategoryTheory.ConcreteCategory.hom (CategoryTheory.eqToHom
      (congrArg (fun L : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) =>
        @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ R ℤ _ L M X p) h))) a =
      Eq.mp (congrArg (fun Y : ModuleCat.{0} ℤ => (Y : Type))
        (congrArg (fun L : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) =>
          @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ R ℤ _ L M X p) h)) a := by
  cases h
  simp

end HodgeAtoms
