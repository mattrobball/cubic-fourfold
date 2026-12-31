module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.chain_level_coefficient_change_public.singularChainCoefficientChange.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.kronecker_coeff_change

public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace HodgeAtoms

/-- A general chain-level square: for a simplicial set `K`, a ring homomorphism `φ : k → k'`,
morphisms of modules `eZ : ULift k ⟶ k` (over `k`) and `eC : ULift k' ⟶ k'` (over `k'`)
sending `ULift.up 1` to `1`, and a chain map `s : C(K; k) ⟶ φ^* C(K; k')` that on the simplicial
chain level is the change of coefficients along the unit `k → k'`, the change of coefficients
along `g : ULift k ⟶ φ^* ULift k'` (sending `x` to `ULift.up (φ x)`) commutes, through `eZ` and
`eC`, with `s`. -/
theorem chainComplexFunctor_map_chainMap_change
    {k k' : Type} [CommRing k] [CommRing k'] (φ : k →+* k') (K : SSet.{0})
    (eZ : ModuleCat.of k (ULift.{0} k) ⟶ ModuleCat.of k k)
    (eC : ModuleCat.of k' (ULift.{0} k') ⟶ ModuleCat.of k' k')
    (hZ : eZ.hom (ULift.up (1 : k)) = (1 : k))
    (hC : eC.hom (ULift.up (1 : k')) = (1 : k'))
    (g : ModuleCat.of k (ULift.{0} k) ⟶
      (ModuleCat.restrictScalars φ).obj (ModuleCat.of k' (ULift.{0} k')))
    (hg : ∀ x : ULift.{0} k, g.hom x = ULift.up (φ x.down))
    (s : K.chainComplex (ModuleCat.of k k) ⟶
      ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (K.chainComplex (ModuleCat.of k' k')))
    (hs : ∀ (n : ℕ) (σ : K _⦋n⦌),
      K.ιChainComplex (R := ModuleCat.of k k) σ ≫ s.f n =
        ModuleCat.unitToRestrictScalars φ ≫
          (ModuleCat.restrictScalars φ).map (K.ιChainComplex (R := ModuleCat.of k' k') σ)) :
    ((SSet.chainComplexFunctor (ModuleCat.{0} k)).map eZ).app K ≫ s =
    SSet.restrictScalarsChainMap φ g K ≫
      ((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.down ℕ)).map
        (((SSet.chainComplexFunctor (ModuleCat.{0} k')).map eC).app K) := by
  have hkey : eZ ≫ ModuleCat.unitToRestrictScalars φ =
      g ≫ (ModuleCat.restrictScalars φ).map eC := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using ULift.rec with
    | up x =>
      have hL : (eZ ≫ ModuleCat.unitToRestrictScalars φ).hom (ULift.up x) = φ x := by
        rw [ModuleCat.comp_apply]
        have hx : (ULift.up x : ULift.{0} k) = x • (ULift.up (1 : k) : ULift.{0} k) := by
          apply ULift.ext; simp
        have hsm : eZ.hom (ULift.up x) = x • eZ.hom (ULift.up (1 : k)) := by
          rw [hx, map_smul]
        rw [hsm, hZ]
        have hone : (x • (1 : k) : (ModuleCat.of k k : Type)) = x := by
          show x • (1 : k) = x
          exact (smul_eq_mul x 1).trans (mul_one x)
        rw [hone]
        change (ModuleCat.unitToRestrictScalars φ).hom x = φ x
        rw [ModuleCat.unitToRestrictScalars_apply]
      have hR : (g ≫ (ModuleCat.restrictScalars φ).map eC).hom (ULift.up x) = φ x := by
        rw [ModuleCat.comp_apply, hg]
        change eC.hom (ULift.up (φ x)) = φ x
        have h2 : (ULift.up (φ x) : ULift.{0} k') =
            (φ x) • (ULift.up (1 : k') : ULift.{0} k') := by
          apply ULift.ext; simp
        rw [h2, map_smul, hC]
        have hone : ((φ x) • (1 : k') : (ModuleCat.of k' k' : Type)) = φ x := by
          show (φ x) • (1 : k') = φ x
          exact (smul_eq_mul (φ x) 1).trans (mul_one (φ x))
        rw [hone]
      exact hL.trans hR.symm
  apply HomologicalComplex.hom_ext
  intro n
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  let ιL := K.ιChainComplex (R := ModuleCat.of k (ULift.{0} k)) σ
  let ιk := K.ιChainComplex (R := ModuleCat.of k k) σ
  let ιU := K.ιChainComplex (R := ModuleCat.of k' (ULift.{0} k')) σ
  let ιk' := K.ιChainComplex (R := ModuleCat.of k' k') σ
  let F := ModuleCat.restrictScalars φ
  let gC : K.chainComplex (ModuleCat.of k' (ULift.{0} k')) ⟶
      K.chainComplex (ModuleCat.of k' k') :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} k')).map eC).app K
  calc ιL ≫ (((SSet.chainComplexFunctor (ModuleCat.{0} k)).map eZ).app K).f n ≫ s.f n
      = (ιL ≫ (((SSet.chainComplexFunctor (ModuleCat.{0} k)).map eZ).app K).f n) ≫ s.f n := by
        rw [Category.assoc]
    _ = (eZ ≫ ιk) ≫ s.f n := by
        rw [SSet.ιChainComplex_chainComplexFunctor_map_app_f eZ]
    _ = eZ ≫ (ιk ≫ s.f n) := by rw [Category.assoc]
    _ = eZ ≫ (ModuleCat.unitToRestrictScalars φ ≫ F.map ιk') := by rw [hs n σ]
    _ = (eZ ≫ ModuleCat.unitToRestrictScalars φ) ≫ F.map ιk' := by rw [Category.assoc]
    _ = (g ≫ F.map eC) ≫ F.map ιk' := by rw [hkey]
    _ = g ≫ F.map eC ≫ F.map ιk' := by rw [Category.assoc]
    _ = g ≫ F.map (eC ≫ ιk') := by rw [Functor.map_comp]
    _ = g ≫ F.map (ιU ≫ gC.f n) := by
        rw [← SSet.ιChainComplex_chainComplexFunctor_map_app_f eC]
    _ = g ≫ (F.map ιU ≫ F.map (gC.f n)) := by rw [Functor.map_comp]
    _ = (g ≫ F.map ιU) ≫ F.map (gC.f n) := by rw [Category.assoc]
    _ = (ιL ≫ (SSet.restrictScalarsChainMap φ g K).f n) ≫ F.map (gC.f n) := by
        rw [SSet.ιChainComplex_restrictScalarsChainMap_f]
    _ = ιL ≫ ((SSet.restrictScalarsChainMap φ g K).f n ≫ F.map (gC.f n)) := by
        rw [Category.assoc]
    _ = ιL ≫ ((SSet.restrictScalarsChainMap φ g K).f n ≫
          (((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.down ℕ)).map gC).f n) := rfl

/-- The chain-level square relating the integral-to-complex change of coefficients on singular
chains (`singularChainCoefficientChange`) with the lifted change `ULift ℤ → ULift ℂ` and the
unlifting of chains `ULift ℤ → ℤ` and `ULift ℂ → ℂ`. -/
theorem singularChainCoefficientChange_square (X : TopCat.{0}) :
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map
        (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.hom).app (TopCat.toSSet.obj X) ≫
      singularChainCoefficientChange X =
    SSet.restrictScalarsChainMap (Int.castRingHom ℂ) (uliftCoefficientChange (Int.castRingHom ℂ))
        (TopCat.toSSet.obj X) ≫
      ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).mapHomologicalComplex
        (ComplexShape.down ℕ)).map
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℂ)).map
          (ULift.moduleEquiv (R := ℂ) (M := ℂ)).toModuleIso.hom).app (TopCat.toSSet.obj X)) := by
  exact chainComplexFunctor_map_chainMap_change (Int.castRingHom ℂ) (TopCat.toSSet.obj X)
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso.hom
    (ULift.moduleEquiv (R := ℂ) (M := ℂ)).toModuleIso.hom
    (by change ULift.moduleEquiv (ULift.up (1 : ℤ)) = (1 : ℤ); simp [ULift.moduleEquiv_apply])
    (by change ULift.moduleEquiv (ULift.up (1 : ℂ)) = (1 : ℂ); simp [ULift.moduleEquiv_apply])
    (uliftCoefficientChange (Int.castRingHom ℂ))
    (fun x => uliftCoefficientChange_apply (Int.castRingHom ℂ) x)
    (singularChainCoefficientChange X)
    (fun n σ => singularChainCoefficientChange_spec.1 X n σ)

end HodgeAtoms
