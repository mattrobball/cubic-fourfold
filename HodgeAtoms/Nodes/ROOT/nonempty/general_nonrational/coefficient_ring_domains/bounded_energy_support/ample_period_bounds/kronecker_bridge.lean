module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.complex_integral_class_ulift_coeff_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.kronecker_coeff_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.kronecker_ulift_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.ample_period_bounds.coefficient_change_chain_square
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.CategoryTheory.Linear.Int
public import TauCeti.CategoryTheory.ConcreteCategory.Basic
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso

public section

open CategoryTheory AlgebraicTopology
open scoped Simplicial

namespace HodgeAtoms

/-- The integral-to-complex coefficient change on homology of a cycle in the lifted integral
chains equals the lifted complex homology class of the changed cycle, through the unlifting
isomorphisms. -/
theorem integralToComplexHomology_cycles_mapIso (X : TopCat.{0}) (d : ℕ)
    (c : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).cycles d) :
    let eZ : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    let eC : ModuleCat.of ℂ (ULift.{0} ℂ) ≅ ModuleCat.of ℂ ℂ :=
      (ULift.moduleEquiv (R := ℂ) (M := ℂ)).toModuleIso
    let K := TopCat.toSSet.obj X
    let MZ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let FC := ModuleCat.of ℂ (ULift.{0} ℂ)
    let R' := ModuleCat.restrictScalars (Int.castRingHom ℂ)
    let m : K.chainComplex MZ ⟶ (R'.mapHomologicalComplex (ComplexShape.down ℕ)).obj (K.chainComplex FC) :=
      SSet.restrictScalarsChainMap (Int.castRingHom ℂ) (uliftCoefficientChange (Int.castRingHom ℂ)) K
    let ΦZ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).mapIso eZ).app X
    let ΦC := ((singularHomologyFunctor (ModuleCat.{0} ℂ) d).mapIso eC).app X
    HodgeAtoms.integralToComplexHomology X d
        (ΦZ.hom ((K.chainComplex MZ).homologyπ d c)) =
      ΦC.hom ((K.chainComplex FC).homologyπ d
        (((K.chainComplex FC).sc d).mapCyclesIso R' |>.hom.hom
          ((HomologicalComplex.cyclesMap m d).hom c))) := by
  intro eZ eC K MZ FC R' m ΦZ ΦC
  let MZ' : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ
  let MC : ModuleCat.{0} ℂ := ModuleCat.of ℂ ℂ
  let CZ : ChainComplex (ModuleCat.{0} ℤ) ℕ := K.chainComplex MZ'
  let CZu : ChainComplex (ModuleCat.{0} ℤ) ℕ := K.chainComplex MZ
  let CC : ChainComplex (ModuleCat.{0} ℂ) ℕ := K.chainComplex MC
  let CCu : ChainComplex (ModuleCat.{0} ℂ) ℕ := K.chainComplex FC
  let hZ : CZu ⟶ CZ := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map eZ.hom).app K
  let hC : CCu ⟶ CC := ((SSet.chainComplexFunctor (ModuleCat.{0} ℂ)).map eC.hom).app K
  let sCC : CZ ⟶ (R'.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC :=
    singularChainCoefficientChange X
  let Rh : ChainComplex (ModuleCat.{0} ℂ) ℕ ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
    R'.mapHomologicalComplex (ComplexShape.down ℕ)
  have hSq : hZ ≫ sCC = m ≫ Rh.map hC := singularChainCoefficientChange_square X
  have hΦZ : ΦZ.hom = HomologicalComplex.homologyMap hZ d := rfl
  have hΦC : ΦC.hom = HomologicalComplex.homologyMap hC d := rfl
  have hInt : ∀ (t : CZ.homology d), HodgeAtoms.integralToComplexHomology X d t =
      ((CC.sc d).mapHomologyIso R' |>.hom) ((HomologicalComplex.homologyMap sCC d) t) := by
    intro t
    have hD2 := (generalChainCoefficientChange.2.2.2.1) X
    have hC11 := (generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.2.2.2.2.2.2.2.1 X d
    simp only [Iso.symm_inv,
      CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at hC11
    rw [hD2] at hC11
    refine (DFunLike.congr_fun hC11 t).trans ?_
    have hsimp : ∀ {A : ModuleCat ℤ} {B : ModuleCat ℂ} (f : ℤ →+* ℂ) (F : A ⟶ (ModuleCat.restrictScalars f).obj B) (a : A),
        ((ModuleCat.semilinearMapAddEquiv f A B).symm F).toAddMonoidHom a = F a := by
      intro A B f F a
      exact ModuleCat.semilinearMapAddEquiv_symm_apply_apply f A B F a
    refine Eq.trans (hsimp (f := Int.castRingHom ℂ) (A := Singular.Homology ℤ X d)
      (B := Singular.Homology ℂ X d) _ t) ?_
    rfl
  -- main chain of equalities on elements of CZ.homology d
  have main : ∀ (z₀ : CZu.cycles d),
      HodgeAtoms.integralToComplexHomology X d (ΦZ.hom ((CZu.homologyπ d) z₀)) =
        ΦC.hom ((CCu.homologyπ d) (((CCu.sc d).mapCyclesIso R' |>.hom.hom) (((HomologicalComplex.cyclesMap m d).hom) z₀))) := by
    intro z₀
    rw [hΦZ]
    refine (hInt (HomologicalComplex.homologyMap hZ d ((CZu.homologyπ d) z₀))).trans ?_
    set w : (Rh.obj CCu).cycles d := (HomologicalComplex.cyclesMap m d) z₀
    -- step: homologyMap hZ d (homπ z₀) = homπ (cyclesMap hZ d z₀)
    have e1 : (HomologicalComplex.homologyMap hZ d) ((CZu.homologyπ d) z₀) =
        (CZ.homologyπ d) ((HomologicalComplex.cyclesMap hZ d) z₀) := by
      have h := congrArg (fun f => f.hom z₀) (HomologicalComplex.homologyπ_naturality hZ d)
      simpa only [ModuleCat.comp_apply] using h
    rw [e1]
    -- step: homologyMap sCC d (homπ y) = homπ (cyclesMap sCC d y)
    have e0 : ∀ (y : CZ.cycles d), (HomologicalComplex.homologyMap sCC d) ((CZ.homologyπ d) y) =
        ((Rh.obj CC).homologyπ d) ((HomologicalComplex.cyclesMap sCC d) y) := by
      intro y
      have h := congrArg (fun f => f.hom y) (HomologicalComplex.homologyπ_naturality sCC d)
      simpa only [ModuleCat.comp_apply] using h
    rw [e0]
    -- step: cyclesMap sCC d (cyclesMap hZ d z₀) = cyclesMap (Rh.map hC) d w
    have e2 : (HomologicalComplex.cyclesMap sCC d) ((HomologicalComplex.cyclesMap hZ d) z₀) =
        (HomologicalComplex.cyclesMap (Rh.map hC) d) w := by
      have h1 : (HomologicalComplex.cyclesMap (hZ ≫ sCC) d) z₀ =
          (HomologicalComplex.cyclesMap sCC d) ((HomologicalComplex.cyclesMap hZ d) z₀) := by
        rw [HomologicalComplex.cyclesMap_comp, ModuleCat.comp_apply]
      have h2 : (HomologicalComplex.cyclesMap (m ≫ Rh.map hC) d) z₀ =
          (HomologicalComplex.cyclesMap (Rh.map hC) d) w := by
        rw [HomologicalComplex.cyclesMap_comp, ModuleCat.comp_apply]
      rw [← h1, hSq, h2]
    rw [e2]
    -- use homologyπ ∘ η = mapCyclesIso ∘ R.map homπ
    have e4 : ∀ (y : (Rh.obj CC).cycles d),
        ((CC.sc d).mapHomologyIso R' |>.hom) (((Rh.obj CC).homologyπ d) y) =
          R'.map (CC.homologyπ d) (((CC.sc d).mapCyclesIso R' |>.hom) y) := by
      intro y
      have h := congrArg (fun f => f.hom y)
        (CategoryTheory.ShortComplex.homologyπ_mapHomologyIso_hom (CC.sc d) R')
      rw [ModuleCat.comp_apply] at h
      rw [ModuleCat.comp_apply] at h
      exact h
    rw [e4]
    -- naturality of mapCyclesIso for hC.sc
    set φ : (CCu.sc d) ⟶ (CC.sc d) := (HomologicalComplex.shortComplexFunctor (ModuleCat ℂ) (ComplexShape.down ℕ) d).map hC
    have e6v : ((CC.sc d).mapCyclesIso R' |>.hom) ((HomologicalComplex.cyclesMap (Rh.map hC) d) w) =
        R'.map (HomologicalComplex.cyclesMap hC d) (((CCu.sc d).mapCyclesIso R' |>.hom) w) := by
      have h := congrArg (fun f => f.hom w) (CategoryTheory.ShortComplex.mapCyclesIso_hom_naturality (F := R') (φ := φ))
      rw [ModuleCat.comp_apply] at h
      rw [ModuleCat.comp_apply] at h
      exact h
    rw [e6v]
    set v : CCu.cycles d := ((CCu.sc d).mapCyclesIso R' |>.hom) w
    have e7 : R'.map (CC.homologyπ d) (R'.map (HomologicalComplex.cyclesMap hC d) v) =
        (HomologicalComplex.homologyMap hC d) ((CCu.homologyπ d) v) := by
      have hnat := HomologicalComplex.homologyπ_naturality hC d
      have step1 : R'.map (HomologicalComplex.cyclesMap hC d ≫ CC.homologyπ d) v =
          R'.map (CC.homologyπ d) (R'.map (HomologicalComplex.cyclesMap hC d) v) := by
        rw [Functor.map_comp, ModuleCat.comp_apply]
      rw [← step1, ← hnat]
      rw [Functor.map_comp, ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply,
        ModuleCat.restrictScalars.map_apply]
    rw [e7]
    rw [← hΦC]
    rfl
  exact main c

/-- The Kronecker map of singular cohomology with values in `ULift ℤ` is the same for the
`ℤ`-linear structure `ModuleCat.instLinear` of the category of modules and the structure
`Linear.preadditiveIntLinear` of a preadditive category. -/
theorem singularKronecker_preadditive_ulift (R : ModuleCat.{0} ℤ) (X : TopCat.{0}) (n : ℕ)
    (a : @TopCat.singularCohomology _ _ _ _ R ℤ _ ModuleCat.instLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) X n) :
    @TopCat.singularKronecker _ _ _ _ R (ModuleCat.of ℤ (ULift.{0} ℤ)) X ℤ _
        Linear.preadditiveIntLinear n a =
      @TopCat.singularKronecker _ _ _ _ R (ModuleCat.of ℤ (ULift.{0} ℤ)) X ℤ _
        ModuleCat.instLinear n a := by
  have h := (TopCat.singularKronecker_eqToHom R (ModuleCat.of ℤ (ULift.{0} ℤ))
    ModuleCat.instLinear Linear.preadditiveIntLinear (Subsingleton.elim _ _) X n a).symm
  have ha : (ConcreteCategory.hom (eqToHom (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
      @TopCat.singularCohomology _ _ _ _ R ℤ _ L (ModuleCat.of ℤ (ULift.{0} ℤ)) X n)
        (Subsingleton.elim ModuleCat.instLinear Linear.preadditiveIntLinear)))) a = a := by
    apply eq_of_heq
    exact TauCeti.eqToHom_apply_heq _ a
  rw [ha] at h
  exact h.symm

/-- The Kronecker bridge: pairing the complex image of an integral cohomology class with the
complex image of an integral homology class equals the integer pairing, read in `ℂ`. -/
theorem singularKronecker_complexIntegralClass_integralToComplexHomology (X : TopCat.{0}) (d : ℕ)
    (a : AlgebraicTopology.Singular.Cohomology ℤ X d)
    (s : AlgebraicTopology.Singular.Homology ℤ X d) :
    (X.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ d
        (HodgeAtoms.complexIntegralClass X d a)).hom
        (HodgeAtoms.integralToComplexHomology X d s) =
      (Int.castRingHom ℂ) ((X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ d
          ((HodgeAtoms.cochainModelComparison ℤ X d).hom a)).hom s) := by
  let K := TopCat.toSSet.obj X
  let z : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) d :=
    (HodgeAtoms.singularCohomologyULiftEquiv ℤ X d).symm ((HodgeAtoms.cochainModelComparison ℤ X d).hom a)
  have hzval : (HodgeAtoms.singularCohomologyULiftEquiv ℤ X d) z =
      (HodgeAtoms.cochainModelComparison ℤ X d).hom a :=
    LinearEquiv.apply_symm_apply _ _
  let β : X.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ (ModuleCat.of ℂ (ULift.{0} ℂ)) d :=
    ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) X).1.2 d).hom z
  let eℂUL := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) d).mapIso
    (HodgeAtoms.singularCochainULiftIso ℂ X).1
  let eℤUL := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) d).mapIso
    (HodgeAtoms.singularCochainULiftIso ℤ X).1
  have hci : HodgeAtoms.complexIntegralClass X d a = eℂUL.hom β := by
    have hinv : ((HodgeAtoms.cochainModelComparison ℤ X d).inv).hom
        ((HodgeAtoms.singularCohomologyULiftEquiv ℤ X d) z) = a := by
      rw [hzval]
      exact ConcreteCategory.congr_hom (HodgeAtoms.cochainModelComparison ℤ X d).hom_inv_id a
    rw [← hinv]
    exact HodgeAtoms.complexIntegralClass_inv_cochainModelComparison_uliftEquiv X d z
  have hzval' : eℤUL.hom z = (HodgeAtoms.cochainModelComparison ℤ X d).hom a := by
    rw [← hzval]; rfl
  let ΦZ := ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).mapIso
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso).app X
  let ΦC := ((singularHomologyFunctor (ModuleCat.{0} ℂ) d).mapIso
      (ULift.moduleEquiv (R := ℂ) (M := ℂ)).toModuleIso).app X
  let xZ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) d).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X :=
    ΦZ.inv s
  have hxZ : ΦZ.hom xZ = s := by simp [xZ]
  obtain ⟨c, hc⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    (K.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))) d xZ
  let y : ((singularHomologyFunctor (ModuleCat.{0} ℂ) d).obj (ModuleCat.of ℂ (ULift.{0} ℂ))).obj X :=
    ((K.chainComplex (ModuleCat.of ℂ (ULift.{0} ℂ))).homologyπ d)
      (((K.chainComplex (ModuleCat.of ℂ (ULift.{0} ℂ))).sc d).mapCyclesIso
          (ModuleCat.restrictScalars (Int.castRingHom ℂ)) |>.hom.hom
        ((HomologicalComplex.cyclesMap
          (SSet.restrictScalarsChainMap (Int.castRingHom ℂ)
            (uliftCoefficientChange (Int.castRingHom ℂ)) K) d).hom c))
  have hL : HodgeAtoms.integralToComplexHomology X d (ΦZ.hom ((K.chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ d c)) =
      ΦC.hom y := integralToComplexHomology_cycles_mapIso X d c
  have hL' : HodgeAtoms.integralToComplexHomology X d s = ΦC.hom y := by
    rw [← hxZ, ← hc]
    exact hL
  have hK1Z := singularKronecker_ulift_general ℤ X d z xZ
  have hK1C := singularKronecker_ulift_general ℂ X d β y
  have hK2 := singularKronecker_singularCoefficientChange_cycles (Int.castRingHom ℂ) X d z c
  have hR : ((X.singularKronecker (R := ModuleCat.of ℤ ℤ) (M := ModuleCat.of ℤ ℤ) ℤ d
          ((HodgeAtoms.cochainModelComparison ℤ X d).hom a)).hom s : ℤ) =
      ((X.singularKronecker (R := ModuleCat.of ℤ (ULift.{0} ℤ))
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ d z).hom xZ).down := by
    rw [show ((HodgeAtoms.cochainModelComparison ℤ X d).hom a :
        X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) d) = eℤUL.hom z from hzval'.symm,
      ← hxZ]
    rw [← TopCat.singularKronecker_instLinear (ModuleCat.of ℤ ℤ) X d (eℤUL.hom z),
      singularKronecker_preadditive_ulift (ModuleCat.of ℤ (ULift.{0} ℤ)) X d z]
    exact hK1Z
  rw [hci, hL', hK1C, hK2, hc, hR]
  rw [singularKronecker_preadditive_ulift (ModuleCat.of ℤ (ULift.{0} ℤ)) X d z]

end HodgeAtoms
