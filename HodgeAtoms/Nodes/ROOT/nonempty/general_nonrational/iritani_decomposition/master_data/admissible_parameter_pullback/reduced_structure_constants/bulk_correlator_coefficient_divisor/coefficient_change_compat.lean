module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api
public import SymplecticGeometry.Algebra.Homology.Additive
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Topology.Category.TopCat.Basic
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology

public section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped Simplicial

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- The rational-to-complex coefficient change on homology after integral-to-rational
coefficient change equals the integral-to-complex coefficient change. -/
theorem rationalToKHomology_comp_general (X : TopCat.{0}) (n : ℕ)
    (c : Homology ℤ X n) :
    (rationalToKHomology ℂ X n).hom
      (((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X n) c) =
    ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 X n) c := by
  classical
  let K := TopCat.toSSet.obj X
  let CZ : ChainCategory ℤ := SingularChainComplex ℤ X
  let CQ : ChainCategory ℚ := SingularChainComplex ℚ X
  let CC : ChainCategory ℂ := SingularChainComplex ℂ X
  let Fzq : ModuleCat ℚ ⥤ ModuleCat ℤ := ModuleCat.restrictScalars (Int.castRingHom ℚ)
  let Fqc : ModuleCat ℂ ⥤ ModuleCat ℚ := ModuleCat.restrictScalars (algebraMap ℚ ℂ)
  let Fzc : ModuleCat ℂ ⥤ ModuleCat ℤ := ModuleCat.restrictScalars (Int.castRingHom ℂ)
  let sQ : CZ ⟶ (Fzq.mapHomologicalComplex (ComplexShape.down ℕ)).obj CQ :=
    (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.1 X
  let sC : CZ ⟶ (Fzc.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC :=
    (generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.1 X
  let coeffQC : ModuleCat.of ℚ ℚ ⟶ Fqc.obj (ModuleCat.of ℂ ℂ) :=
    ModuleCat.semilinearMapAddEquiv (algebraMap ℚ ℂ) _ _
      { toFun := algebraMap ℚ ℂ
        map_add' := (algebraMap ℚ ℂ).map_add
        map_smul' := (algebraMap ℚ ℂ).map_mul }
  let chainMapQC : CQ ⟶ (Fqc.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeffQC).app K ≫
      (SSet.chainComplexFunctorObjCompMapIso Fqc (ModuleCat.of ℂ ℂ)).inv.app K
  -- Formula for the two general homology maps.
  have hQform :=
    (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.2.2.2.2.2.2.2.1 X n
  have hCform :=
    (generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.2.2.2.2.2.2.2.1 X n
  simp only [Iso.symm_inv,
    CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at hQform hCform
  have hQval : ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X n) c =
      (((CQ.sc n).mapHomologyIso Fzq).hom) ((HomologicalComplex.homologyMap sQ n) c) := by
    refine (congrArg (fun f => f c) hQform).trans ?_
    simp only [ModuleCat.semilinearMapAddEquiv_symm_apply_apply]
    rfl
  have hCval : ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 X n) c =
      (((CC.sc n).mapHomologyIso Fzc).hom) ((HomologicalComplex.homologyMap sC n) c) := by
    refine (congrArg (fun f => f c) hCform).trans ?_
    simp only [ModuleCat.semilinearMapAddEquiv_symm_apply_apply]
    rfl
  -- Lift the integral class to a cycle.
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective CZ n c
  let wQ := ((CQ.sc n).mapCyclesIso Fzq).hom (HomologicalComplex.cyclesMap sQ n z)
  let wC1 := ((CC.sc n).mapCyclesIso Fqc).hom (HomologicalComplex.cyclesMap chainMapQC n wQ)
  let wC2 := ((CC.sc n).mapCyclesIso Fzc).hom (HomologicalComplex.cyclesMap sC n z)
  have hsymQ :
      (((CQ.sc n).mapHomologyIso Fzq).hom)
          ((HomologicalComplex.homologyMap sQ n) (CZ.homologyπ n z)) =
        (CQ.homologyπ n) wQ := by
    have h := congrArg (fun f => f z)
      (HomologicalComplex.homologyπ_comp_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
        (F := Fzq) (c := ComplexShape.down ℕ) (i := n) (K := CZ) (L := CQ) (ψ := sQ))
    simp only [ModuleCat.comp_apply] at h
    have hnat : (HomologicalComplex.homologyMap sQ n) (CZ.homologyπ n z) =
        (((Fzq.mapHomologicalComplex (ComplexShape.down ℕ)).obj CQ).homologyπ n)
          ((HomologicalComplex.cyclesMap sQ n) z) := by
      have hn := congrArg (fun f => f.hom z)
        (HomologicalComplex.homologyπ_naturality sQ n)
      simpa only [ModuleCat.comp_apply] using hn
    rw [hnat] at h ⊢
    have hmap : (Fzq.map (HomologicalComplex.homologyπ CQ n))
        (((CQ.sc n).mapCyclesIso Fzq).hom (HomologicalComplex.cyclesMap sQ n z)) =
        (HomologicalComplex.homologyπ CQ n)
          (((CQ.sc n).mapCyclesIso Fzq).hom (HomologicalComplex.cyclesMap sQ n z)) := by
      change (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
        (HomologicalComplex.homologyπ CQ n) _ = _
      exact ModuleCat.restrictScalars.map_apply _ _ _
    have h' := h.trans hmap
    simp only [CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at h'
    exact h'
  have hsymC :
      (((CC.sc n).mapHomologyIso Fzc).hom)
          ((HomologicalComplex.homologyMap sC n) (CZ.homologyπ n z)) =
        (CC.homologyπ n) wC2 := by
    have h := congrArg (fun f => f z)
      (HomologicalComplex.homologyπ_comp_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
        (F := Fzc) (c := ComplexShape.down ℕ) (i := n) (K := CZ) (L := CC) (ψ := sC))
    simp only [ModuleCat.comp_apply] at h
    have hnat : (HomologicalComplex.homologyMap sC n) (CZ.homologyπ n z) =
        (((Fzc.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC).homologyπ n)
          ((HomologicalComplex.cyclesMap sC n) z) := by
      have hn := congrArg (fun f => f.hom z)
        (HomologicalComplex.homologyπ_naturality sC n)
      simpa only [ModuleCat.comp_apply] using hn
    rw [hnat] at h ⊢
    have hmap : (Fzc.map (HomologicalComplex.homologyπ CC n))
        (((CC.sc n).mapCyclesIso Fzc).hom (HomologicalComplex.cyclesMap sC n z)) =
        (HomologicalComplex.homologyπ CC n)
          (((CC.sc n).mapCyclesIso Fzc).hom (HomologicalComplex.cyclesMap sC n z)) := by
      change (ModuleCat.restrictScalars (Int.castRingHom ℂ)).map
        (HomologicalComplex.homologyπ CC n) _ = _
      exact ModuleCat.restrictScalars.map_apply _ _ _
    have h' := h.trans hmap
    simp only [CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at h'
    exact h'
  have hQw : ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 X n) c =
      (CQ.homologyπ n) wQ := by
    rw [hQval, ← hz]
    exact hsymQ
  have hCw : ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 X n) c =
      (CC.homologyπ n) wC2 := by
    rw [hCval, ← hz]
    exact hsymC
  -- The rational-to-complex chain map expression.
  have hrat : ∀ (t : Homology ℚ X n),
      (rationalToKHomology ℂ X n).hom t =
        ((CC.sc n).mapHomologyIso Fqc).hom
          ((HomologicalComplex.homologyMap chainMapQC n) t) := by
    intro t
    rw [rationalToKHomology_eq_chainMap]
    dsimp only [Fqc, coeffQC, chainMapQC, CQ, CC, K]
    change (ConcreteCategory.hom
      (HomologicalComplex.homologyMap chainMapQC n ≫
        ((CC.sc n).mapHomologyIso Fqc).hom)) t = _
    rw [ModuleCat.comp_apply]
    rfl
  have hsymQC :
      (((CC.sc n).mapHomologyIso Fqc).hom)
          ((HomologicalComplex.homologyMap chainMapQC n) ((CQ.homologyπ n) wQ)) =
        (CC.homologyπ n) wC1 := by
    have h := congrArg (fun f => f wQ)
      (HomologicalComplex.homologyπ_comp_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
        (F := Fqc) (c := ComplexShape.down ℕ) (i := n) (K := CQ) (L := CC)
        (ψ := chainMapQC))
    simp only [ModuleCat.comp_apply] at h
    have hnat : (HomologicalComplex.homologyMap chainMapQC n) ((CQ.homologyπ n) wQ) =
        (((Fqc.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC).homologyπ n)
          ((HomologicalComplex.cyclesMap chainMapQC n) wQ) := by
      have hn := congrArg (fun f => f.hom wQ)
        (HomologicalComplex.homologyπ_naturality chainMapQC n)
      simpa only [ModuleCat.comp_apply] using hn
    rw [hnat] at h ⊢
    have hmap : (Fqc.map (HomologicalComplex.homologyπ CC n))
        (((CC.sc n).mapCyclesIso Fqc).hom
          (HomologicalComplex.cyclesMap chainMapQC n wQ)) =
        (HomologicalComplex.homologyπ CC n)
          (((CC.sc n).mapCyclesIso Fqc).hom
            (HomologicalComplex.cyclesMap chainMapQC n wQ)) := by
      change (ModuleCat.restrictScalars (algebraMap ℚ ℂ)).map
        (HomologicalComplex.homologyπ CC n) _ = _
      exact ModuleCat.restrictScalars.map_apply _ _ _
    have h' := h.trans hmap
    simp only [CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at h'
    exact h'
  -- Chain-map equality on simplex generators, hence on all chains.
  have hchain_simplex : ∀ (k : ℕ) (σ : K _⦋k⦌),
      K.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫ (chainMapQC.f k) =
        coeffQC ≫ Fqc.map (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) := by
    intro k σ
    let compIso := SSet.chainComplexFunctorObjCompMapIso Fqc (ModuleCat.of ℂ ℂ)
    have h' : K.ιChainComplex (R := Fqc.obj (ModuleCat.of ℂ ℂ)) σ ≫ (compIso.inv.app K).f k =
        Fqc.map (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) := by
      have h := SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f
        (X := K) (F := Fqc) (R := ModuleCat.of ℂ ℂ) (n := k) σ
      calc K.ιChainComplex (R := Fqc.obj (ModuleCat.of ℂ ℂ)) σ ≫ (compIso.inv.app K).f k
          = (Fqc.map (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) ≫
              (compIso.hom.app K).f k) ≫ (compIso.inv.app K).f k := by rw [h]
        _ = Fqc.map (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) ≫
              ((compIso.hom.app K).f k ≫ (compIso.inv.app K).f k) := by rw [Category.assoc]
        _ = Fqc.map (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) := by
              rw [← HomologicalComplex.comp_f, Iso.hom_inv_id_app]
              simp
    have h2 : K.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
        (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeffQC).app K).f k =
        coeffQC ≫ K.ιChainComplex (R := Fqc.obj (ModuleCat.of ℂ ℂ)) σ := by
      simp [SSet.chainComplexFunctor, SSet.ιChainComplex]
    dsimp only [chainMapQC]
    change K.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
      ((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeffQC).app K).f k ≫
        (compIso.inv.app K).f k) =
      coeffQC ≫ Fqc.map (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ)
    rw [← Category.assoc, h2, Category.assoc, h']
  let transportIso := ModuleCat.restrictScalarsComp'App
    (Int.castRingHom ℚ) (algebraMap ℚ ℂ) (Int.castRingHom ℂ)
    (RingHom.ext_int _ _) (CC.X n)
  let Tn : CZ.X n ⟶ Fzc.obj (CC.X n) :=
    sQ.f n ≫ Fzq.map (chainMapQC.f n) ≫ transportIso.inv
  have hTn_eq : Tn = sC.f n := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have hcast : (algebraMap ℚ ℂ) ((Int.castRingHom ℚ) a) = (Int.castRingHom ℂ) a := by
      simp [Int.castRingHom]
    have e1 : (sQ.f n).hom ((K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a) =
        (K.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom ((Int.castRingHom ℚ) a) :=
      (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.1 X n σ a
    have e2 : (sC.f n).hom ((K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a) =
        (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom ((Int.castRingHom ℂ) a) :=
      (generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.1 X n σ a
    have e3 : ∀ q : ℚ,
        (chainMapQC.f n).hom ((K.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom q) =
          (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom ((algebraMap ℚ ℂ) q) := by
      intro q
      have h := congrArg (fun f => f.hom q) (hchain_simplex n σ)
      have hcoeff : coeffQC.hom q = (algebraMap ℚ ℂ) q := rfl
      calc (chainMapQC.f n).hom ((K.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom q)
          = (coeffQC ≫ Fqc.map (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ)).hom q := h
        _ = Fqc.map (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) (coeffQC.hom q) := by
              rw [ModuleCat.comp_apply]
        _ = (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom ((algebraMap ℚ ℂ) q) := by
              rw [ModuleCat.restrictScalars.map_apply, hcoeff]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
    change Tn.hom ((K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a) =
      (sC.f n).hom ((K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a)
    calc Tn.hom ((K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a)
        = transportIso.inv.hom ((Fzq.map (chainMapQC.f n)).hom
            ((sQ.f n).hom ((K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a))) := by
            dsimp [Tn]
      _ = (chainMapQC.f n).hom
            ((sQ.f n).hom ((K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a)) := by
            rw [ModuleCat.restrictScalars.map_apply,
              ModuleCat.restrictScalarsComp'App_inv_apply]
      _ = (chainMapQC.f n).hom
            ((K.ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom ((Int.castRingHom ℚ) a)) := by
            rw [e1]
      _ = (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom
            ((algebraMap ℚ ℂ) ((Int.castRingHom ℚ) a)) := e3 _
      _ = (K.ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom ((Int.castRingHom ℂ) a) := by
            rw [hcast]
      _ = (sC.f n).hom ((K.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom a) := e2.symm
  have hTn_apply : ∀ (x : CZ.X n),
      (chainMapQC.f n).hom ((sQ.f n).hom x) = (sC.f n).hom x := by
    intro x
    have h := congrArg (fun f => f.hom x) hTn_eq
    dsimp only [Tn, Fzq, Fqc, Fzc, transportIso] at h ⊢
    simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply,
      ModuleCat.restrictScalarsComp'App_inv_apply] at h
    exact h
  -- Compare the two cycles before applying homology class.
  have hi1 : (CC.iCycles n) wC1 =
      ((Fqc.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC).iCycles n
        (HomologicalComplex.cyclesMap chainMapQC n wQ) := by
    have h := congrArg (fun f => f (HomologicalComplex.cyclesMap chainMapQC n wQ))
      (CategoryTheory.Functor.mapCyclesIso_hom_comp_map_iCycles
        (F := Fqc) (c := ComplexShape.down ℕ) (i := n) (K := CC))
    simp only [ModuleCat.comp_apply] at h
    have hmap : (Fqc.map (CC.iCycles n))
        (((CC.sc n).mapCyclesIso Fqc).hom
          (HomologicalComplex.cyclesMap chainMapQC n wQ)) =
        (CC.iCycles n)
          (((CC.sc n).mapCyclesIso Fqc).hom
            (HomologicalComplex.cyclesMap chainMapQC n wQ)) := by
      change (ModuleCat.restrictScalars (algebraMap ℚ ℂ)).map (CC.iCycles n) _ = _
      exact ModuleCat.restrictScalars.map_apply _ _ _
    exact hmap.symm.trans h
  have hi2 : (CC.iCycles n) wC2 =
      ((Fzc.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC).iCycles n
        (HomologicalComplex.cyclesMap sC n z) := by
    have h := congrArg (fun f => f (HomologicalComplex.cyclesMap sC n z))
      (CategoryTheory.Functor.mapCyclesIso_hom_comp_map_iCycles
        (F := Fzc) (c := ComplexShape.down ℕ) (i := n) (K := CC))
    simp only [ModuleCat.comp_apply] at h
    have hmap : (Fzc.map (CC.iCycles n))
        (((CC.sc n).mapCyclesIso Fzc).hom
          (HomologicalComplex.cyclesMap sC n z)) =
        (CC.iCycles n)
          (((CC.sc n).mapCyclesIso Fzc).hom
            (HomologicalComplex.cyclesMap sC n z)) := by
      change (ModuleCat.restrictScalars (Int.castRingHom ℂ)).map (CC.iCycles n) _ = _
      exact ModuleCat.restrictScalars.map_apply _ _ _
    exact hmap.symm.trans h
  have hleft_inc : (CC.iCycles n) wC1 =
      (chainMapQC.f n).hom ((sQ.f n).hom ((CZ.iCycles n) z)) := by
    rw [hi1]
    have hqinc : (CQ.iCycles n) wQ =
        (sQ.f n).hom ((CZ.iCycles n) z) := by
      have h1 := congrArg (fun f => f (HomologicalComplex.cyclesMap sQ n z))
        (CategoryTheory.Functor.mapCyclesIso_hom_comp_map_iCycles
          (F := Fzq) (c := ComplexShape.down ℕ) (i := n) (K := CQ))
      simp only [ModuleCat.comp_apply] at h1
      have h3 : ((Fzq.mapHomologicalComplex (ComplexShape.down ℕ)).obj CQ).iCycles n
          (HomologicalComplex.cyclesMap sQ n z) =
          (sQ.f n).hom ((CZ.iCycles n) z) := by
        have h := congrArg (fun f => f.hom z)
          (HomologicalComplex.cyclesMap_i (φ := sQ) (i := n))
        simpa only [ModuleCat.comp_apply] using h
      have h1' : ((Fzq.mapHomologicalComplex (ComplexShape.down ℕ)).obj CQ).iCycles n
          (HomologicalComplex.cyclesMap sQ n z) = (CQ.iCycles n) wQ := by
        have hmap : (Fzq.map (CQ.iCycles n))
            (((CQ.sc n).mapCyclesIso Fzq).hom
              (HomologicalComplex.cyclesMap sQ n z)) =
            (CQ.iCycles n)
              (((CQ.sc n).mapCyclesIso Fzq).hom
                (HomologicalComplex.cyclesMap sQ n z)) := by
          change (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map (CQ.iCycles n) _ = _
          exact ModuleCat.restrictScalars.map_apply _ _ _
        exact (hmap.symm.trans h1).symm
      exact h1'.symm.trans h3
    have hstep : (((Fqc.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC).iCycles n
          (HomologicalComplex.cyclesMap chainMapQC n wQ)) =
        (chainMapQC.f n).hom ((CQ.iCycles n) wQ) := by
      have h := congrArg (fun f => f.hom wQ)
        (HomologicalComplex.cyclesMap_i (φ := chainMapQC) (i := n))
      simpa only [ModuleCat.comp_apply] using h
    rw [hstep, hqinc]
  have hright_inc : (CC.iCycles n) wC2 =
      (sC.f n).hom ((CZ.iCycles n) z) := by
    rw [hi2]
    have h := congrArg (fun f => f.hom z)
      (HomologicalComplex.cyclesMap_i (φ := sC) (i := n))
    simpa only [ModuleCat.comp_apply] using h
  have hw : wC1 = wC2 := by
    apply CC.moduleCat_iCycles_injective n
    rw [hleft_inc, hright_inc]
    exact hTn_apply ((CZ.iCycles n) z)
  rw [hQw, hCw]
  -- goal: rationalToKHomology .. = CC.homologyπ n wC2
  calc (rationalToKHomology ℂ X n).hom ((CQ.homologyπ n) wQ)
      = ((CC.sc n).mapHomologyIso Fqc).hom
          ((HomologicalComplex.homologyMap chainMapQC n) ((CQ.homologyπ n) wQ)) := hrat _
    _ = (CC.homologyπ n) wC1 := hsymQC
    _ = (CC.homologyπ n) wC2 := by rw [hw]

end HodgeAtoms
