module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import TauCeti.AlgebraicGeometry.Grassmannian.Proper
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.RestrictMeromorphic
public import StacksFrontier.RingTheory.Flat.HenselianFlatFiniteColimit
public import Oka.Topology.Sheaves.Stalks
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.Algebra.DualNumber
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.graph_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.minor_pair_of_linearIndependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_algebra_lift_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_algebra_lift_coordinates_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_power_three_basis_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.chart_vertical_submodule_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.chart_form_section_coefficients_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.basis_of_ringEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.basis_stalk_repr_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.dual_number_eval_coeff_snd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.closed_point_residue_field_equiv_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.closed_point_residue_field_equiv_base_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.lift_mem_homogeneousSubmodule_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.symmetric_power_three_map_eq_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.fano_graph_section_finish
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.fano_graph_section_stalk_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.fano_graph_chart_point_data

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

local notation "BinaryPolynomial" => MvPolynomial (Fin 2) ℂ

/-- Pull the actual restriction section back along graph deformations over dual numbers. -/
@[blueprint "fano_graph_form_section_coefficients"]
theorem fano_graph_form_section_coefficients
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Module.Dual ℂ V) 3)
    (b : Module.Basis (Fin 6) ℂ V)
    (Fpoly : MvPolynomial (Fin 6) ℂ)
    (hFpoly : Fpoly = SymmetricAlgebra.equivMvPolynomial b.dualBasis F) :
    letI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
    let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
    let S :=
      Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle ℂ V (by omega)
    let hS : Scheme.Modules.isFiniteLocallyFree G S := by
      dsimp only [S, Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle]
      exact (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
        ℂ V (by omega) _ (fun _ => rfl)).choose_spec.1.choose
    let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf G := ⟨S, hS⟩
    let B := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower G 3).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)
    let structureMap := Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2)
    let inc : S ⟶ (Scheme.Modules.pullback structureMap).obj
        (tilde (ModuleCat.of (CommRingCat.of ℂ) V)) :=
      by exact SheafOfModules.Submodule.ι _
    let σ : SheafOfModules.unit G.ringCatSheaf ⟶ B.obj :=
      formSection structureMap V S inc 3 F hF ≫
        eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower_obj_obj 3
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)).symm
    ∀ (x : G) (hxTop : x ∈ (⊤ : G.Opens)) (germ : B.obj.presheaf.stalk x),
      IsClosed ({x} : Set G) →
      germ = B.obj.presheaf.germ ⊤ x hxTop (Scheme.Modules.unitHomEquivTop B.obj σ) →
      (∀ (frame : Module.Basis (Fin 4) (G.presheaf.stalk x) (B.obj.presheaf.stalk x))
        (i : Fin 4), IsLocalRing.residue (G.presheaf.stalk x) (frame.repr germ i) = 0) →
      ∃ (e : Fin 2 ⊕ Fin 4 ≃ Fin 6) (a : Fin 4 → Fin 2 → ℂ)
        (frame : Module.Basis (Fin 4) (G.presheaf.stalk x) (B.obj.presheaf.stalk x))
        (r : IsLocalRing.ResidueField (G.presheaf.stalk x) ≃+* ℂ),
        let v : Fin 6 → BinaryPolynomial :=
          Sum.elim MvPolynomial.X (Matrix.toMvPolynomial (Matrix.of a))
            ∘ e.symm
        MvPolynomial.aeval v Fpoly = 0 ∧
        ∀ w : Fin 4 → Fin 2 → ℂ,
          let δ : Fin 6 → BinaryPolynomial :=
            Sum.elim (fun _ => 0) (Matrix.toMvPolynomial (Matrix.of w))
              ∘ e.symm
          ∃ φ : G.presheaf.stalk x →+* DualNumber ℂ,
            (∀ z, (φ z).fst = r (IsLocalRing.residue (G.presheaf.stalk x) z)) ∧
            ∀ i : Fin 4, (φ (frame.repr germ i)).snd =
              ((MvPolynomial.aeval
                (fun k => (TrivSqZeroExt.inl (v k) + TrivSqZeroExt.inr (δ k) : TrivSqZeroExt BinaryPolynomial BinaryPolynomial))
                (MvPolynomial.map (MvPolynomial.C : ℂ →+* BinaryPolynomial) Fpoly)).snd).coeff
                (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val) := by
  intro G S hS E B structureMap inc σ x hxTop germ hx hgerm hzero
  classical
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
  haveI : Module.Free ℂ V := Module.Free.of_basis b
  haveI : Module.Projective ℂ V := Module.Projective.of_free
  -- residue field identification compatible with the base field
  haveI : AlgebraicGeometry.LocallyOfFiniteType (G ↘ Spec (CommRingCat.of ℂ)) := by
    change AlgebraicGeometry.LocallyOfFiniteType
      (Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2))
    exact Module.Grassmannian.locallyOfFiniteType_toSpec
  have hdata := fano_graph_chart_point_data (V := V) hV b x hx
  dsimp only at hdata
  obtain ⟨r, hr, eC, aC, hn, gℂ, ψ, hψ_inl, hψ_inr,
    hgℂ_apply, y, hx_y, hy_asIdeal⟩ := hdata
  let x_chart : Fin (Module.finrank ℂ V - 2) → V := fun i => b (eC (Sum.inr i))
  let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) (finCongr hn.symm)).trans eC
  let a : Fin 4 → Fin 2 → ℂ := fun i => aC (finCongr hn.symm i)
  let A := Module.Grassmannian.ChartAlgebra ℂ x_chart
  haveI hy_prime : y.asIdeal.IsPrime := by
    rw [hy_asIdeal]
    exact RingHom.ker_isPrime (gℂ : A →+* ℂ)
  let NA : Module.Grassmannian A (A ⊗[ℂ] V) (Module.finrank ℂ V - 2) :=
    (Module.Grassmannian.chartHomEquiv ℂ x_chart A (AlgHom.id ℂ A)).val
  let fchart : Spec (CommRingCat.of A) ⟶ G := Module.Grassmannian.toSchemeHom NA
  let WA : Submodule A (A ⊗[ℂ] V) := NA.toSubmodule
  let LA : Module.Dual ℂ V →ₗ[ℂ] Module.Dual A WA :=
    { toFun := fun ℓ => (Module.Dual.baseChange A ℓ).comp WA.subtype
      map_add' := fun ℓ μ => by ext z; simp
      map_smul' := fun c ℓ => by ext z; simp }
  let restrFA : SymmetricAlgebra A (Module.Dual A WA) :=
    SymmetricAlgebra.lift (R := ℂ)
      ((SymmetricAlgebra.ι A (Module.Dual A WA)).restrictScalars ℂ ∘ₗ LA) F
  have hrestrFA : restrFA ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Module.Dual A WA) 3 :=
    lift_mem_homogeneousSubmodule_base LA 3 hF
  obtain ⟨wA, hwA_repr, hwA_horiz, hwA_vert⟩ :=
    chart_vertical_submodule_basis (b := b) (e := eC) (g := AlgHom.id ℂ A)
  obtain ⟨bmA, hbmA_coeff⟩ :=
    symmetric_power_three_basis_coordinates wA.dualBasis ⟨restrFA, hrestrFA⟩
  obtain ⟨eBA, hevalA⟩ :=
    chart_form_section_coefficients_iso (D := A) hV F hF b eC (AlgHom.id ℂ A)
  let Mmod : ModuleCat.{0} (CommRingCat.of A) :=
    (ModuleCat.of (CommRingCat.of A) (Module.Dual A WA)).symmetricPower 3
  let bmAmod : Module.Basis (Fin 4) A Mmod := bmA
  let Dloc := (Spec (CommRingCat.of A)).presheaf.stalk y
  letI hDlocAlg : Algebra A Dloc :=
    (AlgebraicGeometry.StructureSheaf.toStalk A y).hom.toAlgebra
  haveI hDlocLoc : IsLocalization y.asIdeal.primeCompl Dloc :=
    AlgebraicGeometry.StructureSheaf.IsLocalization.to_stalk A y
  letI : Module Dloc ((tilde Mmod).presheaf.stalk y) :=
    SheafOfModules.stalkModule (P := tilde Mmod) y
  letI hAm : Module A ((tilde Mmod).presheaf.stalk y) :=
    AlgebraicGeometry.tilde.instModuleCarrierCarrierStalkAbPresheaf Mmod y
  haveI hST : IsScalarTower A Dloc ((tilde Mmod).presheaf.stalk y) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r x
    obtain ⟨U, hxU, m, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq (C := Ab) (tilde Mmod).presheaf x
    let rU : ((Spec (CommRingCat.of A)).presheaf.obj (op U)) :=
      ((Spec (CommRingCat.of A)).presheaf.map (TopologicalSpace.Opens.leTop U).op)
        ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r)
    have hto : (algebraMap A Dloc r) =
        (Spec (CommRingCat.of A)).presheaf.germ (C := CommRingCat) ⊤ y trivial
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r) := by
      rfl
    have hg : (Spec (CommRingCat.of A)).presheaf.germ (C := CommRingCat) ⊤ y trivial
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r) =
        ((Spec (CommRingCat.of A)).presheaf.germ (C := CommRingCat) U y hxU rU) :=
      ((Spec (CommRingCat.of A)).presheaf.germ_res_apply
        (TopologicalSpace.Opens.leTop U) y hxU _).symm
    have h1 : (Spec (CommRingCat.of A)).presheaf.germ (C := CommRingCat) U y hxU rU •
          TopCat.Presheaf.germ (C := Ab) (tilde Mmod).presheaf U y hxU m =
        TopCat.Presheaf.germ (C := Ab) (tilde Mmod).presheaf U y hxU (rU • m) := by
      exact (PresheafOfModules.germ_smul (tilde Mmod).val y U hxU rU m).symm
    have hleft : (algebraMap A Dloc r) •
        TopCat.Presheaf.germ (C := Ab) (tilde Mmod).presheaf U y hxU m =
        TopCat.Presheaf.germ (C := Ab) (tilde Mmod).presheaf U y hxU (rU • m) := by
      rw [hto, hg, h1]
    have hright : r • TopCat.Presheaf.germ (C := Ab) (tilde Mmod).presheaf U y hxU m =
        TopCat.Presheaf.germ (C := Ab) (tilde Mmod).presheaf U y hxU (rU • m) := by
      rw [← Stacks.AlgebraicGeometry.tilde_germ_smul Mmod hxU r m]
      congr 1
    rw [hleft, hright]
  haveI hTildeLoc : IsLocalizedModule y.asIdeal.primeCompl
      (AlgebraicGeometry.tilde.toStalk Mmod y).hom :=
    AlgebraicGeometry.tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk
      Mmod y
  let bmStalk : Module.Basis (Fin 4) Dloc ((tilde Mmod).presheaf.stalk y) :=
    bmAmod.ofIsLocalizedModule Dloc y.asIdeal.primeCompl
      (AlgebraicGeometry.tilde.toStalk Mmod y).hom
  let eBApre :=
    (SheafOfModules.forget (R := (Spec (CommRingCat.of A)).ringCatSheaf)).mapIso eBA
  let eTilde : (((Scheme.Modules.pullback fchart).obj B.obj).presheaf.stalk y) ≃ₗ[Dloc]
      ((tilde Mmod).presheaf.stalk y) :=
    PresheafOfModules.stalkLinearEquivCommRing y eBApre
  let basisPullback : Module.Basis (Fin 4) Dloc
      (((Scheme.Modules.pullback fchart).obj B.obj).presheaf.stalk y) :=
    bmStalk.map eTilde.symm
  have hfchart_eq : fchart = Module.Grassmannian.chartι ℂ x_chart := by
    change Module.Grassmannian.toSchemeHom
      (Module.Grassmannian.chartHomEquiv ℂ x_chart A (AlgHom.id ℂ A)).val =
      Module.Grassmannian.chartι ℂ x_chart
    exact Module.Grassmannian.toSchemeHom_chartHomEquiv_id (R := ℂ) (M := V)
      (k := Module.finrank ℂ V - 2) x_chart
  have hfchart_toSpec : fchart ≫ structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    rw [hfchart_eq]
    exact Module.Grassmannian.chartι_toSpec (R := ℂ) (M := V)
      (k := Module.finrank ℂ V - 2) x_chart
  haveI hfchartOver : fchart.IsOver (Spec (CommRingCat.of ℂ)) := by
    rw [AlgebraicGeometry.Scheme.Hom.isOver_iff]
    calc
      fchart ≫ (G ↘ Spec (CommRingCat.of ℂ)) = fchart ≫ structureMap := rfl
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := hfchart_toSpec
      _ = Spec (CommRingCat.of A) ↘ Spec (CommRingCat.of ℂ) :=
          (AlgebraicGeometry.specOverSpec_over (R := CommRingCat.of ℂ)
            (A := CommRingCat.of A)).symm
  let xf : G := fchart y
  have hxf : xf = x := by
    change fchart y = x
    rw [hfchart_eq]
    exact hx_y
  let Rf := G.presheaf.stalk xf
  let Mf := B.obj.presheaf.stalk xf
  haveI hOpenf : IsOpenImmersion fchart := by
    rw [hfchart_eq]
    infer_instance
  haveI hStalkIso : IsIso (fchart.stalkMap y) :=
    (AlgebraicGeometry.IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 y
  let fRing : Rf ≃+* Dloc :=
    (asIso (fchart.stalkMap y)).commRingCatIsoToRingEquiv
  letI : Algebra Rf Dloc := (fchart.stalkMap y).hom.toAlgebra
  have hRingHom : (algebraMap Rf Dloc : Rf →+* Dloc) = fRing.toRingHom := by
    ext r
    rfl
  let pbEquiv := Stacks.AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv fchart B.obj y
  let basisTensor : Module.Basis (Fin 4) Dloc (Dloc ⊗[Rf] Mf) :=
    basisPullback.map pbEquiv
  let tensorIncl : Mf →ₗ[Rf] (Dloc ⊗[Rf] Mf) :=
    (TensorProduct.mk Rf Dloc Mf) 1
  let tensorToM : (Dloc ⊗[Rf] Mf) →ₗ[Rf] Mf :=
    TensorProduct.lift
      { toFun := fun d => (fRing.symm d) • (LinearMap.id : Mf →ₗ[Rf] Mf)
        map_add' := by
          intro a b
          ext m
          simp [add_smul]
        map_smul' := by
          intro r d
          ext m
          simp only [LinearMap.smul_apply, LinearMap.id_apply, RingHom.id_apply]
          have hrd : r • d = algebraMap Rf Dloc r * d := rfl
          rw [hrd, map_mul]
          have hr : fRing.symm (algebraMap Rf Dloc r) = r := by
            rw [hRingHom]
            exact fRing.symm_apply_apply r
          rw [hr, mul_smul] }
  have hleft_tens : tensorToM.comp tensorIncl = LinearMap.id := by
    ext m
    simp [tensorToM, tensorIncl, fRing]
  have hright_tens : tensorIncl.comp tensorToM = LinearMap.id := by
    refine LinearMap.ext fun t => ?_
    induction t using TensorProduct.inductionOn with
    | tmul d m =>
        change (1 : Dloc) ⊗ₜ[Rf] (fRing.symm d • m) = d ⊗ₜ[Rf] m
        have hts : (1 : Dloc) ⊗ₜ[Rf] (fRing.symm d • m) =
            ((fRing.symm d) • (1 : Dloc)) ⊗ₜ[Rf] m :=
          TensorProduct.tmul_smul (fRing.symm d) (1 : Dloc) m
        rw [hts]
        congr 1
        have hd : (fRing.symm d • (1 : Dloc)) = d := by
          rw [Algebra.smul_def, mul_one, hRingHom]
          exact fRing.apply_symm_apply d
        exact hd
    | add t s ht hs =>
        simp only [LinearMap.comp_apply, map_add, LinearMap.id_apply, ht, hs]
  let eTensLin : Mf ≃ₗ[Rf] (Dloc ⊗[Rf] Mf) :=
    LinearEquiv.ofLinearMap tensorIncl tensorToM hright_tens hleft_tens
  have heTens_sem : ∀ (r : Rf) (m : Mf),
      eTensLin (r • m) = fRing r • eTensLin m := by
    intro r m
    change (1 : Dloc) ⊗ₜ[Rf] (r • m) =
      fRing r • ((1 : Dloc) ⊗ₜ[Rf] m)
    have hts : (1 : Dloc) ⊗ₜ[Rf] (r • m) =
        (r • (1 : Dloc)) ⊗ₜ[Rf] m :=
      TensorProduct.tmul_smul r (1 : Dloc) m
    rw [hts]
    have hr : (r • (1 : Dloc)) = fRing r := by
      rw [Algebra.smul_def, mul_one, hRingHom]
      rfl
    rw [hr]
    exact TensorProduct.tmul_eq_smul_one_tmul (fRing r) m
  obtain ⟨frameF, hframeF⟩ :=
    basis_of_ringEquiv (fRing) (eTensLin.toAddEquiv) heTens_sem basisTensor
  let eCongR : Rf ≃+* G.presheaf.stalk x :=
    (G.presheaf.stalkCongr (Inseparable.of_eq hxf)).commRingCatIsoToRingEquiv
  let eCongIso := TopCat.Presheaf.stalkCongr (C := Ab) B.obj.presheaf
    (Inseparable.of_eq hxf)
  let eCongMod : Mf ≃+ B.obj.presheaf.stalk x :=
    eCongIso.addCommGroupIsoToAddEquiv
  have heCong_sem : ∀ (r : Rf) (m : Mf),
      eCongMod (r • m) = eCongR r • eCongMod m := by
    intro r m
    exact Stacks.AlgebraicGeometry.stalkCongr_smul B.obj hxf r m
  have heCong_sem_sym : ∀ (r : G.presheaf.stalk x) (m : B.obj.presheaf.stalk x),
      eCongMod.symm (r • m) = eCongR.symm r • eCongMod.symm m := by
    intro r m
    apply eCongMod.injective
    rw [eCongMod.apply_symm_apply]
    have h := heCong_sem (eCongR.symm r) (eCongMod.symm m)
    simpa using h.symm
  obtain ⟨frame, hframe⟩ :=
    basis_of_ringEquiv eCongR.symm eCongMod.symm heCong_sem_sym frameF
  have hstalk := fano_graph_section_stalk_eval (G := G) (x := x) (A := A)
    gℂ r hr y hy_asIdeal fchart hxf fRing (fun z => rfl)
  obtain ⟨χA, toDlocEquiv, hχA_form, htoDloc_χ, hχ_eval⟩ := hstalk
  let S_B := Scheme.Modules.unitHomEquivTop B.obj σ
  let sec_pb := Scheme.Hom.pullbackSections fchart B.obj ⊤ S_B
  have hsec : eBA.hom.app ⊤ sec_pb =
      (AlgebraicGeometry.tilde.toOpen Mmod ⊤).hom ⟨restrFA, hrestrFA⟩ := by
    have hevalA' :
        (Scheme.Modules.pullbackObjUnitIso fchart).inv ≫
            (Scheme.Modules.pullback fchart).map σ ≫ eBA.hom =
          (Scheme.Modules.unitHomEquivTop (tilde Mmod)).symm
            ((AlgebraicGeometry.tilde.toOpen Mmod ⊤).hom ⟨restrFA, hrestrFA⟩) := by
      simpa only [fchart, NA] using hevalA
    have h := congrArg
      (fun φ => Scheme.Modules.unitHomEquivTop (tilde Mmod) φ) hevalA'
    have hleft : Scheme.Modules.unitHomEquivTop (tilde Mmod)
        ((Scheme.Modules.pullbackObjUnitIso fchart).inv ≫
          (Scheme.Modules.pullback fchart).map σ ≫ eBA.hom) =
        eBA.hom.app ⊤ sec_pb := by
      rw [Scheme.Modules.unitHomEquivTop_apply]
      change eBA.hom.app ⊤
          (((Scheme.Modules.pullback fchart).map σ).app (fchart ⁻¹ᵁ (⊤ : G.Opens))
            ((Scheme.Modules.pullbackObjUnitIso fchart).inv.app ⊤
              (1 : Γ(Spec (CommRingCat.of A), ⊤)))) = eBA.hom.app ⊤ sec_pb
      rw [AlgebraicGeometry.Scheme.Hom.pullbackObjUnitIso_inv_app_one]
      have hnat := Scheme.Hom.pullbackSections_naturality fchart (𝟙_ G.Modules)
        (⊤ : G.Opens) σ (1 : Γ(G, ⊤))
      rw [hnat]
      congr 2
      exact (Scheme.Modules.unitHomEquivTop_apply (M := B.obj) (f := σ)).symm
    let s_tilde := (AlgebraicGeometry.tilde.toOpen Mmod ⊤).hom ⟨restrFA, hrestrFA⟩
    have hright : Scheme.Modules.unitHomEquivTop (tilde Mmod)
        ((Scheme.Modules.unitHomEquivTop (tilde Mmod)).symm s_tilde) = s_tilde :=
      Equiv.apply_symm_apply _ _
    exact hleft.symm.trans (h.trans hright)
  let g_pb : ((Scheme.Modules.pullback fchart).obj B.obj).presheaf.stalk y :=
    TopCat.Presheaf.germ (C := Ab) ((Scheme.Modules.pullback fchart).obj B.obj).presheaf
      ⊤ y trivial sec_pb
  have heTilde_germ : eTilde g_pb =
      (AlgebraicGeometry.tilde.toStalk Mmod y).hom ⟨restrFA, hrestrFA⟩ := by
    have hg : eTilde g_pb =
        TopCat.Presheaf.germ (C := Ab) (tilde Mmod).presheaf ⊤ y trivial
          (eBA.hom.app ⊤ sec_pb) := by
      dsimp only [eTilde]
      have hgpb : g_pb = TopCat.Presheaf.germ (C := Ab)
          ((Scheme.Modules.pullback fchart).obj B.obj).presheaf ⊤ y trivial sec_pb := rfl
      rw [hgpb]
      refine (PresheafOfModules.stalkLinearEquivCommRing_apply y eBApre _).trans ?_
      have hgm := PresheafOfModules.stalkMapCommRing_germ (x := y)
        (f := eBApre.hom) (U := (⊤ : (Spec (CommRingCat.of A)).Opens))
        (hx := trivial) (m := sec_pb)
      refine hgm.trans ?_
      rfl
    rw [hg]
    have htoStalk_germ : ∀ m : Mmod,
        (AlgebraicGeometry.tilde.toStalk Mmod y).hom m =
        TopCat.Presheaf.germ (C := Ab) (tilde Mmod).presheaf ⊤ y trivial
          ((AlgebraicGeometry.tilde.toOpen Mmod ⊤).hom m) := by
      intro m
      rfl
    rw [htoStalk_germ]
    congr 1
  have hcoord2 : ∀ i : Fin 4,
      bmStalk.repr ((AlgebraicGeometry.tilde.toStalk Mmod y).hom
        ⟨restrFA, hrestrFA⟩) i =
        algebraMap A Dloc (bmAmod.repr ⟨restrFA, hrestrFA⟩ i) := by
    intro i
    simpa only [bmStalk] using
      (Module.Basis.ofIsLocalizedModule_repr_apply (b := bmAmod)
        (Rₛ := Dloc) (S := y.asIdeal.primeCompl)
        (f := (AlgebraicGeometry.tilde.toStalk Mmod y).hom)
        (m := (⟨restrFA, hrestrFA⟩ : TauCeti.SymmetricAlgebra.homogeneousSubmodule A
          (Module.Dual A WA) 3)) i)
  have hcoord_pb : ∀ i : Fin 4, basisPullback.repr g_pb i =
      algebraMap A Dloc (bmAmod.repr ⟨restrFA, hrestrFA⟩ i) := by
    intro i
    rw [basis_repr_eq_of_linearEquiv eTilde basisPullback bmStalk
      (fun j => by
        change eTilde (bmStalk.map eTilde.symm j) = bmStalk j
        rw [Module.Basis.map_apply]
        exact eTilde.apply_symm_apply (bmStalk j))
      g_pb ((AlgebraicGeometry.tilde.toStalk Mmod y).hom ⟨restrFA, hrestrFA⟩)
      heTilde_germ i]
    exact hcoord2 i
  have hpb_germ : pbEquiv g_pb =
      (1 : Dloc) ⊗ₜ[Rf] (eCongMod.symm germ) := by
    have hgerm_xf : B.obj.presheaf.germ ⊤ xf trivial S_B = eCongMod.symm germ := by
      apply eCongMod.injective
      rw [eCongMod.apply_symm_apply]
      have hstep : eCongMod (B.obj.presheaf.germ ⊤ xf trivial S_B) =
          B.obj.presheaf.germ ⊤ x trivial S_B := by
        change (TopCat.Presheaf.stalkCongr (C := Ab) B.obj.presheaf
          (Inseparable.of_eq hxf)).hom (B.obj.presheaf.germ (C := Ab) ⊤ xf trivial S_B) =
          B.obj.presheaf.germ (C := Ab) ⊤ x trivial S_B
        exact TopCat.Presheaf.stalkCongr_hom_germ (C := Ab) B.obj.presheaf
          (Inseparable.of_eq hxf) ⊤ trivial trivial S_B
      rw [hstep]
      exact hgerm.symm
    have hunit :
        (((Scheme.Modules.pullbackPushforwardAdjunction fchart).unit.app B.obj).val.app
          (op (⊤ : G.Opens))) S_B = sec_pb := by
      rw [← Scheme.Modules.Hom.app_apply, ← Scheme.Hom.pullbackSections_apply]
    have h := Stacks.AlgebraicGeometry.Scheme.Modules.pullbackStalkEquiv_germ
      fchart B.obj y ⊤ trivial S_B
    have h' : pbEquiv g_pb =
        (1 : Dloc) ⊗ₜ[Rf] (B.obj.presheaf.germ ⊤ xf trivial S_B) := by
      rw [hunit] at h
      exact h
    rw [hgerm_xf] at h'
    exact h'
  have heTens_sem_sym : ∀ (d : Dloc) (t : Dloc ⊗[Rf] Mf),
      eTensLin.symm (d • t) = fRing.symm d • eTensLin.symm t := by
    intro d t
    apply eTensLin.injective
    calc eTensLin (eTensLin.symm (d • t)) = d • t := eTensLin.apply_symm_apply _
      _ = fRing (fRing.symm d) • t := by rw [fRing.apply_symm_apply]
      _ = fRing (fRing.symm d) • eTensLin (eTensLin.symm t) := by
            rw [eTensLin.apply_symm_apply]
      _ = eTensLin (fRing.symm d • eTensLin.symm t) := (heTens_sem _ _).symm
  have hpb_expand : pbEquiv g_pb =
      ∑ j, basisPullback.repr g_pb j • basisTensor j := by
    have h1 : pbEquiv g_pb =
        ∑ j, basisPullback.repr g_pb j • pbEquiv (basisPullback j) := by
      calc pbEquiv g_pb
          = pbEquiv (∑ j, basisPullback.repr g_pb j • basisPullback j) := by
              exact congrArg pbEquiv (basisPullback.sum_repr g_pb).symm
        _ = ∑ j, basisPullback.repr g_pb j • pbEquiv (basisPullback j) := by
              refine (map_sum pbEquiv
                (fun j => basisPullback.repr g_pb j • basisPullback j) Finset.univ).trans ?_
              apply Finset.sum_congr rfl
              intro j _
              exact map_smul pbEquiv (basisPullback.repr g_pb j) (basisPullback j)
    refine h1.trans ?_
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun x => basisPullback.repr g_pb j • x)
      (Module.Basis.map_apply (b := basisPullback) (f := pbEquiv) j).symm
  have hframe_germ : ∀ i : Fin 4, frame.repr germ i =
      χA (bmAmod.repr ⟨restrFA, hrestrFA⟩ i) := by
    intro i
    have hpb_eq : eCongMod.symm germ =
        ∑ j, fRing.symm (basisPullback.repr g_pb j) • frameF j := by
      have hlinear : eTensLin (eCongMod.symm germ) =
          (1 : Dloc) ⊗ₜ[Rf] (eCongMod.symm germ) := rfl
      have h2 : eTensLin (eCongMod.symm germ) =
          ∑ j, basisPullback.repr g_pb j • basisTensor j := by
        rw [hlinear, ← hpb_germ]
        exact hpb_expand
      have h3 := congrArg eTensLin.symm h2
      rw [eTensLin.symm_apply_apply] at h3
      rw [h3]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [heTens_sem_sym]
      congr 1
      have hfj : eTensLin.symm (basisTensor j) = frameF j := by
        rw [← hframeF j]
        exact eTensLin.symm_apply_apply (frameF j)
      exact hfj
    have hgerm_sum : germ =
        ∑ j, eCongR (fRing.symm (basisPullback.repr g_pb j)) • frame j := by
      have h4 : germ = eCongMod
          (∑ j, fRing.symm (basisPullback.repr g_pb j) • frameF j) := by
        calc germ = eCongMod (eCongMod.symm germ) := (eCongMod.apply_symm_apply germ).symm
          _ = eCongMod (∑ j, fRing.symm (basisPullback.repr g_pb j) • frameF j) := by
                rw [hpb_eq]
      rw [h4]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [heCong_sem]
      congr 1
      have hfj : eCongMod (frameF j) = frame j := by
        have h := congrArg eCongMod (hframe j)
        simpa using h.symm
      exact hfj
    rw [hgerm_sum]
    rw [Module.Basis.repr_sum_self]
    rw [hcoord_pb i]
    exact (hχA_form (bmAmod.repr ⟨restrFA, hrestrFA⟩ i)).symm
  have hgℂ_coeff : ∀ i : Fin 4,
      gℂ (bmAmod.repr ⟨restrFA, hrestrFA⟩ i) = 0 := by
    intro i
    have hres := hzero frame i
    rw [hframe_germ i] at hres
    have hval := hχ_eval (bmAmod.repr ⟨restrFA, hrestrFA⟩ i)
    rw [hres, map_zero] at hval
    exact hval.symm
  have hLA_eval_horiz : ∀ (l j : Fin 2),
      LA (b.dualBasis (eC (Sum.inl l))) (wA j) =
        if j = l then (1 : A) else 0 := by
    intro l j
    change Module.Dual.baseChange A (b.dualBasis (eC (Sum.inl l))) (wA j) = _
    rw [hwA_horiz l j]
  have hLA_eval_vert : ∀ (r0 : Fin (Module.finrank ℂ V - 2)) (j : Fin 2),
      LA (b.dualBasis (eC (Sum.inr r0))) (wA j) =
        -(Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart
          (b (eC (Sum.inl j))) r0) := by
    intro r0 j
    change Module.Dual.baseChange A (b.dualBasis (eC (Sum.inr r0))) (wA j) = _
    rw [hwA_vert r0 j]
    rfl
  let c : Fin 4 → G.presheaf.stalk x := fun i => frame.repr germ i
  let prep := fano_graph_section_prepare (A := A) (M := WA)
    b F Fpoly hFpoly hF wA LA (gℂ : A →+* ℂ) restrFA rfl
  let coeffP : Fin 4 → A := fun i =>
    prep.P.coeff (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val)
  have hcoeff_eq : ∀ i : Fin 4,
      bmAmod.repr ⟨restrFA, hrestrFA⟩ i = coeffP i := by
    intro i
    change bmAmod.repr ⟨restrFA, hrestrFA⟩ i =
      prep.P.coeff (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val)
    rw [prep.hP_def]
    exact hbmA_coeff i
  have hbmA_coeffP : ∀ i : Fin 4,
      coeffP i =
        prep.P.coeff (Finsupp.single 0 (3 - i.val) + Finsupp.single 1 i.val) :=
    fun _ => rfl
  have hgℂ_coeff' : ∀ i : Fin 4, gℂ (coeffP i) = 0 := by
    intro i
    rw [← hcoeff_eq i]
    exact hgℂ_coeff i
  have hframe_germ' : ∀ i : Fin 4, c i = χA (coeffP i) := by
    intro i
    change frame.repr germ i = χA (coeffP i)
    rw [hframe_germ i, hcoeff_eq i]
  let eA : Module.Grassmannian.ChartAlgebra ℂ x_chart ≃ₐ[ℂ] A := AlgEquiv.refl
  have hfinish := fano_graph_section_finish (A := A)
    (eA := eA) (M := WA)
    (instAlgebraDloc := hDlocAlg) (instLocDloc := hDlocLoc)
    b F Fpoly hFpoly hn eC aC x_chart
    (fun i => rfl) wA LA hLA_eval_horiz hLA_eval_vert
    restrFA gℂ prep coeffP hbmA_coeffP
    ψ hψ_inl hψ_inr hgℂ_apply hgℂ_coeff' G x c r χA
    hframe_germ' Dloc y hy_asIdeal toDlocEquiv htoDloc_χ hχ_eval
  dsimp only at hfinish
  obtain ⟨haeval, hdual⟩ := hfinish
  refine ⟨e, a, frame, r, ?_, ?_⟩
  · exact haeval
  · intro w
    exact hdual w
end HodgeAtoms

