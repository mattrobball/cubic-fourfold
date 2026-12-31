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

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory TensorProduct

namespace HodgeAtoms

local notation "BinaryPolynomial" => MvPolynomial (Fin 2) ℂ

/-- On a closed point of the Grassmannian, choose compatible residue field, chart coordinates,
the chart evaluation algebra map, the linear chart map, and the prime of the closed point. -/
@[blueprint "fano_graph_chart_point_data"]
theorem fano_graph_chart_point_data
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (b : Module.Basis (Fin 6) ℂ V)
    (x : Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2))
    (hx : IsClosed ({x} : Set (Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)))) :
    let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
    ∃ (r : IsLocalRing.ResidueField (G.presheaf.stalk x) ≃+* ℂ)
      (hr : ∀ c : ℂ, r (IsLocalRing.residue (G.presheaf.stalk x)
        (algebraMap ℂ (G.presheaf.stalk x) c)) = c)
      (eC : Fin 2 ⊕ Fin (Module.finrank ℂ V - 2) ≃ Fin 6)
      (aC : Fin (Module.finrank ℂ V - 2) → Fin 2 → ℂ)
      (hn : Module.finrank ℂ V - 2 = 4)
      (gℂ : Module.Grassmannian.ChartAlgebra ℂ (fun i => b (eC (Sum.inr i))) →ₐ[ℂ] ℂ)
      (ψ : V →ₗ[ℂ] (Fin (Module.finrank ℂ V - 2) → ℂ))
      (hψ_inl : ∀ j : Fin 2,
        ψ (b (eC (Sum.inl j))) = fun i => -(aC i j))
      (hψ_inr : ∀ i : Fin (Module.finrank ℂ V - 2),
        ψ (b (eC (Sum.inr i))) = Pi.single i 1)
      (hgℂ_apply : ∀ (m : V) (i : Fin (Module.finrank ℂ V - 2)),
        gℂ (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ (fun i => b (eC (Sum.inr i))) m i) = ψ m i)
      (y : Spec (CommRingCat.of (Module.Grassmannian.ChartAlgebra ℂ (fun i => b (eC (Sum.inr i)))))),
      Module.Grassmannian.chartι ℂ (fun i => b (eC (Sum.inr i))) y = x ∧
      y.asIdeal = RingHom.ker (gℂ : Module.Grassmannian.ChartAlgebra ℂ (fun i => b (eC (Sum.inr i))) →+* ℂ) := by
  classical
  let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
  let structureMap := Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2)
  have hxG : IsClosed ({x} : Set G) := hx
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
  haveI : Module.Free ℂ V := Module.Free.of_basis b
  haveI : Module.Projective ℂ V := Module.Projective.of_free
  -- residue field identification compatible with the base field
  haveI : AlgebraicGeometry.LocallyOfFiniteType (G ↘ Spec (CommRingCat.of ℂ)) := by
    change AlgebraicGeometry.LocallyOfFiniteType
      (Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2))
    exact Module.Grassmannian.locallyOfFiniteType_toSpec
  obtain ⟨r, hr⟩ := closed_point_residue_field_equiv_base_compat
    (X := G) (K := ℂ) hxG
  -- the C-point of G attached to x and r
  let φx : G.presheaf.stalk x →+* ℂ :=
    r.toRingHom.comp (IsLocalRing.residue (G.presheaf.stalk x))
  let xℂ : Spec (CommRingCat.of ℂ) ⟶ G :=
    Spec.map (CommRingCat.ofHom φx) ≫ G.fromSpecStalk x
  have hxℂover : xℂ ≫ structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := by
    have hbase : ∀ c : ℂ,
        φx (algebraMap ℂ (G.presheaf.stalk x) c) = c := by
      intro c
      change r (IsLocalRing.residue (G.presheaf.stalk x)
        (algebraMap ℂ (G.presheaf.stalk x) c)) = c
      exact hr c
    have hcomp : φx.comp (algebraMap ℂ (G.presheaf.stalk x)) = RingHom.id ℂ := by
      ext c
      exact hbase c
    calc
      xℂ ≫ structureMap
          = Spec.map (CommRingCat.ofHom φx) ≫
              (G.fromSpecStalk x ≫ structureMap) := by
              simp [xℂ, Category.assoc]
      _ = Spec.map (CommRingCat.ofHom φx) ≫
            Spec.map (CommRingCat.ofHom (algebraMap ℂ (G.presheaf.stalk x))) := by
              exact congrArg (Spec.map (CommRingCat.ofHom φx) ≫ ·)
                (AlgebraicGeometry.Scheme.fromSpecStalk_comp_over ℂ G x)
      _ = Spec.map (CommRingCat.ofHom (φx.comp (algebraMap ℂ (G.presheaf.stalk x)))) := by
              rw [← Spec.map_comp]
              rfl
      _ = Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by rw [hcomp]
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) := rfl
  let N0 : Module.Grassmannian ℂ (ℂ ⊗[ℂ] V) (Module.finrank ℂ V - 2) :=
    (Module.Grassmannian.schemeHomEquiv ℂ V (Module.finrank ℂ V - 2) ℂ).symm
      ⟨xℂ, hxℂover⟩
  have hN0_to : Module.Grassmannian.toSchemeHom N0 = xℂ :=
    Module.Grassmannian.toSchemeHom_schemeHomEquiv_symm_apply
      (R := ℂ) (M := V) (k := Module.finrank ℂ V - 2) (A := ℂ) ⟨xℂ, hxℂover⟩
  have hfinN0 : Module.finrank ℂ N0.toSubmodule = 2 := by
    rw [Module.Grassmannian.finrank_toSubmodule N0, Module.finrank_tensorProduct, hV]
    norm_num
  let bW0 : Module.Basis (Fin 2) ℂ N0.toSubmodule :=
    Module.finBasisOfFinrankEq ℂ N0.toSubmodule hfinN0
  let eLin : N0.toSubmodule →ₗ[ℂ] (Fin 6 → ℂ) :=
    b.equivFun.toLinearMap.comp
      ((TensorProduct.lid ℂ V).toLinearMap.comp N0.toSubmodule.subtype)
  have heLin_inj : Function.Injective eLin := by
    intro z w h
    apply Subtype.ext
    apply (TensorProduct.lid ℂ V).injective
    apply b.equivFun.injective
    exact h
  let uVec : Fin 2 → (Fin 6 → ℂ) := fun j => eLin (bW0 j)
  have hli : LinearIndependent ℂ ![uVec 0, uVec 1] := by
    have hb_ind : LinearIndependent ℂ (eLin ∘ (bW0 : Fin 2 → N0.toSubmodule)) :=
      bW0.linearIndependent.map' eLin (LinearMap.ker_eq_bot.mpr heLin_inj)
    have hfun : (eLin ∘ (bW0 : Fin 2 → N0.toSubmodule)) = ![uVec 0, uVec 1] := by
      funext j
      fin_cases j <;> rfl
    rwa [hfun] at hb_ind
  obtain ⟨eK, aK, hspan⟩ := graph_coordinates hli
  have hrange : LinearMap.range eLin = graphPlane eK aK := by
    have hmap : LinearMap.range eLin =
        Submodule.span ℂ (Set.range (eLin ∘ (bW0 : Fin 2 → N0.toSubmodule))) := by
      calc
        LinearMap.range eLin = Submodule.map eLin ⊤ := LinearMap.range_eq_map eLin
        _ = Submodule.map eLin
              (Submodule.span ℂ (Set.range (bW0 : Fin 2 → N0.toSubmodule))) := by
              rw [bW0.span_eq]
        _ = Submodule.span ℂ
              (eLin '' Set.range (bW0 : Fin 2 → N0.toSubmodule)) := by
              rw [Submodule.map_span]
        _ = Submodule.span ℂ
              (Set.range (eLin ∘ (bW0 : Fin 2 → N0.toSubmodule))) := by
              rw [Set.range_comp]
    have hfun : (eLin ∘ (bW0 : Fin 2 → N0.toSubmodule)) = ![uVec 0, uVec 1] := by
      funext j
      fin_cases j <;> rfl
    rw [hmap, hfun, hspan]
  have hmem_N0_of_coord : ∀ z : ℂ ⊗[ℂ] V,
      b.equivFun (TensorProduct.lid ℂ V z) ∈ graphPlane eK aK →
      z ∈ N0.toSubmodule := by
    intro z hz
    rw [← hrange] at hz
    obtain ⟨n, hn⟩ := hz
    have hz_eq : (n : ℂ ⊗[ℂ] V) = z := by
      apply (TensorProduct.lid ℂ V).injective
      apply b.equivFun.injective
      exact hn
    rw [← hz_eq]
    exact n.2
  have hn : Module.finrank ℂ V - 2 = 4 := by omega
  let eC : Fin 2 ⊕ Fin (Module.finrank ℂ V - 2) ≃ Fin 6 :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) (finCongr hn)).trans eK
  let aC : Fin (Module.finrank ℂ V - 2) → Fin 2 → ℂ := fun i => aK (finCongr hn i)
  let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 :=
    (Equiv.sumCongr (Equiv.refl (Fin 2)) (finCongr hn.symm)).trans eC
  let a : Fin 4 → Fin 2 → ℂ := fun i => aC (finCongr hn.symm i)
  let x_chart : Fin (Module.finrank ℂ V - 2) → V := fun i => b (eC (Sum.inr i))
  let A := Module.Grassmannian.ChartAlgebra ℂ x_chart
  let ψ : V →ₗ[ℂ] (Fin (Module.finrank ℂ V - 2) → ℂ) :=
    b.constr ℂ (fun l =>
      Sum.elim (fun j => fun i => -(aC i j)) (fun i => Pi.single i 1) (eC.symm l))
  have hψ_inr : ∀ i : Fin (Module.finrank ℂ V - 2),
      ψ (b (eC (Sum.inr i))) = Pi.single i 1 := by
    intro i
    simp [ψ, Module.Basis.constr_basis]
  have hψ_inl : ∀ j : Fin 2,
      ψ (b (eC (Sum.inl j))) = fun i => -(aC i j) := by
    intro j
    simp [ψ, Module.Basis.constr_basis]
  have hψ_self : ∀ i : Fin (Module.finrank ℂ V - 2),
      ψ (x_chart i) = Pi.single i 1 := hψ_inr
  let gℂ : A →ₐ[ℂ] ℂ :=
    (Module.Grassmannian.ChartAlgebra.homEquiv ℂ x_chart).symm
      ⟨ψ, hψ_self⟩
  have hgℂ_apply : ∀ (m : V) (i : Fin (Module.finrank ℂ V - 2)),
      gℂ (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart m i) = ψ m i := by
    intro m i
    have h1 := Module.Grassmannian.ChartAlgebra.homEquiv_apply_apply
      (R := ℂ) (x := x_chart) (A := ℂ) gℂ m i
    have h2 := (Module.Grassmannian.ChartAlgebra.homEquiv ℂ x_chart).apply_symm_apply
      ⟨ψ, hψ_self⟩
    rw [← h1]
    change (Module.Grassmannian.ChartAlgebra.homEquiv ℂ x_chart gℂ).val m i = ψ m i
    rw [h2]
  have hgℂ_inr : ∀ (i i' : Fin (Module.finrank ℂ V - 2)),
      gℂ (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart
        (b (eC (Sum.inr i))) i') = if i = i' then 1 else 0 := by
    intro i i'
    rw [hgℂ_apply, hψ_inr]
    by_cases h : i = i'
    · subst h; simp
    · simp [h, Ne.symm h]
  have hgℂ_inl : ∀ (j : Fin 2) (i : Fin (Module.finrank ℂ V - 2)),
      gℂ (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ x_chart
        (b (eC (Sum.inl j))) i) = -(aC i j) := by
    intro j i
    rw [hgℂ_apply, hψ_inl]
  let Nℂ : Module.Grassmannian ℂ (ℂ ⊗[ℂ] V) (Module.finrank ℂ V - 2) :=
    (Module.Grassmannian.chartHomEquiv ℂ x_chart ℂ gℂ).val
  obtain ⟨wℂ, hwℂ_repr, -, -⟩ :=
    chart_vertical_submodule_basis (b := b) (e := eC) (g := gℂ)
  have hwℂ_mem_N0 : ∀ j : Fin 2, (wℂ j : ℂ ⊗[ℂ] V) ∈ N0.toSubmodule := by
    intro j
    apply hmem_N0_of_coord
    have hrepr := hwℂ_repr j
    -- coordinates of wℂ j under b and lid
    have hcoord : b.equivFun (TensorProduct.lid ℂ V (wℂ j : ℂ ⊗[ℂ] V)) =
        (fun l : Fin 6 =>
          (if eC (Sum.inl j) = l then (1 : ℂ) else 0) +
            ∑ i : Fin (Module.finrank ℂ V - 2),
              aC i j * (if eC (Sum.inr i) = l then (1 : ℂ) else 0)) := by
      have hcongr := congrArg (fun z : ℂ ⊗[ℂ] V =>
        b.equivFun (TensorProduct.lid ℂ V z)) hrepr
      -- Simplify the right side
      rw [show b.equivFun (TensorProduct.lid ℂ V ((wℂ j : Nℂ.toSubmodule) : ℂ ⊗[ℂ] V)) =
        b.equivFun (TensorProduct.lid ℂ V (wℂ j : ℂ ⊗[ℂ] V)) from rfl] at hcongr
      rw [hcongr]
      funext l
      simp only [map_add, map_sum, map_smul, TensorProduct.lid_tmul, one_smul,
        b.equivFun_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply congrArg₂ (· + ·) (by simp)
      apply Finset.sum_congr rfl
      intro i _
      rw [hgℂ_inl j i]
      simp [aC]
    rw [hcoord]
    -- verify graph defect zero
    funext k
    rw [graphDefect_apply, Pi.zero_apply]
    -- express eK via eC
    have heK_inr : eK (Sum.inr k) = eC (Sum.inr ((finCongr hn).symm k)) := by
      simp [eC]
    have heK_inl : ∀ m : Fin 2, eK (Sum.inl m) = eC (Sum.inl m) := by
      intro m; simp [eC]
    -- simplify coordinate at eK inr k
    have hvert :
        (if eC (Sum.inl j) = eK (Sum.inr k) then (1 : ℂ) else 0) +
          ∑ i : Fin (Module.finrank ℂ V - 2),
            aC i j * (if eC (Sum.inr i) = eK (Sum.inr k) then (1 : ℂ) else 0) =
          aK k j := by
      rw [heK_inr]
      have hne_inl : ∀ i : Fin (Module.finrank ℂ V - 2),
          eC (Sum.inl j) ≠ eC (Sum.inr i) := by
        intro i h
        exact Sum.inl_ne_inr (eC.injective h)
      have hne_inl' : eC (Sum.inl j) ≠ eC (Sum.inr ((finCongr hn).symm k)) :=
        hne_inl _
      simp only [hne_inl', if_false, zero_add, eC.injective.eq_iff, Sum.inr.injEq]
      rw [show (∑ i : Fin (Module.finrank ℂ V - 2),
            aC i j * (if i = (finCongr hn).symm k then (1 : ℂ) else 0)) =
          ∑ i : Fin (Module.finrank ℂ V - 2),
            if i = (finCongr hn).symm k then aC i j else 0 by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp]
      rw [Finset.sum_ite_eq']
      simp [aC]
    have hhoriz : ∀ m : Fin 2,
        (if eC (Sum.inl j) = eK (Sum.inl m) then (1 : ℂ) else 0) +
          ∑ i : Fin (Module.finrank ℂ V - 2),
            aC i j * (if eC (Sum.inr i) = eK (Sum.inl m) then (1 : ℂ) else 0) =
          (if j = m then 1 else 0) := by
      intro m
      rw [heK_inl m]
      have hne : ∀ i : Fin (Module.finrank ℂ V - 2), eC (Sum.inr i) ≠ eC (Sum.inl m) := by
        intro i h; exact Sum.inr_ne_inl (eC.injective h)
      simp only [hne, if_false, Finset.sum_const_zero, add_zero]
      simp [eC.injective.eq_iff, Sum.inl.injEq]
    simp only [Fin.sum_univ_two]
    rw [hvert, hhoriz 0, hhoriz 1]
    fin_cases j <;> simp
  have hle : Nℂ.toSubmodule ≤ N0.toSubmodule := by
    intro z hz
    let z' : Nℂ.toSubmodule := ⟨z, hz⟩
    have hzrep : z = ∑ j : Fin 2, (wℂ.repr z' j) • (wℂ j : ℂ ⊗[ℂ] V) := by
      have hval := congrArg (fun x : Nℂ.toSubmodule => (x : ℂ ⊗[ℂ] V))
        (wℂ.sum_repr z')
      rw [Submodule.coe_sum] at hval
      simp only [Submodule.coe_smul] at hval
      exact hval.symm
    rw [hzrep]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (hwℂ_mem_N0 j)
  have hfinNℂ : Module.finrank ℂ Nℂ.toSubmodule = 2 := by
    rw [Module.Grassmannian.finrank_toSubmodule Nℂ, Module.finrank_tensorProduct, hV]
    norm_num
  have hNsub : Nℂ.toSubmodule = N0.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hfinNℂ, hfinN0])
  have hNℂ_eq_N0 : Nℂ = N0 := Module.Grassmannian.ext hNsub
  have htoNℂ : Module.Grassmannian.toSchemeHom Nℂ = xℂ := by
    rw [hNℂ_eq_N0]
    exact hN0_to
  have hxℂ_chart : xℂ = Spec.map (CommRingCat.ofHom (gℂ : A →+* ℂ)) ≫
      Module.Grassmannian.chartι ℂ x_chart := by
    rw [← htoNℂ]
    exact Module.Grassmannian.toSchemeHom_chartHomEquiv (R := ℂ) (x := x_chart)
      (A := ℂ) gℂ
  let pℂ : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint (CommRingCat.of ℂ)
  have hpℂ : pℂ.asIdeal = ⊥ := by
    change IsLocalRing.maximalIdeal ℂ = ⊥
    exact IsLocalRing.maximalIdeal_eq_bot
  have hkerφx : PrimeSpectrum.comap φx pℂ =
      IsLocalRing.closedPoint (G.presheaf.stalk x) := by
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal]
    change Ideal.comap φx pℂ.asIdeal =
      IsLocalRing.maximalIdeal (G.presheaf.stalk x)
    rw [hpℂ, ← RingHom.ker_eq_comap_bot]
    ext a
    constructor
    · intro ha
      rw [RingHom.mem_ker] at ha
      change r (IsLocalRing.residue (G.presheaf.stalk x) a) = 0 at ha
      have hres : IsLocalRing.residue (G.presheaf.stalk x) a = 0 := by
        apply r.injective
        simpa using ha
      exact (IsLocalRing.residue_eq_zero_iff a).mp hres
    · intro ha
      rw [RingHom.mem_ker]
      change r (IsLocalRing.residue (G.presheaf.stalk x) a) = 0
      rw [(IsLocalRing.residue_eq_zero_iff a).mpr ha, map_zero]
  have hxℂ_point : xℂ pℂ = x := by
    have h1 : xℂ pℂ = G.fromSpecStalk x (Spec.map (CommRingCat.ofHom φx) pℂ) := rfl
    rw [h1]
    have h2 : Spec.map (CommRingCat.ofHom φx) pℂ =
        PrimeSpectrum.comap φx pℂ := Spec.map_apply (CommRingCat.ofHom φx) pℂ
    rw [h2, hkerφx]
    exact AlgebraicGeometry.Scheme.fromSpecStalk_closedPoint
  let y : Spec (CommRingCat.of A) := PrimeSpectrum.comap (gℂ : A →+* ℂ) pℂ
  have hy_map : Spec.map (CommRingCat.ofHom (gℂ : A →+* ℂ)) pℂ = y :=
    Spec.map_apply (CommRingCat.ofHom (gℂ : A →+* ℂ)) pℂ
  have hx_y : Module.Grassmannian.chartι ℂ x_chart y = x := by
    calc
      Module.Grassmannian.chartι ℂ x_chart y
          = Module.Grassmannian.chartι ℂ x_chart
              (Spec.map (CommRingCat.ofHom (gℂ : A →+* ℂ)) pℂ) := by rw [hy_map]
      _ = xℂ pℂ := by
            rw [hxℂ_chart, Scheme.Hom.comp_apply]
      _ = x := hxℂ_point
  have hy_asIdeal : y.asIdeal = RingHom.ker (gℂ : A →+* ℂ) := by
    change (PrimeSpectrum.comap (gℂ : A →+* ℂ) pℂ).asIdeal = _
    rw [PrimeSpectrum.comap_asIdeal, hpℂ, RingHom.ker_eq_comap_bot]
  have hx_chart : ∀ i : Fin (Module.finrank ℂ V - 2),
      x_chart i = b (eC (Sum.inr i)) := fun _ => rfl
  refine ⟨r, hr, eC, aC, hn, gℂ, ψ, hψ_inl, hψ_inr,
    hgℂ_apply, y, hx_y, hy_asIdeal⟩
end HodgeAtoms
