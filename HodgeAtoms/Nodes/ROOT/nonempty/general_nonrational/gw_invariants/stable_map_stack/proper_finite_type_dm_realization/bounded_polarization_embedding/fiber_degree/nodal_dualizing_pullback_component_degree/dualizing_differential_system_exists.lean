module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.smooth_chart_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.identity_dualizing_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_affine_open_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_identity_affine_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.section_eq_of_affine_open_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_chart_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.pole_of_global_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.AlgebraicGeometry.AffineScheme

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "Line[" A "]" =>
  localDeterminantLine (LCICurveChart.p A) (LCICurveChart.i A) (LCICurveChart.d A)
    (LCICurveChart.smooth A) (LCICurveChart.positive A) (LCICurveChart.regular A)
    (LCICurveChart.conormalRank A)

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- The relative dualizing line of a nodal curve over a field is the sheaf of differentials with
opposite simple poles at the two branches of each node. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.dualizing_differential_system_exists"]
theorem nonempty_dualizingDifferentialSystem {K : Type u} [Field K] {D : Scheme.{u}}
    (ρ : D ⟶ Spec (CommRingCat.of K)) [PrestableFamily ρ] :
    Nonempty (DualizingDifferentialSystem ρ
      (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ (Category.comp_id ρ)).1.obj) := by
  classical
  obtain ⟨σ, hσdata, hσall⟩ := smooth_chart_differential_identification ρ
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · exact fun {W} (e : W ⟶ D) [Etale e] he =>
      (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ (Category.comp_id ρ)).2.1
          (identityDualizingChart ρ e he) ≪≫ σ (identityDualizingChart ρ e he) he
  · intro W W' e _ he e' _ he' g h U V hV V' hV' hU s
    exact chart_identification_natural ρ σ
      (fun A B hA hB r _ hr => (hσall A B hA hB r hr).2)
      e he e' he' g h U V hV V' hV' hU s
  · intro A
    classical
    let ω : D.Modules := (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
      (Category.comp_id ρ)).1.obj
    obtain ⟨t, xc, v, hbasis, hxc, hv, hgen⟩ :=
      SplitNodeChart.exists_chartTrivialization_generator A
    let M : (Spec (CommRingCat.of A.chartRing)).Modules :=
      (Scheme.Modules.pullback A.toCurve).obj ω
    let gen : Γ(M, ⊤) := Scheme.Modules.trivializationGenerator M t
    let m : Γ(M, ⊤) := -gen
    refine ⟨m, ?_, ?_⟩
    · intro V x
      obtain ⟨c, hc, huniq⟩ := hbasis V x
      refine ⟨-c, ?_, ?_⟩
      · rw [hc]
        simp only [m, map_neg, smul_neg, neg_smul, neg_neg]
        rfl
      · intro c' hc'
        have hc'' : x = (-c') • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op gen := by
          rw [hc']
          simp only [m, map_neg, smul_neg, neg_smul]
          rfl
        have h := huniq (-c') hc''
        simpa using congrArg Neg.neg h
    · intro W e instE he g hg j x hx hunit U V hV V' hV' hU s c hs
      let B := identityDualizingChart ρ e he
      have : Etale g := by
        have hge : Etale (g ≫ A.toCurve) := hg ▸ instE
        exact Etale.of_comp g A.toCurve
      let Q : B.W.Modules := (schemeDifferentialPair (B.e ≫ ρ)).1
      let σB : Line[B] ≅ Q := σ B he
      let θ := (local_orientation_comparison_exists ρ A.lciChart B g hg).exists.choose
      let φA := (schemeNodalDualizingDescent (𝟙 (Spec (CommRingCat.of K))) ρ ρ
        (Category.comp_id ρ)).2.1 A.lciChart
      let n0 : Γ(Line[A.lciChart], ⊤) := φA.hom.app ⊤ gen
      let n : Γ(Line[A.lciChart], ⊤) := φA.hom.app ⊤ m
      let xW : Γ(W, ⊤) := g.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv
          (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X j))))
      have hxW : x = xW := hx
      have hunitW : IsUnit xW := by
        rw [← hxW]
        exact hunit
      have hmn : φA.inv.app ⊤ n = m := by
        exact congrArg (fun f => f.app ⊤ m) φA.hom_inv_id
      have hσB_data := hσdata B he
      obtain ⟨aB, bsB, hzeroB, wB, hSEB, haB, hrelB, hbB, hwB, hσBeq⟩ := hσB_data
      have hEv : xW • σB.hom.app ⊤ (θ.hom.app ⊤
          (g.pullbackSectionsLE (Line[A.lciChart]) ⊤ ⊤ le_top n0)) =
          (-((-1 : Γ(W, ⊤)) ^ (j : ℕ))) •
            (schemeDifferentialPair (B.e ≫ ρ)).2.d xW := by
        apply section_eq_of_affine_open_pullback Q
        intro Uo hnt
        have : Nontrivial Γ(W, Uo.1) := hnt
        let L : Type u := Γ(W, Uo.1)
        let jU : Spec (CommRingCat.of L) ⟶ W := Uo.2.fromSpec
        let _ : Algebra K L := (Spec.preimage (jU ≫ e ≫ ρ)).hom.toAlgebra
        let _ : Algebra A.chartRing L := (Spec.preimage (jU ≫ g)).hom.toAlgebra
        have hKmap : CommRingCat.ofHom (algebraMap K L) = Spec.preimage (jU ≫ e ≫ ρ) := by
          rw [RingHom.algebraMap_toAlgebra]
          exact CommRingCat.ofHom_hom _
        have hAlg : CommRingCat.ofHom (algebraMap A.chartRing L) = Spec.preimage (jU ≫ g) := by
          rw [RingHom.algebraMap_toAlgebra]
          exact CommRingCat.ofHom_hom _
        have hjU : jU ≫ e ≫ ρ = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
          rw [hKmap, Spec.map_preimage]
        have halgKA : algebraMap K A.chartRing =
            RingHom.comp A.restrict (RingHom.comp
              (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing)
              (algebraMap K (MvPolynomial (Fin 2) K))) := rfl
        have hKA : Spec.map (CommRingCat.ofHom (algebraMap K A.chartRing)) =
            A.lciChart.e ≫ ρ := by
          rw [halgKA]
          simp only [CommRingCat.ofHom_comp, Spec.map_comp]
          exact A.toCurve_comp.symm
        have h_ofHom : CommRingCat.ofHom (algebraMap K L) =
            CommRingCat.ofHom ((algebraMap A.chartRing L).comp
              (algebraMap K A.chartRing)) := by
          apply Spec.map_injective
          rw [hKmap, Spec.map_preimage]
          rw [CommRingCat.ofHom_comp, Spec.map_comp]
          rw [hAlg, Spec.map_preimage, hKA]
          calc jU ≫ e ≫ ρ
              = jU ≫ (g ≫ A.lciChart.e) ≫ ρ := by rw [hg]
            _ = (jU ≫ g) ≫ (A.lciChart.e ≫ ρ) := by simp only [Category.assoc]
        have hst : algebraMap K L = (algebraMap A.chartRing L).comp
            (algebraMap K A.chartRing) := by
          have h := congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of L => f.hom) h_ofHom
          simpa using h
        let _ : IsScalarTower K A.chartRing L := IsScalarTower.of_algebraMap_eq' hst
        have : IsOpenImmersion jU := inferInstance
        have : Etale jU :=
          ((isOpenImmersion_iff_etale_and_universallyInjective jU).mp inferInstance).1
        have hJg : Spec.map (CommRingCat.ofHom (algebraMap A.chartRing L)) = jU ≫ g := by
          rw [hAlg, Spec.map_preimage]
        have hEtSpec : Etale (Spec.map (CommRingCat.ofHom (algebraMap A.chartRing L))) := by
          rw [hJg]
          infer_instance
        have : Algebra.Etale A.chartRing L :=
          RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hEtSpec)
        let xcoordIdx : L := algebraMap A.chartRing L
          (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing (MvPolynomial.X j)))
        have hjxW : jU.appTop xW =
            (Scheme.ΓSpecIso (CommRingCat.of L)).inv xcoordIdx := by
          have hcompTop := congrArg (fun f => f ((Scheme.ΓSpecIso
            (CommRingCat.of A.chartRing)).inv
            (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing
              (MvPolynomial.X j))))) (Scheme.Hom.comp_appTop jU g)
          have hspec : jU ≫ g = Spec.map (CommRingCat.ofHom (algebraMap A.chartRing L)) := by
            rw [hAlg, Spec.map_preimage]
          have h1 : jU.appTop xW = (jU ≫ g).appTop ((Scheme.ΓSpecIso
              (CommRingCat.of A.chartRing)).inv
              (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing
                (MvPolynomial.X j)))) := hcompTop.symm
          rw [h1, hspec, Spec.map_appTop]
          simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
          have hcan : (Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).hom
              ((Scheme.ΓSpecIso (CommRingCat.of A.chartRing)).inv
                (A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing
                  (MvPolynomial.X j)))) =
              A.restrict (algebraMap (MvPolynomial (Fin 2) K) A.ambientRing
                (MvPolynomial.X j)) :=
            Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of A.chartRing)) _
          rw [hcan]
        have hunit_coord : IsUnit xcoordIdx := by
          have h1 : IsUnit (jU.appTop xW) := by
            simpa using hunitW.map jU.appTop.hom
          have h2 : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of L)).inv xcoordIdx) := by
            rwa [hjxW] at h1
          have h3 : IsUnit ((Scheme.ΓSpecIso (CommRingCat.of L)).hom
              ((Scheme.ΓSpecIso (CommRingCat.of L)).inv xcoordIdx)) := by
            simpa using h2.map (Scheme.ΓSpecIso (CommRingCat.of L)).hom.hom
          simpa only [Iso.inv_hom_id_apply] using h3
        obtain ⟨hCQ, hσval⟩ := sigma_identityChart_affine_value
          (K := K) (D := D) (ρ := ρ) e he (L := L) jU hjU
          aB bsB wB hwB σB hσBeq haB hbB
        have heval := dualizing_differential_system_affine_open_evaluation
          (K := K) (D := D) (ρ := ρ) A e he g hg t xc v hxc hv hgen
          (L := L) jU hjU hAlg j hunit_coord σB hCQ hσval
        simpa only [jU, θ, n0, xW] using heval
      have hn : n = -n0 := by
        simp only [n, n0, m]
        rw [map_neg]
      have hQ : xW • σB.hom.app ⊤ (θ.hom.app ⊤
          (g.pullbackSectionsLE (Line[A.lciChart]) ⊤ ⊤ le_top n)) =
          ((-1 : Γ(W, ⊤)) ^ (j : ℕ)) •
            (schemeDifferentialPair (B.e ≫ ρ)).2.d xW := by
        have hgn : g.pullbackSectionsLE (Line[A.lciChart]) ⊤ ⊤ le_top n =
            -g.pullbackSectionsLE (Line[A.lciChart]) ⊤ ⊤ le_top n0 := by
          rw [hn]
          exact map_neg _ _
        rw [hgn]
        simp only [map_neg, smul_neg]
        rw [hEv, neg_smul]
        exact neg_neg _
      have hs' : A.lciChart.e.pullbackSectionsLE ω U V hV s =
          c • ((Scheme.Modules.pullback A.lciChart.e).obj ω).presheaf.map
            (homOfLE (le_top : V ≤ ⊤)).op (φA.inv.app ⊤ n) := by
        rw [hmn]
        exact hs
      have hfin := pole_of_pole_on_global_section ρ A.lciChart B g hg σB n xW
        ((-1 : Γ(W, ⊤)) ^ (j : ℕ)) hQ U V hV V' hV' hU s c hs'
      rw [← hxW] at hfin
      simpa [map_pow, map_neg, map_one] using hfin

end HodgeAtoms
