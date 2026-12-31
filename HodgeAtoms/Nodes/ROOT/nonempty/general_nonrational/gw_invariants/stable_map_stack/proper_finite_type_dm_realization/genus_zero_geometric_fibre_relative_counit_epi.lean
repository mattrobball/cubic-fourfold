module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_nonneg_globally_generated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
import StacksFrontier.AlgebraicGeometry.Spaces.VanishingAboveTheDimension
import StacksFrontier.AlgebraicGeometry.FlatBaseChange.Pushforward
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.BaseIsoTransport
import StacksFrontier.AlgebraicGeometry.Modules.PullbackCanonical
import StacksFrontier.AlgebraicGeometry.Descent.FlatBaseChangeComparison

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Pullback of the relative evaluation along a geometric fibre is an epimorphism when every
geometric fibre line bundle has nonnegative component degrees on a genus-zero prestable
family. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_geometric_fibre_relative_counit_epi"]
theorem genusZero_geometricFibre_relativeCounit_epi
    {X S : Scheme.{u}} (π : X ⟶ S) [PrestableFamily π] (hgenus : Stack.GenusZero π)
    (L : InvertibleSheaf X) (e : ℕ)
    (hfib : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      let Ls := (InvertibleSheaf.pullback (pullback.fst π s)).obj L
      InvertibleSheaf.eulerDegree K Ls = (e : ℤ) ∧
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := Scheme.fromSpecResidueField (pullback π s) hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj Ls))
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S) :
    Epi ((Scheme.Modules.pullback (pullback.fst π s)).map
      ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj)) := by
  letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
  haveI : PrestableFamily (pullback.snd π s) := inferInstance
  haveI : PrestableFamily ((pullback π s) ↘ Spec (.of K)) :=
    inferInstanceAs (PrestableFamily (pullback.snd π s))
  have hgenK : Stack.GenusZero (pullback.snd π s) :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π s) hgenus
  let Ls : InvertibleSheaf (pullback π s) :=
    (InvertibleSheaf.pullback (pullback.fst π s)).obj L
  have hnonneg : ∀ (v : Set ↥(pullback π s))
      (hv : v ∈ irreducibleComponents ↥(pullback π s)),
      let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
      0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj Ls) :=
    fun v hv ↦ (hfib K s).2 v hv
  have hFibre :
      Epi ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd π s)).counit.app
        Ls.obj) :=
    genusZero_nonneg_globallyGenerated hgenK Ls hnonneg
  -- The base-change morphism for `π` along `s` is an isomorphism: `L` is acyclic on every
  -- residue-field fibre (tree cohomology over the algebraic closure, dimension for `i ≥ 2`),
  -- so `acyclicPushforwardBaseChange` applies.
  have hE : Scheme.Modules.isFiniteLocallyFree X L.obj := by
    have h := ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property
    simpa using h
  have hRes : ∀ (pt : S) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (π.fiberι pt)).obj L.obj) i) := by
    intro pt i hi
    rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | hi2
    · letI : (π.fiber pt).Over (Spec (.of ↥(S.residueField pt))) :=
        ⟨π.fiberToSpecResidueField pt⟩
      haveI : CompactSpace (π.fiber pt) :=
        QuasiCompact.compactSpace_of_compactSpace (π.fiberToSpecResidueField pt)
      haveI : QuasiSeparatedSpace (π.fiber pt) :=
        quasiSeparatedSpace_of_quasiSeparated (π.fiberToSpecResidueField pt)
      let Kbar : Type u := AlgebraicClosure ↥(S.residueField pt)
      let tK : Spec (.of Kbar) ⟶ Spec (.of ↥(S.residueField pt)) :=
        Spec.map (CommRingCat.ofHom (algebraMap ↥(S.residueField pt) Kbar))
      let ptK : Spec (.of Kbar) ⟶ S := tK ≫ S.fromSpecResidueField pt
      letI : (pullback π ptK).Over (Spec (.of Kbar)) := ⟨pullback.snd π ptK⟩
      haveI : PrestableFamily (pullback.snd π ptK) := inferInstance
      have hgenKbar : Stack.GenusZero (pullback.snd π ptK) :=
        Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π ptK) hgenus
      let LK : InvertibleSheaf (pullback π ptK) :=
        (InvertibleSheaf.pullback (pullback.fst π ptK)).obj L
      have hnonnegK : ∀ (v : Set ↥(pullback π ptK))
          (hv : v ∈ irreducibleComponents ↥(pullback π ptK)),
          let g := (pullback π ptK).fromSpecResidueField hv.1.genericPoint
          let ν := g.fromNormalization
          letI : g.normalization.Over (Spec (.of Kbar)) := ⟨ν ≫ (pullback.snd π ptK)⟩
          0 ≤ InvertibleSheaf.eulerDegree Kbar ((InvertibleSheaf.pullback ν).obj LK) :=
        fun v hv ↦ (hfib Kbar ptK).2 v hv
      haveI : PrestableFamily ((pullback π ptK) ↘ Spec (.of Kbar)) :=
        inferInstanceAs (PrestableFamily (pullback.snd π ptK))
      have htree := genusZeroCurve_cohomology_of_componentDegree_nonneg hgenKbar LK hnonnegK
      let g : pullback π ptK ⟶ π.fiber pt :=
        pullback.lift (pullback.fst π ptK) (pullback.snd π ptK ≫ tK) (by
          rw [pullback.condition, Category.assoc])
      have hg1 : g ≫ pullback.fst π (S.fromSpecResidueField pt) = pullback.fst π ptK :=
        pullback.lift_fst _ _ _
      have hg2 : g ≫ pullback.snd π (S.fromSpecResidueField pt) = pullback.snd π ptK ≫ tK :=
        pullback.lift_snd _ _ _
      have Hsq : IsPullback g (pullback.snd π ptK) (π.fiberToSpecResidueField pt) tK := by
        have h₂ : IsPullback (pullback.fst π (S.fromSpecResidueField pt))
            (pullback.snd π (S.fromSpecResidueField pt)) π (S.fromSpecResidueField pt) :=
          IsPullback.of_hasPullback π _
        have houter : IsPullback (g ≫ pullback.fst π (S.fromSpecResidueField pt))
            (pullback.snd π ptK) π (tK ≫ S.fromSpecResidueField pt) := by
          rw [hg1]
          exact IsPullback.of_hasPullback π ptK
        exact (IsPullback.paste_horiz_iff h₂ hg2).mp houter
      let M : (π.fiber pt).Modules := (Scheme.Modules.pullback (π.fiberι pt)).obj L.obj
      haveI : M.IsQuasicoherent := inferInstanceAs
        ((Scheme.Modules.pullback (π.fiberι pt)).obj L.obj).IsQuasicoherent
      let eM : (Scheme.Modules.pullback g).obj M ≅ LK.obj :=
        (Scheme.Modules.pullbackComp g (π.fiberι pt)).app L.obj ≪≫
          eqToIso (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj L.obj) hg1) ≪≫
          eqToIso (InvertibleSheaf.pullback_obj_obj (pullback.fst π ptK) L).symm
      have hsub1 : Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback g).obj M) 1) :=
        (Scheme.Modules.subsingleton_cohomology_congr eM 1).mpr htree.1
      exact (subsingleton_cohomology_pullback_iff_of_isPullback
        (R := ↥(S.residueField pt)) (R' := Kbar) Hsq M 1).mp hsub1
    · haveI : CompactSpace (π.fiber pt) :=
        QuasiCompact.compactSpace_of_compactSpace (π.fiberToSpecResidueField pt)
      haveI : QuasiSeparatedSpace (π.fiber pt) :=
        quasiSeparatedSpace_of_quasiSeparated (π.fiberToSpecResidueField pt)
      have hdim : topologicalKrullDim (π.fiber pt) ≤ (1 : WithBot ℕ∞) :=
        RelativeDimensionLE.topologicalKrullDim_fiber_le pt
      have h1 := Stacks.AlgebraicGeometry.subsingleton_zariskiCohomology_of_topologicalKrullDim_le
        (π.fiber pt)
        ((_root_.SheafOfModules.toSheaf (π.fiber pt).ringCatSheaf).obj
          ((Scheme.Modules.pullback (π.fiberι pt)).obj L.obj)) 1 i hdim hi2
      exact (Scheme.Modules.cohomologyOnTopIso _ i).addCommGroupIsoToAddEquiv.toEquiv
        |>.subsingleton_congr.mp h1
  obtain ⟨-, -, hbcA⟩ := acyclicPushforwardBaseChange π L.obj hE hRes
  -- Transport the acyclic base-change isomorphism to the square on `pullback π s`,
  -- along `pullbackSymmetry` (same transport as in the parent node).
  have hβiso : IsIso ((Scheme.Modules.pushforwardBaseChange
      (CommSq.mk (pullback.condition (f := π) (g := s)))).app L.obj) := by
    let e := pullbackSymmetry π s
    let w₁ : CommSq (pullback.snd s π) (pullback.fst s π) π s :=
      CommSq.mk (pullback.condition (f := s) (g := π)).symm
    haveI hA : IsIso ((Scheme.Modules.pushforwardBaseChange w₁).app L.obj) := (hbcA s).1
    let w₂ : CommSq e.hom (pullback.snd π s) (pullback.fst s π) (𝟙 (Spec (.of K))) :=
      CommSq.mk (by rw [pullbackSymmetry_hom_comp_fst, Category.comp_id])
    have hbc2eq : (Scheme.Modules.pushforwardBaseChange w₂).app
          ((Scheme.Modules.pullback (pullback.snd s π)).obj L.obj)
        = Stacks.AlgebraicGeometry.FlatBaseChange.pushforwardBaseChange w₂.w
          ((Scheme.Modules.pullback (pullback.snd s π)).obj L.obj) := by
      apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 (Spec (.of K)))).homEquiv _ _).injective
      rw [Adjunction.homEquiv_apply,
        Scheme.Modules.unit_comp_pushforward_map_pushforwardBaseChange_app]
      simp only [Functor.comp_obj,
        Stacks.AlgebraicGeometry.FlatBaseChange.homEquiv_pushforwardBaseChange,
        Stacks.AlgebraicGeometry.FlatBaseChange.pushforwardBaseChangeUnit, NatTrans.comp_app,
        Category.assoc]
    haveI hbc2 : IsIso ((Scheme.Modules.pushforwardBaseChange w₂).app
        ((Scheme.Modules.pullback (pullback.snd s π)).obj L.obj)) := by
      rw [hbc2eq]
      exact Stacks.Algebraization.isIso_pushforwardBaseChange_of_isIso w₂.w _
    let wc := w₂.horiz_comp w₁
    haveI hbcwc : IsIso ((Scheme.Modules.pushforwardBaseChange wc).app L.obj) := by
      show IsIso ((Scheme.Modules.pushforwardBaseChange (w₂.horiz_comp w₁)).app L.obj)
      rw [Scheme.Modules.pushforwardBaseChange_horiz_comp w₁ w₂ L.obj]
      infer_instance
    have hcongr := Scheme.Modules.pushforwardBaseChange_congr
      (CommSq.mk (pullback.condition (f := π) (g := s)) : CommSq (pullback.fst π s)
        (pullback.snd π s) π s)
      wc (Category.id_comp s).symm (pullbackSymmetry_hom_comp_snd π s).symm L.obj
    haveI : IsIso ((Scheme.Modules.pushforward (pullback.snd π s)).map
        ((Scheme.Modules.pullbackCongr (pullbackSymmetry_hom_comp_snd π s).symm).hom.app
          L.obj)) := inferInstance
    have hc : (Scheme.Modules.pushforwardBaseChange
          (CommSq.mk (pullback.condition (f := π) (g := s)))).app L.obj =
        (Scheme.Modules.pullbackCongr (Category.id_comp s).symm).hom.app _ ≫
          (Scheme.Modules.pushforwardBaseChange wc).app L.obj ≫
          inv ((Scheme.Modules.pushforward (pullback.snd π s)).map
            ((Scheme.Modules.pullbackCongr (pullbackSymmetry_hom_comp_snd π s).symm).hom.app
              L.obj)) := by
      rw [← Category.assoc, hcongr, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [hc]
    infer_instance
  -- The mate identification: the pullback of the relative counit along the fibre square is
  -- the fibre counit precomposed with the pullback of the base-change morphism.
  set α : (Scheme.Modules.pullback s ⋙ Scheme.Modules.pullback (pullback.snd π s)) ⟶
      (Scheme.Modules.pullback π ⋙ Scheme.Modules.pullback (pullback.fst π s)) :=
    (Scheme.Modules.pullbackComp (pullback.snd π s) s).hom ≫
      (Scheme.Modules.pullbackCongr (pullback.condition (f := π) (g := s)).symm).hom ≫
      (Scheme.Modules.pullbackComp (pullback.fst π s) π).inv with hα
  set β := (Scheme.Modules.pushforwardBaseChange
    (CommSq.mk (pullback.condition (f := π) (g := s)))).app L.obj with hβ
  haveI : IsIso β := hβiso
  have hconj : conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction π).comp
          (Scheme.Modules.pullbackPushforwardAdjunction (pullback.fst π s)))
        ((Scheme.Modules.pullbackPushforwardAdjunction s).comp
          (Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd π s))) α =
      (Scheme.Modules.pushforwardComp (pullback.fst π s) π).hom ≫
        (Scheme.Modules.pushforwardCongr (pullback.condition (f := π) (g := s))).hom ≫
        (Scheme.Modules.pushforwardComp (pullback.snd π s) s).inv := by
    have ha := Stacks.AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_hom
      (pullback.snd π s) s
    have hb := Stacks.Modules.conjugateEquiv_pullbackCongr_hom
      (pullback.condition (f := π) (g := s))
    have hc := AlgebraicGeometry.Scheme.Modules.conjugateEquiv_pullbackComp_inv
      (pullback.fst π s) π
    rw [hα, ← conjugateEquiv_comp, ← conjugateEquiv_comp, hc, hb, ha, Category.assoc]
  have hβapp : (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction π)
        (Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd π s)) α).app L.obj = β := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction s).homEquiv _ _).injective
    rw [Adjunction.homEquiv_apply, Adjunction.homEquiv_apply]
    have hunit := unit_mateEquiv
      (Scheme.Modules.pullbackPushforwardAdjunction (pullback.fst π s))
      (Scheme.Modules.pullbackPushforwardAdjunction s)
      (mateEquiv (Scheme.Modules.pullbackPushforwardAdjunction π)
        (Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd π s)) α) L.obj
    have hA := Scheme.Modules.unit_comp_pushforward_map_pushforwardBaseChange_app
      (CommSq.mk (pullback.condition (f := π) (g := s))) L.obj
    have hiter := iterated_mateEquiv_conjugateEquiv
      (Scheme.Modules.pullbackPushforwardAdjunction π)
      (Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd π s))
      (Scheme.Modules.pullbackPushforwardAdjunction s)
      (Scheme.Modules.pullbackPushforwardAdjunction (pullback.fst π s)) α
    rw [hconj] at hiter
    rw [hiter] at hunit
    simp only [Functor.id_obj] at hunit
    rw [← hunit, ← hA]
  have hplus : α.app ((Scheme.Modules.pushforward π).obj L.obj) ≫
        (Scheme.Modules.pullback (pullback.fst π s)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj) =
      (Scheme.Modules.pullback (pullback.snd π s)).map β ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd π s)).counit.app
          ((Scheme.Modules.pullback (pullback.fst π s)).obj L.obj) := by
    have h := mateEquiv_counit (Scheme.Modules.pullbackPushforwardAdjunction π)
      (Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd π s)) α L.obj
    rw [hβapp] at h
    exact h.symm
  have hε : Epi ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd π s)).counit.app
      ((Scheme.Modules.pullback (pullback.fst π s)).obj L.obj)) := by
    have hfun : Ls.obj = (Scheme.Modules.pullback (pullback.fst π s)).obj L.obj :=
      InvertibleSheaf.pullback_obj_obj _ _
    rw [hfun] at hFibre
    exact hFibre
  haveI : IsIso ((Scheme.Modules.pullback (pullback.snd π s)).map β) :=
    Functor.map_isIso _ _
  haveI : Epi ((Scheme.Modules.pullback (pullback.snd π s)).map β) := inferInstance
  haveI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd π s)).counit.app
      ((Scheme.Modules.pullback (pullback.fst π s)).obj L.obj)) := hε
  exact epi_of_epi_fac hplus

end HodgeAtoms
