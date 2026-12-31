module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import StacksFrontier.AlgebraicGeometry.FlatBaseChange.Pushforward
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.BaseIsoTransport
import StacksFrontier.AlgebraicGeometry.Spaces.VanishingAboveTheDimension

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Vanishing of the first cohomology on residue-field fibres of a genus-zero prestable
family for a line bundle of nonnegative degree on every geometric-fibre component,
by extension to the algebraic closure and flat descent. -/
private theorem subsingleton_cohomology_one_fiberι_of_componentDegree_nonneg
    {C S : Scheme.{u}} (π : C ⟶ S) [PrestableFamily π] (hgenus : Stack.GenusZero π)
    (Lk : InvertibleSheaf C)
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback ν).obj ((InvertibleSheaf.pullback
            (pullback.fst π s)).obj Lk))) :
    ∀ s : S, Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback (π.fiberι s)).obj Lk.obj) 1) := by
  intro s
  letI : (π.fiber s).Over (Spec (.of ↥(S.residueField s))) :=
    ⟨π.fiberToSpecResidueField s⟩
  haveI : CompactSpace (π.fiber s) :=
    QuasiCompact.compactSpace_of_compactSpace (π.fiberToSpecResidueField s)
  haveI : QuasiSeparatedSpace (π.fiber s) :=
    quasiSeparatedSpace_of_quasiSeparated (π.fiberToSpecResidueField s)
  let K : Type u := AlgebraicClosure ↥(S.residueField s)
  let tK : Spec (.of K) ⟶ Spec (.of ↥(S.residueField s)) :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥(S.residueField s) K))
  let sK : Spec (.of K) ⟶ S := tK ≫ S.fromSpecResidueField s
  letI : (pullback π sK).Over (Spec (.of K)) := ⟨pullback.snd π sK⟩
  haveI : PrestableFamily (pullback.snd π sK) := inferInstance
  have hgenK : Stack.GenusZero (pullback.snd π sK) :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π sK) hgenus
  let LK : InvertibleSheaf (pullback π sK) :=
    (InvertibleSheaf.pullback (pullback.fst π sK)).obj Lk
  have hnonnegK : ∀ (v : Set ↥(pullback π sK))
      (hv : v ∈ irreducibleComponents ↥(pullback π sK)),
      let g := (pullback π sK).fromSpecResidueField hv.1.genericPoint
      let ν := g.fromNormalization
      letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (pullback.snd π sK)⟩
      0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj LK) :=
    fun v hv => hnonneg K sK v hv
  haveI : PrestableFamily ((pullback π sK) ↘ Spec (.of K)) :=
    inferInstanceAs (PrestableFamily (pullback.snd π sK))
  have htree := genusZeroCurve_cohomology_of_componentDegree_nonneg hgenK LK hnonnegK
  let g : pullback π sK ⟶ π.fiber s :=
    pullback.lift (pullback.fst π sK) (pullback.snd π sK ≫ tK) (by
      rw [pullback.condition, Category.assoc])
  have hg1 : g ≫ pullback.fst π (S.fromSpecResidueField s) = pullback.fst π sK :=
    pullback.lift_fst _ _ _
  have hg2 : g ≫ pullback.snd π (S.fromSpecResidueField s) = pullback.snd π sK ≫ tK :=
    pullback.lift_snd _ _ _
  have H : IsPullback g (pullback.snd π sK) (π.fiberToSpecResidueField s) tK := by
    have h₂ : IsPullback (pullback.fst π (S.fromSpecResidueField s))
        (pullback.snd π (S.fromSpecResidueField s)) π (S.fromSpecResidueField s) :=
      IsPullback.of_hasPullback π _
    have houter : IsPullback (g ≫ pullback.fst π (S.fromSpecResidueField s))
        (pullback.snd π sK) π (tK ≫ S.fromSpecResidueField s) := by
      rw [hg1]
      exact IsPullback.of_hasPullback π sK
    exact (IsPullback.paste_horiz_iff h₂ hg2).mp houter
  let M : (π.fiber s).Modules := (Scheme.Modules.pullback (π.fiberι s)).obj Lk.obj
  haveI : M.IsQuasicoherent := inferInstanceAs
    ((Scheme.Modules.pullback (π.fiberι s)).obj Lk.obj).IsQuasicoherent
  let eM : (Scheme.Modules.pullback g).obj M ≅ LK.obj :=
    (Scheme.Modules.pullbackComp g (π.fiberι s)).app Lk.obj ≪≫
      eqToIso (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj Lk.obj) hg1) ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj (pullback.fst π sK) Lk).symm
  have hsub1 : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pullback g).obj M) 1) :=
    (Scheme.Modules.subsingleton_cohomology_congr eM 1).mpr htree.1
  exact (subsingleton_cohomology_pullback_iff_of_isPullback
    (R := ↥(S.residueField s)) (R' := K) H M 1).mp hsub1

/-- For a genus-zero prestable family and a line bundle of nonnegative degree on every
geometric-fibre component, the direct image is finite locally free and commutes with
every base change, in the `pullback π g` square. -/
@[blueprint "HodgeAtoms.Stack.genusZero_acyclic_pushforward"]
theorem genusZero_acyclic_pushforward
    {C S : Scheme.{u}} (π : C ⟶ S) [PrestableFamily π] (hgenus : Stack.GenusZero π)
    (Lk : InvertibleSheaf C)
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback ν).obj ((InvertibleSheaf.pullback
            (pullback.fst π s)).obj Lk))) :
    Scheme.Modules.isFiniteLocallyFree S ((Scheme.Modules.pushforward π).obj Lk.obj) ∧
      ∀ {T : Scheme.{u}} (g : T ⟶ S),
        IsIso ((Scheme.Modules.pushforwardBaseChange
          (CommSq.mk (pullback.condition (f := π) (g := g)))).app Lk.obj) := by
  have hE : Scheme.Modules.isFiniteLocallyFree C Lk.obj := by
    have h := ((InvertibleSheaf.toFiniteLocallyFree C).obj Lk).property
    simpa using h
  have hRes : ∀ (s : S) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (π.fiberι s)).obj Lk.obj) i) := by
    intro s i hi
    rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | hi2
    · exact subsingleton_cohomology_one_fiberι_of_componentDegree_nonneg
        π hgenus Lk hnonneg s
    · haveI : CompactSpace (π.fiber s) :=
        QuasiCompact.compactSpace_of_compactSpace (π.fiberToSpecResidueField s)
      haveI : QuasiSeparatedSpace (π.fiber s) :=
        quasiSeparatedSpace_of_quasiSeparated (π.fiberToSpecResidueField s)
      have hdim : topologicalKrullDim (π.fiber s) ≤ (1 : WithBot ℕ∞) :=
        RelativeDimensionLE.topologicalKrullDim_fiber_le s
      have h1 := Stacks.AlgebraicGeometry.subsingleton_zariskiCohomology_of_topologicalKrullDim_le
        (π.fiber s)
        ((_root_.SheafOfModules.toSheaf (π.fiber s).ringCatSheaf).obj
          ((Scheme.Modules.pullback (π.fiberι s)).obj Lk.obj)) 1 i hdim hi2
      exact (Scheme.Modules.cohomologyOnTopIso _ i).addCommGroupIsoToAddEquiv.toEquiv
        |>.subsingleton_congr.mp h1
  obtain ⟨hFfree, -, hbcA⟩ := acyclicPushforwardBaseChange π Lk.obj hE hRes
  refine ⟨hFfree, ?_⟩
  intro T g
  let e := pullbackSymmetry π g
  let w₁ : CommSq (pullback.snd g π) (pullback.fst g π) π g :=
    CommSq.mk (pullback.condition (f := g) (g := π)).symm
  haveI hA : IsIso ((Scheme.Modules.pushforwardBaseChange w₁).app Lk.obj) := (hbcA g).1
  let w₂ : CommSq e.hom (pullback.snd π g) (pullback.fst g π) (𝟙 T) :=
    CommSq.mk (by rw [pullbackSymmetry_hom_comp_fst, Category.comp_id])
  have hbc2eq : (Scheme.Modules.pushforwardBaseChange w₂).app
        ((Scheme.Modules.pullback (pullback.snd g π)).obj Lk.obj)
      = Stacks.AlgebraicGeometry.FlatBaseChange.pushforwardBaseChange w₂.w
        ((Scheme.Modules.pullback (pullback.snd g π)).obj Lk.obj) := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 T)).homEquiv _ _).injective
    rw [Adjunction.homEquiv_apply,
      Scheme.Modules.unit_comp_pushforward_map_pushforwardBaseChange_app]
    simp only [Functor.comp_obj,
      Stacks.AlgebraicGeometry.FlatBaseChange.homEquiv_pushforwardBaseChange,
      Stacks.AlgebraicGeometry.FlatBaseChange.pushforwardBaseChangeUnit, NatTrans.comp_app,
      Category.assoc]
  haveI hbc2 : IsIso ((Scheme.Modules.pushforwardBaseChange w₂).app
      ((Scheme.Modules.pullback (pullback.snd g π)).obj Lk.obj)) := by
    rw [hbc2eq]
    exact Stacks.Algebraization.isIso_pushforwardBaseChange_of_isIso w₂.w _
  let wc := w₂.horiz_comp w₁
  haveI hbcwc : IsIso ((Scheme.Modules.pushforwardBaseChange wc).app Lk.obj) := by
    show IsIso ((Scheme.Modules.pushforwardBaseChange (w₂.horiz_comp w₁)).app Lk.obj)
    rw [Scheme.Modules.pushforwardBaseChange_horiz_comp w₁ w₂ Lk.obj]
    infer_instance
  have hcongr := Scheme.Modules.pushforwardBaseChange_congr
    (CommSq.mk (pullback.condition (f := π) (g := g)) : CommSq (pullback.fst π g)
      (pullback.snd π g) π g)
    wc (Category.id_comp g).symm (pullbackSymmetry_hom_comp_snd π g).symm Lk.obj
  haveI : IsIso ((Scheme.Modules.pushforward (pullback.snd π g)).map
      ((Scheme.Modules.pullbackCongr (pullbackSymmetry_hom_comp_snd π g).symm).hom.app
        Lk.obj)) := inferInstance
  have hc : (Scheme.Modules.pushforwardBaseChange
        (CommSq.mk (pullback.condition (f := π) (g := g)))).app Lk.obj =
      (Scheme.Modules.pullbackCongr (Category.id_comp g).symm).hom.app _ ≫
        (Scheme.Modules.pushforwardBaseChange wc).app Lk.obj ≫
        inv ((Scheme.Modules.pushforward (pullback.snd π g)).map
          ((Scheme.Modules.pullbackCongr (pullbackSymmetry_hom_comp_snd π g).symm).hom.app
            Lk.obj)) := by
    rw [← Category.assoc, hcongr, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hc]
  infer_instance

end HodgeAtoms.Stack
