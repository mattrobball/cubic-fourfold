module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import HodgeAtoms.Nodes.def.stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_geometric_fiber_epi
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.VanishingAboveTheDimension
import StacksFrontier.AlgebraicGeometry.FlatBaseChange.Pushforward
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionProper.BaseIsoTransport
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.AffinePushforward
import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_geometric_fibre_relative_counit_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_pushforward_constant_rank
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Residue-field descent for a genus-zero prestable family with a line bundle of constant
Euler degree `e` on geometric fibres and nonnegative component degrees: the first cohomology
of the pullback to every residue-field fibre vanishes and the zeroth has dimension `e + 1`.
Extended from the algebraic closure of the residue field by flat base change. -/
private theorem residueField_genusZero_cohomology_descent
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
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj Ls)) :
    ∀ (s : S),
      letI : (π.fiber s).Over (Spec (.of ↥(S.residueField s))) :=
        ⟨π.fiberToSpecResidueField s⟩
      Subsingleton (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback (π.fiberι s)).obj L.obj) 1) ∧
        Module.finrank ↥(S.residueField s)
          (Scheme.Modules.Cohomology
            ((Scheme.Modules.pullback (π.fiberι s)).obj L.obj) 0) = e + 1 := by
    intro s
    letI : (π.fiber s).Over (Spec (.of ↥(S.residueField s))) :=
      ⟨π.fiberToSpecResidueField s⟩
    haveI : CompactSpace (π.fiber s) :=
      QuasiCompact.compactSpace_of_compactSpace (π.fiberToSpecResidueField s)
    haveI : QuasiSeparatedSpace (π.fiber s) :=
      quasiSeparatedSpace_of_quasiSeparated (π.fiberToSpecResidueField s)
    -- The geometric fibre over the algebraic closure of the residue field.
    let K : Type u := AlgebraicClosure ↥(S.residueField s)
    let tK : Spec (.of K) ⟶ Spec (.of ↥(S.residueField s)) :=
      Spec.map (CommRingCat.ofHom (algebraMap ↥(S.residueField s) K))
    let sK : Spec (.of K) ⟶ S := tK ≫ S.fromSpecResidueField s
    letI : (pullback π sK).Over (Spec (.of K)) := ⟨pullback.snd π sK⟩
    haveI : PrestableFamily (pullback.snd π sK) := inferInstance
    have hgenK : Stack.GenusZero (pullback.snd π sK) :=
      Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π sK) hgenus
    let LK : InvertibleSheaf (pullback π sK) :=
      (InvertibleSheaf.pullback (pullback.fst π sK)).obj L
    have hfibK := hfib K sK
    have hdegK : InvertibleSheaf.eulerDegree K LK = (e : ℤ) := hfibK.1
    have hnonnegK : ∀ (v : Set ↥(pullback π sK))
        (hv : v ∈ irreducibleComponents ↥(pullback π sK)),
        let g := (pullback π sK).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ (pullback.snd π sK)⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj LK) :=
      fun v hv ↦ hfibK.2 v hv
    haveI : PrestableFamily ((pullback π sK) ↘ Spec (.of K)) :=
      inferInstanceAs (PrestableFamily (pullback.snd π sK))
    have htree := genusZeroCurve_cohomology_of_componentDegree_nonneg hgenK LK hnonnegK
    -- The projection from the geometric fibre to the residue-field fibre, as a pullback square.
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
    -- Identify the pullback of the residue-field line bundle along `g` with the geometric one.
    let M : (π.fiber s).Modules := (Scheme.Modules.pullback (π.fiberι s)).obj L.obj
    haveI : M.IsQuasicoherent := inferInstanceAs
      ((Scheme.Modules.pullback (π.fiberι s)).obj L.obj).IsQuasicoherent
    let eM : (Scheme.Modules.pullback g).obj M ≅ LK.obj :=
      (Scheme.Modules.pullbackComp g (π.fiberι s)).app L.obj ≪≫
        eqToIso (congrArg (fun h ↦ (Scheme.Modules.pullback h).obj L.obj) hg1) ≪≫
        eqToIso (InvertibleSheaf.pullback_obj_obj (pullback.fst π sK) L).symm
    have hsub1 : Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback g).obj M) 1) :=
      (Scheme.Modules.subsingleton_cohomology_congr eM 1).mpr htree.1
    have hfinK : Module.finrank K (Scheme.Modules.Cohomology LK.obj 0) =
        Module.finrank ↥(S.residueField s) (Scheme.Modules.Cohomology M 0) := by
      rw [← Scheme.Modules.finrank_cohomology_congr K eM 0]
      exact finrank_cohomology_pullback_eq_of_isPullback H M 0
    refine ⟨(subsingleton_cohomology_pullback_iff_of_isPullback
      (R := ↥(S.residueField s)) (R' := K) H M 1).mp hsub1, ?_⟩
    have hz : (Module.finrank ↥(S.residueField s)
        (Scheme.Modules.Cohomology M 0) : ℤ) = (e : ℤ) + 1 := by
      rw [← hfinK]
      exact htree.2.trans (congrArg (· + 1) hdegK)
    show Module.finrank ↥(S.residueField s) (Scheme.Modules.Cohomology M 0) = e + 1
    omega

/-- For a proper, flat, finitely presented genus-zero prestable family over an arbitrary scheme,
an invertible sheaf whose Euler degree on every geometric fibre is `e` and whose degree on the
normalization of each fibre component is nonnegative has direct image finite locally free of
constant rank `e + 1`. For every base change, the canonical comparison map on direct images is an
isomorphism, and the relative evaluation map `π^* π_* L → L` is surjective. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_pushforward_base_change"]
theorem genusZero_pushforward_baseChange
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
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj Ls)) :
    let F := (Scheme.Modules.pushforward π).obj L.obj
    (∃ hF : Scheme.Modules.isFiniteLocallyFree _ F,
      FiniteLocallyFreeSheaf.isConstantRank S (e + 1) ⟨F, hF⟩) ∧
    (∀ (T : Scheme.{u}) (g : T ⟶ S),
      IsIso ((Scheme.Modules.pushforwardBaseChange
        (CommSq.mk (pullback.condition (f := π) (g := g)))).app L.obj)) ∧
    Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj) := by
  classical
  have hE : Scheme.Modules.isFiniteLocallyFree X L.obj := by
    have h := ((InvertibleSheaf.toFiniteLocallyFree X).obj L).property
    simpa using h
  haveI : L.obj.IsQuasicoherent := by
    let F : SheafOfModules X.ringCatSheaf := L.obj
    have : F.IsLocallyFree := hE.1
    exact inferInstanceAs F.IsQuasicoherent
  -- Residue-field fibre step: extend the residue field to its algebraic closure, apply the
  -- tree cohomology theorem there, and descend by flat base change over a field extension.
  have hCore := residueField_genusZero_cohomology_descent π hgenus L e hfib
  have hRes : ∀ (s : S) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (π.fiberι s)).obj L.obj) i) := by
    intro s i hi
    rcases (show i = 1 ∨ 2 ≤ i by omega) with rfl | hi2
    · exact (hCore s).1
    · haveI : CompactSpace (π.fiber s) :=
        QuasiCompact.compactSpace_of_compactSpace (π.fiberToSpecResidueField s)
      haveI : QuasiSeparatedSpace (π.fiber s) :=
        quasiSeparatedSpace_of_quasiSeparated (π.fiberToSpecResidueField s)
      have hdim : topologicalKrullDim (π.fiber s) ≤ (1 : WithBot ℕ∞) :=
        RelativeDimensionLE.topologicalKrullDim_fiber_le s
      have h1 := Stacks.AlgebraicGeometry.subsingleton_zariskiCohomology_of_topologicalKrullDim_le
        (π.fiber s)
        ((_root_.SheafOfModules.toSheaf (π.fiber s).ringCatSheaf).obj
          ((Scheme.Modules.pullback (π.fiberι s)).obj L.obj)) 1 i hdim hi2
      exact (Scheme.Modules.cohomologyOnTopIso _ i).addCommGroupIsoToAddEquiv.toEquiv
        |>.subsingleton_congr.mp h1
  have hFinrank : ∀ (s : S),
      letI : (π.fiber s).Over (Spec (.of ↥(S.residueField s))) :=
        ⟨π.fiberToSpecResidueField s⟩
      Module.finrank ↥(S.residueField s)
        (Scheme.Modules.Cohomology
          ((Scheme.Modules.pullback (π.fiberι s)).obj L.obj) 0) = e + 1 :=
    fun s ↦ (hCore s).2
  -- Geometric-fibre generation: reduce to the classical tree case over Spec K via the
  -- fibre family, then compare the relative counit pullback to the fibre counit.
  have hgen : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      Epi ((Scheme.Modules.pullback (pullback.fst π s)).map
        ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj)) :=
    fun K _ _ s ↦ genusZero_geometricFibre_relativeCounit_epi π hgenus L e hfib s
  obtain ⟨hFfree, -, hbcA⟩ := acyclicPushforwardBaseChange π L.obj hE hRes
  -- Transport the acyclic base-change isomorphism from the square on `pullback g π` to the
  -- square on `pullback π g` used in the statement, along `pullbackSymmetry`.
  have hbc : ∀ (T : Scheme.{u}) (g : T ⟶ S),
      IsIso ((Scheme.Modules.pushforwardBaseChange
        (CommSq.mk (pullback.condition (f := π) (g := g)))).app L.obj) := by
    intro T g
    let e := pullbackSymmetry π g
    let w₁ : CommSq (pullback.snd g π) (pullback.fst g π) π g :=
      CommSq.mk (pullback.condition (f := g) (g := π)).symm
    haveI hA : IsIso ((Scheme.Modules.pushforwardBaseChange w₁).app L.obj) := (hbcA g).1
    let w₂ : CommSq e.hom (pullback.snd π g) (pullback.fst g π) (𝟙 T) :=
      CommSq.mk (by rw [pullbackSymmetry_hom_comp_fst, Category.comp_id])
    have hbc2eq : (Scheme.Modules.pushforwardBaseChange w₂).app
          ((Scheme.Modules.pullback (pullback.snd g π)).obj L.obj)
        = Stacks.AlgebraicGeometry.FlatBaseChange.pushforwardBaseChange w₂.w
          ((Scheme.Modules.pullback (pullback.snd g π)).obj L.obj) := by
      apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 T)).homEquiv _ _).injective
      rw [Adjunction.homEquiv_apply,
        Scheme.Modules.unit_comp_pushforward_map_pushforwardBaseChange_app]
      simp only [Functor.comp_obj,
        Stacks.AlgebraicGeometry.FlatBaseChange.homEquiv_pushforwardBaseChange,
        Stacks.AlgebraicGeometry.FlatBaseChange.pushforwardBaseChangeUnit, NatTrans.comp_app,
        Category.assoc]
    haveI hbc2 : IsIso ((Scheme.Modules.pushforwardBaseChange w₂).app
        ((Scheme.Modules.pullback (pullback.snd g π)).obj L.obj)) := by
      rw [hbc2eq]
      exact Stacks.Algebraization.isIso_pushforwardBaseChange_of_isIso w₂.w _
    let wc := w₂.horiz_comp w₁
    haveI hbcwc : IsIso ((Scheme.Modules.pushforwardBaseChange wc).app L.obj) := by
      show IsIso ((Scheme.Modules.pushforwardBaseChange (w₂.horiz_comp w₁)).app L.obj)
      rw [Scheme.Modules.pushforwardBaseChange_horiz_comp w₁ w₂ L.obj]
      infer_instance
    have hcongr := Scheme.Modules.pushforwardBaseChange_congr
      (CommSq.mk (pullback.condition (f := π) (g := g)) : CommSq (pullback.fst π g)
        (pullback.snd π g) π g)
      wc (Category.id_comp g).symm (pullbackSymmetry_hom_comp_snd π g).symm L.obj
    haveI : IsIso ((Scheme.Modules.pushforward (pullback.snd π g)).map
        ((Scheme.Modules.pullbackCongr (pullbackSymmetry_hom_comp_snd π g).symm).hom.app
          L.obj)) := inferInstance
    have hc : (Scheme.Modules.pushforwardBaseChange
          (CommSq.mk (pullback.condition (f := π) (g := g)))).app L.obj =
        (Scheme.Modules.pullbackCongr (Category.id_comp g).symm).hom.app _ ≫
          (Scheme.Modules.pushforwardBaseChange wc).app L.obj ≫
          inv ((Scheme.Modules.pushforward (pullback.snd π g)).map
            ((Scheme.Modules.pullbackCongr (pullbackSymmetry_hom_comp_snd π g).symm).hom.app
              L.obj)) := by
      rw [← Category.assoc, hcongr, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [hc]
    infer_instance
  haveI : ((Scheme.Modules.pushforward π).obj L.obj).IsQuasicoherent := by
    let F : SheafOfModules S.ringCatSheaf := (Scheme.Modules.pushforward π).obj L.obj
    have : F.IsLocallyFree := hFfree.1
    exact inferInstanceAs F.IsQuasicoherent
  haveI : ((Scheme.Modules.pullback π).obj
      ((Scheme.Modules.pushforward π).obj L.obj)).IsQuasicoherent := inferInstance
  haveI : ((Scheme.Modules.pushforward π ⋙ Scheme.Modules.pullback π).obj
      L.obj).IsQuasicoherent :=
    inferInstanceAs ((Scheme.Modules.pullback π).obj
      ((Scheme.Modules.pushforward π).obj L.obj)).IsQuasicoherent
  haveI : L.obj.IsQuasicoherent := by
    let F : SheafOfModules X.ringCatSheaf := L.obj
    have : F.IsLocallyFree := hE.1
    exact inferInstanceAs F.IsQuasicoherent
  haveI : L.obj.IsFiniteType := by
    have hfp : L.obj.IsFinitePresentation := hE.2
    exact inferInstanceAs L.obj.IsFiniteType
  haveI : ((𝟭 X.Modules).obj L.obj).IsQuasicoherent :=
    inferInstanceAs L.obj.IsQuasicoherent
  haveI : ((𝟭 X.Modules).obj L.obj).IsFiniteType :=
    inferInstanceAs L.obj.IsFiniteType
  refine ⟨⟨hFfree, ?_⟩, ?_, ?_⟩
  · exact genusZero_pushforward_isConstantRank π L e hFfree hbc hFinrank
  · exact hbc
  · exact epi_of_geometricFiber_epi π _ _ _ hgen

end HodgeAtoms
