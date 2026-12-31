module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.branch_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.stalk_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph_connected
public import Hironaka.AnalyticSpace.KSpace
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Order.SuccPred.Fin
import Mathlib.Topology.Sheaves.LocallySurjective
import Oka.Algebra.Category.Grp.EpiMono
import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
import Oka.AlgebraicGeometry.Modules.Tilde
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import TauCeti.AlgebraicGeometry.LineBundle.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms

noncomputable section

/-- For every `Scheme.{0}` `ℂ`-scheme `S`, every prestable family `π : C ⟶ S` (Tau Ceti `PrestableFamily`), every algebraically closed
field `K` with its `ℂ`-algebra structure, and every compatible `ℂ`-point `s : Spec K ⟶ S`, take
the actual geometric fiber `D := pullback π s` and its structure map
`rho := pullback.snd π s`. Use the scheme normalization `ν : D̃ ⟶ D` obtained from the
coproduct of the residue-field spectra of the generic points of all irreducible components of
`D`, and let `q` range over the actual ordinary-node locus `«def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho`. For every
simultaneous ordering of the two normalization points over every node, let
`u : O_D ⟶ ν_* O_D̃` be the canonical unit map
`SheafOfModules.unitToPushforwardObjUnit`, and let `δ` be the existing `branchDifference` map,
whose `q`-component is the difference of the residue values on the two ordered actual
normalization branches, with target the finite product of
`AlgebraicGeometry.Scheme.skyscraperResidueField q`. The sequence
`0 → O_D → ν_* O_D̃ → ∏_q skyscraperResidueField q → 0` is short exact as a sequence of
`O_D`-modules (including the empty node-locus case, interpreted by the finite product). Also,
for every pair of irreducible components `v w` of this same fiber, the incidence graph
`dualGraph K D rho hDim hCompleted` is connected in the explicit sense
`Relation.ReflTransGen (dualGraph K D rho hDim hCompleted).Adj v w`; its edges are the nodes
attached to the components containing their two actual normalization branches. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence"]
theorem normalizationExactSequence
    (C S : Scheme.{0}) (sS : S ⟶ Scheme.Spec.obj (op (CommRingCat.of ℂ)))
    (π : C ⟶ S) [TauCeti.AlgebraicGeometry.PrestableFamily π]
    (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (s : Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S)
    (_hs : s ≫ sS = Scheme.Spec.map (CommRingCat.ofHom (algebraMap ℂ K)).op) :
    let D : Scheme := pullback π s
    let rho : D ⟶ Scheme.Spec.obj (op (CommRingCat.of K)) := pullback.snd π s
    let hN := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal π K s
    letI : IsReduced D := hN.1
    letI : IsProper rho := inferInstance
    letI : Subsingleton (Scheme.Spec.obj (op (CommRingCat.of K))) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    letI : Nonempty (Scheme.Spec.obj (op (CommRingCat.of K))) :=
      inferInstanceAs (Nonempty (PrimeSpectrum K))
    letI : ConnectedSpace D :=
      GeometricallyConnected.connectedSpace_of_subsingleton (f := rho)
    have hDim : ∀ Z ∈ irreducibleComponents D,
        topologicalKrullDim {x : D // x ∈ Z} = 1 := hN.2.1
    have hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
        ∀ [_hPrime : (rho x).asIdeal.IsPrime]
          [A : Algebra K (D.presheaf.stalk x)],
        A = RingHom.toAlgebra ((rho.stalkMap x).hom.comp
          ((Spec.stalkIso (CommRingCat.of K) (rho x)).inv.hom.comp
            (algebraMap K (Localization.AtPrime (rho x).asIdeal)))) →
        (Nonempty (AlgEquiv K
            (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
              (D.presheaf.stalk x)) (PowerSeries K)) ∨
          Nonempty (AlgEquiv K
            (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
              (D.presheaf.stalk x))
            (MvPowerSeries (Fin 2) K ⧸ Ideal.span
              ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
                MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
                Set (MvPowerSeries (Fin 2) K))))) := by
      intro x hx _ A hA
      subst hA
      exact hN.2.2 x hx
    let g := Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint)
    letI : QuasiCompact g := generic_residue_field_coproduct_quasi_compact K D rho
    letI : QuasiSeparated g := generic_residue_field_coproduct_quasi_separated K D rho
    (∀ e : ∀ q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho, Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1,
      let Dtilde := Scheme.Hom.normalization g
      let nu := Scheme.Hom.fromNormalization g
      letI : Finite (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho => (q.1 : D))) :=
        (Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
          K D rho hDim hCompleted).1
      letI : Finite («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho) :=
        Finite.of_equiv (Set.range (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho => (q.1 : D)))
          (Equiv.ofInjective (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho => (q.1 : D))
            (fun a b h => Subtype.ext h)).symm
      letI : Fintype («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho) := Fintype.ofFinite _
      letI : DecidableEq («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho) := Classical.decEq _
      letI : HasFiniteBiproducts D.Modules := Abelian.hasFiniteBiproducts
      letI : HasBiproduct (fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho => D.skyscraperResidueField q.1) := HasBiproduct.of_hasProduct _
      let source : D.Modules :=
        (Scheme.Modules.pushforward nu).obj (SheafOfModules.unit Dtilde.ringCatSheaf)
      let u : SheafOfModules.unit D.ringCatSheaf ⟶ source :=
        SheafOfModules.unitToPushforwardObjUnit nu.toRingCatSheafHom
      let Qsh : D.Modules :=
        ⨁ fun q : «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D rho => D.skyscraperResidueField q.1
      let δ : source ⟶ Qsh :=
        branchDifference nu (fun q => q.1) (fun q j => (e q j).val) (fun q j => (e q j).property)
          (fun q j => by
            let b := e q j
            let hbranches := two_branches_and_residue_maps K D rho q
            exact (Function.Bijective.of_comp_iff
              (((D.residueFieldCongr b.property).inv ≫ nu.residueFieldMap b.val).hom) hbranches.1).mp
              (hbranches.2.2 b).2.1)
      let QshS : SheafOfModules D.ringCatSheaf := Qsh
      let δS : (source : SheafOfModules D.ringCatSheaf) ⟶ QshS := δ
      ∃ w : u ≫ δS = 0,
        (ShortComplex.mk (C := SheafOfModules D.ringCatSheaf) u δS w).ShortExact) ∧
    ∀ v w : irreducibleComponents D,
      Relation.ReflTransGen (dualGraph K D rho hDim hCompleted).Adj v w := by
  intro D rho hN hDim hCompleted g
  let : IsReduced D := hN.1
  let : IsProper rho := inferInstance
  let : Subsingleton (Scheme.Spec.obj (op (CommRingCat.of K))) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  let : Nonempty (Scheme.Spec.obj (op (CommRingCat.of K))) :=
    inferInstanceAs (Nonempty (PrimeSpectrum K))
  let : ConnectedSpace D := GeometricallyConnected.connectedSpace_of_subsingleton (f := rho)
  refine ⟨?_, ?_⟩
  · intro e Dtilde nu source u Qsh δ QshS δS
    have hordered := stalk_exactness K D rho hDim hCompleted e
    have hzero : u ≫ δS = 0 := hordered.2.2.1
    have hstalk (x : D) :
        Function.Injective
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
              (Scheme.Modules.Hom.mapPresheaf u)) ∧
          AddMonoidHom.ker
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
                (Scheme.Modules.Hom.mapPresheaf δS)).hom =
            AddMonoidHom.range
              ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
                (Scheme.Modules.Hom.mapPresheaf u)).hom ∧
          Function.Surjective
            ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
              (Scheme.Modules.Hom.mapPresheaf δS)) := by
      exact hordered.2.2.2.2.1 x
    let complex := ShortComplex.mk u δS hzero
    let forgetModules := SheafOfModules.toSheaf D.ringCatSheaf
    have hAbExact : (complex.map forgetModules).Exact := by
      rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
      intro x
      rw [ShortComplex.ab_exact_iff_range_eq_ker]
      exact (hstalk x).2.1.symm
    have hAbMono : Mono (complex.map forgetModules).f := by
      rw [TopCat.Presheaf.mono_iff_stalk_mono]
      intro x
      rw [AddCommGrpCat.mono_iff_injective]
      exact (hstalk x).1
    have hAbEpi : Epi (complex.map forgetModules).g := by
      rw [← TopCat.Sheaf.isLocallySurjective_iff_epi]
      rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
      intro x
      exact (hstalk x).2.2
    exact ⟨hzero, ShortComplex.ShortExact.mk'
      ((complex.exact_map_iff_of_faithful forgetModules).1 hAbExact)
      (forgetModules.mono_of_mono_map hAbMono) (forgetModules.epi_of_epi_map hAbEpi)⟩
  · exact (dualGraphConnected K D rho inferInstance isConnected_univ hDim hCompleted).2.2.2

end

end HodgeAtoms
