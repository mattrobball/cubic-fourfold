module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_pullback
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFibreEulerCharacteristicUnconditional
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.LineBundle.Degree
import StacksFrontier.AlgebraicGeometry.Descent.DescentLocusComparison0BF1
import StacksFrontier.AlgebraicGeometry.InvertibleTrivialization.Sheaf
import StacksFrontier.AlgebraicGeometry.Picard.RelativeCurveDegree
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Scalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.GaCohomologyAddEquiv
import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.Basic
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
import TauCeti.Algebra.Category.ModuleCat.Finrank
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- On a proper scheme of dimension at most one over a field, the StacksFrontier Euler sum
`eulerSum` of a module equals the degree-two truncated Euler characteristic in the TauCeti
spelling. -/
private theorem eulerSum_eq_eulerCharBelow_two_aux.{u}
    {k : Type u} [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))]
    (hdim : topologicalKrullDim Y ≤ 1) (M : Y.Modules) :
    Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum k (Y ↘ Spec (.of k)) M =
      Scheme.Modules.eulerCharBelow k Y M 2 := by
  have scalarEndo_eq : ∀ (M : Y.Modules) (r : Γ(Y, ⊤)),
      Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo M r = M.globalSectionsSmul r := by
    intro M r
    ext U s
    simp only [Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo, Scheme.Modules.globalSectionsSmul_app]
    rfl
  have fieldScalar_eq : ∀ a : k,
      Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar k (Y ↘ Spec (.of k)) a =
        Scheme.Modules.baseRingToGlobalSections k Y a := by
    intro a
    have happ : (Y ↘ Spec (.of k)).appLE ⊤ ⊤ (by simp) = (Y ↘ Spec (.of k)).appTop :=
      (congrArg (fun φ : Γ(Y, (Y ↘ Spec (.of k)) ⁻¹ᵁ (⊤ : (Spec (.of k)).Opens)) ⟶ Γ(Y, ⊤) ↦
        (Y ↘ Spec (.of k)).app ⊤ ≫ φ)
        (Y.presheaf.map_id (Opposite.op (⊤ : Y.Opens)))).trans (Category.comp_id _)
    simp only [Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar,
      Scheme.Modules.baseRingToGlobalSections_apply, CommRingCat.hom_comp, RingHom.comp_apply]
    rw [happ]
  let eH1 : ∀ M : Y.Modules, (Stacks.Hgroup Y.ringCatSheaf ⊤ 1 M : Type u) ≃+
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M 1 := fun M =>
    (((Stacks.AlgebraicGeometry.hgroupNatIso (X := Y) ⊤ 0).app M).addCommGroupIsoToAddEquiv).trans
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyOnTopIso M 1).addCommGroupIsoToAddEquiv)
  have eH1_map : ∀ (M : Y.Modules) (φ : M ⟶ M) (y : Stacks.Hgroup Y.ringCatSheaf ⊤ 1 M),
      eH1 M ((Stacks.Hfunctor Y.ringCatSheaf ⊤ 1).map φ y) =
        (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor Y 1).map φ (eH1 M y) := by
    intro M φ y
    have h1 := CategoryTheory.NatTrans.naturality_apply
      (Stacks.AlgebraicGeometry.hgroupNatIso (X := Y) ⊤ 0).hom φ y
    have h2 := AlgebraicGeometry.Scheme.Modules.cohomologyOnTopIso_hom_cohomologyOnMap
      (X := Y) (M := M) (N := M) φ 1
      (((Stacks.AlgebraicGeometry.hgroupNatIso (X := Y) ⊤ 0).app M).hom y)
    exact (congrArg _ h1).trans h2
  have key1 : ∀ M : Y.Modules,
      Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (Y ↘ Spec (.of k)) M 1) =
        Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M 1) := by
    intro M
    let eLin : Stacks.AlgebraicGeometry.cohomologyOverField k (Y ↘ Spec (.of k)) M 1 ≃ₗ[k]
        TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M 1 :=
      { toAddEquiv := (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup k (Y ↘ Spec (.of k)) M 1).trans (eH1 M)
        map_smul' := fun a x => by
          have hφ : Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo M
              (Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar k (Y ↘ Spec (.of k)) a) =
              M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k Y a) := by
            rw [scalarEndo_eq, fieldScalar_eq]
          have step1 : (eH1 M) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup k (Y ↘ Spec (.of k)) M 1 (a • x)) =
              (TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor Y 1).map
                (M.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k Y a))
                ((eH1 M) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup k (Y ↘ Spec (.of k)) M 1 x)) := by
            rw [Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup_smul, hφ]
            exact eH1_map M _ _
          change (eH1 M) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup k (Y ↘ Spec (.of k)) M 1 (a • x)) =
            a • ((eH1 M) (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup k (Y ↘ Spec (.of k)) M 1 x))
          rw [step1, ← AlgebraicGeometry.Scheme.Modules.cohomology_smul,
            ← AlgebraicGeometry.Scheme.Modules.base_smul_cohomology] }
    exact eLin.finrank_eq
  have key0 : ∀ M : Y.Modules,
      Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (Y ↘ Spec (.of k)) M 0) =
        Module.finrank k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M 0) := by
    intro M
    let eΓ : (↑((Stacks.AlgebraicGeometry.restrictScalarsOverBase k (Y ↘ Spec (.of k))).obj
          ((SheafOfModules.evaluation Y.ringCatSheaf (Opposite.op (⊤ : Y.Opens))).obj M)) : Type u) ≃ₗ[k] Γ(M, ⊤) :=
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun a s => by
          show (Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar k (Y ↘ Spec (.of k)) a) • s =
            (Scheme.Modules.baseRingToGlobalSections k Y a) • s
          rw [fieldScalar_eq] }
    rw [(AlgebraicGeometry.Scheme.Modules.cohomologyZeroBaseLinearEquiv k Y M).finrank_eq,
      ← eΓ.finrank_eq]
    exact (Stacks.AlgebraicGeometry.cohomologyOverFieldZeroLinearIso k (Y ↘ Spec (.of k)) M).toLinearEquiv.finrank_eq
  have hzero : ∀ (M : Y.Modules) (n : ℕ), 1 < n →
      Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (Y ↘ Spec (.of k)) M n) = 0 := by
    intro M n hn
    exact ModuleCat.finrank_eq_zero_of_isZero
      (Stacks.AlgebraicGeometry.isZero_cohomologyOverField_of_topologicalKrullDim_le k (Y ↘ Spec (.of k)) M
        (d := 1) (i := n) hdim hn)
  have hsupp : ∀ M : Y.Modules,
      Function.support (fun n : ℕ => (-1 : ℤ) ^ n *
        (Module.finrank k (Stacks.AlgebraicGeometry.cohomologyOverField k (Y ↘ Spec (.of k)) M n) : ℤ)) ⊆
        ({0, 1} : Finset ℕ) := by
    intro M n hn
    by_contra hmem
    have hn2 : 1 < n := by
      by_contra hle
      have hle1 : n ≤ 1 := by omega
      interval_cases n <;> simp_all
    apply hn
    simp [hzero M n hn2]
  unfold Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum
  rw [finsum_eq_sum_of_support_subset _ (hsupp M)]
  simp only [Finset.sum_pair (show (0 : ℕ) ≠ 1 by norm_num)]
  erw [Scheme.Modules.eulerCharBelow_two, key0 M, key1 M]
  simp
  ring

set_option linter.style.haveILetI false in
/-- The fibre Euler degree of an invertible sheaf, corrected by the Euler characteristic of the
structure sheaf of the fibre, is locally constant in a family of curves over an affine base. -/
@[blueprint "affine_residue_line_euler_characteristic"]
theorem affineResidue_lineEulerCharacteristic_locallyConstant.{u}
    {X S Y : Scheme.{u}} [IsAffine S] (p : X ⟶ S) [FamilyOfCurves p]
    (g : X ⟶ Y) (H : InvertibleSheaf Y) :
    IsLocallyConstant fun x : S =>
      let K := S.residueField x
      let fiber := p.fiber x
      letI := p.fiberOverSpecResidueField x
      fiberEulerDegree p g H K (S.fromSpecResidueField x) +
        Scheme.Modules.eulerCharBelow K fiber (InvertibleSheaf.trivial fiber).obj 2 := by
  have hpt : ∀ x : S,
      (let K := S.residueField x
       let fiber := p.fiber x
       letI := p.fiberOverSpecResidueField x
       fiberEulerDegree p g H K (S.fromSpecResidueField x) +
         Scheme.Modules.eulerCharBelow K fiber (InvertibleSheaf.trivial fiber).obj 2)
        = Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.fibreEulerCharacteristic p
            ((InvertibleSheaf.pullback g).obj H).obj x := by
    intro x
    letI : (pullback p (S.fromSpecResidueField x)).Over
        (Spec (.of (S.residueField x))) :=
      ⟨pullback.snd p (S.fromSpecResidueField x)⟩
    have hdeg : fiberEulerDegree p g H (S.residueField x) (S.fromSpecResidueField x)
        = ((InvertibleSheaf.pullback
            (pullback.fst p (S.fromSpecResidueField x) ≫ g)).obj H).eulerDegree
            (S.residueField x) := by
      calc fiberEulerDegree p g H (S.residueField x) (S.fromSpecResidueField x)
          = fiberEulerDegree (pullback.snd p (S.fromSpecResidueField x))
              (pullback.fst p (S.fromSpecResidueField x) ≫ g) H (S.residueField x)
              (𝟙 (Spec (.of (S.residueField x)))) := by
            simpa using (fiberEulerDegree_pullback p g H (S.residueField x)
              (S.fromSpecResidueField x) (𝟙 (Spec (.of (S.residueField x))))).symm
        _ = ((InvertibleSheaf.pullback
              (pullback.fst p (S.fromSpecResidueField x) ≫ g)).obj H).eulerDegree
              (S.residueField x) :=
            fiberEulerDegree_identity
              (Over.mk (pullback.snd p (S.fromSpecResidueField x)))
              (pullback.fst p (S.fromSpecResidueField x) ≫ g) H
    have hdim : topologicalKrullDim ↥(pullback p (S.fromSpecResidueField x)) ≤ 1 := by
      have hfam : FamilyOfCurves (pullback.snd p (S.fromSpecResidueField x)) :=
        inferInstance
      exact ((familyOfCurves_iff_of_field
        (pullback.snd p (S.fromSpecResidueField x))).mp hfam).2
    haveI : IsProper ((pullback p (S.fromSpecResidueField x)) ↘
        Spec (.of (S.residueField x))) :=
      inferInstanceAs (IsProper (pullback.snd p (S.fromSpecResidueField x)))
    have e1 : ((InvertibleSheaf.pullback g).obj H).obj
        = (Scheme.Modules.pullback g).obj H.obj :=
      InvertibleSheaf.pullback_obj_obj g H
    have e2 : ((InvertibleSheaf.pullback
          (pullback.fst p (S.fromSpecResidueField x) ≫ g)).obj H).obj
        = (Scheme.Modules.pullback
            (pullback.fst p (S.fromSpecResidueField x) ≫ g)).obj H.obj :=
      InvertibleSheaf.pullback_obj_obj _ H
    have eiso : (Scheme.Modules.pullback (pullback.fst p (S.fromSpecResidueField x))).obj
          ((InvertibleSheaf.pullback g).obj H).obj
        ≅ ((InvertibleSheaf.pullback
            (pullback.fst p (S.fromSpecResidueField x) ≫ g)).obj H).obj :=
      eqToIso (congrArg
        (Scheme.Modules.pullback (pullback.fst p (S.fromSpecResidueField x))).obj e1) ≪≫
        (Scheme.Modules.pullbackComp (pullback.fst p (S.fromSpecResidueField x)) g).app
          H.obj ≪≫ eqToIso e2.symm
    show fiberEulerDegree p g H (S.residueField x) (S.fromSpecResidueField x) +
        Scheme.Modules.eulerCharBelow (S.residueField x)
          (pullback p (S.fromSpecResidueField x))
          (InvertibleSheaf.trivial (pullback p (S.fromSpecResidueField x))).obj 2
      = Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.fibreEulerCharacteristic p
          ((InvertibleSheaf.pullback g).obj H).obj x
    calc fiberEulerDegree p g H (S.residueField x) (S.fromSpecResidueField x) +
          Scheme.Modules.eulerCharBelow (S.residueField x)
            (pullback p (S.fromSpecResidueField x))
            (InvertibleSheaf.trivial (pullback p (S.fromSpecResidueField x))).obj 2
        = Scheme.Modules.eulerCharBelow (S.residueField x)
            (pullback p (S.fromSpecResidueField x))
            (((InvertibleSheaf.pullback
              (pullback.fst p (S.fromSpecResidueField x) ≫ g)).obj H).obj) 2 := by
          rw [hdeg, InvertibleSheaf.eulerDegree_def]
          ring
      _ = Scheme.Modules.eulerCharBelow (S.residueField x)
            (pullback p (S.fromSpecResidueField x))
            ((Scheme.Modules.pullback (pullback.fst p (S.fromSpecResidueField x))).obj
              ((InvertibleSheaf.pullback g).obj H).obj) 2 :=
          Scheme.Modules.eulerCharBelow_congr (S.residueField x) eiso.symm 2
      _ = Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.fibreEulerCharacteristic p
            ((InvertibleSheaf.pullback g).obj H).obj x := by
          show _ = Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.eulerSum
            (S.residueField x) (pullback.snd p (S.fromSpecResidueField x))
            ((Scheme.Modules.pullback (pullback.fst p (S.fromSpecResidueField x))).obj
              ((InvertibleSheaf.pullback g).obj H).obj)
          exact (eulerSum_eq_eulerCharBelow_two_aux hdim _).symm
  have hfinp : Stacks.AlgebraicGeometry.FinitePresentation p :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have hfp : (((InvertibleSheaf.pullback g).obj H).obj).IsFinitePresentation :=
    AlgebraicGeometry.Scheme.Modules.isFinitePresentation_of_isInvertible _
  haveI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property
      ((InvertibleSheaf.pullback g).obj H).obj := by
    obtain ⟨q, hq⟩ :=
      ((InvertibleSheaf.pullback g).obj H).property.exists_isInvertible
    apply (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one
      X ((InvertibleSheaf.pullback g).obj H).obj).mpr
    refine ⟨q, hq.isLocallyFreeData, fun i => ⟨?_⟩⟩
    haveI : Subsingleton (q.generators i).I := hq.basisSubsingleton i
    exact { toFun := fun _ => 0
            invFun := fun _ => (hq.basisNonempty i).some
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Subsingleton.elim _ _ }
  have hflat : Stacks.AlgebraicGeometry.IsFlatOver
      (AlgebraicGeometry.LocallyRingedSpace.Hom.toShHom
        (AlgebraicGeometry.Scheme.Hom.toLRSHom p))
      ((InvertibleSheaf.pullback g).obj H).obj :=
    Stacks.AlgebraicGeometry.DescentLocusComparison.isFlatOver_of_isInvertible p _
  have hstack : IsLocallyConstant
      (Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.fibreEulerCharacteristic p
        ((InvertibleSheaf.pullback g).obj H).obj) :=
    Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.isLocallyConstant_fibreEulerCharacteristic
      p hfinp _ hfp hflat
  rw [show (fun x : S =>
        let K := S.residueField x
        let fiber := p.fiber x
        letI := p.fiberOverSpecResidueField x
        fiberEulerDegree p g H K (S.fromSpecResidueField x) +
          Scheme.Modules.eulerCharBelow K fiber (InvertibleSheaf.trivial fiber).obj 2)
      = Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic.fibreEulerCharacteristic p
          ((InvertibleSheaf.pullback g).obj H).obj from funext hpt]
  exact hstack

end HodgeAtoms.HilbertGraph
