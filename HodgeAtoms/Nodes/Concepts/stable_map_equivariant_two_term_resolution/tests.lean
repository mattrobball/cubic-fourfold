module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.spanning
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.finite
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.finite_affine_chart_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleFilteredColimitSections
import StacksFrontier.Topology.Sheaves.Cohomology.LocallyConcentratedFormality
import TauCeti.CategoryTheory.Sites.Over.Basic

public noncomputable section

open Stacks.Sheaves.LocalGeneration TauCeti.AlgebraicGeometry.Spaces

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
/-- Lift finite generating tuples through an epimorphism on a finite affine étale cover. -/
theorem finiteAffineLiftCover {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {Z H : DifferentialStackModules X.X} (p : Z ⟶ H) [Epi p] [H.IsFiniteType] :
    ∃ (I : Type) (_ : Fintype I) (U : I → AffineEtaleChart X.X),
      (etaleTopology X.X.toSchPseudofunctor).CoversTop (fun i => (U i).object) ∧
      ∀ i, ∃ (n : ℕ) (s : Fin n → Z.val.obj (op (U i).object)),
        LocallySpans H (fun j => p.val.app (op (U i).object) (s j)) := by
  classical
  let J := etaleTopology X.X.toSchPseudofunctor
  obtain ⟨-, A, hqc, -⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp hft
  have hcomp : CompactSpace A.U := QuasiCompact.compactSpace_of_compactSpace (X.atlasStr A)
  obtain ⟨ι, hi, V, hcov, haff⟩ := dmStack_finiteAffineEtaleCoversTop hX ⟨A,hcomp⟩
  have localCover (i : ι) : ∃ (n : ℕ) (W : Fin n → AffineEtaleChart X.X)
      (f : ∀ k, (W k).object ⟶ V i),
      Sieve.ofArrows (fun k => (W k).object) f ∈ J (V i) ∧
      ∀ k, ∃ (m : ℕ) (s : Fin m → Z.val.obj (op (W k).object)),
        LocallySpans H (fun j => p.val.app (op (W k).object) (s j)) := by
    obtain ⟨S,hS,hs⟩ := locallySpanningLifts
      (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) p (V i)
    let T := Over.mk (𝟙 (V i))
    obtain ⟨n, W, j, hw, ha, hj⟩ := affineSlice_finiteAffineSubcover X.X hX (V i) (haff i)
        ((Sieve.overEquiv T).symm S) (J.overEquiv_symm_mem_over T S hS)
    let U : Fin n → AffineEtaleChart X.X := fun k => by
      let B := ((isAffineEtaleObject_iff _).mp (ha k)).choose
      haveI : IsAffine B := ((isAffineEtaleObject_iff _).mp (ha k)).choose_spec.1
      exact ⟨⟨(W k).left,B,((isAffineEtaleObject_iff _).mp (ha k)).choose_spec.2.some⟩,
        _, B.isoSpec⟩
    exact ⟨n,U,fun k => (j k).left, (J.ofArrows_mem_over_iff W j).mp hw,
      fun k => hs _ (j k).left (hj k)⟩
  choose n W f hw hs using localCover
  refine ⟨Σ i, Fin (n i),inferInstance,fun q => W q.1 q.2,?_, fun q => hs q.1 q.2⟩
  exact Stacks.Sites.coversTop_bind hcov (Y := fun i k => (W i k).object) f hw

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- On a finite type complex Deligne–Mumford stack let C represent a perfect object of amplitude [−1,0]. There are finitely many sections of its degree zero cycles over affine étale charts whose homology classes detect equality of maps out of the zeroth homology sheaf. -/
theorem affineCycleGenerators {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {K : DerivedCategory (DifferentialStackModules X.X)}
    (C : CochainComplex (DifferentialStackModules X.X) ℤ)
    (m : DerivedCategory.Q.obj C ≅ K) (hK : PerfectAmplitudeComplex X.X hX K) :
    ∃ (n : ℕ) (U : Fin n → AffineEtaleChart X.X)
      (s : ∀ i, (C.cycles 0).val.obj (op (U i).object)),
      ∀ (W : DifferentialStackModules X.X) (g h : C.homology 0 ⟶ W),
        (∀ i, (C.homologyπ 0 ≫ g).val.app (op (U i).object) (s i) =
          (C.homologyπ 0 ≫ h).val.app (op (U i).object) (s i)) → g = h := by
  classical
  have : (C.homology 0).IsFiniteType := finiteTypeHomologyZero hX C m hK
  obtain ⟨I,hI,U,hcov,h⟩ := finiteAffineLiftCover (X:=X) hX hft (C.homologyπ 0)
  choose n s hs using h
  let e := Fintype.equivFin (Σ i, Fin (n i))
  refine ⟨_,fun j => U (e.symm j).1,fun j => s _ (e.symm j).2,?_⟩
  intro W g h eq
  let R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)
  apply Stacks.SheafOfModules.hom_ext_of_coversTop (R := R) hcov
  intro i
  apply hom_ext_of_locallySpans (R:=R) _ (hs i) g h
  intro k
  have H (z : Σ i, Fin (n i)) :
      (C.homologyπ 0 ≫ g).val.app (op (U z.1).object) (s _ z.2) =
      (C.homologyπ 0 ≫ h).val.app (op (U z.1).object) (s _ z.2) := by
    obtain ⟨j,rfl⟩ := e.symm.surjective z
    exact eq j
  exact H ⟨i,k⟩

end HodgeAtoms
