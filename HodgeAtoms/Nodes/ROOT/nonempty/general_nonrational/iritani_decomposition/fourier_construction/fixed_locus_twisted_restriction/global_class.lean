module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.slice_formula_for_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.identify_slice
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_class
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.def.chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Stabilize the given universal obstruction arrow globally without
changing its presentation or its virtual class. -/
theorem bigJFixed_global_class
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {B C : StackInGroupoids.{0}}
    (p : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (q : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (T : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F))
    (d : ℕ) [SmoothOfRelativeDimension d Y.structureMap]
    (H : ∀ U : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom
      (stableMapDMRealization Y n β).X D → StackInGroupoids.Hom E D → Prop,
      U p q → stableMapUniversalSquareWith Y n β (some U)) :
    let X := stableMapDMRealization Y n β
    let hX : IsSeparatedDMFiniteType X := ⟨T.hM, T.hSep, T.hFT⟩
    let B' : StackOver (Spec (.of ℂ)) := ⟨B,T.b⟩
    let g : StackOver.Hom X B' := StackOver.Hom.mk' p (fun U x => by
      rw [← T.hpOver]
      exact StackOver.Hom.str_app T.pOver U x)
    ∃ (r s : ℕ) (E : RelativePerfectObstructionTheory p T.hM T.hB)
      (h : E.presentation = T.pot.presentation)
      (a : DerivedCategory.Q.obj E.resolution ≅ DerivedCategory.Q.obj T.pot.resolution)
      (W : BehrendFantechiConeWitness hX T.hB_dim g E r s),
      a.hom ≫ T.pot.morphism = E.morphism ≫
        eqToHom (congrArg (fun P => P.cotangentObject T.hM T.hB) h) ∧
      E.HasRanks r s ∧ (s : ℤ) - r = (d : ℤ) + (tangentFirstChernClass Y.over d).2.2 β ∧
      behrendFantechiVirtualClass hX T.hB_dim g E W =
        virtualFundamentalClass Y n β ((n : ℤ) - 3 + s - r) := by
  classical
  intro X hX B' g
  obtain ⟨⟨ι,fin,A,hA,_,r,s,E,W,hp⟩,_⟩ :=
    sliceFormulaForData Y d n β X rfl p q _ _ _ _
      ⟨p, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ T
  obtain ⟨a,b,F,h,i,hi,rank,diff⟩ :=
    pot_hasRanks_stabilization_partition hX T.hB_dim g T.pot A hA r s E
      (fun j => ⟨_,(hp j).1⟩) (fun j => (W j).geometry.ranks)
      ((d : ℤ) + (tangentFirstChernClass Y.over d).2.2 β) (fun j => (hp j).2)
  obtain ⟨J⟩ := relativeBehrendFantechiConePresentation hX T.hB_dim g F
    (RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks hX T.hB_dim g F rank)
  refine ⟨a,b,F,h,i,J,hi,rank,diff,?_⟩
  obtain ⟨κ,fin',P,hP,hj,hs⟩ := bigJFixed_slice_restriction p q T d H
  rw [rationalChow_eq_sum_partition hX P hP hj _ (behrendFantechiVirtualClass hX T.hB_dim g F J),
    rationalChow_eq_sum_partition hX P hP hj _ (virtualFundamentalClass Y n β _)]
  refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
  let Z := P.piece l
  let j := Z.inclusionOver X
  by_cases ne : Nonempty (GeometricPoint (Z.toStackOver X).X)
  · obtain ⟨u,v,f,e,G,V,⟨pull⟩,hr,hw⟩ := hs l
    have compat : T.pot.IsBaseChangeCompatible G j.left (𝟙 B) e :=
      ⟨pull.comparison,pull.commutes⟩
    have comp := RelativePerfectObstructionTheory.IsBaseChangeCompatible.of_source_iso h i hi compat
    have eq := (hr ne).trans diff.symm
    have cmp := bigJFixed_open_class hX (hP l) T.hB_dim j (P.isOpen l) g f e F G J V comp eq
    have shift : ∀ (k : ℤ) (hk : (n : ℤ) - 3 + v - u = k),
        openChowRestriction (hP l) hX j (P.isOpen l) k (virtualFundamentalClass Y n β k) =
          rationalChowReindex hk (behrendFantechiVirtualClass (hP l) T.hB_dim f G V) := by
      rintro _ rfl
      rw [rationalChowReindex_rfl]
      exact hw
    exact cmp.trans (shift ((n : ℤ) - 3 + b - a) (by omega)).symm
  · let := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ ne
    let := rationalChowGroup_subsingleton_of_isEmpty (Z.toStackOver X).X ((n : ℤ) - 3 + b - a)
    exact Subsingleton.elim _ _

end HodgeAtoms
