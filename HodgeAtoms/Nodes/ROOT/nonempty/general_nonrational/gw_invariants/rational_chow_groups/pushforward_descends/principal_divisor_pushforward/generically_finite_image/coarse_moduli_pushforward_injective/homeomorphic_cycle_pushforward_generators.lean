module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_space_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open IntegralSubstack

/-- A proper map to an algebraic space inducing a homeomorphism on points takes distinct integral
cycle generators to nonzero multiples of distinct generators in the same dimension. -/
@[blueprint "homeomorphic_cycle_pushforward_generators"]
theorem cyclePushforward_generators_of_pointsHomeomorph {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (π : StackOver.Hom Z (StackOver.ofAlgSpace M))
    (hπ : IsProperMorphismDMStacks hZ hM π)
    (e : @Homeomorph (dmFiniteTypeProperStacks.points Z.X) (Points M.left.obj)
      (dmFiniteTypeProperStacks.pointsTopology Z.X) inferInstance)
    (he :
      ∀ a : StackFieldPoint Z.X.toSchPseudofunctor,
        e (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
          (Points.mk ⟨a.S, a.isSpecOfField,
            pt M.left.obj ((π.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩ : Points M.left.obj)) (k : ℤ) :
    let source := {W : IntegralClosedSubstack Z //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    let target := {V : IntegralClosedSubstack (StackOver.ofAlgSpace M) //
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    ∃ (v : source → target) (c : source → ℚ),
      Function.Injective v ∧ (∀ w, c w ≠ 0) ∧
      ∀ w, cyclePushforward hZ hM π hπ k (Finsupp.single w 1) = Finsupp.single (v w) (c w) := by
  classical
  dsimp only
  let source := {W : IntegralClosedSubstack Z //
    W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
  let target := {V : IntegralClosedSubstack (StackOver.ofAlgSpace M) //
    V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
  choose V r d hr hcomp hdense hdegree hsingle hzero using
    (fun w : source => cyclePushforward_single_spec hZ hM π hπ k w)
  let Y := StackOver.ofAlgSpace M
  let (X : StackInGroupoids.{u}) : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
    dmFiniteTypeProperStacks.pointsTopology X
  obtain ⟨eM, heM⟩ := points_space_agreement_homeomorph M.left
  let E := e.trans eM
  have hsupport (w : source) :
      Set.range (V w).W.pointsMap = Set.range (E ∘ w.1.W.pointsMap) := by
    let i := w.1.W.pointsMap
    let j := (V w).W.pointsMap
    obtain ⟨f, _, hf⟩ := exists_continuous_points_map_mk
      (show StackInGroupoids.Hom w.1.W.toStack (V w).W.toStack from (r w).left)
    have hdf : DenseRange f := by
      apply (hdense w).mono
      rintro y ⟨a, rfl⟩
      exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩, hf a⟩
    have hmaps : j ∘ f = E ∘ i := by
      funext x
      induction x using Quot.ind with
      | mk a =>
        rcases a with ⟨S, hS, x⟩
        let b : StackFieldPoint w.1.W.toStack.toSchPseudofunctor := ⟨S, hS, x⟩
        let bZ : StackFieldPoint Z.X.toSchPseudofunctor := ⟨b.S, b.isSpecOfField, b.x.obj⟩
        change j (f (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩)) =
          eM (e (Quot.mk _ ⟨bZ.S, bZ.isSpecOfField, bZ.x⟩))
        rw [hf b, he bZ, heM]
        obtain ⟨iso⟩ := hcomp w
        refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        let m : (((r w).left.app ⟨op b.S⟩).toFunctor.obj b.x).obj ⟶
            (π.left.app ⟨op b.S⟩).toFunctor.obj bZ.x :=
          (iso.hom.as.app ⟨op b.S⟩).toNatTrans.app b.x
        have hm := (Y.X.isGroupoid b.S).all_isIso m
        exact (Y.X.toSchPseudofunctor.map (𝟙 b.S).op.toLoc).toFunctor.mapIso
          (@asIso _ _ _ _ m hm)
    have hj : Continuous j := (V w).W.pointsMap_embedding.continuous
    have hclosed : IsClosed (Set.range (E ∘ i)) := by
      rw [Set.range_comp]
      exact E.isClosedMap _ w.1.W.pointsMap_isClosed_range
    change Set.range j = Set.range (E ∘ i)
    apply le_antisymm
    · have himage : j '' Set.range f = Set.range (E ∘ i) :=
        (Set.range_comp j f).symm.trans (congrArg Set.range hmaps)
      have hclosure := image_closure_subset_closure_image (s := Set.range f) hj
      rw [hdf.closure_eq, Set.image_univ, himage] at hclosure
      exact hclosure.trans hclosed.closure_eq.le
    · rw [← hmaps]
      exact Set.range_comp_subset_range f j
  have hdimPoints {X : StackOver (Spec (CommRingCat.of K))}
      (W : IntegralClosedSubstack X) :
      topologicalKrullDim (dmFiniteTypeProperStacks.points W.W.toStack) = W.dimension := by
    let a := selectedCoarseDenseAffineOpen X W
    obtain ⟨ea, _⟩ := coarseMap_pointsHomeomorph
      (Z := W.W.toStackOver X) ⟨a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1⟩
      a.1 a.2.1 a.2.2.2.2.2.2.2.1
    exact (ea.isHomeomorph.topologicalKrullDim_eq _).trans (selectedCoarseSpace_dimension X W)
  have hdim (w : source) : (V w).dimension = w.1.dimension := by
    let i := (E.isEmbedding.comp w.1.W.pointsMap_embedding).toHomeomorph
    let j := (V w).W.pointsMap_embedding.toHomeomorph
    let hw := (j.trans (Homeomorph.setCongr (hsupport w))).trans i.symm
    exact (hdimPoints (V w)).symm.trans
      ((hw.isHomeomorph.topologicalKrullDim_eq _).trans (hdimPoints w.1))
  let v (w : source) : target := ⟨V w, (hdim w).trans w.2.1, w.2.2⟩
  let c (w : source) : ℚ :=
    (d w : ℚ) * (genericStabilizerOrder (StackOver.ofAlgSpace M) (V w) : ℚ) /
      (genericStabilizerOrder Z w.1 : ℚ)
  have hle (W W' : IntegralClosedSubstack Z)
      (hs : Set.range W.W.pointsMap ⊆ Set.range W'.W.pointsMap) : W.W ≤ W'.W := by
    apply ClosedSubstack.le_iff.mpr
    intro T x hx
    refine IntegralClosedSubstack.map_mem_of_fieldPoints W (W.W.inclusionOver Z).left W'.W
      (fun a => ?_) T ⟨x, hx⟩
    have hmem : W.W.pointsMap (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        Set.range W'.W.pointsMap := hs ⟨_, rfl⟩
    obtain ⟨q, hq⟩ := hmem
    induction q using Quot.ind with
    | mk b =>
      exact W'.W.mem_of_points_eq ⟨a.S, a.isSpecOfField, a.x.obj⟩
        ⟨b.S, b.isSpecOfField, b.x.obj⟩ hq.symm b.x.property
  have hext (W W' : IntegralClosedSubstack Z) (hW : W.W = W'.W)
      (hd : W.dimension = W'.dimension) : W = W' := by
    cases W
    cases W'
    cases hW
    cases hd
    rfl
  have hinj : Function.Injective v := by
    intro w w' h
    have hV : V w = V w' := congrArg Subtype.val h
    have hRange := (hsupport w).symm.trans
      ((congrArg (fun A : IntegralClosedSubstack Y => Set.range A.W.pointsMap) hV).trans
        (hsupport w'))
    rw [Set.range_comp, Set.range_comp] at hRange
    have hww := Set.image_injective.mpr E.injective hRange
    exact Subtype.ext (hext w.1 w'.1 (le_antisymm
      (hle w.1 w'.1 hww.le) (hle w'.1 w.1 hww.ge)) (w.2.1.trans w'.2.1.symm))
  have hne (w : source) : c w ≠ 0 := by
    obtain ⟨A, B, g, hA, hB, hg, f, jA, jB, hf, hcomm, hAa, hAn, hBa, hBn,
      hjA, hjAd, hjB, hjBd, hsq, hfin⟩ :=
      compatibleDenseAffineOpens w.1 (V w) (r w) (hr w) (hdense w)
    let : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
    have : FiniteDimensional B.functionField A.functionField := hfin (hdim w).symm
    have hcoarse : HasCoarseDegree w.1 (V w) (r w)
        (Module.finrank B.functionField A.functionField) :=
      ⟨A, B, g, hA, hB, hg, f, jA, jB, hf, hcomm, hAa, hAn, hBa, hBn,
        hjA, hjAd, hjB, hjBd, hsq, rfl⟩
    have hd := HasCoarseDegree.unique ⟨Iso.refl _⟩ (hdegree w) hcoarse
    have hdpos : 0 < d w := hd ▸ Module.finrank_pos
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast hdpos.ne')
      (by exact_mod_cast (genericStabilizerOrder_pos _ (V w)).ne'))
      (by exact_mod_cast (genericStabilizerOrder_pos Z w.1).ne')
  exact ⟨v, c, hinj, hne, fun w => hsingle w (v w).2⟩

end HodgeAtoms.Stack
