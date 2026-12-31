module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.segre_operation_total
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.segre_operation_total.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.c1_commutation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleStack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack








universe u

/-- Descent for the Segre Whitney identity along a projective bundle: if the graded Segre
identity holds for the pulled-back modules `π^*E', π^*E, π^*E''` on `P(E'')`, then it holds
for `E', E, E''` on `Y`. The proof applies the identity on `P(E'')` to
`ξ^{r''-1} ∩ π^*α` and pushes forward along `π`, using pullback and pushforward naturality
of the Segre operations and `π_*(ξ^{r''-1} ∩ π^*α) = α`. -/
theorem segreWhitney_descent_dm_stacks
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (E' E E'' : StackFiniteLocallyFreeModule Y.X) (r' r n : ℕ)
    (hE' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E'.pullback x).rank t = r')
    (hE : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (hE'' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E''.pullback x).rank t = n + 1)
    (hident :
      let E''_et := stackFiniteLocallyFree_toEtale E''
      let hE''_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE''
      let P := stackProjectiveBundleStack Y hY.1 E''_et hE''_et
      let π := stackProjectiveBundleProj Y hY.1 E''_et hE''_et
      let hP : IsDeligneMumford (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack P ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
        ⟨stackProjectiveBundle_isDeligneMumford hY.1 E''_et hE''_et,
          HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 E''_et hE''_et,
          stackProjectiveBundle_isFiniteType hY.1 hY.2.2 E''_et hE''_et⟩
      ∀ (k : ℕ) (m : ℤ) (β : rationalChowGroup P.X m),
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup P.X d) (m - (k : ℤ))
            ((segreOperationsDMStacks P hP (stackFiniteLocallyFree_pullback π.left E) r
              (fun x t => hE ((Pseudofunctor.CoGrothendieck.map π.left).obj x) t)).2 k m β) =
          ∑ p ∈ Finset.antidiagonal k,
            DirectSum.lof ℚ ℤ (fun d => rationalChowGroup P.X d)
                (m - (p.2 : ℤ) - (p.1 : ℤ))
              ((segreOperationsDMStacks P hP (stackFiniteLocallyFree_pullback π.left E') r'
                (fun x t => hE' ((Pseudofunctor.CoGrothendieck.map π.left).obj x) t)).2 p.1
                  (m - (p.2 : ℤ))
                ((segreOperationsDMStacks P hP (stackFiniteLocallyFree_pullback π.left E'') (n + 1)
                  (fun x t => hE'' ((Pseudofunctor.CoGrothendieck.map π.left).obj x) t)).2 p.2 m β))) :
    ∀ (k : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m),
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
          ((segreOperationsDMStacks Y hY E r hE).2 k m γ) =
        ∑ p ∈ Finset.antidiagonal k,
          DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d)
              (m - (p.2 : ℤ) - (p.1 : ℤ))
            ((segreOperationsDMStacks Y hY E' r' hE').2 p.1 (m - (p.2 : ℤ))
              ((segreOperationsDMStacks Y hY E'' (n + 1) hE'').2 p.2 m γ)) := by
  classical
  have hP : IsDeligneMumford (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) :=
    ⟨stackProjectiveBundle_isDeligneMumford hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE''),
      HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE''),
      stackProjectiveBundle_isFiniteType hY.1 hY.2.2 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')⟩
  have hpProper : IsProperMorphismDMStacks hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) :=
    stackProjectiveBundle_isProper hY (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')
  have hpFlat : IsFlatMorphismDMStacks (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left :=
    stackProjectiveBundle_isFlat hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')
  have hpDim : IsPureRelativeDimensionDMStacks (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left n :=
    stackProjectiveBundle_isPureRelativeDimension hY.1 (stackFiniteLocallyFree_toEtale E'') (Nat.succ_pos n) (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X.toSchPseudofunctor) (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) :=
    etaleModuleHasRank_one_isInvertible (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting)
      (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting 1 (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting_rank_eq)
  have hπE' : ∀ (x : (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left E').pullback x).rank t = r' :=
    fun x t => hE' ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left).obj x) t
  have hπE : ∀ (x : (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left E).pullback x).rank t = r :=
    fun x t => hE ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left).obj x) t
  have hπE'' : ∀ (x : (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left E'').pullback x).rank t = n + 1 :=
    fun x t => hE'' ((Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left).obj x) t
  -- Generic cast commutations (by cases on the index equality).
  have hidZ : ∀ (Z : StackOver (Spec (CommRingCat.of K))) {a b : ℤ} (h : a = b)
      (x : rationalChowGroup Z.X a),
      ((h ▸ (LinearMap.id : rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X a) :
        rationalChowGroup Z.X a →ₗ[ℚ] rationalChowGroup Z.X b) x) =
        cast (congrArg (rationalChowGroup Z.X) h) x := by
    intro Z a b h x
    cases h
    rfl
  have hcast0Z : ∀ (Z : StackOver (Spec (CommRingCat.of K))) {a b : ℤ} (h : a = b),
      cast (congrArg (rationalChowGroup Z.X) h) (0 : rationalChowGroup Z.X a) = 0 := by
    intro Z a b h
    cases h
    rfl
  have hlofcastZ : ∀ (Z : StackOver (Spec (CommRingCat.of K))) {a b : ℤ} (h : a = b)
      (x : rationalChowGroup Z.X a),
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Z.X d) b
          (cast (congrArg (rationalChowGroup Z.X) h) x) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Z.X d) a x := by
    intro Z a b h x
    cases h
    rfl
  have hlofInj : ∀ (Z : StackOver (Spec (CommRingCat.of K))) (i : ℤ),
      Function.Injective (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Z.X d) i) := by
    intro Z i x y hxy
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at hxy
    change DFinsupp.single i x = DFinsupp.single i y at hxy
    rcases (DFinsupp.single_eq_single_iff i i x y).1 hxy with ⟨-, h⟩ | ⟨hx, hy⟩
    · exact eq_of_heq h
    · rw [hx, hy]
  have hcastSegre2 : ∀ (Z : StackOver (Spec (CommRingCat.of K)))
      (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (F : StackFiniteLocallyFreeModule Z.X) (rr : ℕ)
      (hF : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = rr) (j : ℕ) {a b : ℤ} (h : a = b)
      (x : rationalChowGroup Z.X a),
      (segreOperationsDMStacks Z hZ F rr hF).2 j b
          (cast (congrArg (rationalChowGroup Z.X) h) x) =
        cast (congrArg (rationalChowGroup Z.X) (congrArg (fun z => z - (j : ℤ)) h))
          ((segreOperationsDMStacks Z hZ F rr hF).2 j a x) := by
    intro Z hZ F rr hF j a b h x
    cases h
    rfl
  have hcastS : ∀ (Z : StackOver (Spec (CommRingCat.of K)))
      (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (F : StackFiniteLocallyFreeModule Z.X) (rr : ℕ)
      (hF : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = rr) (e : ℕ) {a b : ℤ} (h : a = b)
      (x : rationalChowGroup Z.X a),
      (segreOperationsDMStacks Z hZ F rr hF).1 e b
          (cast (congrArg (rationalChowGroup Z.X) h) x) =
        cast (congrArg (rationalChowGroup Z.X)
            (congrArg (fun z => z + (rr : ℤ) - 1 - (e : ℤ)) h))
          ((segreOperationsDMStacks Z hZ F rr hF).1 e a x) := by
    intro Z hZ F rr hF e a b h x
    cases h
    rfl
  have hcoeff2 : ∀ (Z : StackOver (Spec (CommRingCat.of K)))
      (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (F : StackFiniteLocallyFreeModule Z.X) (nn : ℕ)
      (hF : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = nn + 1) (j : ℕ) (a : ℤ)
      (x : rationalChowGroup Z.X a),
      (segreOperationsDMStacks Z hZ F (nn + 1) hF).2 j a x =
        cast (congrArg (rationalChowGroup Z.X)
            (by push_cast; ring : a + ((nn + 1 : ℕ) : ℤ) - 1 - ((nn + j : ℕ) : ℤ) =
              a - (j : ℤ)))
          ((segreOperationsDMStacks Z hZ F (nn + 1) hF).1 (nn + j) a x) := by
    intro Z hZ F nn hF j a x
    dsimp only [segreOperationsDMStacks]
    simp only [LinearMap.comp_apply, hidZ]
  have hz0 : ∀ (Z : StackOver (Spec (CommRingCat.of K)))
      (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (F : StackFiniteLocallyFreeModule Z.X) (r : ℕ)
      (hF : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r) (b : ℤ) (x : rationalChowGroup Z.X b),
      (segreOperationsDMStacks Z hZ F r hF).2 0 b x =
        cast (congrArg (rationalChowGroup Z.X) (by simp : b = b - ((0 : ℕ) : ℤ))) x := by
    intro Z hZ F r hF b x
    rw [segreOperationsDMStacks_zero_eq_id Z hZ F r hF b]
    exact hidZ Z _ _
  have hzsucc : ∀ (Z : StackOver (Spec (CommRingCat.of K)))
      (hZ : IsDeligneMumford Z.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
      (F : StackFiniteLocallyFreeModule Z.X)
      (hF : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = 0) (i : ℕ) (b : ℤ) (x : rationalChowGroup Z.X b),
      (segreOperationsDMStacks Z hZ F 0 hF).2 (i + 1) b x = 0 := by
    intro Z hZ F hF i b x
    rw [segreOperationsDMStacks_zero_succ_eq_zero Z hZ F hF i b, LinearMap.zero_apply]
  have hcastPush : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X a),
      chowProperPushforward K b hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper
          (cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X) h) x) =
        cast (congrArg (rationalChowGroup Y.X) h)
          (chowProperPushforward K a hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper x) := by
    intro a b h x
    cases h
    rfl
  have hcastPull : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup Y.X a),
      rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim b
          (cast (congrArg (rationalChowGroup Y.X) h) x) =
        cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X) (congrArg (· + (n : ℤ)) h))
          (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim a x) := by
    intro a b h x
    cases h
    rfl
  have hcastC1P : ∀ {a b : ℤ} (h : a = b) (x : rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X a),
      firstChernChowOperation (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) b (cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X) h) x) =
        cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X) (congrArg (fun z => z - 1) h))
          (firstChernChowOperation (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) a x) := by
    intro a b h x
    cases h
    rfl
  have hcastIterP : ∀ (t : ℕ) {a b : ℤ} (h : a = b) (x : rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X a),
      firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t b
          (cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X) h) x) =
        cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X) (congrArg (fun z => z - (t : ℤ)) h))
          (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t a x) := by
    intro t a b h x
    cases h
    rfl
  have hiter0P : ∀ (a : ℤ) (x : rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X a),
      firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) 0 a x =
        cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X) (by simp : a = a - ((0 : ℕ) : ℤ))) x := by
    intro a x
    simp only [firstChernChowOperationIter]
    exact hidZ (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) _ _
  have hiterSuccP : ∀ (t : ℕ) (a : ℤ) (x : rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X a),
      firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) (t + 1) a x =
        cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X)
            (by push_cast; ring : a - (t : ℤ) - 1 = a - ((t + 1 : ℕ) : ℤ)))
          (firstChernChowOperation (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) (a - (t : ℤ))
            (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t a x)) := by
    intro t a x
    simp only [firstChernChowOperationIter, LinearMap.comp_apply]
    exact hidZ (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) _ _
  -- The unindexed Segre operation `S_n(E'')` as a pushforward (definition unfolding).
  have hSraw : ∀ (a : ℤ) (δ : rationalChowGroup Y.X a),
      (segreOperationsDMStacks Y hY E'' (n + 1) hE'').1 n a δ =
        cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; ring : a + (n : ℤ) - (n : ℤ) =
              a + ((n + 1 : ℕ) : ℤ) - 1 - (n : ℤ)))
          (chowProperPushforward K (a + (n : ℤ) - (n : ℤ)) hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper
            (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) n (a + (n : ℤ))
              (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim a δ))) := by
    intro a δ
    have hrfl : (segreOperationsDMStacks Y hY E'' (n + 1) hE'').1 n a δ =
        (((by push_cast; ring : a + (n : ℤ) - (n : ℤ) =
            a + ((n + 1 : ℕ) : ℤ) - 1 - (n : ℤ)) ▸
          (LinearMap.id : rationalChowGroup Y.X (a + (n : ℤ) - (n : ℤ)) →ₗ[ℚ]
            rationalChowGroup Y.X (a + (n : ℤ) - (n : ℤ))) :
          rationalChowGroup Y.X (a + (n : ℤ) - (n : ℤ)) →ₗ[ℚ]
            rationalChowGroup Y.X (a + ((n + 1 : ℕ) : ℤ) - 1 - (n : ℤ))).comp
          ((chowProperPushforward K (a + (n : ℤ) - (n : ℤ)) hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper).comp
            ((firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) n (a + (n : ℤ))).comp
              (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim a)))) δ := rfl
    simpa only [LinearMap.comp_apply, hidZ] using hrfl
  have hSrawLof : ∀ (a : ℤ) (δ : rationalChowGroup Y.X a),
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) ((a + (n : ℤ)) - (n : ℤ))
          (chowProperPushforward K ((a + (n : ℤ)) - (n : ℤ)) hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper
            (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) n (a + (n : ℤ))
              (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim a δ))) =
        DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) a δ := by
    intro a δ
    have h0 : (segreOperationsDMStacks Y hY E'' (n + 1) hE'').2 0 a δ =
        cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; ring : a + ((n + 1 : ℕ) : ℤ) - 1 - ((n + 0 : ℕ) : ℤ) =
              a - ((0 : ℕ) : ℤ)))
          ((segreOperationsDMStacks Y hY E'' (n + 1) hE'').1 n a δ) := by
      have h := hcoeff2 Y hY E'' n hE'' 0 a δ
      simpa using h
    rw [← hlofcastZ Y (show (a + (n : ℤ)) - (n : ℤ) =
        a + ((n + 1 : ℕ) : ℤ) - 1 - (n : ℤ) by push_cast; ring),
      ← hSraw a δ,
      ← hlofcastZ Y (show a + ((n + 1 : ℕ) : ℤ) - 1 - (n : ℤ) =
        a - ((0 : ℕ) : ℤ) by push_cast; ring),
      ← h0, segreOperationsDMStacks_zero_eq_id Y hY E'' (n + 1) hE'' a]
    simp only [hidZ, Nat.cast_zero, sub_zero]
    exact hlofcastZ Y (show a = a - ((0 : ℕ) : ℤ) by simp) δ
  have hpushiter : ∀ (a : ℤ) (δ : rationalChowGroup Y.X a),
      chowProperPushforward K ((a + (n : ℤ)) - (n : ℤ)) hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper
          (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) n (a + (n : ℤ))
            (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim a δ)) =
        cast (congrArg (rationalChowGroup Y.X)
          (show a = (a + (n : ℤ)) - (n : ℤ) by ring)) δ := by
    intro a δ
    apply hlofInj Y ((a + (n : ℤ)) - (n : ℤ))
    rw [hSrawLof, hlofcastZ Y (show a = (a + (n : ℤ)) - (n : ℤ) by ring) δ]
  -- Segre operations commute with pushforward along `(stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE''))` (indexed form).
  have hsegrePush : ∀ (F : StackFiniteLocallyFreeModule Y.X) (rr : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = rr)
      (hπF : ∀ (x : (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F).pullback x).rank t = rr)
      (j : ℕ) (a : ℤ) (γ : rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X a),
      chowProperPushforward K (a - (j : ℤ)) hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper
          ((segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F) rr
            hπF).2 j a γ) =
        (segreOperationsDMStacks Y hY F rr hF).2 j a
          (chowProperPushforward K a hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper γ) := by
    intro F rr hF hπF j a γ
    cases rr with
    | zero =>
      cases j with
      | zero =>
        erw [hz0 (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP _ 0 hπF a γ, hz0 Y hY F 0 hF a
          ((chowProperPushforward K a hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper) γ)]
        exact hcastPush (show a = a - ((0 : ℕ) : ℤ) by simp) γ
      | succ j =>
        erw [hzsucc (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP _ hπF j a γ,
          hzsucc Y hY F hF j a ((chowProperPushforward K a hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper) γ)]
        simp only [map_zero]
    | succ rr' =>
      apply hlofInj Y
      have hpp := segreOperations_properPushforward Y hY F (rr' + 1) hF a (rr' + j)
        (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper γ
      erw [hcoeff2 (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP _ rr' hπF j a γ,
        hcoeff2 Y hY F rr' hF j a ((chowProperPushforward K a hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper) γ),
        hcastPush (show a + ((rr' + 1 : ℕ) : ℤ) - 1 - ((rr' + j : ℕ) : ℤ) = a - (j : ℤ) by push_cast; ring), hpp]
  -- Segre operations commute with flat pullback along `(stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE''))` (indexed form).
  have hsegrePull : ∀ (F : StackFiniteLocallyFreeModule Y.X) (rr : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = rr)
      (hπF : ∀ (x : (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F).pullback x).rank t = rr)
      (j : ℕ) (a : ℤ) (δ : rationalChowGroup Y.X a),
      cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X)
          (show a - (j : ℤ) + (n : ℤ) = a + (n : ℤ) - (j : ℤ) by ring))
          (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim (a - (j : ℤ))
            ((segreOperationsDMStacks Y hY F rr hF).2 j a δ)) =
        (segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F) rr
          hπF).2 j (a + (n : ℤ))
          (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim a δ) := by
    intro F rr hF hπF j a δ
    cases rr with
    | zero =>
      cases j with
      | zero =>
        erw [hz0 Y hY F 0 hF a δ, hz0 (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP _ 0 hπF (a + (n : ℤ))
          ((rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim a) δ)]
        rw [hcastPull (show a = a - ((0 : ℕ) : ℤ) by simp) δ]
        simp only [cast_cast]
      | succ j =>
        erw [hzsucc Y hY F hF j a δ, hzsucc (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP _ hπF j (a + (n : ℤ))
          ((rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim a) δ)]
        simp only [map_zero]
        exact hcast0Z _ (show a - ((j + 1 : ℕ) : ℤ) + (n : ℤ) = a + (n : ℤ) - ((j + 1 : ℕ) : ℤ) by push_cast; ring)
    | succ rr' =>
      apply hlofInj (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE''))
      have hpb := segreOperations_projectiveBundlePullback Y hY F (rr' + 1) hF a (rr' + j)
        (Nat.succ_pos n) (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'') δ
      simp only [Nat.succ_sub_one, Nat.cast_succ, Nat.cast_add, Nat.cast_one] at hpb
      have hplain : (segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F) (rr' + 1)
            hπF).2 j (a + (n : ℤ))
          ((rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim a) δ) =
          cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X)
              (show (a - (j : ℤ)) + (n : ℤ) = a + (n : ℤ) - (j : ℤ) by ring))
            ((rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim (a - (j : ℤ)))
              ((segreOperationsDMStacks Y hY F (rr' + 1) hF).2 j a δ)) := by
        erw [hcoeff2 Y hY F rr' hF j a δ, hcastPull,
          hcoeff2 (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP _ rr' hπF j (a + (n : ℤ))
            ((rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim a) δ), ← hpb]
        simp
        all_goals (push_cast; ring)
      exact congrArg _ hplain.symm
  -- Unindexed Segre operations commute with `ξ`-iterates on `(stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE''))(E'')`.
  have hcommIter : ∀ (F : StackFiniteLocallyFreeModule Y.X) (rr : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = rr)
      (hπF : ∀ (x : (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F).pullback x).rank t = rr)
      (e t : ℕ) (a : ℤ) (γ : rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X a),
      (segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F) rr
          hπF).1 e (a - (t : ℤ))
          (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t a γ) =
        cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X)
            (show a + (rr : ℤ) - 1 - (e : ℤ) - (t : ℤ) =
              a - (t : ℤ) + (rr : ℤ) - 1 - (e : ℤ) by ring))
          (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t (a + (rr : ℤ) - 1 - (e : ℤ))
            ((segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F) rr
              hπF).1 e a γ)) := by
    intro F rr hF hπF e t
    induction t with
    | zero =>
      intro a γ
      erw [hiter0P, hcastS _ _ _ _ _ _ (show a = a - ((0 : ℕ) : ℤ) by simp) γ, hiter0P]
      simp only [cast_cast, Nat.cast_zero, sub_zero]
    | succ t ih =>
      intro a γ
      erw [hiterSuccP, hcastS _ _ _ _ _ _ (show a - (t : ℤ) - 1 = a - ((t + 1 : ℕ) : ℤ) by push_cast; ring) (firstChernChowOperation (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) (a - (t : ℤ)) (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t a γ))]
      have hc1comm := segreOperations_c1Commutation (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP
        (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F) rr hπF (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) (a - (t : ℤ)) e
        (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t a γ)
      have hstep : (segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F)
            rr hπF).1 e ((a - (t : ℤ)) - 1)
            (firstChernChowOperation (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) (a - (t : ℤ))
              (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t a γ)) =
          cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X)
              (show a - (t : ℤ) + (rr : ℤ) - 1 - (e : ℤ) - 1 =
                a - (t : ℤ) - 1 + (rr : ℤ) - 1 - (e : ℤ) by ring))
            (firstChernChowOperation (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) (a - (t : ℤ) + (rr : ℤ) - 1 - (e : ℤ))
              ((segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F)
                rr hπF).1 e (a - (t : ℤ))
                (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t a γ))) := by
        apply hlofInj (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE''))
        rw [hlofcastZ _ (show a - (t : ℤ) + (rr : ℤ) - 1 - (e : ℤ) - 1 =
            a - (t : ℤ) - 1 + (rr : ℤ) - 1 - (e : ℤ) by ring), ← hc1comm,
          hlofcastZ _ (show a - (t : ℤ) + (rr : ℤ) - 1 - (e : ℤ) - 1 =
            a - (t : ℤ) - 1 + (rr : ℤ) - 1 - (e : ℤ) by ring)]
      rw [hstep, ih, hcastC1P, hiterSuccP]
      simp
      all_goals ring_nf
  have hcommIter2 : ∀ (F : StackFiniteLocallyFreeModule Y.X) (nn : ℕ)
      (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = nn + 1)
      (hπF : ∀ (x : (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        ((stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F).pullback x).rank t = nn + 1)
      (j t : ℕ) (a : ℤ) (γ : rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X a),
      (segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F) (nn + 1)
          hπF).2 j (a - (t : ℤ)) (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t a γ) =
        cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X)
            (show a - (j : ℤ) - (t : ℤ) = a - (t : ℤ) - (j : ℤ) by ring))
          (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t (a - (j : ℤ))
            ((segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left F)
              (nn + 1) hπF).2 j a γ)) := by
    intro F nn hF hπF j t a γ
    erw [hcoeff2 (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP _ nn hπF j (a - (t : ℤ))
        (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) t a γ),
      hcoeff2 (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP _ nn hπF j a γ,
      hcommIter F (nn + 1) hF hπF (nn + j) t a γ, hcastIterP]
    simp only [cast_cast] <;> congr <;> first | ring_nf | rfl | (congr <;> first | ring_nf | rfl)
    all_goals (push_cast; ring)
  intro k m α
  set β : rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X m :=
    cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X)
        (show (m + (n : ℤ)) - (n : ℤ) = m by ring))
      (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) n (m + (n : ℤ))
        (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim m α)) with hβdef
  have hπβ : chowProperPushforward K m hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper β = α := by
    apply hlofInj Y m
    rw [hβdef, hcastPush (show (m + (n : ℤ)) - (n : ℤ) = m by ring),
      hlofcastZ Y (show (m + (n : ℤ)) - (n : ℤ) = m by ring)]
    exact hSrawLof m α
  have hinner : ∀ (j : ℕ),
      (segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left E'') (n + 1)
          hπE'').2 j m β =
        cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X)
            (show (m - (j : ℤ) + (n : ℤ)) - (n : ℤ) = m - (j : ℤ) by ring))
          (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) n (m - (j : ℤ) + (n : ℤ))
            (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim (m - (j : ℤ))
              ((segreOperationsDMStacks Y hY E'' (n + 1) hE'').2 j m α))) := by
    intro j
    erw [hβdef, hcastSegre2 _ _ _ _ _ _ (show (m + (n : ℤ)) - (n : ℤ) = m by ring),
      hcommIter2 E'' n hE'' hπE'' j n (m + (n : ℤ))
      (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim m α),
      ← hsegrePull E'' (n + 1) hE'' hπE'' j m α,
      hcastIterP n (show (m - (j : ℤ)) + (n : ℤ) = m + (n : ℤ) - (j : ℤ) by ring)]
    simp only [cast_cast] <;> first
      | exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)
      | ring
    all_goals ring
  have houter : ∀ (j1 j2 : ℕ),
      (segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left E') r'
          hπE').2 j1 (m - (j2 : ℤ))
          ((segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left E'')
            (n + 1) hπE'').2 j2 m β) =
        cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X)
            (show (m - (j2 : ℤ) - (j1 : ℤ) + (n : ℤ)) - (n : ℤ) =
              m - (j2 : ℤ) - (j1 : ℤ) by ring))
          (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) n (m - (j2 : ℤ) - (j1 : ℤ) + (n : ℤ))
            (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim (m - (j2 : ℤ) - (j1 : ℤ))
              ((segreOperationsDMStacks Y hY E' r' hE').2 j1 (m - (j2 : ℤ))
                ((segreOperationsDMStacks Y hY E'' (n + 1) hE'').2 j2 m α)))) := by
    intro j1 j2
    cases r' with
    | zero =>
      cases j1 with
      | zero =>
        erw [hinner j2, segreOperationsDMStacks_zero_eq_id (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP _ 0 hπE' _,
          segreOperationsDMStacks_zero_eq_id Y hY E' 0 hE' (m - (j2 : ℤ))]
        simp only [hidZ, Nat.cast_zero, sub_zero]
        rw [hcastPull, hcastIterP]
        simp only [cast_cast, Nat.cast_zero, sub_zero] <;> first
          | exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm)
          | ring
        all_goals ring
      | succ j1 =>
        erw [hinner j2, segreOperationsDMStacks_zero_succ_eq_zero (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP _ hπE' j1 _,
          segreOperationsDMStacks_zero_succ_eq_zero Y hY E' hE' j1 (m - (j2 : ℤ))]
        simp [hcast0Z]
    | succ r'' =>
      rw [hinner j2]
      erw [hcastSegre2 (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP _ (r'' + 1) hπE' j1 (show (m - (j2 : ℤ) + (n : ℤ)) - (n : ℤ) = m - (j2 : ℤ) by ring) (firstChernChowOperationIter (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY.1 E'' hE'').twisting) n (m - (j2 : ℤ) + (n : ℤ)) ((rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim (m - (j2 : ℤ))) ((segreOperationsDMStacks Y hY E'' (n + 1) hE'').2 j2 m α))),
        hcommIter2 E' r'' hE' hπE' j1 n
        (m - (j2 : ℤ) + (n : ℤ))
        (rationalChowFlatPullback hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpFlat n hpDim (m - (j2 : ℤ)) _),
        ← hsegrePull E' (r'' + 1) hE' hπE' j1 (m - (j2 : ℤ)) _,
        hcastIterP n (show (m - (j2 : ℤ) - (j1 : ℤ)) + (n : ℤ) = m - (j2 : ℤ) - (j1 : ℤ) + (n : ℤ) by ring)]
      simp only [cast_cast]
      apply eq_of_heq
      apply HEq.trans (cast_heq _ _)
      apply HEq.trans _ (cast_heq _ _).symm
      congr 1
      congr 1 <;> first | exact cast_heq _ _ | ring_nf | rfl | (push_cast; ring) | (congr <;> first | ring_nf | rfl | (push_cast; ring))
      all_goals (first | (rw [show (m - (j2 : ℤ) - (j1 : ℤ)) + (n : ℤ) = (m - (j2 : ℤ) + (n : ℤ)) - (j1 : ℤ) by ring]) | exact HEq.of_eq (congrArg (rationalChowGroup _ (by first | ring | (push_cast; ring)))) | (push_cast; ring) | ring_nf | exact cast_heq _ _ | rfl)
  have hcomp := hident k m β
  have hcomp' : (segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left E) r
        hπE).2 k m β =
      ∑ q ∈ (Finset.antidiagonal k).attach,
        cast (congrArg (rationalChowGroup (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).X)
            (show m - (q.1.2 : ℤ) - (q.1.1 : ℤ) = m - (k : ℤ) by
              have hp := Finset.mem_antidiagonal.1 q.2
              have hp' : (q.1.1 : ℤ) + (q.1.2 : ℤ) = (k : ℤ) := by exact_mod_cast hp
              omega))
          ((segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left E') r'
              hπE').2 q.1.1 (m - (q.1.2 : ℤ))
            ((segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left E'')
              (n + 1) hπE'').2 q.1.2 m β)) := by
    apply hlofInj (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) (m - (k : ℤ))
    rw [map_sum, Finset.sum_congr rfl
      (fun q _ => hlofcastZ (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) (show m - (q.1.2 : ℤ) - (q.1.1 : ℤ) = m - (k : ℤ) by
        have hp := Finset.mem_antidiagonal.1 q.2
        have hp' : (q.1.1 : ℤ) + (q.1.2 : ℤ) = (k : ℤ) := by exact_mod_cast hp
        omega) _)]
    exact hcomp.trans (Finset.sum_attach _ _).symm
  have step1 : DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
        ((segreOperationsDMStacks Y hY E r hE).2 k m α) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
        (chowProperPushforward K (m - (k : ℤ)) hP hY (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hpProper
          ((segreOperationsDMStacks (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')) hP (stackFiniteLocallyFree_pullback (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale E'') (stackFiniteLocallyFree_toEtale_hasRank hY.1 E'' (n + 1) hE'')).left E) r hπE).2 k m β)) := by
    congr 1
    rw [hsegrePush E r hE hπE k m β, hπβ]
  rw [step1, hcomp', map_sum, map_sum,
    ← Finset.sum_attach (Finset.antidiagonal k)
      (fun p => DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (p.2 : ℤ) - (p.1 : ℤ))
        (((segreOperationsDMStacks Y hY E' r' hE').2 p.1 (m - (p.2 : ℤ)))
          ((segreOperationsDMStacks Y hY E'' (n + 1) hE'').2 p.2 m α)))]
  apply Finset.sum_congr rfl
  intro q _
  rw [hcastPush (show m - (q.1.2 : ℤ) - (q.1.1 : ℤ) = m - (k : ℤ) by
        have hp := Finset.mem_antidiagonal.1 q.2
        have hp' : (q.1.1 : ℤ) + (q.1.2 : ℤ) = (k : ℤ) := by exact_mod_cast hp
        omega), houter,
    hcastPush (show (m - (q.1.2 : ℤ) - (q.1.1 : ℤ) + (n : ℤ)) - (n : ℤ) =
      m - (q.1.2 : ℤ) - (q.1.1 : ℤ) by ring), hpushiter,
    hlofcastZ Y (show m - (q.1.2 : ℤ) - (q.1.1 : ℤ) = m - (k : ℤ) by
        have hp := Finset.mem_antidiagonal.1 q.2
        have hp' : (q.1.1 : ℤ) + (q.1.2 : ℤ) = (k : ℤ) := by exact_mod_cast hp
        omega)]
  simp only [cast_cast]
  congr 1

end HodgeAtoms.Stack
