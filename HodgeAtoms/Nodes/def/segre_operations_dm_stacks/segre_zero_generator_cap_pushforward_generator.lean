module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_proper
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.proper_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_cover_degree
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_top_restriction
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_affine_framed
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Etale.StandardEtale
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Geometric core of the zeroth Segre value on a generator: whatever cycle represents the
`r'`-fold cap of the flat pullback of `[W]` along the projective bundle pushes forward to the
class of `[W]` in the rational cycle presentation. -/
@[blueprint "segre_zero_generator_cap_pushforward_generator"]
theorem segreZero_generator_cap_pushforward_generator
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpProper : IsProperMorphismDMStacks hP hY p :=
      stackProjectiveBundle_isProper hY F_et hF_et
    let hpFlat : IsFlatMorphismDMStacks p.left := stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpRelDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1) :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et hρ hF_et
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    let O1 := stackFiniteLocallyFree_toEtale taut.twisting
    letI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf P.X.toSchPseudofunctor) O1 :=
      etaleModuleHasRank_one_isInvertible O1
        (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1 taut.twisting_rank_eq)
    ∀ (m : ℤ) (W : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m})
      (Z : IntegralClosedSubstack P)
      (hZ : Z.dimension = WithBot.some (Int.toNat (m + ((ρ - 1 : ℕ) : ℤ)) : ℕ∞))
      (hmr : 0 ≤ m + ((ρ - 1 : ℕ) : ℤ))
      (hpull : flatPullbackCycleMap hP hY p hpFlat (ρ - 1) hpRelDim
        (flat_pullback_dimension_over_field K hP hY p hpFlat (ρ - 1) hpRelDim) m
        (Finsupp.single ⟨W.1, W.2.1, W.2.2⟩ 1) = Finsupp.single ⟨Z, hZ, hmr⟩ 1)
      (γ : rationalCycleGroupDMStack P hP.1 hP.2.1 hP.2.2
        (m + ((ρ - 1 : ℕ) : ℤ) - ((ρ - 1 : ℕ) : ℤ)))
      (hγ : firstChernChowOperationIter P hP O1 (ρ - 1) (m + ((ρ - 1 : ℕ) : ℤ))
          ((rationalChowQuotientComparison P hP (m + ((ρ - 1 : ℕ) : ℤ))).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZ, hmr⟩ 1))) =
        (rationalChowQuotientComparison P hP
          (m + ((ρ - 1 : ℕ) : ℤ) - ((ρ - 1 : ℕ) : ℤ))).exists.choose
          (Submodule.Quotient.mk γ)),
      (rationalEquivalenceSubspace K Y hY
        (m + ((ρ - 1 : ℕ) : ℤ) - ((ρ - 1 : ℕ) : ℤ))).mkQ
        (cyclePushforward hP hY p hpProper
          (m + ((ρ - 1 : ℕ) : ℤ) - ((ρ - 1 : ℕ) : ℤ)) γ) =
      cast (congrArg
        (fun n : ℤ => rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 n ⧸
          rationalEquivalenceSubspace K Y hY n)
        (by push_cast; omega : m = m + ((ρ - 1 : ℕ) : ℤ) - ((ρ - 1 : ℕ) : ℤ)))
        ((rationalEquivalenceSubspace K Y hY m).mkQ
          (Finsupp.single ⟨W.1, W.2.1, W.2.2⟩ (1 : ℚ))) := by
  classical
  cases ρ with
  | zero => simp at hρ
  | succ r' =>
    intro F_etPS hF_etPS P p hP hpProper hpFlat hpRelDim taut O1 m W Z hZ hmr hpull γ hγ
    have hCore : (segreOperationsDMStacks Y hY F (r' + 1) hF).1 r' m
        ((rationalChowQuotientComparison Y hY m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨W.1, W.2.1, W.2.2⟩ (1 : ℚ)))) =
        cast (congrArg (rationalChowGroup Y.X)
          (by push_cast; omega :
            m = m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ)))
          ((rationalChowQuotientComparison Y hY m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨W.1, W.2.1, W.2.2⟩ (1 : ℚ)))) := by
      obtain ⟨Zc, hZint, hTZ, _pW, _hpW, u, hu, _hfacW, WZ, hWZtop, hWZdim, a, ha, hpush⟩ :=
        segreZero_gen_cover_degree Y hY m W.2.2 W
      set EZ : rationalChowGroup
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))).X m :=
        (rationalChowQuotientComparison
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))) hTZ m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WZ, hWZdim, W.2.2⟩ (1 : ℚ))) with hEZdef
      set EYW : rationalChowGroup Y.X m :=
        (rationalChowQuotientComparison Y hY m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨W.1, W.2.1, W.2.2⟩ (1 : ℚ))) with hEYWdef
      obtain ⟨U, j, hj, _hUne, hUaff, hUint, hTU, g, hgOpen, hgFlat, hgDim, _hgind, WU, hWUtop,
        hWUdim, hinj, hpullclass⟩ :=
        segreZero_gen_top_restriction Zc hZint hTZ m W.2.2 WZ hWZtop hWZdim
      set EU : rationalChowGroup
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X m :=
        (rationalChowQuotientComparison
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))) hTU m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUdim, W.2.2⟩ (1 : ℚ))) with hEUdef
      set uF := stackFiniteLocallyFree_pullback u.left F with huFdef
      have huF : ∀ (x : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (uF.pullback x).rank t = r' + 1 :=
        fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
      set gF := stackFiniteLocallyFree_pullback g.left uF with hgFdef
      have hgF : ∀ (x : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (gF.pullback x).rank t = r' + 1 :=
        fun x t => huF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t
      have hFF : cast (congrArg (rationalChowGroup
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
            (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
          ((segreOperationsDMStacks
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))) hTU gF (r' + 1) hgF).1 r' m EU) = EU :=
        segreZero_gen_affine_framed (Over.mk (j ≫ Zc.hom)) hUint hUaff hTU m W.2.2 WU
          hWUtop hWUdim r' gF hgF
      obtain ⟨hgFlat', hgDim', hEq⟩ :=
        segreOperations_openImmersionPullback
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))) hTZ uF (r' + 1) huF
          m r' (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))) hTU g hgOpen
      have hEq' : ∀ γ : rationalChowGroup
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))).X m,
          cast (congrArg (rationalChowGroup
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
              (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) + ((0 : ℕ) : ℤ) =
                m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ)))
            (rationalChowFlatPullback hTU hTZ g hgFlat 0 hgDim
              (m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ))
              ((segreOperationsDMStacks
                  (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))) hTZ uF (r' + 1) huF).1 r' m γ)) =
          (segreOperationsDMStacks
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))) hTU gF (r' + 1) hgF).1 r' (m + ((0 : ℕ) : ℤ))
            (rationalChowFlatPullback hTU hTZ g hgFlat 0 hgDim m γ) := hEq
      have hcastEq : ∀ {X : StackOver (Spec (CommRingCat.of K))} {a b : ℤ} (h₁ h₂ : a = b)
          (x : rationalChowGroup X.X a),
          cast (congrArg (rationalChowGroup X.X) h₁) x =
            cast (congrArg (rationalChowGroup X.X) h₂) x := by
        intro X a b h₁ h₂ x
        cases h₁; cases h₂; rfl
      have hcastMerge : ∀ {X : StackOver (Spec (CommRingCat.of K))} {a b c : ℤ}
          (h₁ : a = b) (h₂ : b = c) (x : rationalChowGroup X.X a),
          cast (congrArg (rationalChowGroup X.X) h₂)
              (cast (congrArg (rationalChowGroup X.X) h₁) x) =
            cast (congrArg (rationalChowGroup X.X) (h₁.trans h₂)) x := by
        intro X a b c h₁ h₂ x; cases h₁; cases h₂; rfl
      have hcastOmega : ∀ {X : StackOver (Spec (CommRingCat.of K))} {a b c : ℤ}
          (h₁ : a = b) (h₂ : a = c) (x : rationalChowGroup X.X a),
          cast (congrArg (rationalChowGroup X.X) h₂) x =
            cast (congrArg (rationalChowGroup X.X) (show b = c by omega))
              (cast (congrArg (rationalChowGroup X.X) h₁) x) := by
        intro X a b c h₁ h₂ x
        cases h₁; cases h₂; rfl
      have hcastS : ∀ {X : StackOver (Spec (CommRingCat.of K))}
          (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
            dmFiniteTypeProperStacks.IsFiniteTypeStack X)
          (G : StackFiniteLocallyFreeModule X.X) (r : ℕ)
          (hG : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (G.pullback x).rank t = r)
          {p q : ℤ} (h : p = q) (x : rationalChowGroup X.X p),
          (segreOperationsDMStacks X hX G r hG).1 r' q
              (cast (congrArg (rationalChowGroup X.X) h) x) =
            cast (congrArg (rationalChowGroup X.X)
              (congrArg (fun z => z + (r : ℤ) - 1 - (r' : ℤ)) h))
              ((segreOperationsDMStacks X hX G r hG).1 r' p x) := by
        intro X hX G r hG p q h x; cases h; rfl
      have hcastPull : ∀ {p q : ℤ} (h : p = q) (x : rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))).X p),
          rationalChowFlatPullback hTU hTZ g hgFlat 0 hgDim q
              (cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))).X) h) x) =
            cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
              (congrArg (fun z => z + ((0 : ℕ) : ℤ)) h))
              (rationalChowFlatPullback hTU hTZ g hgFlat 0 hgDim p x) := by
        intro p q h x; cases h; rfl
      have hcastPush : ∀ {p q : ℤ} (h : p = q) (x : rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))).X p),
          chowProperPushforward K q hTZ hY u hu
              (cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))).X) h) x) =
            cast (congrArg (rationalChowGroup Y.X) h)
              (chowProperPushforward K p hTZ hY u hu x) := by
        intro p q h x; cases h; rfl
      have hST : cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))).X)
            (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
          ((segreOperationsDMStacks (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))) hTZ uF (r' + 1) huF).1 r' m EZ) = EZ := by
        apply hinj
        rw [hcastPull (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m)
          ((segreOperationsDMStacks (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))) hTZ uF (r' + 1) huF).1 r' m EZ), hpullclass]
        have h1 := hEq' EZ
        rw [hpullclass, hcastS hTU gF (r' + 1) hgF (by simp : m = m + ((0 : ℕ) : ℤ)) EU] at h1
        calc cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
                (congrArg (fun z => z + ((0 : ℕ) : ℤ))
                  (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m)))
              (rationalChowFlatPullback hTU hTZ g hgFlat 0 hgDim
                (m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ))
                ((segreOperationsDMStacks (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))) hTZ uF (r' + 1) huF).1 r' m EZ))
            = cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
                (show m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) =
                  m + ((0 : ℕ) : ℤ) by omega))
              (cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
                (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) + ((0 : ℕ) : ℤ) =
                  m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ)))
              (rationalChowFlatPullback hTU hTZ g hgFlat 0 hgDim
                (m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ))
                ((segreOperationsDMStacks (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))) hTZ uF (r' + 1) huF).1 r' m EZ))) :=
          (hcastOmega (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) + ((0 : ℕ) : ℤ) =
                m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ))
              (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) + ((0 : ℕ) : ℤ) =
                m + ((0 : ℕ) : ℤ)) _)
          _ = cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
                (show m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) =
                  m + ((0 : ℕ) : ℤ) by omega))
              (cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
                (congrArg (fun z => z + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ))
                  (by simp : m = m + ((0 : ℕ) : ℤ))))
              ((segreOperationsDMStacks (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))) hTU gF (r' + 1) hgF).1 r' m EU)) :=
            congrArg _ h1
          _ = cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
                (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) =
                  m + ((0 : ℕ) : ℤ)))
              ((segreOperationsDMStacks (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))) hTU gF (r' + 1) hgF).1 r' m EU) :=
            hcastMerge (congrArg (fun z => z + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ))
                (by simp : m = m + ((0 : ℕ) : ℤ)))
              (show m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) =
                m + ((0 : ℕ) : ℤ) by omega) _
          _ = cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
                (by simp : m = m + ((0 : ℕ) : ℤ)))
              (cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
                (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
              ((segreOperationsDMStacks (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))) hTU gF (r' + 1) hgF).1 r' m EU)) :=
            (hcastOmega (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m)
              (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) =
                m + ((0 : ℕ) : ℤ)) _)
          _ = cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ Zc.hom)))).X)
                (by simp : m = m + ((0 : ℕ) : ℤ))) EU := by
            rw [hFF]
      have hprop : chowProperPushforward K (m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ))
            hTZ hY u hu
            ((segreOperationsDMStacks (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))) hTZ uF (r' + 1) huF).1 r' m EZ) =
          (segreOperationsDMStacks Y hY F (r' + 1) hF).1 r' m
            (chowProperPushforward K m hTZ hY u hu EZ) :=
        segreOperations_properPushforward Y hY F (r' + 1) hF m r' (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))) hTZ u hu EZ
      rw [hpush, map_smul] at hprop
      have hcastSmul : ∀ {p q : ℤ} (h : p = q) (c : ℚ) (x : rationalChowGroup Y.X p),
          cast (congrArg (rationalChowGroup Y.X) h) (c • x) =
            c • cast (congrArg (rationalChowGroup Y.X) h) x := by
        intro p q h c x; cases h; rfl
      have hkey : a • cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
          ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 r' m EYW) = a • EYW := by
        calc a • cast (congrArg (rationalChowGroup Y.X)
                (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
              ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 r' m EYW)
            = cast (congrArg (rationalChowGroup Y.X)
                (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
              (a • ((segreOperationsDMStacks Y hY F (r' + 1) hF).1 r' m EYW)) :=
            (hcastSmul (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m) _ _).symm
          _ = cast (congrArg (rationalChowGroup Y.X)
                (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
              (chowProperPushforward K (m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ))
                hTZ hY u hu
                ((segreOperationsDMStacks (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))) hTZ uF (r' + 1) huF).1 r' m EZ)) := by
            rw [hprop]
          _ = chowProperPushforward K m hTZ hY u hu
              (cast (congrArg (rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))).X)
                (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
              ((segreOperationsDMStacks (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Zc.hom))) hTZ uF (r' + 1) huF).1 r' m EZ)) :=
            (hcastPush (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m) _).symm
          _ = chowProperPushforward K m hTZ hY u hu EZ := by
            rw [hST]
          _ = a • EYW := hpush
      have ha0 : a ≠ 0 := ne_of_gt ha
      have hcan := congrArg (fun x : rationalChowGroup Y.X m => a⁻¹ • x) hkey
      simp only [smul_smul, inv_mul_cancel₀ ha0, one_smul] at hcan
      have hinv : ∀ {p q : ℤ} (h : p = q) (x : rationalChowGroup Y.X p)
          (y : rationalChowGroup Y.X q),
          cast (congrArg (rationalChowGroup Y.X) h) x = y →
            x = cast (congrArg (rationalChowGroup Y.X) h.symm) y := by
        intro p q h x y hh; cases h; exact hh
      exact hinv (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m) _ _ hcan
    set EYW : rationalChowGroup Y.X m :=
      (rationalChowQuotientComparison Y hY m).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨W.1, W.2.1, W.2.2⟩ (1 : ℚ))) with hEYWdef
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf P.X.toSchPseudofunctor) O1 :=
      etaleModuleHasRank_one_isInvertible O1
        (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1 taut.twisting_rank_eq)
    have hPull : rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m EYW =
        (rationalChowQuotientComparison P hP (m + (r' : ℤ))).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZ, hmr⟩ (1 : ℚ))) := by
      rw [rationalChowFlatPullback_def]
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap]
      have hs : (rationalChowQuotientComparison Y hY m).exists.choose.symm EYW =
          Submodule.Quotient.mk (Finsupp.single ⟨W.1, W.2.1, W.2.2⟩ (1 : ℚ)) :=
        LinearEquiv.apply_symm_apply _ _
      rw [hs, FlatPullback_mkQ, Submodule.mapQ_apply]
      exact congrArg
        (fun c => (rationalChowQuotientComparison P hP (m + (r' : ℤ))).exists.choose
          (Submodule.Quotient.mk c)) hpull
    have hγ' : firstChernChowOperationIter P hP O1 r' (m + (r' : ℤ))
          ((rationalChowQuotientComparison P hP (m + (r' : ℤ))).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZ, hmr⟩ (1 : ℚ)))) =
        (rationalChowQuotientComparison P hP (m + (r' : ℤ) - (r' : ℤ))).exists.choose
          (Submodule.Quotient.mk γ) := hγ
    have hStep : chowProperPushforward K (m + (r' : ℤ) - (r' : ℤ)) hP hY p hpProper
          (firstChernChowOperationIter P hP O1 r' (m + (r' : ℤ))
            ((rationalChowQuotientComparison P hP (m + (r' : ℤ))).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨Z, hZ, hmr⟩ (1 : ℚ))))) =
        (rationalChowQuotientComparison Y hY (m + (r' : ℤ) - (r' : ℤ))).exists.choose
          (Submodule.Quotient.mk
            (cyclePushforward hP hY p hpProper (m + (r' : ℤ) - (r' : ℤ)) γ)) := by
      rw [hγ']
      exact (((pushforward_descends K _).2.1 hP hY p hpProper).2 γ).2
    have hSY : (segreOperationsDMStacks Y hY F (r' + 1) hF).1 r' m EYW =
        cast (congrArg (rationalChowGroup Y.X)
          (by push_cast; omega : m + (r' : ℤ) - (r' : ℤ) =
            m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ)))
          (chowProperPushforward K (m + (r' : ℤ) - (r' : ℤ)) hP hY p hpProper
            (firstChernChowOperationIter P hP O1 r' (m + (r' : ℤ))
              (rationalChowFlatPullback hP hY p hpFlat r' hpRelDim m EYW))) :=
      projectiveBundlePullbackSY Y hY F r' hF m r' EYW
    rw [hPull, hStep] at hSY
    have hcastMerge : ∀ {a b c : ℤ} (h₁ : a = b) (h₂ : b = c)
        (x : rationalChowGroup Y.X a),
        cast (congrArg (rationalChowGroup Y.X) h₂)
            (cast (congrArg (rationalChowGroup Y.X) h₁) x) =
          cast (congrArg (rationalChowGroup Y.X) (h₁.trans h₂)) x := by
      intro a b c h₁ h₂ x; cases h₁; cases h₂; rfl
    have hinv : ∀ {p q : ℤ} (h : p = q) (x : rationalChowGroup Y.X p)
        (y : rationalChowGroup Y.X q),
        cast (congrArg (rationalChowGroup Y.X) h) x = y →
          x = cast (congrArg (rationalChowGroup Y.X) h.symm) y := by
      intro p q h x y hh; cases h; exact hh
    have hET : ∀ (a b : ℤ) (h : a = b)
        (q : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 a ⧸
          rationalEquivalenceSubspace K Y hY a),
        (rationalChowQuotientComparison Y hY b).exists.choose
            (cast (congrArg
              (fun n : ℤ => rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 n ⧸
                rationalEquivalenceSubspace K Y hY n) h) q) =
          cast (congrArg (rationalChowGroup Y.X) h)
            ((rationalChowQuotientComparison Y hY a).exists.choose q) := by
      intro a b h q; cases h; rfl
    apply EquivLike.injective (rationalChowQuotientComparison Y hY _).exists.choose
    rw [hET m (m + (((r' + 1 - 1 : ℕ)) : ℤ) - (((r' + 1 - 1 : ℕ)) : ℤ))
      (by push_cast; omega :
        m = m + (((r' + 1 - 1 : ℕ)) : ℤ) - (((r' + 1 - 1 : ℕ)) : ℤ))]
    calc (rationalChowQuotientComparison Y hY (m + (r' : ℤ) - (r' : ℤ))).exists.choose
          (Submodule.Quotient.mk
            (cyclePushforward hP hY p hpProper (m + (r' : ℤ) - (r' : ℤ)) γ))
        = cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; omega :
              m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m + (r' : ℤ) - (r' : ℤ)))
          (cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; omega :
              m = m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ)))
          EYW) :=
        hinv (by push_cast; omega : m + (r' : ℤ) - (r' : ℤ) =
            m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ)) _ _ (hSY.symm.trans hCore)
      _ = cast (congrArg (rationalChowGroup Y.X)
            (by push_cast; omega : m = m + (r' : ℤ) - (r' : ℤ)))
          EYW :=
        hcastMerge (by push_cast; omega :
              m = m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ))
            (by push_cast; omega :
              m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m + (r' : ℤ) - (r' : ℤ)) _
    all_goals push_cast
    all_goals omega

end HodgeAtoms.Stack
