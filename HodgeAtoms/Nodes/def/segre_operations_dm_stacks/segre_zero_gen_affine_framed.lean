module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_affine_framed.common
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_affine_framed.proj_space_ind
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_gen_affine_framed.proj_bundle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.rank_one
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.separated_of_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_identity_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_rank_one_cover_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Frame
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The top Segre operation fixes the whole class over an affine integral scheme: for an
affine integral scheme `U` over `K`, an integer `m ≥ 0`, the whole integral closed substack
`WU` of its stack of dimension `m`, a natural number `r'`, and a Cartesian finite locally
free module `G` of constant rank `r' + 1` on the stack of `U`, the Segre operation
`S_{r'}(G)` applied to the class of `WU` is the class of `WU`, transported along the degree
equality `m + (r' + 1) - 1 - r' = m`. -/
@[blueprint "segre_zero_gen_affine_framed"]
theorem segreZero_gen_affine_framed
    {K : Type u} [Field K]
    (U : Over (Spec (CommRingCat.of K))) (hUint : IsIntegral U.left)
    (hUaff : IsAffine U.left)
    (hTU : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))))
    (m : ℤ) (hm : 0 ≤ m)
    (WU : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))))
    (hWUtop : WU.W.objects.prop = ⊤)
    (hWUdim : WU.dimension = WithBot.some (Int.toNat m : ℕ∞))
    (r' : ℕ) (G : StackFiniteLocallyFreeModule
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X)
    (hG : ∀ (x : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X.toSchPseudofunctor.CoGrothendieck)
        (t : x.base), (G.pullback x).rank t = r' + 1) :
    cast (congrArg (rationalChowGroup
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X)
      (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
      ((segreOperationsDMStacks
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))) hTU G (r' + 1) hG).1 r' m
        ((rationalChowQuotientComparison
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))) hTU m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUdim, hm⟩ (1 : ℚ))))) =
      ((rationalChowQuotientComparison
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))) hTU m).exists.choose
        (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUdim, hm⟩ (1 : ℚ)))) := by
  classical
  have hcastMerge : ∀ {X : StackOver (Spec (CommRingCat.of K))} {a b c : ℤ}
      (h₁ : a = b) (h₂ : b = c) (x : rationalChowGroup X.X a),
      cast (congrArg (rationalChowGroup X.X) h₂)
          (cast (congrArg (rationalChowGroup X.X) h₁) x) =
        cast (congrArg (rationalChowGroup X.X) (h₁.trans h₂)) x := by
    intro X a b c h₁ h₂ x; cases h₁; cases h₂; rfl
  by_cases hr0 : r' = 0
  · subst hr0
    let γ := (rationalChowQuotientComparison
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))) hTU m).exists.choose
      (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUdim, hm⟩ (1 : ℚ)))
    have hr1 := segreOperations_rankOne
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))) hTU G 1 hG m 0 rfl γ
    have hcastId : ∀ {a b : ℤ} (h : a = b)
        (x : rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X a),
        ((h ▸ (LinearMap.id : rationalChowGroup
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X a →ₗ[ℚ]
          rationalChowGroup
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X a)) :
          rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X a →ₗ[ℚ]
          rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X b) x =
        cast (congrArg (rationalChowGroup
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X) h) x := by
      intro a b h x; cases h; rfl
    have h0 : cast (congrArg (rationalChowGroup
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X)
        (by omega : m + ((0 + 1 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ)))
        ((segreOperationsDMStacks
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))) hTU G 1 hG).1 0 m γ) =
        cast (congrArg (rationalChowGroup
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X)
          (by simp : m = m - ((0 : ℕ) : ℤ))) γ := by
      have hr1' : cast (congrArg (rationalChowGroup
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X)
          (by omega : m + ((0 + 1 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ)))
          ((segreOperationsDMStacks
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))) hTU G 1 hG).1 0 m γ) =
          (((by simp : m = m - ((0 : ℕ) : ℤ)) ▸ (LinearMap.id : rationalChowGroup
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X m →ₗ[ℚ]
            rationalChowGroup
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X m)) :
            rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X m →ₗ[ℚ]
            rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X
              (m - ((0 : ℕ) : ℤ))) γ := by
        simpa [firstChernChowOperationIter] using hr1
      exact hr1'.trans (hcastId _ _)
    exact (hcastMerge
        (by omega : m + ((0 + 1 : ℕ) : ℤ) - 1 - ((0 : ℕ) : ℤ) = m - ((0 : ℕ) : ℤ))
        (by simp : m - ((0 : ℕ) : ℤ) = m) _).symm.trans
      ((congrArg (cast (congrArg (rationalChowGroup
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X)
        (by simp : m - ((0 : ℕ) : ℤ) = m))) h0).trans
        (hcastMerge (by simp : m = m - ((0 : ℕ) : ℤ))
          (by simp : m - ((0 : ℕ) : ℤ) = m) γ))
  have hcast_ne_zero : ∀ {X : StackOver (Spec (CommRingCat.of K))} {a b : ℤ} (h : a = b)
      {x : rationalChowGroup X.X a}, x ≠ 0 →
        cast (congrArg (rationalChowGroup X.X) h) x ≠ 0 := by
    intro X a b h x hx h0; cases h; exact hx h0
  have hcastS : ∀ {X : StackOver (Spec (CommRingCat.of K))}
      (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (F : StackFiniteLocallyFreeModule X.X) (r : ℕ)
      (hF : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r)
      {p q : ℤ} (h : p = q) (x : rationalChowGroup X.X p),
      (segreOperationsDMStacks X hX F r hF).1 r' q
          (cast (congrArg (rationalChowGroup X.X) h) x) =
        cast (congrArg (rationalChowGroup X.X)
          (congrArg (fun z => z + (r : ℤ) - 1 - (r' : ℤ)) h))
          ((segreOperationsDMStacks X hX F r hF).1 r' p x) := by
    intro X hX F r hF p q h x; cases h; rfl
  have hcastPull : ∀ {X Y : StackOver (Spec (CommRingCat.of K))}
      (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (g : StackOver.Hom X Y) (hgFlat : IsFlatMorphismDMStacks g.left)
      (hgDim : IsPureRelativeDimensionDMStacks g.left 0)
      {p q : ℤ} (h : p = q) (x : rationalChowGroup Y.X p),
      rationalChowFlatPullback hX hY g hgFlat 0 hgDim q
          (cast (congrArg (rationalChowGroup Y.X) h) x) =
        cast (congrArg (rationalChowGroup X.X)
          (congrArg (fun z => z + ((0 : ℕ) : ℤ)) h))
          (rationalChowFlatPullback hX hY g hgFlat 0 hgDim p x) := by
    intro X Y hX hY g hgFlat hgDim p q h x; cases h; rfl
  have hcastPush : ∀ {X Y : StackOver (Spec (CommRingCat.of K))}
      (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
      {a b : ℤ} (h : a = b) (x : rationalChowGroup X.X a),
      chowProperPushforward K b hX hY p hp (cast (congrArg (rationalChowGroup X.X) h) x) =
        cast (congrArg (rationalChowGroup Y.X) h) (chowProperPushforward K a hX hY p hp x) := by
    intro X Y hX hY p hp a b h x; cases h; rfl
  obtain ⟨_, hTopU⟩ := segreZero_top_span_aux m hm U hTU WU hWUtop hWUdim
  obtain ⟨cU, hcU⟩ := hTopU
    (cast (congrArg (rationalChowGroup
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))).X)
      (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
      ((segreOperationsDMStacks
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))) hTU G (r' + 1) hG).1 r' m
        ((rationalChowQuotientComparison
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))) hTU m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUdim, hm⟩ (1 : ℚ))))))
  -- Shrink to a nonempty affine open `V ⊆ U` trivializing `G|_{U}`.
  let SU := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map U.hom))
  have hU_lft : LocallyOfFiniteType U.hom := by
    have hid_et : IsRepresentableWith (HoldsViaSome @Etale)
        (show StackInGroupoids.Hom (schemeStack U.left) SU.X from
          Pseudofunctor.StrongTrans.id _) := by
      refine IsRepresentableWith.of_fiberwiseEquiv
        (show StackInGroupoids.Hom SU.X SU.X from Pseudofunctor.StrongTrans.id _)
        (StackInGroupoids.Hom.isFiberwiseEquiv_id SU.X) _ ?_
      intro T
      refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
      have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by simp
      rw [hid]
      exact inferInstanceAs (Etale (𝟙 T))
    exact IntegralSubstack.chart_locallyOfFiniteType SU hTU.2.2 U.left
      (Pseudofunctor.StrongTrans.id _) hid_et
  let xU : SU.X.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.mk U.left
      (show SU.X.toSchPseudofunctor.obj (LocallyDiscrete.mk (Opposite.op U.left)) from
        (show ULift.{u + 1} (Discrete (U.left ⟶ U.left)) from ⟨⟨𝟙 U.left⟩⟩))
  let E : FiniteLocallyFreeSheaf U.left := (G.pullback xU).dual
  have hE_rank : ∀ t : U.left, E.rank t = r' + 1 :=
    fun t => (FiniteLocallyFreeSheaf.rank_dual_apply (G.pullback xU) t).trans (hG xU t)
  let Efix : FiniteLocallyFreeSheaf.FixedRank U.left (r' + 1) :=
    ⟨E, (FiniteLocallyFreeSheaf.isConstantRank_iff E (r' + 1)).mpr hE_rank⟩
  have : IsIntegral U.left := hUint
  have : Nonempty U.left := inferInstance
  let u₀ : U.left := genericPoint U.left
  obtain ⟨V₀, hV₀aff, hu₀V₀, _, ⟨b₀⟩⟩ :=
    FiniteLocallyFreeSheaf.FixedRank.exists_isAffineOpen_basis_sections Efix (W := ⊤) trivial
  let V : Scheme.{u} := (V₀ : Scheme.{u})
  let j : V ⟶ U.left := V₀.ι
  have hj : IsOpenImmersion j := inferInstance
  have hVne : Nonempty V := ⟨⟨u₀, hu₀V₀⟩⟩
  have : Nonempty V := hVne
  have hVaff : IsAffine V := hV₀aff
  have hVint : IsIntegral V := isIntegral_of_isOpenImmersion j
  let SV := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ U.hom)))
  let g : StackOver.Hom SV SU :=
    StackOver.ofAlgSpaceMap (Over.homMk (AlgSpace.ofScheme.map j)
      (AlgSpace.ofScheme.map_comp j U.hom).symm)
  have hgOpen : representableOpenImmersion SU.X.toSchPseudofunctor SV.X.toSchPseudofunctor
      g.left := by
    have hg_eq : g.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map j) :=
      StackOver.ofAlgSpaceMap_left _
    rw [hg_eq]
    exact representableOpenImmersion_schemeMap j
  have hSVDM : IsDeligneMumford SV.X := by
    have : SV.X = schemeStack V := ofAlgSpace_ofScheme_eq_schemeStack V
    rw [this]
    exact schemeStack_isDeligneMumford V
  have hV_lft : LocallyOfFiniteType (j ≫ U.hom) := inferInstance
  have : IsAffine V := hVaff
  have hV_qc : QuasiCompact (j ≫ U.hom) := inferInstance
  have hSVSep : dmFiniteTypeProperStacks.IsSeparatedStack SV := by
    have hg_eq : g.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map j) :=
      StackOver.ofAlgSpaceMap_left _
    refine isSeparatedStack_of_fibrewiseFullyFaithful g.left ?_ hTU.2.1 hSVDM.1 ?_
    · intro T
      have hDiscEq : ∀ {α : Type u} {a b : ULift.{u + 1} (Discrete α)}
          (p q : @Quiver.Hom _ (CategoryTheory.uliftCategory (C := Discrete α)).toQuiver a b),
          p = q := by
        intro α a b p q
        exact Subsingleton.elim p q
      refine { preimage := ?_, map_preimage := ?_, preimage_map := ?_ }
      · intro x y f
        have hf := CategoryTheory.Discrete.eq_of_hom f
        have hxy : x.down.as = y.down.as := (cancel_mono j).mp (by
          simpa [hg_eq, ofPresheafHom, Pseudofunctor.ofPresheafMap, AlgSpace.ofScheme] using hf)
        exact Discrete.eqToHom hxy
      · intro _ _ _; exact hDiscEq _ _
      · intro _ _ _; exact hDiscEq _ _
    · intro T x
      have hw := congrArg (fun k => (k.app ⟨Opposite.op T⟩).toFunctor.obj x) g.w
      exact congrArg (fun z : ULift.{u + 1} (Discrete (T ⟶ Spec (CommRingCat.of K))) => z.down.as) hw
  have hSVFT : dmFiniteTypeProperStacks.IsFiniteTypeStack SV := by
    rw [dmFiniteTypeProperStacks_isFiniteTypeStack_iff]
    refine ⟨hSVDM.1, ?_⟩
    have hid_surj : IsRepresentableWith (HoldsViaSome @Surjective)
        (show StackInGroupoids.Hom SV.X SV.X from Pseudofunctor.StrongTrans.id _) := by
      refine IsRepresentableWith.of_fiberwiseEquiv
        (show StackInGroupoids.Hom SV.X SV.X from Pseudofunctor.StrongTrans.id _)
        (StackInGroupoids.Hom.isFiberwiseEquiv_id SV.X) _ ?_
      intro T
      refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
      have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by simp
      rw [hid]
      exact ⟨Function.surjective_id⟩
    let A : SmoothAtlas SV.X.toSchPseudofunctor :=
      { U := V
        map := Pseudofunctor.StrongTrans.id _
        isSmooth := stackIdentity_isRepresentableWithSmooth SV.X
        isSurjective := hid_surj }
    have hA_str : SV.atlasStr A = j ≫ U.hom := by
      refine (StackOver.ofAlgSpace_str (Over.mk (AlgSpace.ofScheme.map (j ≫ U.hom))) _).trans ?_
      simp [pt, AlgSpace.ofScheme, A]
      exact Category.id_comp (j ≫ U.hom)
    refine ⟨A, ?_, ?_⟩
    · rw [hA_str]; exact hV_qc
    · rw [hA_str]; exact hV_lft
  have hTV : IsDeligneMumford SV.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack SV ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack SV := ⟨hSVDM, hSVSep, hSVFT⟩
  have : IsIntegral V := hVint
  have : AlgebraicGeometry.IsClosedImmersion (𝟙 V) := inferInstance
  obtain ⟨WV, eWV, hWV_krull, heWV⟩ :=
    exists_integralClosedSubstack_of_closedSubscheme (K := K) (T := V) (hT := j ≫ U.hom) hTV (𝟙 V)
  have hWVtop : WV.W.objects.prop = ⊤ := by
    funext T x
    apply propext
    constructor
    · intro _; trivial
    · intro _
      have hx := ((eWV.inv.left.app T).toFunctor.obj x).property
      have heWV' : eWV.inv.left.vcomp (WV.W.inclusionOver SV).left = schemeStackMap (𝟙 V) := heWV
      have hobj : ((eWV.inv.left.app T).toFunctor.obj x).obj = x := by
        have h := congrArg (fun k => (k.app T).toFunctor.obj x) heWV'
        exact (show ((eWV.inv.left.app T).toFunctor.obj x).obj =
            ((eWV.inv.left.vcomp (WV.W.inclusionOver SV).left).app T).toFunctor.obj x from rfl).trans
          (h.trans (by
            rcases x with ⟨⟨x⟩⟩
            exact congrArg (fun z => (⟨⟨z⟩⟩ : ULift.{u + 1} (Discrete (T.as.unop ⟶ V))))
              (Category.comp_id x)))
      rw [← hobj]
      exact hx
  have hVdim_eq : topologicalKrullDim V = WithBot.some (Int.toNat m : ℕ∞) := by
    have hopen : Topology.IsOpenEmbedding j.base := hj.base_open
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
      U.hom hopen]
    let pU : StackInGroupoids.Hom (schemeStack U.left) WU.W.toStack :=
      ClosedSubstack.lift WU.W
        (show StackInGroupoids.Hom (schemeStack U.left) SU.X from Pseudofunctor.StrongTrans.id _)
        (fun _ _ => by rw [hWUtop]; trivial)
    have hfe : StackInGroupoids.Hom.IsFiberwiseEquiv pU := by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro T
      exact (CategoryTheory.Equivalence.mk
        (pU.app (.mk (Opposite.op T))).toFunctor
        { obj := fun y => y.obj
          map := fun f => f.hom
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
          simp only [Iso.refl_hom]
          exact (Category.comp_id _).trans (Category.id_comp _).symm))
        (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
          simp only [Iso.refl_hom]
          exact (Category.comp_id _).trans (Category.id_comp _).symm))).isEquivalence_functor
    have hpUEt : IsRepresentableWith (HoldsViaSome @Etale) pU := by
      refine IsRepresentableWith.of_fiberwiseEquiv pU hfe _ fun T => ?_
      refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
      have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by simp
      rw [hid]; exact inferInstanceAs (Etale (𝟙 T))
    have hpUSurj : IsRepresentableWith (HoldsViaSome @Surjective) pU := by
      refine IsRepresentableWith.of_fiberwiseEquiv pU hfe _ fun T => ?_
      refine ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, ?_⟩
      have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by simp
      rw [hid]; exact ⟨Function.surjective_id⟩
    rw [WU.dimension_eq_atlas U.left pU hpUEt hpUSurj, hWUdim]
  have hWVdim : WV.dimension = WithBot.some (Int.toNat m : ℕ∞) := hWV_krull.trans hVdim_eq
  let gF := stackFiniteLocallyFree_pullback g.left G
  have hgF : ∀ (x : SV.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (gF.pullback x).rank t = r' + 1 :=
    fun x t => hG ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t
  -- Transport basis `b₀` of `Γ(E, V₀)` to a basis of `Γ(((gF.pullback id_V).dual).obj, ⊤)`.
  have hb : Nonempty (Module.Basis (Fin (r' + 1)) Γ(V, ⊤)
      Γ(((gF.pullback (⟨V, ⟨⟨𝟙 V⟩⟩⟩ : SV.X.toSchPseudofunctor.CoGrothendieck)).dual).obj, ⊤)) := by
    let xV : SV.X.toSchPseudofunctor.CoGrothendieck := ⟨V, ⟨⟨𝟙 V⟩⟩⟩
    let gxV : SU.X.toSchPseudofunctor.CoGrothendieck :=
      (Pseudofunctor.CoGrothendieck.map g.left).obj xV
    have hgxV_fiber : gxV.fiber = ⟨⟨j⟩⟩ := by
      have hg_eq : g.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map j) :=
        StackOver.ofAlgSpaceMap_left _
      change (g.left.app ⟨Opposite.op V⟩).toFunctor.obj ⟨⟨𝟙 V⟩⟩ = ⟨⟨j⟩⟩
      rw [hg_eq]
      exact congrArg (fun f => (⟨⟨f⟩⟩ : ULift.{u + 1} (Discrete (V ⟶ U.left))))
        (Category.id_comp j)
    let arr : gxV ⟶ xU :=
      { base := j
        fiber := Discrete.eqToHom (by
          have h1 : gxV.fiber.down.as = j :=
            congrArg (fun z : ULift.{u + 1} (Discrete (V ⟶ U.left)) => z.down.as) hgxV_fiber
          change gxV.fiber.down.as = j ≫ 𝟙 U.left
          rw [Category.comp_id, h1]) }
    let eTrans : (FiniteLocallyFreeSheaf.pullback j).obj (G.pullback xU) ≅ G.pullback gxV :=
      stackFiniteLocallyFree_trans G arr
    let eDualTrans : (FiniteLocallyFreeSheaf.pullback j).obj E ≅ (gF.pullback xV).dual :=
      FiniteLocallyFreeSheaf.pullbackDualIso j (G.pullback xU) ≪≫
        FiniteLocallyFreeSheaf.dualFunctor.mapIso eTrans.op.symm
    let eObj : (Scheme.Modules.restrictFunctor j).obj E.obj ≅ ((gF.pullback xV).dual).obj :=
      (Scheme.Modules.restrictFunctorIsoPullback j).app E.obj ≪≫
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j E)).symm ≪≫
        (ObjectProperty.ι _).mapIso eDualTrans
    let eSec : Γ((Scheme.Modules.restrictFunctor j).obj E.obj, ⊤) ≃ₗ[Γ(V, ⊤)]
        Γ(((gF.pullback xV).dual).obj, ⊤) :=
      { toFun := (eObj.hom.val.app (Opposite.op ⊤)).hom
        invFun := (eObj.inv.val.app (Opposite.op ⊤)).hom
        map_add' := map_add (eObj.hom.val.app (Opposite.op ⊤)).hom
        map_smul' := map_smul (eObj.hom.val.app (Opposite.op ⊤)).hom
        left_inv := fun s => by
          have h := congrArg (fun f => f.hom s)
            (congrArg (fun η => η.val.app (Opposite.op ⊤)) eObj.hom_inv_id)
          exact h
        right_inv := fun s => by
          have h := congrArg (fun f => f.hom s)
            (congrArg (fun η => η.val.app (Opposite.op ⊤)) eObj.inv_hom_id)
          exact h }
    let eRing : Γ(U.left, V₀) ≃+* Γ(V, ⊤) :=
      (asIso (j.appLE V₀ ⊤ (fun x _ => x.2))).commRingCatIsoToRingEquiv
    let eAdd : Γ(E.obj, V₀) ≃+ Γ((Scheme.Modules.restrictFunctor j).obj E.obj, ⊤) :=
      (Scheme.Modules.restrictAppTopIso E.obj V₀).symm.addCommGroupIsoToAddEquiv
    have heAdd_smul : ∀ (r : Γ(U.left, V₀)) (s : Γ(E.obj, V₀)),
        eAdd (r • s) = eRing r • eAdd s := by
      have hsymm : ∀ (c : Γ(V, ⊤)) (y : Γ((Scheme.Modules.restrictFunctor j).obj E.obj, ⊤)),
          eAdd.symm (c • y) = eRing.symm c • eAdd.symm y := by
        intro c y
        have hdef : ∀ z, eAdd.symm z =
            (E.obj.presheaf.map (eqToHom V₀.ι_image_top.symm).op)
              ((E.obj.restrictAppIso V₀.ι ⊤).hom z) := fun z =>
          congrArg (fun f => f.hom z) (Scheme.Modules.restrictAppTopIso_hom E.obj V₀)
        rw [hdef, hdef, Scheme.Modules.smul_restrictAppIso_hom_apply]
        have hsmul := E.obj.val.map_smul (eqToHom V₀.ι_image_top.symm).op
          ((V₀.ι.appIso ⊤).inv c) ((E.obj.restrictAppIso V₀.ι ⊤).hom y)
        refine hsmul.trans ?_
        congr 1
        apply eRing.injective
        rw [eRing.apply_symm_apply]
        have h1 : (V₀.ι.appIso ⊤).hom =
            U.left.presheaf.map (eqToHom V₀.ι_image_top.symm).op ≫
              j.appLE V₀ ⊤ (fun x _ => x.2) := by
          rw [Scheme.Hom.appIso_hom']
          exact (j.map_appLE (fun x _ => x.2) (eqToHom V₀.ι_image_top.symm).op).symm
        have h2 := congrArg (fun f => f.hom c)
          (congrArg (fun g => (V₀.ι.appIso ⊤).inv ≫ g) h1)
        have h3 : ((V₀.ι.appIso ⊤).inv ≫ (V₀.ι.appIso ⊤).hom).hom c = c := by
          rw [Iso.inv_hom_id]; rfl
        exact h2.symm.trans h3
      intro r s
      apply eAdd.symm.injective
      rw [hsymm, eRing.symm_apply_apply, eAdd.symm_apply_apply, eAdd.symm_apply_apply]
    let eFun : (Fin (r' + 1) → Γ(V, ⊤)) ≃ₗ[Γ(V, ⊤)]
        Γ((Scheme.Modules.restrictFunctor j).obj E.obj, ⊤) :=
      { toFun := fun v => eAdd (b₀.equivFun.symm (fun i => eRing.symm (v i)))
        invFun := fun s i => eRing (b₀.equivFun (eAdd.symm s) i)
        left_inv := fun v => by
          funext i
          dsimp only
          rw [eAdd.symm_apply_apply, b₀.equivFun.apply_symm_apply, eRing.apply_symm_apply]
        right_inv := fun s => by
          dsimp only
          have : (fun i => eRing.symm (eRing (b₀.equivFun (eAdd.symm s) i))) =
              b₀.equivFun (eAdd.symm s) := by funext i; exact eRing.symm_apply_apply _
          rw [this, b₀.equivFun.symm_apply_apply, eAdd.apply_symm_apply]
        map_add' := fun v w => by
          have : (fun i => eRing.symm ((v + w) i)) =
              (fun i => eRing.symm (v i)) + (fun i => eRing.symm (w i)) := by
            funext i; exact map_add eRing.symm _ _
          rw [this, map_add, map_add]
        map_smul' := fun c v => by
          have : (fun i => eRing.symm ((c • v) i)) =
              eRing.symm c • (fun i => eRing.symm (v i)) := by
            funext i; exact map_mul eRing.symm _ _
          rw [this, map_smul, heAdd_smul, eRing.apply_symm_apply]
          rfl }
    exact ⟨(Module.Basis.ofEquivFun eFun.symm).map eSec⟩
  -- Assemble `hFramedV` from `segreZero_projSpace_ind_aux` and `segreZero_projBundle_equiv_projSpace_aux`.
  have hFramedV :
      cast (congrArg (rationalChowGroup SV.X)
        (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
        ((segreOperationsDMStacks SV hTV gF (r' + 1) hgF).1 r' m
          ((rationalChowQuotientComparison SV hTV m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ))))) =
        ((rationalChowQuotientComparison SV hTV m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ)))) := by
    let := MvPolynomial.gradedAlgebra (σ := Fin (r' + 1)) (R := Γ(V, ⊤))
    let := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := Γ(V, ⊤))
    let Pr := AlgebraicGeometry.Proj
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V, ⊤) r')
    let P0 := AlgebraicGeometry.Proj
      (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V, ⊤) 0)
    let fPr : Pr ⟶ Spec (CommRingCat.of K) :=
      AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V, ⊤) r') ≫
      V.isoSpec.inv ≫ j ≫ U.hom
    let fP0 : P0 ⟶ Spec (CommRingCat.of K) :=
      AlgebraicGeometry.Proj.toSpecCoeff
        (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V, ⊤) 0) ≫
      V.isoSpec.inv ≫ j ≫ U.hom
    let SPr := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fPr))
    let SP0 := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map fP0))
    let πr : StackOver.Hom SPr SV :=
      StackOver.ofAlgSpaceMap (Over.homMk
        (AlgSpace.ofScheme.map
          (AlgebraicGeometry.Proj.toSpecCoeff
              (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V, ⊤) r') ≫
            V.isoSpec.inv))
        (by
          change AlgSpace.ofScheme.map _ ≫ AlgSpace.ofScheme.map (j ≫ U.hom) =
            AlgSpace.ofScheme.map fPr
          rw [← AlgSpace.ofScheme.map_comp, Category.assoc]))
    let π0 : StackOver.Hom SP0 SV :=
      StackOver.ofAlgSpaceMap (Over.homMk
        (AlgSpace.ofScheme.map
          (AlgebraicGeometry.Proj.toSpecCoeff
              (Stacks.AlgebraicGeometry.ProjPolyChart.polyGrading Γ(V, ⊤) 0) ≫
            V.isoSpec.inv))
        (by
          change AlgSpace.ofScheme.map _ ≫ AlgSpace.ofScheme.map (j ≫ U.hom) =
            AlgSpace.ofScheme.map fP0
          rw [← AlgSpace.ofScheme.map_comp, Category.assoc]))
    obtain ⟨hSPr, hSP0, WPr, hWPr_top, hWPr_dim, WP0, hWP0_top, hWP0_dim,
      j0, hj0_proper, hπ0_proper, hj0_comp, hBase0, hInd⟩ :=
      segreZero_projSpace_ind_aux (Over.mk (j ≫ U.hom)) hVint hVaff hV_lft hTV m hm
        WV hWVtop hWVdim hVdim_eq r'
    obtain ⟨φ, hφ_proper, M, hM_rank, hφp_iso, eM, hSegreEq⟩ :=
      segreZero_projBundle_equiv_projSpace_aux (Over.mk (j ≫ U.hom)) hVint hVaff hV_lft hTV m hm
        WV hWVtop hWVdim r' gF hgF hb hSPr WPr hWPr_top hWPr_dim
    let F_et := stackFiniteLocallyFree_toEtale gF
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hTV.1 gF (r' + 1) hgF
    let P := stackProjectiveBundleStack SV hTV.1 F_et hF_et
    let p := stackProjectiveBundleProj SV hTV.1 F_et hF_et
    let hP : IsDeligneMumford P.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hTV.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hTV.1 hTV.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hTV.1 hTV.2.2 F_et hF_et⟩
    let hpProper : IsProperMorphismDMStacks hP hTV p :=
      stackProjectiveBundle_isProper hTV F_et hF_et
    have hIndM := hInd M hM_rank eM
    letI : CategoryTheory.Bicategory SchPseudofunctor.{u} :=
      CategoryTheory.Pseudofunctor.StrongTrans.instBicategory _ _
    have hcomp1 : chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hSP0 hTV π0 hπ0_proper =
        (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hP hTV p hpProper).comp
          (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hSP0 hP
            (show SP0.toOver ⟶ P.toOver from j0 ≫ φ)
            (dmStackProperComposition hSP0 hSPr hP j0 φ hj0_proper hφ_proper)) := by
      refine chowProperPushforward_comp_eq_of_iso hSP0 hP hTV
        (show SP0.toOver ⟶ P.toOver from j0 ≫ φ) p π0
        (dmStackProperComposition hSP0 hSPr hP j0 φ hj0_proper hφ_proper) hpProper hπ0_proper
        ?_ (m + ((0 : ℕ) : ℤ))
      obtain ⟨e1⟩ := hφp_iso
      exact ⟨CategoryTheory.Bicategory.associator
          (show SP0.X.toSchPseudofunctor ⟶ SPr.X.toSchPseudofunctor from j0.left)
          (show SPr.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor from φ.left)
          (show P.X.toSchPseudofunctor ⟶ SV.X.toSchPseudofunctor from p.left) ≪≫
        CategoryTheory.Bicategory.whiskerLeftIso _ e1 ≪≫
        eqToIso (congrArg Over.Hom.left hj0_comp)⟩
    have hcomp2 : chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hSP0 hP
          (show SP0.toOver ⟶ P.toOver from j0 ≫ φ)
          (dmStackProperComposition hSP0 hSPr hP j0 φ hj0_proper hφ_proper) =
        (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hSPr hP φ hφ_proper).comp
          (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hSP0 hSPr j0 hj0_proper) :=
      chowProperPushforward_comp_eq_of_iso hSP0 hSPr hP j0 φ
        (show SP0.toOver ⟶ P.toOver from j0 ≫ φ) hj0_proper hφ_proper
        (dmStackProperComposition hSP0 hSPr hP j0 φ hj0_proper hφ_proper)
        ⟨Iso.refl _⟩ (m + ((0 : ℕ) : ℤ))
    refine hSegreEq.trans ?_
    have hd1 : m + ((0 : ℕ) : ℤ) = m + (r' : ℤ) - (r' : ℤ) := by omega
    have hd2 : m + (r' : ℤ) - (r' : ℤ) = m := by omega
    rw [hIndM]
    change cast (congrArg (rationalChowGroup SV.X) hd2)
        (chowProperPushforward K (m + (r' : ℤ) - (r' : ℤ)) hP hTV p hpProper
          (chowProperPushforward K (m + (r' : ℤ) - (r' : ℤ)) hSPr hP φ hφ_proper
            (cast (congrArg (rationalChowGroup SPr.X) hd1)
              (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hSP0 hSPr j0 hj0_proper
                ((rationalChowQuotientComparison SP0 hSP0 (m + ((0 : ℕ) : ℤ))).exists.choose
                  (Submodule.Quotient.mk (Finsupp.single ⟨WP0, hWP0_dim, by omega⟩ (1 : ℚ)))))))) = _
    rw [hcastPush hSPr hP φ hφ_proper hd1, hcastPush hP hTV p hpProper hd1, hcastMerge hd1 hd2]
    have hpushEq : chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hP hTV p hpProper
          (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hSPr hP φ hφ_proper
            (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hSP0 hSPr j0 hj0_proper
              ((rationalChowQuotientComparison SP0 hSP0 (m + ((0 : ℕ) : ℤ))).exists.choose
                (Submodule.Quotient.mk (Finsupp.single ⟨WP0, hWP0_dim, by omega⟩ (1 : ℚ)))))) =
        chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hSP0 hTV π0 hπ0_proper
          ((rationalChowQuotientComparison SP0 hSP0 (m + ((0 : ℕ) : ℤ))).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨WP0, hWP0_dim, by omega⟩ (1 : ℚ)))) := by
      have h1 := LinearMap.congr_fun hcomp1
        ((rationalChowQuotientComparison SP0 hSP0 (m + ((0 : ℕ) : ℤ))).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WP0, hWP0_dim, by omega⟩ (1 : ℚ))))
      have h2 := LinearMap.congr_fun hcomp2
        ((rationalChowQuotientComparison SP0 hSP0 (m + ((0 : ℕ) : ℤ))).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WP0, hWP0_dim, by omega⟩ (1 : ℚ))))
      simp only [LinearMap.comp_apply] at h1 h2
      rw [← h2, ← h1]
    exact (congrArg (cast (congrArg (rationalChowGroup SV.X)
        (by omega : m + ((0 : ℕ) : ℤ) = m))) hpushEq).trans hBase0
  -- Open-restriction scalar comparison to conclude `cU = 1`.
  obtain ⟨hWVne, _⟩ := segreZero_top_span_aux m hm (Over.mk (j ≫ U.hom)) hTV WV hWVtop hWVdim
  obtain ⟨hgFlat, hgDim, hEq⟩ :=
    segreOperations_openImmersionPullback SU hTU G (r' + 1) hG m r' SV hTV g hgOpen
  have hPullWV := segreZero_open_pullback_whole_aux m hm hTU hTV g hgOpen hgFlat hgDim
    WU hWUtop hWUdim WV hWVtop hWVdim
  have hEq' := hEq ((rationalChowQuotientComparison SU hTU m).exists.choose
    (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUdim, hm⟩ (1 : ℚ))))
  have key : cU • cast (congrArg (rationalChowGroup SV.X) (by simp : m = m + ((0 : ℕ) : ℤ)))
        ((rationalChowQuotientComparison SV hTV m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ)))) =
      cast (congrArg (rationalChowGroup SV.X) (by simp : m = m + ((0 : ℕ) : ℤ)))
        ((rationalChowQuotientComparison SV hTV m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ)))) := by
    calc cU • cast (congrArg (rationalChowGroup SV.X) (by simp : m = m + ((0 : ℕ) : ℤ)))
            ((rationalChowQuotientComparison SV hTV m).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ))))
        = rationalChowFlatPullback hTV hTU g hgFlat 0 hgDim m
            (cU • ((rationalChowQuotientComparison SU hTU m).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUdim, hm⟩ (1 : ℚ))))) := by
          rw [map_smul, hPullWV]
      _ = rationalChowFlatPullback hTV hTU g hgFlat 0 hgDim m
            (cast (congrArg (rationalChowGroup SU.X)
              (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
              ((segreOperationsDMStacks SU hTU G (r' + 1) hG).1 r' m
                ((rationalChowQuotientComparison SU hTU m).exists.choose
                  (Submodule.Quotient.mk (Finsupp.single ⟨WU, hWUdim, hm⟩ (1 : ℚ)))))) := by
          rw [hcU]
      _ = cast (congrArg (rationalChowGroup SV.X) (by simp : m = m + ((0 : ℕ) : ℤ)))
            ((rationalChowQuotientComparison SV hTV m).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ)))) := by
          have hcastOmega : ∀ {a b c : ℤ} (h₁ : a = b) (h₂ : a = c)
              (x : rationalChowGroup SV.X a),
              cast (congrArg (rationalChowGroup SV.X) h₂) x =
                cast (congrArg (rationalChowGroup SV.X) (show b = c by omega))
                  (cast (congrArg (rationalChowGroup SV.X) h₁) x) := by
            intro a b c h₁ h₂ x; cases h₁; cases h₂; rfl
          rw [hPullWV] at hEq'
          rw [hcastS hTV gF (r' + 1) hgF (by simp : m = m + ((0 : ℕ) : ℤ))
            ((rationalChowQuotientComparison SV hTV m).exists.choose
              (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ))))] at hEq'
          exact
            (hcastPull hTV hTU g hgFlat hgDim
              (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m) _).trans
              ((hcastOmega
                  (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) + ((0 : ℕ) : ℤ) =
                    m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ))
                  (congrArg (fun z => z + ((0 : ℕ) : ℤ))
                    (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m))
                  _).trans
                ((congrArg _ hEq').trans
                  ((hcastMerge
                      (congrArg (fun z => z + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ))
                        (by simp : m = m + ((0 : ℕ) : ℤ)))
                      (by omega : m + ((0 : ℕ) : ℤ) + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) =
                        m + ((0 : ℕ) : ℤ))
                      _).trans
                    ((hcastOmega
                        (by push_cast; omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m)
                        (by omega : m + ((r' + 1 : ℕ) : ℤ) - 1 - (r' : ℤ) = m + ((0 : ℕ) : ℤ))
                        _).trans
                      (congrArg _ hFramedV)))))
  have hc1 : cU = 1 := by
    have hne := hcast_ne_zero (X := SV) (by simp : m = m + ((0 : ℕ) : ℤ)) hWVne
    have hz : (cU - 1) • cast (congrArg (rationalChowGroup SV.X) (by simp : m = m + ((0 : ℕ) : ℤ)))
          ((rationalChowQuotientComparison SV hTV m).exists.choose
            (Submodule.Quotient.mk (Finsupp.single ⟨WV, hWVdim, hm⟩ (1 : ℚ)))) = 0 := by
      rw [sub_smul, one_smul, key, sub_self]
    rcases smul_eq_zero.mp hz with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hne
  rw [hcU, hc1, one_smul]

end HodgeAtoms.Stack
