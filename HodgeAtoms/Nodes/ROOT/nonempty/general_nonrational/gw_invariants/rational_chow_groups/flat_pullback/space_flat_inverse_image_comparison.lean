module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.FlatInverseImageDeltaDimension

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.space_comparison_chart_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.space_comparison_chart_height
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point_height
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.represented_delta_dimension_height
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.flat_pullback_component_chart_exists
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrivateChow.FieldSpaceSituation
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RepresentedCycles
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RepresentedProperPushforward
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiSeparatedTfae
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RepresentedAffineSpacePullback
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.RepresentedFlatPullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TopologicalSpace
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- Realize the component in Stacks 0EP5 on étale atlases `T → V` and `U → X ×_Y T`.
The morphism of represented spaces comes from the second projection, the chosen
component lies over the generic point of `Z`, and both δ-dimensions agree with the
corresponding stack dimensions. -/
@[blueprint "dm_stack_flat_pullback_dimension_le_space_comparison"]
theorem spaceFlatInverseImageComparison
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z) :
    ∃ (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
      (U T : Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)
      (sU : yoneda.obj U ⟶ D.space) (sT : yoneda.obj T ⟶ D.space)
      (hU : D.IsGood sU) (hT : D.IsGood sT)
      (g : U ⟶ T) (hbase : yoneda.map g ≫ sT = sU)
      (hflat : Stacks.AlgebraicGeometry.Space.IsFlat D.site D.base D.base_mem (yoneda.map g))
      (hrel : Stacks.AlgebraicGeometry.Space.HasRelativeDimension n D.site D.base D.base_mem (yoneda.map g))
      (V' : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem (yoneda.obj T))
      (C : irreducibleComponents
        (V'.preimagePointSet D.site D.base D.base_mem (yoneda.map g))),
      Stacks.AlgebraicGeometry.Space.deltaDimension D sT V' = k ∧
      Z.dimension = WithBot.some ((Stacks.AlgebraicGeometry.Space.deltaDimension D sU
        (V'.preimageComponent D.site D.base D.base_mem (yoneda.map g) hU.1
          (D.isDecentSpace_of_isGood sU hU) hT.1 C)).toNat : ℕ∞) ∧
      let F := Stacks.AlgebraicGeometry.BigFppfOver.toScheme D.site D.base D.base_mem
      ∃ (B : Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)
        (b : F.obj B ≅ Spec (CommRingCat.of K)) (e : yoneda.obj B ≅ D.space) (a : T ⟶ B)
        (t : StackOver.Hom
          ⟨schemeStack (F.obj T), ofPresheafHom (yoneda.map (F.map a ≫ b.hom))⟩
          (V.W.toStackOver Y))
        (p : (schemeStack (F.obj U)).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left
            (t.left.vcomp (V.W.inclusionOver Y).left)))
        (x : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem (yoneda.obj U)),
        sT = yoneda.map a ≫ e.hom ∧ (∀ y, D.delta.toFun y = 0) ∧
        IsRepresentableWith (HoldsViaSome @Etale) t.left ∧
        IsRepresentableWith (HoldsViaSome @Surjective) t.left ∧
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧
        F.map g = yoneda.preimage (homOfStrongTrans
          (X := yoneda.obj (F.obj U)) (Y := yoneda.obj (F.obj T))
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
            (t.left.vcomp (V.W.inclusionOver Y).left)))) ∧
        Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem (yoneda.obj T)
          V'.subspace ∈ irreducibleComponents
            (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem (yoneda.obj T)) ∧
        IsGenericPoint x (Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem
          (yoneda.obj U) (V'.preimageComponent D.site D.base D.base_mem (yoneda.map g) hU.1
            (D.isDecentSpace_of_isGood sU hU) hT.1 C).subspace) ∧
        IsGenericPoint (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem
          (yoneda.obj U) (yoneda.map g) x)
          (Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem (yoneda.obj T)
            V'.subspace) ∧
        let u₀ := Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph D.site D.base D.base_mem U x
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack (F.obj T) t.left (F.map g u₀))
          Set.univ ∧
        ∃ (A : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack A) Z.W.toStack) (z : A),
          @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
            (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack A q z) Set.univ ∧
          dmFiniteTypeProperStacks.pointOfScheme X.X A (q.vcomp (Z.W.inclusionOver X).left) z =
            dmFiniteTypeProperStacks.pointOfScheme X.X (F.obj U)
              (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
                (t.left.vcomp (V.W.inclusionOver Y).left))) u₀ := by
  classical
  -- Étale charts from `flat_pullback_component_chart_exists`.
  obtain ⟨Tsch, t0, hTnoeth, htE, htS, _hTdim, hUexists⟩ :=
    flat_pullback_component_chart_exists K hX hY f n hn V
  obtain ⟨Usch, p0, hUnoeth, hpE, hpS, hpure⟩ := hUexists
  let gsch : Usch ⟶ Tsch := yoneda.preimage (homOfStrongTrans (X := yoneda.obj Usch)
    (Y := yoneda.obj Tsch)
    (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
      (t0.vcomp (V.W.inclusionOver Y).left))))
  let sTch : Tsch ⟶ Spec (CommRingCat.of K) :=
    (V.W.toStackOver Y).str ((t0.app (.mk (Opposite.op Tsch))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (Tsch ⟶ Tsch)) from ⟨⟨𝟙 Tsch⟩⟩))
  have hEtaleToSmooth : ∀ {F : SchPseudofunctor.{u}} {U' : Scheme.{u}}
      (q : (schemeStack U').toSchPseudofunctor.StrongTrans F),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Smooth) q := by
    intro F U' q ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun T' t' => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T' t'
    exact ⟨R, π, by have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; infer_instance⟩
  have hVprops := closedSubstack_inherits_stack_properties Y V
  obtain ⟨hVdm, _hVsep, hVft⟩ := hVprops
  obtain ⟨_, A0, _hqc, hlft0⟩ := hVft
  let AT : SmoothAtlas V.W.toStack.toSchPseudofunctor :=
    { U := Tsch
      map := t0
      isSmooth := hEtaleToSmooth t0 htE
      isSurjective := htS }
  have hlft_sTch : LocallyOfFiniteType sTch :=
    finite_type_atlas_lft_transfer _ hVdm.isAlgebraicStack A0 AT hlft0
  obtain ⟨A0X, _hAqc, hlftA0X⟩ := hX.2.2.exists_atlas
  have hXlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X :=
    ⟨hX.2.2.isAlgebraicStack, A0X, hlftA0X⟩
  let Wstack : StackOver Tsch :=
    ⟨twoFibreProductStack f.left (t0.vcomp (V.W.inclusionOver Y).left),
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
        (t0.vcomp (V.W.inclusionOver Y).left)⟩
  have hWlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack Wstack :=
    stackBaseChange_locallyOfFiniteType f hXlft hY.1.isAlgebraicStack
      (t0.vcomp (V.W.inclusionOver Y).left)
  let AU : SmoothAtlas Wstack.X.toSchPseudofunctor :=
    { U := Usch
      map := p0
      isSmooth := hEtaleToSmooth p0 hpE
      isSurjective := hpS }
  have hlftU : LocallyOfFiniteType (Wstack.atlasStr AU) :=
    (finite_type_atlas_criterion Wstack hWlft.1).1.mpr hWlft AU
  have hatlas : Wstack.atlasStr AU = gsch := by
    have hg_eq : yoneda.map gsch = homOfStrongTrans
        (p0.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
          (t0.vcomp (V.W.inclusionOver Y).left))) :=
      yoneda.map_preimage _
    have h := congrArg (fun τ : yoneda.obj Usch ⟶ yoneda.obj Tsch =>
      τ.app (Opposite.op Usch) (𝟙 Usch)) hg_eq
    simp at h
    exact h.symm
  have hlft_gsch : LocallyOfFiniteType gsch := hatlas.symm ▸ hlftU
  let sUch : Usch ⟶ Spec (CommRingCat.of K) := gsch ≫ sTch
  have hlft_sUch : LocallyOfFiniteType sUch := by
    haveI : LocallyOfFiniteType gsch := hlft_gsch
    haveI : LocallyOfFiniteType sTch := hlft_sTch
    infer_instance
  -- A big fppf site containing the charts and `Spec K`.
  obtain ⟨κ, hκ1, hκ2, hκ3, hκ4⟩ := Stacks.AlgebraicGeometry.exists_size_cutoff
    ({Tsch, Usch, Spec (CommRingCat.of K)} : Set Scheme.{u})
  let Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u} :=
    Stacks.AlgebraicGeometry.BigFppfSite.ofCutoff κ hκ1 hκ2 hκ3 _ hκ4
  have hTcont : Bsite.Contains Tsch := hκ4 _ (by simp)
  have hUcont : Bsite.Contains Usch := hκ4 _ (by simp)
  have hkSpec : Bsite.Contains (Spec (CommRingCat.of K)) := hκ4 _ (by simp)
  let Tobj : Stacks.AlgebraicGeometry.BigFppfOver Bsite (Spec (CommRingCat.of K)) hkSpec :=
    Stacks.AlgebraicGeometry.siteObject Bsite (Spec (CommRingCat.of K)) hkSpec hTcont sTch
  let Uobj : Stacks.AlgebraicGeometry.BigFppfOver Bsite (Spec (CommRingCat.of K)) hkSpec :=
    Stacks.AlgebraicGeometry.siteObject Bsite (Spec (CommRingCat.of K)) hkSpec hUcont sUch
  let aT : Tobj ⟶ Stacks.AlgebraicGeometry.Space.baseObject K Bsite hkSpec :=
    Over.homMk Tobj.hom (by simp [Stacks.AlgebraicGeometry.Space.baseObject])
  let aU : Uobj ⟶ Stacks.AlgebraicGeometry.Space.baseObject K Bsite hkSpec :=
    Over.homMk Uobj.hom (by simp [Stacks.AlgebraicGeometry.Space.baseObject])
  have hpre : ∀ f : Bsite.inclusion.obj (Bsite.obj hUcont) ⟶
        Bsite.inclusion.obj (Bsite.obj hTcont),
      (Bsite.inclusion.preimage f).hom = f :=
    fun f => CategoryTheory.Functor.map_preimage Bsite.inclusion f
  let gsite : Uobj ⟶ Tobj :=
    Over.homMk (Bsite.inclusion.preimage gsch) (by
      apply Bsite.inclusion.map_injective
      simp [Tobj, Uobj, sUch, hpre])
  have hFaT : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite (Spec (CommRingCat.of K)) hkSpec).map aT = sTch := rfl
  have hFaU : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite (Spec (CommRingCat.of K)) hkSpec).map aU = sUch := rfl
  have hFag : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite (Spec (CommRingCat.of K)) hkSpec).map gsite = gsch := by
    simp [gsite, hpre]
  have hbase : yoneda.map gsite ≫ yoneda.map aT = yoneda.map aU := by
    rw [← yoneda.map_comp]
    congr 1
    ext
    simp [gsite, aT, aU, Tobj, Uobj, sUch, hpre]
  have hgoodT : (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec).IsGood
      (yoneda.map aT) := by
    haveI : IsLocallyNoetherian Tsch := hTnoeth
    have hqs : AlgebraicGeometry.QuasiSeparated sTch := by infer_instance
    refine ⟨Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Tobj, ?_, ?_⟩
    · exact (Stacks.AlgebraicGeometry.Space.isQuasiSeparated_yoneda_map_iff Bsite _ hkSpec aT).2
        (hFaT.symm ▸ hqs)
    · exact (Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_yoneda_map_iff Bsite _ hkSpec aT).2
        (hFaT.symm ▸ hlft_sTch)
  have hgoodU : (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec).IsGood
      (yoneda.map aU) := by
    haveI : IsLocallyNoetherian Usch := hUnoeth
    have hqs : AlgebraicGeometry.QuasiSeparated sUch := by infer_instance
    refine ⟨Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Uobj, ?_, ?_⟩
    · exact (Stacks.AlgebraicGeometry.Space.isQuasiSeparated_yoneda_map_iff Bsite _ hkSpec aU).2
        (hFaU.symm ▸ hqs)
    · exact (Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_yoneda_map_iff Bsite _ hkSpec aU).2
        (hFaU.symm ▸ hlft_sUch)
  have hflat_sch : Flat gsch := hf Tsch _ Usch p0 hpE hpS
  have hflat : Stacks.AlgebraicGeometry.Space.IsFlat Bsite (Spec (CommRingCat.of K)) hkSpec
      (yoneda.map gsite) := by
    haveI : Flat ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite (Spec (CommRingCat.of K)) hkSpec).map gsite) :=
      hFag.symm ▸ hflat_sch
    exact Stacks.AlgebraicGeometry.Space.isFlat_yoneda_map_of_flat
      (D := Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec) gsite
  have hrel : Stacks.AlgebraicGeometry.Space.HasRelativeDimension n Bsite
      (Spec (CommRingCat.of K)) hkSpec (yoneda.map gsite) := by
    haveI : TauCeti.AlgebraicGeometry.PureRelativeDimension n gsch := hpure
    haveI : LocallyOfFiniteType gsch := hlft_gsch
    have hrelsch : Stacks.AlgebraicGeometry.RelativeDimension gsch n := by
      intro s hs
      have hpurefib : TauCeti.IsPureDimensional n (gsch.fiber s) :=
        TauCeti.AlgebraicGeometry.PureRelativeDimension.isPureDimensional_fiber gsch s
      refine ⟨?_, ?_⟩
      · exact fun Z hZ W hW => (TauCeti.isPureDimensional_iff.mp hpurefib Z hZ).trans
          (TauCeti.isPureDimensional_iff.mp hpurefib W hW).symm
      · obtain ⟨x⟩ := hs
        have hdimcomp : topologicalKrullDim (irreducibleComponent x) =
            (n : WithBot ℕ∞) :=
          TauCeti.isPureDimensional_iff.mp hpurefib _
            (irreducibleComponent_mem_irreducibleComponents x)
        have hle := TauCeti.AlgebraicGeometry.RelativeDimensionLE.topologicalKrullDim_fiber_le
          (d := n) (f := gsch) s
        have hge : (n : WithBot ℕ∞) ≤ topologicalKrullDim (gsch.fiber s) := by
          rw [← hdimcomp]
          exact topologicalKrullDim_subspace_le _ _
        exact le_antisymm hle hge
    haveI : LocallyOfFiniteType
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite (Spec (CommRingCat.of K)) hkSpec).map gsite) := by
      rw [hFag]; exact hlft_gsch
    exact (Stacks.AlgebraicGeometry.Space.hasRelativeDimension_yoneda_map_iff Bsite _ hkSpec
      gsite n).2 (by convert hrelsch using 1 <;> first | rfl | exact hFag)
  -- Choose a generic point on the chart above the generic point of Z.
  obtain ⟨u0sch, Asch, q0, z0, hu0gen, htgen, hVgen, hzgen, hzX⟩ :=
    space_comparison_chart_point K hX hY f hf V Z hZ Tsch t0 htE htS
      Usch p0 hpE hpS
  have htgh : Order.height (gsch u0sch) = ((Int.toNat k : ℕ) : ℕ∞) :=
    atlas_generic_point_height K V (Int.toNat k) (by simpa using hV) Tsch t0 htE htS _
      htgen
  obtain ⟨huh, hufin⟩ := space_comparison_chart_height K f n k V hV Z hZ.1
    Tsch t0 htE htS Usch hUnoeth p0 hpE hpS hpure u0sch hu0gen Asch q0 z0 hzgen hzX
  -- The integral closed subspace `V'` and the point `x` of the represented `U`.
  let V' : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace Bsite
      (Spec (CommRingCat.of K)) hkSpec (yoneda.obj Tobj) :=
    (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.equivSchemePoints Bsite
      (Spec (CommRingCat.of K)) hkSpec Tobj).symm (gsch u0sch)
  let xspace : Stacks.AlgebraicGeometry.Space.points Bsite (Spec (CommRingCat.of K)) hkSpec
      (yoneda.obj Uobj) :=
    (Stacks.AlgebraicGeometry.Space.pointsEquivScheme Bsite (Spec (CommRingCat.of K)) hkSpec
      Uobj).symm u0sch
  have hxToScheme : Stacks.AlgebraicGeometry.Space.pointsToScheme Bsite
      (Spec (CommRingCat.of K)) hkSpec Uobj xspace = u0sch :=
    Equiv.apply_symm_apply
      (Stacks.AlgebraicGeometry.Space.pointsEquivScheme Bsite (Spec (CommRingCat.of K)) hkSpec Uobj)
      u0sch
  have htg_eq : Stacks.AlgebraicGeometry.Space.pointsToScheme Bsite
        (Spec (CommRingCat.of K)) hkSpec Tobj
        (Stacks.AlgebraicGeometry.Space.pointsMap Bsite (Spec (CommRingCat.of K)) hkSpec
          (yoneda.obj Uobj) (yoneda.map gsite) xspace) = gsch u0sch := by
    rw [Stacks.AlgebraicGeometry.Space.pointsToScheme_pointsMap, hxToScheme, hFag]
  have hmemV : Stacks.AlgebraicGeometry.Space.pointsMap Bsite (Spec (CommRingCat.of K)) hkSpec
        (yoneda.obj Uobj) (yoneda.map gsite) xspace ∈
      Stacks.AlgebraicGeometry.Space.subspacePointSet Bsite (Spec (CommRingCat.of K)) hkSpec
        (yoneda.obj Tobj) V'.subspace := by
    have hmem : gsch u0sch ∈ closure ({gsch u0sch} : Set Tsch) := subset_closure rfl
    rw [← Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.image_subspacePointSet_equivSchemePoints_symm
      Bsite (Spec (CommRingCat.of K)) hkSpec Tobj (gsch u0sch)] at hmem
    obtain ⟨y, hy, hyy⟩ := hmem
    have hxy : Stacks.AlgebraicGeometry.Space.pointsMap Bsite (Spec (CommRingCat.of K)) hkSpec
        (yoneda.obj Uobj) (yoneda.map gsite) xspace = y := by
      apply (Stacks.AlgebraicGeometry.Space.pointsEquivScheme Bsite
        (Spec (CommRingCat.of K)) hkSpec Tobj).injective
      show Stacks.AlgebraicGeometry.Space.pointsToScheme Bsite (Spec (CommRingCat.of K)) hkSpec
          Tobj _ =
        Stacks.AlgebraicGeometry.Space.pointsToScheme Bsite (Spec (CommRingCat.of K)) hkSpec Tobj y
      rw [htg_eq, hyy]
    rwa [hxy]
  have hxmem : xspace ∈ V'.preimagePointSet Bsite (Spec (CommRingCat.of K)) hkSpec
      (yoneda.map gsite) := hmemV
  have hcompU : closure ({xspace} : Set
        (Stacks.AlgebraicGeometry.Space.points Bsite (Spec (CommRingCat.of K)) hkSpec
          (yoneda.obj Uobj))) ∈
      irreducibleComponents (Stacks.AlgebraicGeometry.Space.points Bsite
        (Spec (CommRingCat.of K)) hkSpec (yoneda.obj Uobj)) := by
    have h1 : closure ({u0sch} : Set Usch) ∈ irreducibleComponents Usch := hu0gen
    have h2 := (Stacks.Homeomorph.image_mem_irreducibleComponents (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph Bsite
      (Spec (CommRingCat.of K)) hkSpec Uobj).symm h1)
    have h3 : (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph Bsite
          (Spec (CommRingCat.of K)) hkSpec Uobj).symm '' closure ({u0sch} : Set Usch) =
        closure ({xspace} : Set (Stacks.AlgebraicGeometry.Space.points Bsite
          (Spec (CommRingCat.of K)) hkSpec (yoneda.obj Uobj))) := by
      rw [(Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph Bsite
        (Spec (CommRingCat.of K)) hkSpec Uobj).symm.image_closure, Set.image_singleton]
      rfl
    rwa [h3] at h2
  have hsubclosed : IsClosed (V'.preimagePointSet Bsite (Spec (CommRingCat.of K)) hkSpec
      (yoneda.map gsite)) :=
    V'.isClosed_preimagePointSet Bsite (Spec (CommRingCat.of K)) hkSpec _
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Tobj)
  have hsub : closure ({xspace} : Set (Stacks.AlgebraicGeometry.Space.points Bsite
        (Spec (CommRingCat.of K)) hkSpec (yoneda.obj Uobj))) ⊆
      V'.preimagePointSet Bsite (Spec (CommRingCat.of K)) hkSpec (yoneda.map gsite) :=
    closure_minimal (Set.singleton_subset_iff.mpr hxmem) hsubclosed
  have hvaleq : Subtype.val '' closure ({⟨xspace, hxmem⟩} :
        Set (V'.preimagePointSet Bsite (Spec (CommRingCat.of K)) hkSpec
          (yoneda.map gsite))) =
      closure ({xspace} : Set (Stacks.AlgebraicGeometry.Space.points Bsite
        (Spec (CommRingCat.of K)) hkSpec (yoneda.obj Uobj))) := by
    apply Set.Subset.antisymm
    · calc Subtype.val '' closure ({⟨xspace, hxmem⟩} : Set _) ⊆
            closure (Subtype.val '' ({⟨xspace, hxmem⟩} : Set _)) :=
          image_closure_subset_closure_image continuous_subtypeVal
        _ = closure ({xspace} : Set _) := by simp
    · intro y hy
      refine ⟨⟨y, hsub hy⟩, ?_, rfl⟩
      rw [closure_subtype]
      simp only [Set.image_singleton]
      exact hy
  have hCmem : closure ({⟨xspace, hxmem⟩} :
        Set (V'.preimagePointSet Bsite (Spec (CommRingCat.of K)) hkSpec
          (yoneda.map gsite))) ∈
      irreducibleComponents (V'.preimagePointSet Bsite (Spec (CommRingCat.of K)) hkSpec
        (yoneda.map gsite)) := by
    refine ⟨isIrreducible_singleton.closure, ?_⟩
    intro W hWirr hle
    have hWUirr : IsIrreducible (closure (Subtype.val '' W)) :=
      (hWirr.image _ continuous_subtypeVal.continuousOn).closure
    have hleU : closure ({xspace} : Set _) ⊆ closure (Subtype.val '' W) := by
      rw [← hvaleq]
      exact subset_closure.trans (closure_mono (Set.image_mono hle))
    have hmax : closure (Subtype.val '' W) ⊆ closure ({xspace} : Set _) :=
      hcompU.2 hWUirr hleU
    intro w hw
    have hw2 : (w : Stacks.AlgebraicGeometry.Space.points Bsite (Spec (CommRingCat.of K)) hkSpec
        (yoneda.obj Uobj)) ∈ closure ({xspace} : Set _) :=
      hmax (subset_closure (Set.mem_image_of_mem _ hw))
    have hBeq : Subtype.val ⁻¹' closure ({xspace} : Set
          (Stacks.AlgebraicGeometry.Space.points Bsite (Spec (CommRingCat.of K)) hkSpec
            (yoneda.obj Uobj))) =
        closure ({⟨xspace, hxmem⟩} :
          Set (V'.preimagePointSet Bsite (Spec (CommRingCat.of K)) hkSpec
            (yoneda.map gsite))) := by
      ext w
      simp only [Set.mem_preimage, closure_subtype, Set.image_singleton]
    have hw3 : w ∈ Subtype.val ⁻¹' closure ({xspace} : Set
        (Stacks.AlgebraicGeometry.Space.points Bsite (Spec (CommRingCat.of K)) hkSpec
          (yoneda.obj Uobj))) := hw2
    rwa [hBeq] at hw3
  let C : irreducibleComponents (V'.preimagePointSet Bsite (Spec (CommRingCat.of K)) hkSpec
      (yoneda.map gsite)) :=
    ⟨closure ({⟨xspace, hxmem⟩} : Set _), hCmem⟩
  have hgenx : IsGenericPoint xspace
      (Stacks.AlgebraicGeometry.Space.subspacePointSet Bsite (Spec (CommRingCat.of K)) hkSpec
        (yoneda.obj Uobj)
        (V'.preimageComponent Bsite (Spec (CommRingCat.of K)) hkSpec (yoneda.map gsite)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Uobj)
          ((Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec).isDecentSpace_of_isGood
            (yoneda.map aU) hgoodU)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Tobj) C).subspace) := by
    rw [Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.subspacePointSet_preimageComponent]
    have hgen_sub : IsGenericPoint (⟨xspace, hxmem⟩ :
        V'.preimagePointSet Bsite (Spec (CommRingCat.of K)) hkSpec (yoneda.map gsite))
        (closure ({⟨xspace, hxmem⟩} : Set _)) := rfl
    have h := hgen_sub.image continuous_subtypeVal
    have hclosed : IsClosed (Subtype.val '' closure ({⟨xspace, hxmem⟩} : Set _)) := by
      rw [hvaleq]; exact isClosed_closure
    rwa [hclosed.closure_eq] at h
  have hgenmap : IsGenericPoint
      (Stacks.AlgebraicGeometry.Space.pointsMap Bsite (Spec (CommRingCat.of K)) hkSpec
        (yoneda.obj Uobj) (yoneda.map gsite) xspace)
      (Stacks.AlgebraicGeometry.Space.subspacePointSet Bsite (Spec (CommRingCat.of K)) hkSpec
        (yoneda.obj Tobj) V'.subspace) := by
    have h1 : Stacks.AlgebraicGeometry.Space.pointsMap Bsite (Spec (CommRingCat.of K)) hkSpec
        (yoneda.obj Uobj) (yoneda.map gsite) xspace =
        V'.ambientGenericPoint Bsite (Spec (CommRingCat.of K)) hkSpec := by
      apply (Stacks.AlgebraicGeometry.Space.pointsEquivScheme Bsite
        (Spec (CommRingCat.of K)) hkSpec Tobj).injective
      show Stacks.AlgebraicGeometry.Space.pointsToScheme Bsite (Spec (CommRingCat.of K)) hkSpec
          Tobj _ =
        Stacks.AlgebraicGeometry.Space.pointsToScheme Bsite (Spec (CommRingCat.of K)) hkSpec
          Tobj _
      rw [htg_eq,
        ← Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.schemeGenericPoint_eq_pointsToScheme]
      exact (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.schemeGenericPoint_equivSchemePoints_symm
        Bsite (Spec (CommRingCat.of K)) hkSpec Tobj (gsch u0sch)).symm
    rw [h1]
    exact Stacks.AlgebraicGeometry.Space.isGenericPoint_pointsMap_genericPoint Bsite
      (Spec (CommRingCat.of K)) hkSpec
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Tobj) V'
  -- Read both δ-dimensions as heights of the chart points.
  have hδV : Stacks.AlgebraicGeometry.Space.deltaDimension
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec) (yoneda.map aT) V' = k := by
    have h := represented_delta_dimension_height K Bsite hkSpec Tsch hTcont sTch aT hFaT V'
    have hsg : V'.schemeGenericPoint Bsite (Spec (CommRingCat.of K)) hkSpec Tobj =
        gsch u0sch :=
      Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.schemeGenericPoint_equivSchemePoints_symm
        Bsite (Spec (CommRingCat.of K)) hkSpec Tobj (gsch u0sch)
    rw [hsg, htgh] at h
    simpa [Int.toNat_of_nonneg hk] using h
  have hδC : Stacks.AlgebraicGeometry.Space.deltaDimension
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec) (yoneda.map aU)
        (V'.preimageComponent Bsite (Spec (CommRingCat.of K)) hkSpec (yoneda.map gsite)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Uobj)
          ((Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec).isDecentSpace_of_isGood
            (yoneda.map aU) hgoodU)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Tobj) C) =
      ((Order.height u0sch).toNat : ℤ) := by
    have h := represented_delta_dimension_height K Bsite hkSpec Usch hUcont sUch aU hFaU
      (V'.preimageComponent Bsite (Spec (CommRingCat.of K)) hkSpec (yoneda.map gsite)
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Uobj)
        ((Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec).isDecentSpace_of_isGood
          (yoneda.map aU) hgoodU)
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Tobj) C)
    haveI : T0Space (Stacks.AlgebraicGeometry.Space.points Bsite (Spec (CommRingCat.of K)) hkSpec
        (yoneda.obj Uobj)) :=
      Stacks.AlgebraicGeometry.Space.t0Space_points_of_isDecentSpace Bsite
        (Spec (CommRingCat.of K)) hkSpec
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Uobj)
        (Stacks.AlgebraicGeometry.Space.isDecentSpace_yoneda Bsite (Spec (CommRingCat.of K)) hkSpec
          Uobj)
    have hamb : (V'.preimageComponent Bsite (Spec (CommRingCat.of K)) hkSpec
          (yoneda.map gsite)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Uobj)
          ((Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec).isDecentSpace_of_isGood
            (yoneda.map aU) hgoodU)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Tobj)
          C).ambientGenericPoint Bsite (Spec (CommRingCat.of K)) hkSpec = xspace :=
      IsGenericPoint.eq (Stacks.AlgebraicGeometry.Space.isGenericPoint_pointsMap_genericPoint Bsite
        (Spec (CommRingCat.of K)) hkSpec
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Uobj) _) hgenx
    have hsg : (V'.preimageComponent Bsite (Spec (CommRingCat.of K)) hkSpec
          (yoneda.map gsite)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Uobj)
          ((Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec).isDecentSpace_of_isGood
            (yoneda.map aU) hgoodU)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Tobj)
          C).schemeGenericPoint Bsite (Spec (CommRingCat.of K)) hkSpec Uobj = u0sch := by
      rw [Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.schemeGenericPoint_eq_pointsToScheme,
        hamb, hxToScheme]
    rwa [hsg] at h
  have hZdim : Z.dimension = WithBot.some
      ((Stacks.AlgebraicGeometry.Space.deltaDimension
        (Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec) (yoneda.map aU)
        (V'.preimageComponent Bsite (Spec (CommRingCat.of K)) hkSpec (yoneda.map gsite)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Uobj)
          ((Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec).isDecentSpace_of_isGood
            (yoneda.map aU) hgoodU)
          (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Tobj) C)).toNat : ℕ∞) := by
    rw [hδC]
    simp only [Int.toNat_natCast]
    rw [ENat.natCast_toNat hufin, ← huh]
  -- The chart `t` as a morphism over `Spec K`.
  let tStack : StackOver.Hom
      ⟨schemeStack ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite (Spec (CommRingCat.of K)) hkSpec).obj Tobj),
        ofPresheafHom (yoneda.map
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Bsite (Spec (CommRingCat.of K)) hkSpec).map aT ≫
            (Iso.refl _).hom))⟩
      (V.W.toStackOver Y) :=
    Over.homMk t0 (by
      rw [hFaT]
      simp only [Iso.refl_hom, Category.comp_id]
      obtain ⟨α, hα⟩ := CategoryTheory.Pseudofunctor.exists_eq_ofPresheafMap
        (t0 ≫ (V.W.toStackOver Y).toOver.hom)
      have hα2 : homOfStrongTrans (t0 ≫ (V.W.toStackOver Y).toOver.hom) = α := by
        rw [hα]; ext c x; rfl
      have hαeq : α = yoneda.map sTch := by
        rw [← hα2]
        ext S f
        have h := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom
          ((Cat.Hom.toNatIso ((t0 ≫ (V.W.toStackOver Y).toOver.hom).naturality
            f.op.toLoc)).app
            (show ULift.{u + 1} (Discrete (Tsch ⟶ Tsch)) from ⟨⟨𝟙 Tsch⟩⟩)).hom
        simp only [homOfStrongTrans, CategoryTheory.yoneda_map_app,
          TypeCat.hom_ofHom, TypeCat.ofHom_apply]
        convert h using 2
        · congr 1 <;> apply
            (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv S).injective <;>
            simp [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj]
        · change f ≫ sTch = CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv S
            ((((CategoryTheory.Pseudofunctor.ofPresheaf
                (yoneda.obj (Spec (CommRingCat.of K)))).map
              f.op.toLoc).toFunctor.obj
              (((t0 ≫ (V.W.toStackOver Y).toOver.hom).app
                (.mk (Opposite.op Tsch))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (Tsch ⟶ Tsch)) from ⟨⟨𝟙 Tsch⟩⟩))))
          rfl
      exact hα.trans (by
        rw [hαeq]
        show CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map sTch) =
          ofPresheafHom (yoneda.map (sTch ≫ 𝟙 _))
        simp only [Category.comp_id]))
  have hu0eq : Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph Bsite
      (Spec (CommRingCat.of K)) hkSpec Uobj xspace = u0sch := by
    rw [Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply, hxToScheme]
  have hV'comp : Stacks.AlgebraicGeometry.Space.subspacePointSet Bsite
        (Spec (CommRingCat.of K)) hkSpec (yoneda.obj Tobj) V'.subspace ∈
      irreducibleComponents (Stacks.AlgebraicGeometry.Space.points Bsite
        (Spec (CommRingCat.of K)) hkSpec (yoneda.obj Tobj)) := by
    have h2 := (Stacks.Homeomorph.image_mem_irreducibleComponents (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph Bsite
      (Spec (CommRingCat.of K)) hkSpec Tobj).symm htgen)
    have h3 : (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph Bsite
          (Spec (CommRingCat.of K)) hkSpec Tobj).symm ''
        closure ({gsch u0sch} : Set Tsch) =
        Stacks.AlgebraicGeometry.Space.subspacePointSet Bsite (Spec (CommRingCat.of K)) hkSpec
          (yoneda.obj Tobj) V'.subspace := by
      rw [(Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph Bsite
        (Spec (CommRingCat.of K)) hkSpec Tobj).symm.image_closure, Set.image_singleton]
      have hsymm : (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph Bsite
            (Spec (CommRingCat.of K)) hkSpec Tobj).symm (gsch u0sch) =
          V'.ambientGenericPoint Bsite (Spec (CommRingCat.of K)) hkSpec := by
        apply (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph Bsite
          (Spec (CommRingCat.of K)) hkSpec Tobj).injective
        rw [Homeomorph.apply_symm_apply,
          Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply,
          ← Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.schemeGenericPoint_eq_pointsToScheme]
        exact (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.schemeGenericPoint_equivSchemePoints_symm
          Bsite (Spec (CommRingCat.of K)) hkSpec Tobj (gsch u0sch)).symm
      rw [hsymm]
      exact (Stacks.AlgebraicGeometry.Space.isGenericPoint_pointsMap_genericPoint Bsite
        (Spec (CommRingCat.of K)) hkSpec
        (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda Bsite _ hkSpec Tobj) V').def
    exact h3.symm ▸ h2
  refine ⟨Stacks.AlgebraicGeometry.Space.fieldSpaceSituation K Bsite hkSpec, Uobj, Tobj,
    yoneda.map aU, yoneda.map aT, hgoodU, hgoodT, gsite, hbase, hflat, hrel, V', C,
    hδV, hZdim, ?_⟩
  refine ⟨Stacks.AlgebraicGeometry.Space.baseObject K Bsite hkSpec, Iso.refl _, Iso.refl _, aT,
    tStack, p0, xspace, (Category.comp_id _).symm,
    fun y => Stacks.AlgebraicGeometry.Space.fieldSpaceSituation_delta K Bsite hkSpec y,
    htE, htS, hpE, hpS, hFag, hV'comp, hgenx, hgenmap, ?_, ?_⟩
  · dsimp only
    rw [hu0eq, hFag]
    exact hVgen
  · refine ⟨Asch, q0, z0, hzgen, ?_⟩
    dsimp only
    rw [hu0eq]
    exact hzX

end HodgeAtoms.Stack
