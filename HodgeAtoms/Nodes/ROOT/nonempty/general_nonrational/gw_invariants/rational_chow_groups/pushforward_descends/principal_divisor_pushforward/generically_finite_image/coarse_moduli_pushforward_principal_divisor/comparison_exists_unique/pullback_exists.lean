module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.choice_independence
import HodgeAtoms.Nodes.def.stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.def.stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.def.stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field_public.integralCoarseSpace_exists_dense_affine_open
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space_public.integral_coarse_moduli_space
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback.api
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.Geometry.RingedSpace.OpenImmersion


public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Associativity of vertical composition of strong transformations into an algebraic
space is an equality. -/
theorem strongTrans_vcomp_assoc_algSpace {F G H : SchPseudofunctor.{u}}
    {Malg : AlgSpace.{u}} (η : F.StrongTrans G) (θ : G.StrongTrans H)
    (ι : H.StrongTrans (ofAlgSpace Malg).toSchPseudofunctor) :
    (η.vcomp θ).vcomp ι = η.vcomp (θ.vcomp ι) :=
  strongTrans_eq_of_modification_ofAlgSpace
    ⟨(CategoryTheory.Pseudofunctor.StrongTrans.associator η θ ι).hom.as⟩

/-- The strong transformation induced by a composite of presheaf morphisms between
algebraic-space presheaves is the composite of the induced transformations. -/
theorem ofPresheafHom_comp_algSpace {A B C : AlgSpace.{u}}
    (α : A.obj ⟶ B.obj) (β : B.obj ⟶ C.obj) :
    ofPresheafHom (α ≫ β) = (ofPresheafHom α).vcomp (ofPresheafHom β) :=
  strongTrans_eq_of_modification_ofAlgSpace
    ⟨(CategoryTheory.Pseudofunctor.ofPresheafMapComp α β).hom.as⟩

/-- The identity strong transformation of an algebraic-space pseudofunctor is the
transformation induced by the identity presheaf morphism. -/
theorem strongTrans_id_ofPresheafHom_algSpace {A : AlgSpace.{u}} :
    (Pseudofunctor.StrongTrans.id (ofAlgSpace A).toSchPseudofunctor) =
      ofPresheafHom (𝟙 A.obj) := by
  apply strongTrans_eq_of_pt
  intro T x
  rfl

/-- Vertical composition with the identity strong transformation into an algebraic
space is an equality. -/
theorem strongTrans_vcomp_id_algSpace {F : SchPseudofunctor.{u}} {Malg : AlgSpace.{u}}
    (η : F.StrongTrans (ofAlgSpace Malg).toSchPseudofunctor) :
    η.vcomp (Pseudofunctor.StrongTrans.id _) = η :=
  strongTrans_eq_of_modification_ofAlgSpace
    ⟨(CategoryTheory.Pseudofunctor.StrongTrans.rightUnitor η).hom.as⟩

/-- A comparison isomorphism between the selected coarse space of an integral closed
substack and another coarse space over `Spec K` is over `Spec K` when it identifies
the coarse maps up to modification. -/
theorem coarseModuli_isOver_of_modification {K : Type u} [Field K]
    {Y : StackOver (Spec (CommRingCat.of K))} {Z : IntegralClosedSubstack Y}
    {Msel Moth : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)))}
    {πsel : StackOver.Hom (Z.W.toStackOver Y) (StackOver.ofAlgSpace Msel)}
    {πoth : StackInGroupoids.Hom Z.W.toStack (ofAlgSpace Moth.left)}
    {e : Msel.left ≅ Moth.left}
    {hDM : IsDeligneMumford Z.W.toStack}
    {hSep : dmFiniteTypeProperStacks.IsSeparatedStack (Z.W.toStackOver Y)}
    {hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (Z.W.toStackOver Y)}
    (hCoarseSel : coarseModuliSpaceDMStack (Z.W.toStackOver Y) hDM hSep hFT
      Msel.left πsel.left)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πsel.left.vcomp (ofPresheafHom e.hom.hom)) πoth))
    (hothbase : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πoth.vcomp (ofPresheafHom Moth.hom.hom)) (Z.W.toStackOver Y).toBase)) :
    e.hom ≫ Moth.hom = Msel.hom := by
  have hselbase : πsel.left.vcomp (ofPresheafHom Msel.hom.hom) =
      (Z.W.toStackOver Y).toBase := πsel.w
  obtain ⟨f0, -, huniq⟩ := hCoarseSel.1 (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)))
    (πsel.left.vcomp (ofPresheafHom Msel.hom.hom))
  have hmodcomp : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πsel.left.vcomp (ofPresheafHom (e.hom ≫ Moth.hom).hom))
      (πsel.left.vcomp (ofPresheafHom Msel.hom.hom))) :=
    nonempty_modification_trans
      (nonempty_modification_of_eq (congrArg _
        (ofPresheafHom_comp_algSpace e.hom.hom Moth.hom.hom)))
      (nonempty_modification_trans
        ⟨(CategoryTheory.Pseudofunctor.StrongTrans.associator πsel.left
          (ofPresheafHom e.hom.hom) (ofPresheafHom Moth.hom.hom)).inv.as⟩
        (nonempty_modification_trans
          ⟨(CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight ⟨hmod.some⟩
            (ofPresheafHom Moth.hom.hom)).as⟩
          (nonempty_modification_trans hothbase
            (nonempty_modification_of_eq hselbase.symm))))
  exact (huniq (e.hom ≫ Moth.hom) hmodcomp).trans
    (huniq Msel.hom ⟨Pseudofunctor.StrongTrans.Modification.id _⟩).symm

/-- Step of the coarse divisor formula comparison: given the lift `π₀` of the coarse map
through the whole substack `M_whole` and the transported coarse pairs for the whole
substack of the normalization source and for `M_whole` (from
`coarseModuli_divisorFormula_comparison_liftCoarse`), the canonical comparison of function
fields for the two coarse pairs over `M` gives an isomorphism `e : K(W) ~= K(M_whole)` such
that `ν^*` composed with `e⁻¹` is the pullback along `π₀` on the selected coarse dense
affine opens. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.comparison_exists_unique.pullback_exists"]
theorem coarseModuli_divisorFormula_comparison_pullbackExists {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMtop : MWhole.W.objects.prop = ⊤)
    (π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)))
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
      π.left))
    (hSrcCoarse : coarseModuliSpaceDMStack (ν.sourceWhole.W.toStackOver ν.source)
      (closedSubstack_inherits_stack_properties ν.source ν.sourceWhole).1
      (closedSubstack_inherits_stack_properties ν.source ν.sourceWhole).2.1
      (closedSubstack_inherits_stack_properties ν.source ν.sourceWhole).2.2
      M.left ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp π.left))
    (hMCoarse : coarseModuliSpaceDMStack (MWhole.W.toStackOver (StackOver.ofAlgSpace M))
      (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) MWhole).1
      (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) MWhole).2.1
      (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) MWhole).2.2
      M.left (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left) :
    ∃ e : substackFunctionField X W ≃+*
        substackFunctionField (StackOver.ofAlgSpace M) MWhole,
      StackFunctionFieldPullback (StackOver.ofAlgSpace M) ν.source MWhole ν.sourceWhole π₀
        (ν.fieldIso.toRingHom.comp e.symm.toRingHom) := by
  -- Selected coarse dense affine opens for the two whole substacks.
  set AS0 := selectedCoarseDenseAffineOpen ν.source ν.sourceWhole with hAS0
  set AS1 := selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole with hAS1
  have hDM0 := AS0.2.2.2.2.1
  have hSep0 := AS0.2.2.2.2.2.1
  have hFT0 := AS0.2.2.2.2.2.2.1
  have hCoarse0 := AS0.2.2.2.2.2.2.2.1
  have hV0 := AS0.2.2.2.2.2.2.2.2.1
  have hj0 := AS0.2.2.2.2.2.2.2.2.2.1
  have hd0 := AS0.2.2.2.2.2.2.2.2.2.2
  have hDM1 := AS1.2.2.2.2.1
  have hSep1 := AS1.2.2.2.2.2.1
  have hFT1 := AS1.2.2.2.2.2.2.1
  have hCoarse1 := AS1.2.2.2.2.2.2.2.1
  have hV1 := AS1.2.2.2.2.2.2.2.2.1
  have hj1 := AS1.2.2.2.2.2.2.2.2.2.1
  have hd1 := AS1.2.2.2.2.2.2.2.2.2.2
  letI : AlgebraicGeometry.IsIntegral AS0.2.2.1 := hV0.2.2
  letI : AlgebraicGeometry.IsIntegral AS1.2.2.1 := hV1.2.2
  -- A dense affine open `Va` in `M`.
  have hIntM : integralAlgebraicSpace M.left :=
    integral_coarse_moduli_space ν.source ν.sourceWhole M.left
      ⟨hDM0, hSep0, hFT0, _, hSrcCoarse⟩
  obtain ⟨Va, hVaAff, hVaNe, hVaInt, ja, hja, hda⟩ :=
    integralCoarseSpace_exists_dense_affine_open ν.source ν.sourceWhole M.left
      ⟨hDM0, hSep0, hFT0, _, hSrcCoarse⟩ hIntM
  letI : AlgebraicGeometry.IsIntegral Va := hVaInt
  -- Canonical comparison for the whole substack of the normalization source.
  obtain ⟨hs⟩ := substackFunctionField_canonicalCFieldComparison ν.source ν.sourceWhole
    AS0.1.left M.left hDM0 hSep0 hFT0 AS0.2.1.left
    ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp π.left)
    hCoarse0 hSrcCoarse AS0.2.2.1 Va hV0 ⟨hVaAff, hVaNe, hVaInt⟩ AS0.2.2.2.1 ja hj0 hja hd0 hda
  obtain ⟨es, Cs, psb, psVa, φs, hsmod, hsc, hpsbO, hpsVaO, hpsbD, hpsVaD, hsfield, -⟩ := hs
  -- Canonical comparison for `MWhole`.
  obtain ⟨hm⟩ := substackFunctionField_canonicalCFieldComparison
    (StackOver.ofAlgSpace M) MWhole
    AS1.1.left M.left hDM1 hSep1 hFT1 AS1.2.1.left
    (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left
    hCoarse1 hMCoarse AS1.2.2.1 Va hV1 ⟨hVaAff, hVaNe, hVaInt⟩ AS1.2.2.2.1 ja hj1 hja hd1 hda
  obtain ⟨em, Cm, pma, pmVa, φm, hmmod, hmc, hpmaO, hpmVaO, hpmaD, hpmVaD, hmfield, -⟩ := hm
  haveI : IsOpenImmersion psb := hpsbO
  haveI : IsOpenImmersion psVa := hpsVaO
  haveI : IsOpenImmersion pma := hpmaO
  haveI : IsOpenImmersion pmVa := hpmVaO
  have hCsNe : Nonempty Cs := by
    by_contra hEmpty
    haveI : IsEmpty Cs := not_nonempty_iff.mp hEmpty
    obtain ⟨v⟩ := hV0.2.1
    have hv := hpsbD v
    have hrange : Set.range (⇑psb) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨x, -⟩
      exact (IsEmpty.false x).elim
    rw [hrange] at hv
    simp at hv
  have hCmNe : Nonempty Cm := by
    by_contra hEmpty
    haveI : IsEmpty Cm := not_nonempty_iff.mp hEmpty
    obtain ⟨v⟩ := hV1.2.1
    have hv := hpmaD v
    have hrange : Set.range (⇑pma) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro y ⟨x, -⟩
      exact (IsEmpty.false x).elim
    rw [hrange] at hv
    simp at hv
  haveI : Nonempty Cs := hCsNe
  haveI : Nonempty Cm := hCmNe
  haveI : AlgebraicGeometry.IsIntegral Cs := isIntegral_of_isOpenImmersion psb
  haveI : AlgebraicGeometry.IsIntegral Cm := isIntegral_of_isOpenImmersion pma
  -- The common chart: the intersection of the two dense opens in `Va`.
  let W : Va.Opens := psVa.opensRange ⊓ pmVa.opensRange
  have hWne : Nonempty ↥W.toScheme := by
    obtain ⟨c⟩ := hCsNe
    obtain ⟨d⟩ := hCmNe
    have h1 : (psVa.opensRange : Set Va).Nonempty := by
      rw [Scheme.Hom.coe_opensRange]
      exact ⟨psVa c, c, rfl⟩
    have h2 : (pmVa.opensRange : Set Va).Nonempty := by
      rw [Scheme.Hom.coe_opensRange]
      exact ⟨pmVa d, d, rfl⟩
    obtain ⟨y, -, hy1, hy2⟩ := (inferInstance : IrreducibleSpace Va).isPreirreducible_univ
      (psVa.opensRange : Set Va) (pmVa.opensRange : Set Va)
      psVa.opensRange.isOpen pmVa.opensRange.isOpen (by simpa using h1) (by simpa using h2)
    exact ⟨⟨y, hy1, hy2⟩⟩
  haveI : Nonempty ↥W.toScheme := hWne
  haveI : AlgebraicGeometry.IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  let kU : W.toScheme ⟶ Va := W.ι
  have hrange_s : Set.range (⇑kU) ⊆ Set.range (⇑psVa) := by
    rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange]
    intro y hy
    exact hy.1
  have hrange_m : Set.range (⇑kU) ⊆ Set.range (⇑pmVa) := by
    rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange]
    intro y hy
    exact hy.2
  let ls : W.toScheme ⟶ Cs := IsOpenImmersion.lift psVa kU hrange_s
  let lm : W.toScheme ⟶ Cm := IsOpenImmersion.lift pmVa kU hrange_m
  have hls : ls ≫ psVa = kU := IsOpenImmersion.lift_fac psVa kU hrange_s
  have hlm : lm ≫ pmVa = kU := IsOpenImmersion.lift_fac pmVa kU hrange_m
  haveI : IsOpenImmersion ls :=
    AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift
      psVa.toLRSHom kU.toLRSHom hrange_s
  haveI : IsOpenImmersion lm :=
    AlgebraicGeometry.LocallyRingedSpace.IsOpenImmersion.isOpenImmersion_lift
      pmVa.toLRSHom kU.toLRSHom hrange_m
  haveI : IsDominant ls := by
    haveI : IsDominant (ls ≫ psVa) := by
      rw [hls]
      infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion ls psVa
  haveI : IsDominant lm := by
    haveI : IsDominant (lm ≫ pmVa) := by
      rw [hlm]
      infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion lm pmVa
  let iU : W.toScheme ⟶ AS0.2.2.1 := ls ≫ psb
  let jU : W.toScheme ⟶ AS1.2.2.1 := lm ≫ pma
  haveI : IsDominant iU := inferInstanceAs (IsDominant (ls ≫ psb))
  haveI : IsDominant jU := inferInstanceAs (IsDominant (lm ≫ pma))
  -- The comparison isomorphism of the selected coarse spaces, over the base.
  have hbase_s : Nonempty (Pseudofunctor.StrongTrans.Modification
        (((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp
          π.left).vcomp (ofPresheafHom M.hom.hom))
        (ν.sourceWhole.W.toStackOver ν.source).toBase) := by
    have hπw : π.left.vcomp (ofPresheafHom M.hom.hom) = ν.source.toBase := π.w
    have hinclw : (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp
        ν.source.toBase = (ν.sourceWhole.W.toStackOver ν.source).toBase :=
      (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).w
    refine nonempty_modification_trans
      ⟨(CategoryTheory.Pseudofunctor.StrongTrans.associator
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left π.left
        (ofPresheafHom M.hom.hom)).hom.as⟩
      (nonempty_modification_trans
        ⟨(CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
          ⟨(nonempty_modification_of_eq hπw).some⟩).as⟩
        (nonempty_modification_of_eq hinclw))
  have hbase_m : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left.vcomp
          (ofPresheafHom M.hom.hom))
        (MWhole.W.toStackOver (StackOver.ofAlgSpace M)).toBase) :=
    nonempty_modification_of_eq
      (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).w
  have hover_s : es.hom ≫ M.hom = AS0.1.hom :=
    coarseModuli_isOver_of_modification hCoarse0 hsmod hbase_s
  have hover_m : em.hom ≫ M.hom = AS1.1.hom :=
    coarseModuli_isOver_of_modification hCoarse1 hmmod hbase_m
  have hover_c : (es.hom ≫ em.inv) ≫ AS1.1.hom = AS0.1.hom := by
    calc (es.hom ≫ em.inv) ≫ AS1.1.hom
        = es.hom ≫ (em.inv ≫ AS1.1.hom) := Category.assoc _ _ _
      _ = es.hom ≫ (em.inv ≫ (em.hom ≫ M.hom)) := by rw [hover_m]
      _ = es.hom ≫ ((em.inv ≫ em.hom) ≫ M.hom) := by rw [Category.assoc]
      _ = es.hom ≫ M.hom := by rw [em.inv_hom_id, Category.id_comp]
      _ = AS0.1.hom := hover_s
  let cOver : AS0.1 ⟶ AS1.1 := Over.homMk (es.hom ≫ em.inv) hover_c
  -- Equalities of strong transformations into `M`.
  have hs_eq : AS0.2.1.left.vcomp (ofPresheafHom es.hom.hom) =
      (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp π.left :=
    strongTrans_eq_of_modification_ofAlgSpace hsmod
  have hm_eq : AS1.2.1.left.vcomp (ofPresheafHom em.hom.hom) =
      (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left :=
    strongTrans_eq_of_modification_ofAlgSpace hmmod
  have hmod_eq : π₀.left.vcomp
        (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left = π.left :=
    strongTrans_eq_of_modification_ofAlgSpace hmod
  -- The field isomorphism.
  let e_equiv : substackFunctionField ν.source ν.sourceWhole ≃+*
      substackFunctionField (StackOver.ofAlgSpace M) MWhole :=
    φs.trans φm.symm
  refine ⟨ν.fieldIso.trans e_equiv, ?_⟩
  rw [stackFunctionFieldPullback_eq_substack, substackFunctionFieldPullback_def]
  refine ⟨cOver, W.toScheme, iU, jU, ?_, ?_, inferInstance, ?_, inferInstance, inferInstance,
    inferInstance, ?_⟩
  · -- The modification comparing the coarse maps.
    have hcompId : em.hom.hom ≫ em.inv.hom = 𝟙 AS1.1.left.obj :=
      congrArg (fun f => f.hom) em.hom_inv_id
    have hEqId : (Pseudofunctor.StrongTrans.id (ofAlgSpace AS1.1.left).toSchPseudofunctor) =
        (ofPresheafHom em.hom.hom).vcomp (ofPresheafHom em.inv.hom) := by
      rw [strongTrans_id_ofPresheafHom_algSpace, ← hcompId]
      exact ofPresheafHom_comp_algSpace em.hom.hom em.inv.hom
    let g₀ : (ν.sourceWhole.W.toStackOver ν.source).toOver ⟶
        (MWhole.W.toStackOver (StackOver.ofAlgSpace M)).toOver :=
      (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W) ≫ π₀
    have hRmod : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((g₀.left).vcomp
          AS1.2.1.left)
        (Pseudofunctor.StrongTrans.vcomp
          ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp π.left)
          (ofPresheafHom em.inv.hom))) := by
      have h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (((g₀.left).vcomp
            AS1.2.1.left).vcomp (ofPresheafHom em.hom.hom))
          ((ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left.vcomp π.left)) :=
        nonempty_modification_trans
          ⟨(CategoryTheory.Pseudofunctor.StrongTrans.associator
            g₀.left
            AS1.2.1.left (ofPresheafHom em.hom.hom)).hom.as⟩
          (nonempty_modification_trans
            ⟨(CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft
              g₀.left
              ⟨hmmod.some⟩).as⟩
            (nonempty_modification_trans
              ⟨(CategoryTheory.Pseudofunctor.StrongTrans.associator
                (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left π₀.left
                (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left).hom.as⟩
              ⟨(CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft
                (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
                ⟨hmod.some⟩).as⟩))
      have h2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          ((g₀.left).vcomp
            AS1.2.1.left)
          (Pseudofunctor.StrongTrans.vcomp
            (((g₀.left).vcomp AS1.2.1.left).vcomp (ofPresheafHom em.hom.hom))
            (ofPresheafHom em.inv.hom))) :=
        nonempty_modification_trans
          ⟨(CategoryTheory.Pseudofunctor.StrongTrans.rightUnitor
            (g₀.left.vcomp
              AS1.2.1.left)).inv.as⟩
          (nonempty_modification_trans
            ⟨(CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft
              (g₀.left.vcomp
                AS1.2.1.left)
              ⟨(nonempty_modification_of_eq hEqId).some⟩).as⟩
            ⟨(CategoryTheory.Pseudofunctor.StrongTrans.associator
              (g₀.left.vcomp
                AS1.2.1.left)
              (ofPresheafHom em.hom.hom) (ofPresheafHom em.inv.hom)).inv.as⟩)
      exact nonempty_modification_trans h2
        ⟨(CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight ⟨h1.some⟩
          (ofPresheafHom em.inv.hom)).as⟩
    refine nonempty_modification_trans
      (nonempty_modification_trans
        (nonempty_modification_of_eq (congrArg _
          (ofPresheafHom_comp_algSpace es.hom.hom em.inv.hom)))
        (nonempty_modification_trans
          ⟨(CategoryTheory.Pseudofunctor.StrongTrans.associator AS0.2.1.left
            (ofPresheafHom es.hom.hom) (ofPresheafHom em.inv.hom)).inv.as⟩
          ⟨(CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight ⟨hsmod.some⟩
            (ofPresheafHom em.inv.hom)).as⟩))
      (nonempty_modification_symm_stack hRmod)
  · -- The chart equation in the selected coarse space of `MWhole`.
    have hcompId : em.hom.hom ≫ em.inv.hom = 𝟙 AS1.1.left.obj :=
      congrArg (fun f => f.hom) em.hom_inv_id
    have hpm : yoneda.map pma ≫ AS1.2.2.2.1 =
        (yoneda.map pmVa ≫ ja) ≫ em.inv.hom := by
      calc yoneda.map pma ≫ AS1.2.2.2.1
          = (yoneda.map pma ≫ AS1.2.2.2.1 ≫ em.hom.hom) ≫ em.inv.hom := by
            simp only [Category.assoc, hcompId, Category.comp_id]
        _ = (yoneda.map pmVa ≫ ja) ≫ em.inv.hom := by rw [← hmc]
    calc yoneda.map iU ≫ AS0.2.2.2.1 ≫ cOver.left.hom
        = yoneda.map ls ≫ yoneda.map psb ≫ AS0.2.2.2.1 ≫ es.hom.hom ≫ em.inv.hom := by
          show yoneda.map (ls ≫ psb) ≫ AS0.2.2.2.1 ≫ (es.hom.hom ≫ em.inv.hom) = _
          simp only [yoneda.map_comp, Category.assoc]
      _ = (yoneda.map ls ≫ (yoneda.map psb ≫ AS0.2.2.2.1 ≫ es.hom.hom)) ≫ em.inv.hom := by
          simp only [Category.assoc]
      _ = (yoneda.map ls ≫ (yoneda.map psVa ≫ ja)) ≫ em.inv.hom := by
          rw [← hsc]
      _ = (yoneda.map ls ≫ yoneda.map psVa) ≫ ja ≫ em.inv.hom := by
          simp only [Category.assoc]
      _ = yoneda.map kU ≫ ja ≫ em.inv.hom := by
          rw [← yoneda.map_comp, hls]
      _ = (yoneda.map lm ≫ yoneda.map pmVa) ≫ ja ≫ em.inv.hom := by
          rw [← hlm, yoneda.map_comp]
      _ = yoneda.map jU ≫ AS1.2.2.2.1 := by
          show (yoneda.map lm ≫ yoneda.map pmVa) ≫ ja ≫ em.inv.hom =
            yoneda.map (lm ≫ pma) ≫ AS1.2.2.2.1
          simp only [yoneda.map_comp, Category.assoc, hpm]
  · -- `iU` has dense range.
    exact (inferInstance : IsDominant iU).denseRange
  · -- The function field equation.
    intro _ _ _ x
    have hψ : (ν.fieldIso.toRingHom.comp (ν.fieldIso.trans e_equiv).symm.toRingHom) x =
        e_equiv.symm x := by
      simp
    have hψ0 : e_equiv.symm x = φs.symm (φm x) := rfl
    have key : ∀ z : AS1.2.2.1.functionField,
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap iU) (φs.symm (φm z)) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap jU) z := by
      intro z
      calc (AlgebraicGeometry.Scheme.Hom.functionFieldMap iU) (φs.symm (φm z))
          = (AlgebraicGeometry.Scheme.Hom.functionFieldMap ls)
              ((AlgebraicGeometry.Scheme.Hom.functionFieldMap psb)
                (φs.symm (φm z))) := by
            show (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ls ≫ psb)) _ = _
            simp [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
        _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap ls)
              ((AlgebraicGeometry.Scheme.Hom.functionFieldMap psVa) (φm z)) := by
            congr 1
            have h := hsfield (φs.symm (φm z))
            rw [RingEquiv.apply_symm_apply] at h
            exact h.symm
        _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ls ≫ psVa)) (φm z) := by
            simp [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
        _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (lm ≫ pmVa)) (φm z) := by
            have hfm : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ls ≫ psVa)) =
                (AlgebraicGeometry.Scheme.Hom.functionFieldMap (lm ≫ pmVa)) := by
              congr 1
              exact hls.trans hlm.symm
            rw [hfm]
        _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap lm)
              ((AlgebraicGeometry.Scheme.Hom.functionFieldMap pmVa) (φm z)) := by
            simp [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
        _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap lm)
              ((AlgebraicGeometry.Scheme.Hom.functionFieldMap pma) z) :=
            congrArg _ (hmfield z)
        _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap jU) z := by
            show _ = (AlgebraicGeometry.Scheme.Hom.functionFieldMap (lm ≫ pma)) z
            simp [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
    rw [hψ, hψ0]
    exact key x

end HodgeAtoms.Stack
