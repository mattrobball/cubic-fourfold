module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_hom_closed
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_independent
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_module
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_finite_support_child2
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_finite_support_child2_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_object_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
import HodgeAtoms.Nodes.«def».chow.unit_trivializationGeneratorRationalUnit_self
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.TowerStep
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.Spaces
open AlgebraicGeometry.Scheme.Modules (trivializationGenerator)

/-- Compute the order in a frame given on an integral order chart. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_contracted_eq_zero.0.HodgeAtoms.Stack.sectionOrder_zero_of_integral_frame"]
private theorem sectionOrder_zero_of_integral_frame
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (a : normalizationDatum X W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M) (hs : s ≠ zeroRationalSection a.source.X M)
    (r : rationalSectionRepresentative a.source.X M) (hr : rationalSection.mk r = s)
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartEtale X W a D)
    (hP : ∀ (L : Scheme.{u}) (g : AlgSpace.ofScheme.obj L ⟶ AlgSpace.ofScheme.obj c.U) (l : L),
      dmFiniteTypeProperStacks.pointOfScheme a.source.X L
        ((ofPresheafHom g.hom).vcomp c.p) l ∈ r.denseOpen.val)
    (hframe : ∀ {A : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor}
      (k : A ⟶ ⟨AlgSpace.ofScheme.obj c.U, c.p, c.hp⟩) (m : M.val.obj (op A)),
      let z : M.val.obj (op A) :=
        r.sectionData.val (op ⟨A, denseOpenEtale_mem_of_hom r.denseOpen.val k hP⟩)
      ∃! b : (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op A), b • z = m) :
    sectionOrder X W a M s hs D = 0 := by
  classical
  let S := a.source.X
  let R := structureSheaf S.toSchPseudofunctor
  let A : AlgebraicSpaceEtaleObject S.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj c.U, c.p, c.hp⟩
  let obj (V : (Over A)ᵒᵖ) : denseOpenEtaleSubcategory S r.denseOpen :=
    ⟨V.unop.left, denseOpenEtale_mem_of_hom _ V.unop.hom hP⟩
  let z : (M.over A).sections := ⟨fun V => r.sectionData.val (op (obj V)), by
    intro V V' f
    let m : M.val.obj (op V.unop.left) := r.sectionData.val (op (obj V))
    let m' : M.val.obj (op V'.unop.left) := r.sectionData.val (op (obj V'))
    change (M.val.map f.unop.left.op).hom m = m'
    exact r.sectionData.property
      (ObjectProperty.homMk (X := obj V') (Y := obj V) f.unop.left).op⟩
  have hi : IsIso ((M.over A).unitHomEquiv.symm z) := by
    apply TauCeti.SheafOfModules.isIso_unitHomEquiv_symm
    intro V
    apply (Function.bijective_iff_existsUnique _).2
    intro m
    exact hframe V.unop.hom m
  let e := asIso ((M.over A).unitHomEquiv.symm z)
  let : IsIntegral c.U := c.hIntegral
  let : IsLocallyNoetherian c.U := c.hLocallyNoetherian
  obtain ⟨N, α, hN, -⟩ := sectionOrderChartTrivializationModule_exists X W a M D c
  let : SheafOfModules.isInvertible c.U N := hN
  let Z := zariskiRestrictionObj S.toSchPseudofunctor c.U c.p c.hp
  have compareFrame : ∃ (j : Z ⊤ ⟶ A)
      (b : _root_.SheafOfModules.free (R := c.U.ringCatSheaf.over ⊤) PUnit ≅ N.over ⊤),
      (α.hom.app (op ⊤) (ULift.up (trivializationGenerator N b)) : M.val.obj (op (Z ⊤))) =
        e.hom.val.app (op (Over.mk j)) (1 : R.obj.obj (op (Z ⊤))) := by
    obtain ⟨j, ρ, hcmp⟩ := exists_chartFrameComparison S a.sourceWhole.isDeligneMumford c.U c.p c.hp
    obtain ⟨b, hb⟩ := hcmp M N α e
    refine ⟨j ⊤, b, ?_⟩
    have heq := hb ⊤ 1
    have htop : homOfLE (le_top : (⊤ : c.U.Opens) ≤ ⊤) = 𝟙 (⊤ : c.U.Opens) :=
      Subsingleton.elim _ _
    rw [htop, op_id, N.presheaf.map_id, ConcreteCategory.id_apply,
      one_smul, map_one, one_smul] at heq
    exact heq
  obtain ⟨j, b, hb⟩ := compareFrame
  have hgen : (α.hom.app (op ⊤) (ULift.up (trivializationGenerator N b)) :
      M.val.obj (op (Z ⊤))) =
      r.sectionData.val (op (obj (op (Over.mk j)))) := by
    refine hb.trans ?_
    let V := op (Over.mk j)
    exact (TauCeti.SheafOfModules.unitHomEquiv_symm_val_app (M := M.over A) z V 1).trans
      (one_smul ((R.over A).obj.obj V) (z.eval V))
  let m : sectionOrderChartTrivialization X W a M s hs D c :=
    { Mchart := N, hMchart := α, hInvertible := hN, O := ⊤, e := b, hDense := dense_univ
      sRep := r, sRep_eq := hr, hChartMem := (obj (op (Over.mk j))).property, hGenerator := hgen }
  obtain ⟨l⟩ := sectionOrderChartPulled_exists X W a M s hs D c m
  have horder : sectionOrder X W a M s hs D =
      HodgeAtoms.Chow.rationalSectionDivisor N b dense_univ c.u :=
    sectionOrderFiniteSupport_child2 X W a M s hs D ⟨c, m, l⟩
  let : Nonempty (⊤ : c.U.Opens) := ⟨⟨c.u, trivial⟩⟩
  rw [horder, HodgeAtoms.Chow.rationalSectionDivisor_apply N b dense_univ b
    (show c.u ∈ (⊤ : c.U.Opens) from trivial),
    HodgeAtoms.Chow.trivializationGeneratorRationalUnit_self, inv_one, Units.val_one, Scheme.ord_one]
  rfl

/-- A representative framing the slice of a chart through the generic point
has order zero. Restrict to an integral neighbourhood before reading the order. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_contracted_eq_zero.0.HodgeAtoms.Stack.sectionOrder_zero_of_pointed_frame"]
theorem sectionOrder_zero_of_pointed_frame
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (a : normalizationDatum X W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M) (hs : s ≠ zeroRationalSection a.source.X M)
    (r : rationalSectionRepresentative a.source.X M) (hr : rationalSection.mk r = s)
    (D : IntegralClosedSubstack a.source)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D.W.toStack) (x : T)
    (hx : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack T t x) Set.univ)
    (P : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack P) a.source.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p) (y : P)
    (hy : dmFiniteTypeProperStacks.pointOfScheme a.source.X P p y =
      dmFiniteTypeProperStacks.pointOfScheme a.source.X T
        (t.vcomp (D.W.inclusionOver a.source).left) x)
    (hP : ∀ (L : Scheme.{u}) (g : AlgSpace.ofScheme.obj L ⟶ AlgSpace.ofScheme.obj P) (l : L),
      dmFiniteTypeProperStacks.pointOfScheme a.source.X L
        ((ofPresheafHom g.hom).vcomp p) l ∈ r.denseOpen.val)
    (hframe : ∀ {A : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor}
      (k : A ⟶ ⟨AlgSpace.ofScheme.obj P, p, hp⟩) (m : M.val.obj (op A)),
      let z : M.val.obj (op A) :=
        r.sectionData.val (op ⟨A, denseOpenEtale_mem_of_hom r.denseOpen.val k hP⟩)
      ∃! b : (structureSheaf a.source.X.toSchPseudofunctor).obj.obj (op A), b • z = m) :
    sectionOrder X W a M s hs D = 0 := by
  classical
  let S := a.source.X
  let π : P ⟶ B := a.source.str ((p.app (.mk (op P))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩))
  let : LocallyOfFiniteType π := chart_locallyOfFiniteType a.source a.sourceWhole.isFiniteType P p hp
  let : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian π
  let : IsNormalScheme P := a.normal_etale_chart P p hp
  let : Stacks.AlgebraicGeometry.IsNormal P :=
    (Stacks.AlgebraicGeometry.isNormal_iff_stalk_normal P).2 (fun _ => ⟨inferInstance, inferInstance⟩)
  obtain ⟨O, hyO, hO⟩ :=
    Stacks.AlgebraicGeometry.GoodNeighbourhood.exists_isIntegral_opens_of_isNormal P y
  let q : StackInGroupoids.Hom (schemeStack O.toScheme) S :=
    (ofPresheafHom (yoneda.map O.ι)).vcomp p
  have hq : IsRepresentableWith (HoldsViaSome @Etale) q :=
    openRestriction_isEtale S.toSchPseudofunctor P p hp O
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := points_map_continuous_existsUnique q
  let c : sectionOrderChartEtale X W a D :=
    { U := O.toScheme, p := q, hp := hq, hSchemeDM := schemeStack_isDeligneMumford _
      fPts := g, hfPts := hg, hfPtsEq := hg', hPullDense := etaleChart_pullDense q hq g hg'
      hIntegral := hO, hLocallyNoetherian := isLocallyNoetherian_of_isOpenImmersion O.ι
      u := ⟨y, hyO⟩
      hGeneric := ⟨T, t, x, hx, (StackPoints.ofScheme_precomp p O.ι ⟨y, hyO⟩).trans hy⟩ }
  let A : AlgebraicSpaceEtaleObject S.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj c.U, c.p, c.hp⟩
  let A₀ : AlgebraicSpaceEtaleObject S.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj P, p, hp⟩
  let k : A ⟶ A₀ := ⟨AlgSpace.ofScheme.map O.ι, Iso.refl _⟩
  refine sectionOrder_zero_of_integral_frame X W a M s hs r hr D c
    (denseOpenEtale_mem_of_hom _ k hP) ?_
  intro A' j m
  exact hframe (j ≫ k) m

end HodgeAtoms.Stack
