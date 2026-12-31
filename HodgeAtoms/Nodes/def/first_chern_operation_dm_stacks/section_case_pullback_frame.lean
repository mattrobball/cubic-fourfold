module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unit_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.exists_pointed_pullback_frame
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If a rational section on `Y` comes from an isomorphism `𝒪_Y ≅ M`, then its pullback along
a morphism `φ` with dense preimages has section order zero along every integral closed substack
of the normalization source of `X`. -/
theorem sectionOrder_pullback_rationalSectionOfUnitIso_eq_zero
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (a : normalizationDatum X W)
    (Y : StackInGroupoids.{u}) (hY : IsDeligneMumford Y)
    (M : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    [hM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.toSchPseudofunctor) M]
    (e : SheafOfModules.unit (structureSheaf Y.toSchPseudofunctor) ≅ M)
    (φ : StackInGroupoids.Hom a.source.X Y)
    (fPts : dmFiniteTypeProperStacks.points a.source.X →
      dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) a.source.X) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme Y T
          (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A)) :
    let Mq := rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford hY M
    let s := rationalSectionPullback φ a.sourceWhole.isDeligneMumford hY M
      fPts hfPts hfPtsEq hPullDense (rationalSectionOfUnitIso M e)
    ∀ (hs : s ≠ zeroRationalSection a.source.X Mq)
      (E : IntegralClosedSubstack a.source),
      @sectionOrder _ _ _ _ X W a Mq
        (isInvertible_rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford hY M hM)
        s hs E = 0 := by
  classical
  intro Mq s hs E
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) Mq :=
    isInvertible_rationalSectionPullbackTarget φ a.sourceWhole.isDeligneMumford hY M hM
  let r : rationalSectionRepresentative Y M := rationalSectionRepresentativeOfUnitIso M e
  have hr : rationalSection.mk r = rationalSectionOfUnitIso M e := (rationalSectionOfUnitIso_eq_mk M e).symm
  obtain ⟨c⟩ := sectionOrderChartEtale_exists X W a E
  obtain ⟨T, t, x, hx, hgen⟩ := c.hGeneric
  let x0 : dmFiniteTypeProperStacks.points a.source.X :=
    dmFiniteTypeProperStacks.pointOfScheme a.source.X c.U c.p c.u
  obtain ⟨U0, q0, hq0E, hq0S⟩ := hY.exists_etale_atlas
  have hq0Smooth : IsRepresentableWith (HoldsViaSome @Smooth) q0 := by
    obtain ⟨h1, h2, h3⟩ := hq0E
    refine ⟨h1, h2, fun T' t' => ?_⟩
    obtain ⟨Rr, π, hπ⟩ := h3 T' t'
    refine ⟨Rr, π, ?_⟩
    haveI := hπ
    infer_instance
  let A0 : SmoothAtlas Y.toSchPseudofunctor :=
    { U := U0
      map := q0
      isSmooth := hq0Smooth
      isSurjective := hq0S }
  have hsurj := smoothAtlas_pointOfScheme_surjective Y A0
  obtain ⟨y0, hy0⟩ := hsurj (fPts x0)
  have hU0 : ∀ (L : Scheme.{u})
      (g : AlgSpace.ofScheme.obj L ⟶
        (⟨AlgSpace.ofScheme.obj U0, q0, hq0E⟩ :
          AlgebraicSpaceEtaleObject Y.toSchPseudofunctor).V) (l : L),
      dmFiniteTypeProperStacks.pointOfScheme Y L
        ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp q0) l ∈ r.denseOpen.val := by
    intro L g l
    rw [show r.denseOpen = ⟨Set.univ,
      @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology Y),
      @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology Y)⟩ from
        rationalSectionRepresentativeOfUnitIso_denseOpen M e]
    trivial
  have hframeU0 : ∀ {A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (k : A ⟶ ⟨AlgSpace.ofScheme.obj U0, q0, hq0E⟩) (m : M.val.obj (op A)),
      let z : M.val.obj (op A) :=
        r.sectionData.val (op ⟨A, denseOpenEtale_mem_of_hom r.denseOpen.val k hU0⟩)
      ∃! b : (structureSheaf Y.toSchPseudofunctor).obj.obj (op A), b • z = m := by
    intro A k m
    have hmem : ∀ (T' : Scheme.{u}) (g : AlgSpace.ofScheme.obj T' ⟶ A.V) (t' : T'),
        dmFiniteTypeProperStacks.pointOfScheme Y T'
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) A.v) t' ∈
          ((rationalSectionRepresentativeOfUnitIso M e).denseOpen).val :=
      denseOpenEtale_mem_of_hom r.denseOpen.val k hU0
    exact frame_of_unitIso M e A hmem m
  obtain ⟨v, P, p, hp, y, hP, hvEq, hyx, hvframe⟩ :=
    exists_pointed_pullback_frame φ a.sourceWhole.isDeligneMumford hY M
      fPts hfPts hfPtsEq hPullDense r U0 q0 hq0E hU0 hframeU0
      (rationalSectionOfUnitIso M e) hr x0 ⟨y0, hy0⟩
  have hP' : ∀ (L : Scheme.{u}) (g : AlgSpace.ofScheme.obj L ⟶ AlgSpace.ofScheme.obj P) (l : L),
      dmFiniteTypeProperStacks.pointOfScheme a.source.X L
        ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp p) l ∈ v.denseOpen.val := hP
  have hy : dmFiniteTypeProperStacks.pointOfScheme a.source.X P p y =
      dmFiniteTypeProperStacks.pointOfScheme a.source.X T
        (t.vcomp (E.W.inclusionOver a.source).left) x := hyx.trans hgen
  refine sectionOrder_zero_of_pointed_frame X W a Mq s hs v ?_ E T t x hx P p hp y hy hP ?_
  · dsimp only [s]
    exact hvEq
  · intro A k m
    exact hvframe k m

end HodgeAtoms.Stack
