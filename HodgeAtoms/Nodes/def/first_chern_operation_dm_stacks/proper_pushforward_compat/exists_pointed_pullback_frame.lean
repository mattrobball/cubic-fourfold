module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_hom_closed
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.dominant_rational_section_pullback_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.Spaces

/-- Lift a frame for a representative through a point of the source,
retaining the representative of the pulled-back germ. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.proper_pushforward_compat.section_divisor_pullback_contracted_eq_zero.0.HodgeAtoms.Stack.exists_pointed_pullback_frame"]
theorem exists_pointed_pullback_frame
    {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (t.vcomp φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (r : rationalSectionRepresentative Y F)
    (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) Y)
    (hq : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hU : ∀ (T : Scheme.{u})
      (g : AlgSpace.ofScheme.obj T ⟶ (⟨AlgSpace.ofScheme.obj U, q, hq⟩ :
        AlgebraicSpaceEtaleObject Y.toSchPseudofunctor).V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme Y T
        ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp q) t ∈ r.denseOpen.val)
    (hframe : ∀ {T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
      (f : T ⟶ ⟨AlgSpace.ofScheme.obj U, q, hq⟩) (m : F.val.obj (op T)),
      let z : F.val.obj (op T) :=
        r.sectionData.val (op ⟨T, denseOpenEtale_mem_of_hom r.denseOpen.val f hU⟩)
      ∃! a : (structureSheaf Y.toSchPseudofunctor).obj.obj (op T), a • z = m)
    (s : rationalSection Y F) (hr : rationalSection.mk r = s)
    (x : dmFiniteTypeProperStacks.points X)
    (hx : fPts x ∈ Set.range (dmFiniteTypeProperStacks.pointOfScheme Y U q)) :
    let M := rationalSectionPullbackTarget φ hX hY F
    ∃ (v : rationalSectionRepresentative X M)
      (P : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack P) X)
      (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
      (y : P)
      (hP : ∀ (L : Scheme.{u}) (g : AlgSpace.ofScheme.obj L ⟶ AlgSpace.ofScheme.obj P) (l : L),
        dmFiniteTypeProperStacks.pointOfScheme X L
          ((ofPresheafHom g.hom).vcomp p) l ∈ v.denseOpen.val),
      rationalSection.mk v = rationalSectionPullback φ hX hY F fPts hfPts hfPtsEq hPullDense s ∧
      dmFiniteTypeProperStacks.pointOfScheme X P p y = x ∧
      ∀ {A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (k : A ⟶ ⟨AlgSpace.ofScheme.obj P, p, hp⟩) (m : M.val.obj (op A)),
        let z : M.val.obj (op A) :=
          v.sectionData.val (op ⟨A, denseOpenEtale_mem_of_hom v.denseOpen.val k hP⟩)
        ∃! b : (structureSheaf X.toSchPseudofunctor).obj.obj (op A), b • z = m := by
  intro M
  let v := rationalSectionRepresentative.pullback φ hX hY F fPts hfPts hfPtsEq hPullDense r
  have hv : x ∈ v.denseOpen.val := by
    obtain ⟨u, hu⟩ := hx
    have hmem : dmFiniteTypeProperStacks.pointOfScheme Y U q u ∈ r.denseOpen.val := by
      have hj := hU U (AlgSpace.ofScheme.map (𝟙 U)) u
      exact (congrArg (fun y => y ∈ r.denseOpen.val)
        ((StackPoints.ofScheme_precomp q (𝟙 U) u).trans (by rw [dmFiniteTypeProperStacks_pointOfScheme]; simp))).mp hj
    dsimp only [v]
    rw [rationalSectionRepresentative.pullback_domain]
    exact Set.mem_preimage.mpr ((congrArg (fun y => y ∈ r.denseOpen.val) hu).mp hmem)
  obtain ⟨P, p, hp, j, ⟨e⟩, ⟨y, hy⟩, hP⟩ :=
    exists_pointed_etale_chart_span φ hX hY fPts hfPts hfPtsEq U q hq x hx
      v.denseOpen.val v.denseOpen.property.1 hv
  refine ⟨v, P, p, hp, y, hP, ?_, hy, ?_⟩
  · exact (rationalSectionPullback_quotMk φ hX hY F fPts hfPts hfPtsEq hPullDense r).symm.trans
      (congrArg (rationalSectionPullback φ hX hY F fPts hfPts hfPtsEq hPullDense) hr)
  · intro A k m
    exact rationalSectionPullback_slice_frame φ hX hY F fPts hfPts hfPtsEq hPullDense r
      U q hq hU hframe P p hp j e hP k m

end HodgeAtoms.Stack
