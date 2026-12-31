module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.zero_rational_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_zero_germ_open_vanish
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_open_section_vanishing_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_germ_eqvgen
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

theorem rationalSectionPullback_quotMk {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (r : rationalSectionRepresentative Y L) :
    rationalSectionPullback φ hX hY L fPts hfPts hfPtsEq hPullDense (rationalSection.mk r) =
      (rationalSection.mk (rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r) :
        rationalSection X ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison X).inv).obj
          ((CategoryTheory.Sheaf.modulePullback
            (structureSheafCommRing Y.toSchPseudofunctor)
            (structureSheafCommRing X.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism φ hY hX)).obj
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison Y).hom).obj L)))) := by
  simp only [rationalSectionPullback, rationalSection.lift_mk]

theorem quotMk_eq_zero_of_eqvgen {α : Type*} (R : α → α → Prop)
    (a b : α) (q : Quot R)
    (hq : Relation.EqvGen R a b)
    (hzPull : Quot.mk R a = q) :
    Quot.mk R b = q :=
  (Quot.eq.mpr hq).symm.trans hzPull

/-- Equal germs of rational-section representatives are related by dense-open agreement. -/
private theorem rationalSectionGerm_of_mk_eq_mk {X : StackInGroupoids.{u}}
    {N : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
    {a b : rationalSectionRepresentative X N}
    (h : rationalSection.mk a = rationalSection.mk b) : rationalSectionGermRelation X N a b :=
  rationalSectionGerm_eqvgen X N a b (rationalSection.mk_eq_mk.mp h)

/-- Every representative of an equality of rational sections can be chosen on the
right-hand side so that it is germ-related to the given representative on the left. -/
private theorem exists_germRelation_of_mk_eq {X : StackInGroupoids.{u}}
    {N : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
    {a : rationalSectionRepresentative X N} {q : rationalSection X N}
    (h : rationalSection.mk a = q) :
    ∃ b, rationalSection.mk b = q ∧ rationalSectionGermRelation X N a b := by
  revert h
  refine rationalSection.inductionOn q ?_
  intro b h
  exact ⟨b, rfl, rationalSectionGerm_of_mk_eq_mk h⟩

/-- A pulled-back representative whose germ is zero agrees on a dense open with some
representative of the zero rational section. -/
private theorem exists_germRelation_of_pullback_mk_eq_zero {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (r : rationalSectionRepresentative Y L)
    (h : rationalSectionPullback φ hX hY L fPts hfPts hfPtsEq hPullDense (rationalSection.mk r) =
      zeroRationalSection X (rationalSectionPullbackTarget φ hX hY L)) :
    ∃ z', (rationalSection.mk z' : rationalSection X (rationalSectionPullbackTarget φ hX hY L)) =
      zeroRationalSection X (rationalSectionPullbackTarget φ hX hY L) ∧
      rationalSectionGermRelation X (rationalSectionPullbackTarget φ hX hY L)
        (rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r) z' := by
  have hPull := (rationalSectionPullback_quotMk φ hX hY L fPts hfPts hfPtsEq hPullDense r).symm.trans h
  exact exists_germRelation_of_mk_eq hPull

/-- A zero pullback germ gives an open dense part of the source on which the pulled-back
representative vanishes. -/
@[blueprint "normalization_pullback_zero_source_open_vanish"]
private theorem normalization_pullback_zero_source_open_vanish
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (hWDM : IsDeligneMumford W.W.toStack)
    (M : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points a.source.X →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) a.source.X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t a.nu.left) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A))
    (r : rationalSectionRepresentative W.W.toStack M) :
    let N := rationalSectionPullbackTarget
      (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
      a.sourceWhole.isDeligneMumford hWDM M
    let r' := rationalSectionRepresentative.pullback
      (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
      a.sourceWhole.isDeligneMumford hWDM M fPts hfPts hfPtsEq hPullDense r
    (hcontra : rationalSectionPullback (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
      a.sourceWhole.isDeligneMumford hWDM M fPts hfPts hfPtsEq hPullDense
      (rationalSection.mk r) = zeroRationalSection a.source.X N) →
    ∃ B' : {s : Set (dmFiniteTypeProperStacks.points a.source.X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) s},
      ∃ hB' : B'.1 ⊆ r'.1.1,
        ∀ (V : AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor)
          (hV : ∀ (T : Scheme.{u})
            (g : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
            dmFiniteTypeProperStacks.pointOfScheme a.source.X T
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ B'.1),
          (r'.2.1 (Opposite.op ⟨V, fun T g t => hB' (hV T g t)⟩) :
            N.val.presheaf.obj (Opposite.op V)) =
            (0 : N.val.presheaf.obj (Opposite.op V)) := by
  intro N r' hcontra
  obtain ⟨z', hz', hGerm⟩ := exists_germRelation_of_pullback_mk_eq_zero
    (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
    a.sourceWhole.isDeligneMumford hWDM M fPts hfPts hfPtsEq hPullDense r hcontra
  have hmkSource : (rationalSection.mk r' : rationalSection a.source.X N) =
      zeroRationalSection a.source.X N :=
    (rationalSection.sound hGerm).trans hz'
  exact rationalSection_mk_eq_zero_gives_dense_open_vanish N r' hmkSource

/-- Pulling back a nonzero rational section of a module sheaf along the normalization morphism of
an integral closed substack yields a nonzero rational section. -/
@[blueprint "normalization_rational_section_pullback_ne_zero"]
theorem normalization_rationalSectionPullback_ne_zero
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (hWDM : IsDeligneMumford W.W.toStack)
    (M : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points a.source.X →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology a.source.X)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) a.source.X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme a.source.X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t a.nu.left) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology a.source.X) (fPts ⁻¹' A))
    (s : rationalSection W.W.toStack M)
    (hs : s ≠ zeroRationalSection W.W.toStack M) :
    rationalSectionPullback (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
      a.sourceWhole.isDeligneMumford hWDM M
      fPts hfPts hfPtsEq hPullDense s ≠
      zeroRationalSection a.source.X
        (rationalSectionPullbackTarget (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
          a.sourceWhole.isDeligneMumford hWDM M) := by
  revert hs
  refine rationalSection.inductionOn s ?_
  intro r hs hcontra
  rcases normalization_pullback_zero_source_open_vanish Y W a hWDM M fPts hfPts
      hfPtsEq hPullDense r hcontra with
    ⟨B', hB', hVanish'⟩
  rcases normalization_openSection_vanishing_descent Y W a hWDM M
      fPts hfPts hfPtsEq hPullDense r B' hB' hVanish' with
    ⟨C, hC, hVanishW⟩
  have hGermW : rationalSectionGermRelation W.W.toStack M r
      ⟨⟨Set.univ, @isOpen_univ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack),
        @dense_univ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)⟩,
        ⟨fun V => (0 : M.val.presheaf.obj (Opposite.op V.unop.1)),
          fun _ => map_zero (M.val.presheaf.map _).hom⟩⟩ :=
    ⟨⟨C.1, C.2.1, C.2.2⟩, fun _ hx => ⟨hC hx, trivial⟩,
      fun U => hVanishW U.unop.1 U.unop.2⟩
  exact hs (rationalSection.sound hGermW)

end HodgeAtoms.Stack.IntegralSubstack
