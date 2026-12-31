module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Base change of marked prestable curve families

The base change of an `n`-marked prestable curve family over a scheme `T` (with algebraic-space
total space, `Stack.MarkedCurveFamily`) along a morphism of schemes `h : T' ⟶ T`: the total space
is the fibre product of presheaves `C ×_T T'`, and the markings are the induced sections.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

namespace Stack

universe u

/-- The functor of points of a morphism of schemes, as a morphism of presheaves between the
underlying presheaves of `AlgSpace.ofScheme`. -/
local notation "Y⟪" f "⟫" => InducedCategory.Hom.hom (AlgSpace.ofScheme.map f)

/-- The base change of an `n`-marked prestable curve family `F` over `T` along a morphism of
schemes `h : T' ⟶ T`. Its total space is the fibre product of presheaves
`F.space ×_{T} T'` of the structure map of `F` and the functor of points of `h` (an algebraic
space by `isAlgebraicSpace_pullback`), with the second projection as structure map; its `i`th
marking is the section with first component `h ≫ sᵢ` and second component the identity. -/
@[blueprint "def.stack_layer.marked_curve_family_pullback"]
noncomputable def MarkedCurveFamily.pullback {T T' : Scheme.{u}} {n : ℕ} (h : T' ⟶ T)
    (F : MarkedCurveFamily T n) : MarkedCurveFamily T' n where
  space := Over.mk (ObjectProperty.homMk (Y := AlgSpace.ofScheme.obj T')
      (X := (⟨Limits.pullback F.space.hom.hom Y⟪h⟫,
        isAlgebraicSpace_pullback _ _ F.space.left.property
          (AlgSpace.ofScheme.obj T').property (AlgSpace.ofScheme.obj T).property⟩ :
            AlgSpace.{u}))
      (pullback.snd F.space.hom.hom Y⟪h⟫))
  marking i := ObjectProperty.homMk (X := AlgSpace.ofScheme.obj T')
      (Y := (⟨Limits.pullback F.space.hom.hom Y⟪h⟫,
        isAlgebraicSpace_pullback _ _ F.space.left.property
          (AlgSpace.ofScheme.obj T').property (AlgSpace.ofScheme.obj T).property⟩ :
            AlgSpace.{u}))
      (pullback.lift (AlgSpace.ofScheme.map h ≫ F.marking i).hom (𝟙 _) (by
        have := congrArg InducedCategory.Hom.hom
          (congrArg (AlgSpace.ofScheme.map h ≫ ·) (F.marking_comp_hom i))
        exact this.trans (Category.comp_id _) |>.trans (Category.id_comp _).symm))
  marking_comp_hom i := by
    ext1
    exact pullback.lift_snd _ _ _
  etaleLocally := by
    obtain ⟨𝒰, h𝒰⟩ := F.etaleLocally
    have : Scheme.etalePrecoverage.{u}.IsStableUnderBaseChange :=
      @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
        @Etale.{u} (Scheme.isJointlySurjectivePreserving _) inferInstance
    -- The cover of `T'`: `V'ᵢ = T' ×_T Vᵢ`, projections `p₁ : V'ᵢ ⟶ T'`, `p₂ : V'ᵢ ⟶ Vᵢ`.
    refine ⟨𝒰.pullback₁ h, fun i => ?_⟩
    -- Notation in the comments: `C' = C ×_T T'`, `L = C' ×_{T'} V'` and `M = C ×_T V`.
    have Ycomp : ∀ {X Y Z : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z),
        Y⟪a ≫ b⟫ = Y⟪a⟫ ≫ Y⟪b⟫ := fun a b => by
      rw [Functor.map_comp]; rfl
    obtain ⟨P, e, he, hm⟩ : ∃ (P : PointedPrestableFamily (𝒰.X i) n)
        (e : Limits.pullback F.space.hom.hom Y⟪𝒰.f i⟫ ≅
          (AlgSpace.ofScheme.obj P.total).obj),
        e.hom ≫ Y⟪P.toBase⟫ = pullback.snd F.space.hom.hom Y⟪𝒰.f i⟫ ∧
        ∀ j, Y⟪P.marking j⟫ ≫ e.inv ≫ pullback.fst F.space.hom.hom Y⟪𝒰.f i⟫ =
          Y⟪𝒰.f i⟫ ≫ (F.marking j).hom := h𝒰 i
    -- `C'` is the pullback of `C` along `h`.
    have S1 : IsPullback (pullback.fst F.space.hom.hom Y⟪h⟫)
        (pullback.snd F.space.hom.hom Y⟪h⟫) F.space.hom.hom Y⟪h⟫ :=
      IsPullback.of_hasPullback _ _
    -- `L` is the pullback of `C'` along `p₁`.
    have S2 : IsPullback
        (pullback.fst (pullback.snd F.space.hom.hom Y⟪h⟫) Y⟪pullback.fst h (𝒰.f i)⟫)
        (pullback.snd (pullback.snd F.space.hom.hom Y⟪h⟫) Y⟪pullback.fst h (𝒰.f i)⟫)
        (pullback.snd F.space.hom.hom Y⟪h⟫) Y⟪pullback.fst h (𝒰.f i)⟫ :=
      IsPullback.of_hasPullback _ _
    -- `M` is the pullback of `C` along `fᵢ : Vᵢ ⟶ T`.
    have S3 : IsPullback (pullback.fst F.space.hom.hom Y⟪𝒰.f i⟫)
        (pullback.snd F.space.hom.hom Y⟪𝒰.f i⟫) F.space.hom.hom Y⟪𝒰.f i⟫ :=
      IsPullback.of_hasPullback _ _
    have hcond : Y⟪pullback.snd h (𝒰.f i)⟫ ≫ Y⟪𝒰.f i⟫ =
        Y⟪pullback.fst h (𝒰.f i)⟫ ≫ Y⟪h⟫ := by
      rw [← Ycomp, ← Ycomp, pullback.condition]
    -- `L` is the pullback of `C` along `p₂ ≫ fᵢ = p₁ ≫ h` (pasting).
    have S12 : IsPullback
        (pullback.fst (pullback.snd F.space.hom.hom Y⟪h⟫) Y⟪pullback.fst h (𝒰.f i)⟫ ≫
          pullback.fst F.space.hom.hom Y⟪h⟫)
        (pullback.snd (pullback.snd F.space.hom.hom Y⟪h⟫) Y⟪pullback.fst h (𝒰.f i)⟫)
        F.space.hom.hom (Y⟪pullback.snd h (𝒰.f i)⟫ ≫ Y⟪𝒰.f i⟫) := by
      rw [hcond]
      exact S2.paste_horiz S1
    -- Hence `L` is the pullback of `M` along `p₂`, and (through `e`) of `Xᵢ` along `p₂`.
    have SL := IsPullback.of_right' S12 S3
    have Se : IsPullback e.hom (pullback.snd F.space.hom.hom Y⟪𝒰.f i⟫)
        Y⟪P.toBase⟫ (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
    have SLe := SL.paste_horiz Se
    rw [Category.comp_id] at SLe
    -- The functor of points of `Xᵢ ×_{Vᵢ} V'ᵢ` is also that pullback.
    have ST : IsPullback Y⟪pullback.fst P.toBase (pullback.snd h (𝒰.f i))⟫
        Y⟪pullback.snd P.toBase (pullback.snd h (𝒰.f i))⟫ Y⟪P.toBase⟫
        Y⟪pullback.snd h (𝒰.f i)⟫ :=
      (IsPullback.of_hasPullback P.toBase (pullback.snd h (𝒰.f i))).map yoneda
    refine ⟨P.pullback (pullback.snd h (𝒰.f i)), SLe.isoIsPullback _ _ ST, ?_, fun j => ?_⟩
    · exact SLe.isoIsPullback_hom_snd _ _ ST
    · have ht : (P.pullback (pullback.snd h (𝒰.f i))).marking j ≫
            pullback.fst P.toBase (pullback.snd h (𝒰.f i)) =
          pullback.snd h (𝒰.f i) ≫ P.marking j := pullback.lift_fst _ _ _
      have ht' : (P.pullback (pullback.snd h (𝒰.f i))).marking j ≫
          pullback.snd P.toBase (pullback.snd h (𝒰.f i)) = 𝟙 _ :=
        pullback.lift_snd _ _ _
      have k1 : (SLe.isoIsPullback _ _ ST).inv ≫
          pullback.fst (pullback.snd F.space.hom.hom Y⟪h⟫) Y⟪pullback.fst h (𝒰.f i)⟫ ≫
            pullback.fst F.space.hom.hom Y⟪h⟫ =
          Y⟪pullback.fst P.toBase (pullback.snd h (𝒰.f i))⟫ ≫ e.inv ≫
            pullback.fst F.space.hom.hom Y⟪𝒰.f i⟫ := by
        rw [← SLe.isoIsPullback_inv_fst_assoc _ _ ST]
        simp
        exact (IsPullback.lift_fst _ _ _ _).symm
      have h2 : Y⟪(P.pullback (pullback.snd h (𝒰.f i))).marking j⟫ ≫
            Y⟪pullback.fst P.toBase (pullback.snd h (𝒰.f i))⟫ =
          Y⟪pullback.snd h (𝒰.f i)⟫ ≫ Y⟪P.marking j⟫ :=
        (Ycomp _ _).symm.trans ((congrArg (fun x => Y⟪x⟫) ht).trans (Ycomp _ _))
      have h3 : Y⟪(P.pullback (pullback.snd h (𝒰.f i))).marking j⟫ ≫
          Y⟪pullback.snd P.toBase (pullback.snd h (𝒰.f i))⟫ = 𝟙 _ :=
        (Ycomp _ _).symm.trans ((congrArg (fun x => Y⟪x⟫) ht').trans
          (by rw [CategoryTheory.Functor.map_id]; rfl))
      have k2 : Y⟪(P.pullback (pullback.snd h (𝒰.f i))).marking j⟫ ≫
            Y⟪pullback.fst P.toBase (pullback.snd h (𝒰.f i))⟫ ≫
            e.inv ≫ pullback.fst F.space.hom.hom Y⟪𝒰.f i⟫ =
          Y⟪pullback.fst h (𝒰.f i)⟫ ≫ Y⟪h⟫ ≫ (F.marking j).hom :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ e.inv ≫ pullback.fst F.space.hom.hom Y⟪𝒰.f i⟫) h2).trans
          ((Category.assoc _ _ _).trans
          ((congrArg (Y⟪pullback.snd h (𝒰.f i)⟫ ≫ ·) (hm j)).trans
          ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (F.marking j).hom) hcond).trans (Category.assoc _ _ _))))))
      have s1 : ((SLe.isoIsPullback _ _ ST).inv ≫
          pullback.fst (pullback.snd F.space.hom.hom Y⟪h⟫) Y⟪pullback.fst h (𝒰.f i)⟫) ≫
            pullback.snd F.space.hom.hom Y⟪h⟫ =
          Y⟪pullback.snd P.toBase (pullback.snd h (𝒰.f i))⟫ ≫
            Y⟪pullback.fst h (𝒰.f i)⟫ := by
        rw [Category.assoc, pullback.condition, SLe.isoIsPullback_inv_snd_assoc _ _ ST]
      show Y⟪(P.pullback (pullback.snd h (𝒰.f i))).marking j⟫ ≫
          (SLe.isoIsPullback _ _ ST).inv ≫
          pullback.fst (pullback.snd F.space.hom.hom Y⟪h⟫) Y⟪pullback.fst h (𝒰.f i)⟫ =
        Y⟪pullback.fst h (𝒰.f i)⟫ ≫ pullback.lift (f := F.space.hom.hom) (g := Y⟪h⟫)
          (AlgSpace.ofScheme.map h ≫ F.marking j).hom (𝟙 _) _
      apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [pullback.lift_fst]
        erw [Category.assoc]
        exact (congrArg (Y⟪(P.pullback (pullback.snd h (𝒰.f i))).marking j⟫ ≫ ·) k1).trans
          k2
      · simp only [Category.assoc]
        rw [pullback.lift_snd]
        erw [← Category.assoc]
        exact (congrArg (Y⟪(P.pullback (pullback.snd h (𝒰.f i))).marking j⟫ ≫ ·) s1).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ Y⟪pullback.fst h (𝒰.f i)⟫) h3).trans
              ((Category.id_comp _).trans (Category.comp_id _).symm)))

end Stack

end HodgeAtoms
