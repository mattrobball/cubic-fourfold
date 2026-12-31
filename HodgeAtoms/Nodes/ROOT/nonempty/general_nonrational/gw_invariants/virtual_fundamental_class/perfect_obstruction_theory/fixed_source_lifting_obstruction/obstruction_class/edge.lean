module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import Hironaka.Scheme.BlowUp.InverseImage
import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

/-- The pullback of a square-zero ideal sheaf is square-zero. -/
private lemma comap_sq_eq_bot {X Y : Scheme.{u}} (I : Y.IdealSheafData) (g : X ⟶ Y)
    (hI : I ^ 2 = ⊥) :
    (I.comap g) ^ 2 = ⊥ := by
  let ι := {p : X.affineOpens × Y.affineOpens // p.1.1 ≤ g ⁻¹ᵁ p.2.1}
  refine le_bot_iff.mp (Scheme.IdealSheafData.le_of_iSup_eq_top (ι := ι) (fun p => p.1.1) ?_ ?_)
  · refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨U, hU, hxU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      Y.isBasis_affineOpens) (show g x ∈ (⊤ : Y.Opens) from trivial)
    obtain ⟨V, hV, hxV, hVU⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      X.isBasis_affineOpens) (show x ∈ g ⁻¹ᵁ U from hxU)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(⟨V, hV⟩, ⟨U, hU⟩), hVU⟩, hxV⟩
  · rintro ⟨⟨V, U⟩, e⟩
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply,
      Scheme.IdealSheafData.hironaka_ideal_comap_of_le I g U V e, ← Ideal.map_pow,
      ← Pi.pow_apply, ← Scheme.IdealSheafData.ideal_pow, hI]
    simp [Scheme.IdealSheafData.ideal_bot]

/-- The base change of a square-zero immersion of schemes to an algebraic space is a
representable nilpotent closed immersion. -/
@[blueprint "square_zero_alg_space_base_change_nilpotent"]
theorem squareZeroBaseChange_nilpotent
    {T T' : Scheme.{u}} (i : T ⟶ T') (hi : IsSquareZeroThickening i)
    {X X' : AlgSpace.{u}} (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T)
    (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (h : IsPullback j π π' (AlgSpace.ofScheme.map i)) :
    MorphismProperty.presheaf
      (fun _ _ k => IsClosedImmersion k ∧ IsNilpotent (Scheme.Hom.ker k)) j.hom := by
  let Q : MorphismProperty Scheme.{u} := @TauCeti.AlgebraicGeometry.IsFirstOrderThickening.{u}
  have hi' : TauCeti.AlgebraicGeometry.IsFirstOrderThickening i := by
    rw [TauCeti.AlgebraicGeometry.isFirstOrderThickening_iff]
    have ⟨h1, h2⟩ := (isSquareZeroThickening_iff i).mp hi
    rw [pow_two, Scheme.IdealSheafData.zero_eq_bot] at h2
    exact ⟨h1, h2⟩
  have hQ : Q.presheaf (yoneda.map i) := by
    have : Q.IsStableUnderBaseChange :=
      TauCeti.AlgebraicGeometry.IsFirstOrderThickening.isStableUnderBaseChange.{u}
    exact MorphismProperty.relative_map (F := yoneda) (P := Q) hi'
  have hP := IsPullback.of_hasPullback π'.hom (yoneda.map i)
  have hAS : IsAlgebraicSpace (pullback π'.hom (yoneda.map i)) :=
    isAlgebraicSpace_pullback _ _ X'.property (IsAlgebraicSpace.yoneda_obj T)
      (IsAlgebraicSpace.yoneda_obj T')
  let Pb : AlgSpace.{u} := ⟨_, hAS⟩
  let fst' : Pb ⟶ X' := ObjectProperty.homMk (pullback.fst π'.hom (yoneda.map i))
  let snd' : Pb ⟶ AlgSpace.ofScheme.obj T :=
    ObjectProperty.homMk (pullback.snd π'.hom (yoneda.map i))
  have hP' : IsPullback fst' snd' π' (AlgSpace.ofScheme.map i) :=
    IsPullback.of_map AlgSpace.toPresheaf (by ext1; exact pullback.condition) hP
  let e := h.isoIsPullback _ _ hP'
  have hj : j.hom = e.hom.hom ≫ pullback.fst π'.hom (yoneda.map i) :=
    (congrArg InducedCategory.Hom.hom (h.isoIsPullback_hom_fst _ _ hP')).symm
  have hfst : Q.presheaf (pullback.fst π'.hom (yoneda.map i)) :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) Q).of_isPullback hP.flip hQ
  have : IsIso e.hom.hom := (AlgSpace.toPresheaf.mapIso e).isIso_hom
  rw [hj]
  exact MorphismProperty.relative_monotone (P := Q)
    (fun _ _ k (hk : TauCeti.AlgebraicGeometry.IsFirstOrderThickening k) =>
      ⟨hk.toIsClosedImmersion, 2, by
        rw [pow_two, hk.ker_mul_self, Scheme.IdealSheafData.zero_eq_bot]⟩) _
    ((MorphismProperty.cancel_left_of_respectsIso _ _ _).mpr hfst)


end HodgeAtoms.Stack
