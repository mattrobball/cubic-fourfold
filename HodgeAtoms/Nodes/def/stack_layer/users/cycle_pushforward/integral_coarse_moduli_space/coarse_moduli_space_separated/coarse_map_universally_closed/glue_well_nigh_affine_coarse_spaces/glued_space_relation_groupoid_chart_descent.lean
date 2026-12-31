module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Sites.SheafOfTypes

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- A morphism from a scheme to a scheme that is compatible over an fppf cover descends
uniquely: a flat, surjective, locally of finite presentation morphism `p : Z ⟶ T` and a
morphism `r : Z ⟶ M` whose two pullbacks to `Z ×_T Z` agree come from a unique morphism
`T ⟶ M`. This is descent for morphisms into a scheme, i.e. the sheaf condition for the
Yoneda presheaf of `M` in the fppf topology (Stacks Project, Tag 02P1). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_glued_space_relation_groupoid_chart_descent"]
theorem glue_wellNighAffine_coarseSpaces_gluedSpace_relation_groupoid_chartDescent
    {T Z M : Scheme.{u}} (p : Z ⟶ T)
    (hflat : Flat p) (hsurj : Surjective p) (hlfp : LocallyOfFinitePresentation p)
    (r : Z ⟶ M) (hcompat : pullback.fst p p ≫ r = pullback.snd p p ≫ r) :
    ∃! s : T ⟶ M, p ≫ s = r := by
  haveI : Flat p := hflat
  haveI : Surjective p := hsurj
  haveI : LocallyOfFinitePresentation p := hlfp
  have hP : CategoryTheory.Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj M) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hmem : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
    Precoverage.mem_toGrothendieck_iff.mpr
      (Precoverage.Saturate.of T _ (Scheme.Hom.singleton_mem_fppfPrecoverage p))
  have hsheaf := Presieve.IsSheaf.isSheafFor hP (Presieve.singleton p) hmem
  let x : Presieve.FamilyOfElements (yoneda.obj M) (Presieve.singleton p) :=
    fun {Y} (f : Y ⟶ T) (hf : Presieve.singleton p f) => by
      cases hf
      exact r
  have hxcompat : x.Compatible := by
    rw [Presieve.FamilyOfElements.compatible_singleton_iff]
    intro W p₁ p₂ hp
    calc (yoneda.obj M).map p₁.op (x p ⟨⟩) = p₁ ≫ r := rfl
      _ = (pullback.lift p₁ p₂ hp ≫ pullback.fst p p) ≫ r := by rw [pullback.lift_fst]
      _ = pullback.lift p₁ p₂ hp ≫ (pullback.fst p p ≫ r) := Category.assoc _ _ _
      _ = pullback.lift p₁ p₂ hp ≫ (pullback.snd p p ≫ r) := by rw [hcompat]
      _ = (pullback.lift p₁ p₂ hp ≫ pullback.snd p p) ≫ r := (Category.assoc _ _ _).symm
      _ = p₂ ≫ r := by rw [pullback.lift_snd]
      _ = (yoneda.obj M).map p₂.op (x p ⟨⟩) := rfl
  obtain ⟨s, hs, hsuniq⟩ := hsheaf x hxcompat
  have hps : p ≫ s = r := hs p ⟨⟩
  refine ⟨s, hps, ?_⟩
  intro s' hs'
  apply hsuniq
  intro Y f hf
  cases hf
  exact hs'

end HodgeAtoms.Stack
