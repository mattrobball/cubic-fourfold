module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Hironaka.Scheme.BlowUp.UniversalProperty
import Hironaka.Scheme.BlowUpSequence.CompositeBlowUp
import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.blowup_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.section_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.group_action_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.blowup_last_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.torus_geometrically_irreducible
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36Assembly
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ClassClosure
import Hironaka.Scheme.BlowUpSequence.Projective
import Hironaka.Scheme.ProjectiveBundle.Proper
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj
  TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

namespace HodgeAtoms

/-- The equivariant projective resolution of `exists_equivariant_resolution`, which is moreover a
single blow-up. -/
theorem exists_equivariant_resolution_isBlowUp {Y : Scheme} (y : Y ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsIntegral Y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk y)] :
    ∃ (Y' : Scheme) (r : Y' ⟶ Y) (_ : ModObj 𝐆 (Over.mk (r ≫ y))),
      AlgebraicGeometry.IsIntegral Y' ∧ IsGrothendieckProjective r ∧ Smooth (r ≫ y) ∧
      IsModHom 𝐆 (Over.homMk r rfl : Over.mk (r ≫ y) ⟶ Over.mk y) ∧ IsIso (r ∣_ y.smoothLocus) ∧
      ∃ K : Y.IdealSheafData, IsBlowUp K r := by
  let : Y.Over 𝐒 := ⟨y⟩
  have : IsSeparated (Y ↘ 𝐒) := ‹IsSeparated y›
  have : LocallyOfFiniteType (Y ↘ 𝐒) := ‹LocallyOfFiniteType y›
  have : QuasiCompact (Y ↘ 𝐒) := ‹QuasiCompact y›
  have : Smooth 𝐆.hom :=
    (TauCeti.DiagonalizableGroup.smooth_groupScheme_iff ℂ 1 _).mpr fun g hg => by simpa using hg
  have : GeometricallyIrreducible 𝐆.hom := torus_geometricallyIrreducible
  let : ModObj 𝐆 (Over.mk (Y ↘ 𝐒)) := ‹ModObj 𝐆 (Over.mk y)›
  obtain ⟨act, hact⟩ := groupFunctorialResolutionActionLift 𝐆 (Y := Y)
  have hY : Y.IsReducedEquidimensional ℂ :=
    Hironaka.Resolution.isReducedEquidimensional_of_isIntegral Y
  have hiso : IsIso (((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite ∣_
      (Y ↘ 𝐒).smoothLocus) :=
    Hironaka.Resolution.BR_isIso_over_smoothLocus_of_class Y hY
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ 𝐒)
  have : AlgebraicGeometry.IsNoetherian Y :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ 𝐒) }
  have hη : genericPoint Y ∈ (Y ↘ 𝐒).smoothLocus :=
    (Y ↘ 𝐒).genericPoint_mem_smoothLocus_of_perfectField
  have hne : Nonempty ((Hironaka.Resolution.BRFunctor ℂ).seq Y).last :=
    ⟨(inv (((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite ∣_
      (Y ↘ 𝐒).smoothLocus) ⟨_, hη⟩).1⟩
  have hblow : ∃ K : Y.IdealSheafData,
      IsBlowUp K ((Hironaka.Resolution.BRFunctor ℂ).seq Y).composite := by
    obtain ⟨K, -, e, he, -⟩ := exists_blowUp_composite_iso ((Hironaka.Resolution.BRFunctor ℂ).seq Y)
    exact ⟨K, IsBlowUp.of_isIso_comp (Scheme.IdealSheafData.blowUp.isBlowUp K) he⟩
  exact ⟨_, _, act, isIntegral_blowUpSequence_last Y _ inferInstance inferInstance hne,
    Scheme.BlowUpSequence.isProjective_composite _,
    Hironaka.Resolution.BR_smooth_last_of_class Y hY, hact, hiso, hblow⟩

/-- A variety over `ℂ` with an action of the rank-one torus has a projective equivariant resolution
of singularities by a smooth variety, which is an isomorphism over the smooth locus. -/
theorem exists_equivariant_resolution {Y : Scheme} (y : Y ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsIntegral Y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk y)] :
    ∃ (Y' : Scheme) (r : Y' ⟶ Y) (_ : ModObj 𝐆 (Over.mk (r ≫ y))),
      AlgebraicGeometry.IsIntegral Y' ∧ IsGrothendieckProjective r ∧ Smooth (r ≫ y) ∧
      IsModHom 𝐆 (Over.homMk r rfl : Over.mk (r ≫ y) ⟶ Over.mk y) ∧ IsIso (r ∣_ y.smoothLocus) := by
  obtain ⟨Y', r, act, h1, h2, h3, h4, h5, -⟩ := exists_equivariant_resolution_isBlowUp y
  exact ⟨Y', r, act, h1, h2, h3, h4, h5⟩

/-- Let `r : Y' ⟶ Y` be a separated equivariant morphism that is an isomorphism over the open set
`W`. A closed immersion into `Y` with image in `W` that the group fixes lifts to a closed immersion
into `Y'` that the group fixes. -/
theorem exists_fixed_closedImmersion_lift {S : Scheme.{0}} (G : Over S) [GrpObj G] {X Y Y' : Over S}
    [ModObj G Y] [ModObj G Y'] (r : Y' ⟶ Y) [IsModHom G r] [IsSeparated r.left] (W : Y.left.Opens)
    [IsIso (r.left ∣_ W)] (s : X ⟶ Y) [IsClosedImmersion s.left] (hs : ∀ x, s.left x ∈ W)
    (hfix : (G ◁ s) ≫ ModObj.smul (M := G) (X := Y) = snd G X ≫ s) :
    ∃ s' : X ⟶ Y', s' ≫ r = s ∧ IsClosedImmersion s'.left ∧
      Set.range s'.left = r.left ⁻¹' Set.range s.left ∧
      (G ◁ s') ≫ ModObj.smul (M := G) (X := Y') = snd G X ≫ s' := by
  obtain ⟨t, ht, htc, htr⟩ := exists_closedImmersion_lift r.left W s.left hs
  let s' : X ⟶ Y' := Over.homMk t (by rw [← Over.w r, ← Category.assoc, ht, Over.w s])
  have h : s' ≫ r = s := Over.OverMorphism.ext ht
  have h1 : ((G ◁ s') ≫ ModObj.smul (M := G) (X := Y')) ≫ r = (snd G X ≫ s') ≫ r := by
    have hr : ModObj.smul (M := G) (X := Y') ≫ r = (G ◁ r) ≫ ModObj.smul (M := G) (X := Y) :=
      IsModHom.smul_hom
    rw [Category.assoc, hr, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      Category.assoc, h, hfix]
  refine ⟨s', h, htc, htr, Over.OverMorphism.ext
    (eq_of_comp_eq_of_isIso_restrict r.left W _ _ (congrArg CommaMorphism.left h1) fun z => ?_)⟩
  have h2 : ((G ◁ s') ≫ ModObj.smul (M := G) (X := Y')).left ≫ r.left =
      (snd G X).left ≫ s.left := by
    rw [← Over.comp_left, h1, Category.assoc, h, Over.comp_left]
  rw [h2]
  exact hs ((snd G X).left z)

end HodgeAtoms
