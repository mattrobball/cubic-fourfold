module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.FibreConnectedness
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The equalizer is clopen and meets every fibre along the section. -/
theorem eq_of_section_of_geometricallyConnected {B X Y T : Scheme.{u}}
    (p : X ⟶ B) [GeometricallyConnected p] (i : B ⟶ X) (hi : i ≫ p = 𝟙 B)
    (q : Y ⟶ T) [IsSeparated q] [FormallyUnramified q] [LocallyOfFiniteType q]
    (f g : X ⟶ Y) (h : f ≫ q = g ≫ q) (he : i ≫ f = i ≫ g) : f = g := by
  let X' : Over T := Over.mk (f ≫ q)
  let Y' : Over T := Over.mk q
  let B' : Over T := Over.mk (i ≫ f ≫ q)
  let f' : X' ⟶ Y' := Over.homMk f rfl
  let g' : X' ⟶ Y' := Over.homMk g h.symm
  let i' : B' ⟶ X' := Over.homMk i rfl
  have : IsSeparated Y'.hom := ‹IsSeparated q›
  have : FormallyUnramified Y'.hom := ‹FormallyUnramified q›
  have : LocallyOfFiniteType Y'.hom := ‹LocallyOfFiniteType q›
  let e := (equalizer.ι f' g').left
  let l := equalizer.lift i' (f := f') (g := g') (by ext1; exact he)
  have hl : l.left ≫ e = i := congrArg (fun k => k.left) (equalizer.lift_ι i' (f := f')
    (g := g') (by ext1; exact he))
  have cl : IsClopen (Set.range e) :=
    ⟨e.isClosedEmbedding.isClosed_range, e.isOpenEmbedding.isOpen_range⟩
  have surj : Surjective e := by
    constructor
    intro x
    have meet : (p ⁻¹' {p x} ∩ Set.range e).Nonempty := by
      refine ⟨i (p x), ?_, l.left (p x), ?_⟩
      · change (i ≫ p) (p x) = p x
        rw [hi]
        rfl
      · change (l.left ≫ e) (p x) = i (p x)
        rw [hl]
    exact (p.isConnected_preimage_singleton (p x)).isPreconnected.subset_isClopen cl meet
      (show x ∈ p ⁻¹' {p x} from rfl)
  have : IsIso e := (isIso_iff_isOpenImmersion_and_surjective e).mpr ⟨inferInstance, surj⟩
  apply (cancel_epi e).mp
  exact congrArg (fun k => k.left) (equalizer.condition f' g')

/-- Any lift to a separated unramified scheme descends uniquely along a flat,
locally finitely presented map with geometrically connected fibres. -/
theorem existsUnique_descend_of_geometricallyConnected {B X Y T : Scheme.{u}}
    (p : X ⟶ B) [GeometricallyConnected p] [Flat p] [LocallyOfFinitePresentation p]
    (q : Y ⟶ T) [IsSeparated q] [FormallyUnramified q] [LocallyOfFiniteType q]
    (b : B ⟶ T) (f : X ⟶ Y) (h : f ≫ q = p ≫ b) :
    ∃! g : B ⟶ Y, p ≫ g = f ∧ g ≫ q = b := by
  have overlap : pullback.fst p p ≫ f = pullback.snd p p ≫ f := by
    apply eq_of_section_of_geometricallyConnected (pullback.fst p p)
      (pullback.diagonal p) (pullback.diagonal_fst p) q
    · rw [Category.assoc, Category.assoc, h, ← Category.assoc, pullback.condition,
        Category.assoc]
    · rw [← Category.assoc, ← Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd]
  have hs : Presieve.IsSheafFor (yoneda.obj Y) (Presieve.singleton p) :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology)
      (yoneda.obj Y)).isSheafFor_of_mem_precoverage (Scheme.Hom.singleton_mem_fppfPrecoverage p)
  have compat : ∀ {W : Scheme.{u}} (a c : W ⟶ X), a ≫ p = c ≫ p → a ≫ f = c ≫ f := by
    intro W a c eq
    have w := congrArg (pullback.lift a c eq ≫ ·) overlap
    rwa [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_snd] at w
  obtain ⟨g, hg, uniq⟩ := (Presieve.isSheafFor_singleton.mp hs) f (fun a c e => compat a c e)
  change p ≫ g = f at hg
  have : Epi p := Flat.epi_of_flat_of_surjective p
  refine ⟨g, ⟨hg, (cancel_epi p).mp ?_⟩, fun k hk => uniq k hk.1⟩
  rw [← Category.assoc, hg, h]

open CartesianMonoidalCategory
open scoped MonObj

/-- The shear square identifies the fibres of a torsor after base change
with those of the acting group. -/
theorem IsFppfGTorsor.geometricallyConnected {S : Scheme.{u}} {G E B : Over S}
    [GrpObj G] [ModObj G E] [GeometricallyConnected G.hom] (π : E ⟶ B)
    [h : IsFppfGTorsor (G := G) π] : GeometricallyConnected π.left := by
  have : GeometricallyConnected (snd G E).left :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) (isPullback_overTensor G E)
      (inferInstance : GeometricallyConnected G.hom)
  have : IsIso (fppfTorsorMap π h.actOver) := h.isTorsorIso
  have sq : IsPullback γ[G, E].left (snd G E).left π.left π.left :=
    IsPullback.of_iso_pullback ⟨congrArg Over.Hom.left h.actOver⟩
      (asIso (fppfTorsorMap π h.actOver)) (fppfTorsorMap_fst π h.actOver) (fppfTorsorMap_snd π h.actOver)
  have : Surjective π.left := h.isSurjective
  rw [GeometricallyConnected.iff_geometricallyConnected_fiber]
  intro x
  obtain ⟨y, rfl⟩ := π.left.surjective x
  exact Stacks.AlgebraicGeometry.ConnectedComponentSection.geometricallyConnected_of_pullback_fiber
    sq y (inferInstance : GeometricallyConnected ((snd G E).left.fiberToSpecResidueField y))

end HodgeAtoms.Stack
