module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_base_change
import TauCeti.AlgebraicGeometry.RationalPoint.Image

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Step 1 of `dm_from_finite_stabilizers` (assessment #444): transfer of étaleness to a
geometric fibre of an Isom chart. Let `π : h_U ⟶ Isom_T(a, b)` be an étale presentation whose
composite `g : U ⟶ T` is locally of finite type, and let `s : Spec K ⟶ T` be a point with `K`
algebraically closed. If `a(s)` is isomorphic to `c(𝟙)` for an object `c` over `Spec K` whose
self-Isom space `Isom_{Spec K}(c, c) ⟶ h_{Spec K}` (for a representation `R₀`) is étale, then the
base change `U ×_T Spec K ⟶ Spec K` of `g` along `s` is étale. -/
@[blueprint "def.stack_layer.users.dm_realization.isom_chart_geometric_etale"]
theorem etale_pullback_snd_of_isomChart_of_geometricPoint
    {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {a b : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep a b)
    (π : EtalePresentation R.isomSpace) (g : π.U ⟶ T)
    (hg : yoneda.map g = π.a ≫ R.isomToBase) [LocallyOfFiniteType g]
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T)
    {c : (schemeStack (Spec (.of K))).toSchPseudofunctor.StrongTrans G} (R₀ : SpaceRep c c)
    (ha : Nonempty ((a.app (.mk (op (Spec (.of K))))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ T)) from ⟨⟨s⟩⟩) ≅
      (c.app (.mk (op (Spec (.of K))))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from ⟨⟨𝟙 _⟩⟩)))
    (hq : MorphismProperty.presheaf @Etale R₀.isomToBase) :
    Etale (Limits.pullback.snd g s) := by
  classical
  by_cases hP : IsEmpty ↥(Limits.pullback g s : Scheme.{u})
  · infer_instance
  rw [not_isEmpty_iff] at hP
  -- a `K`-point of the fibre, projected to `U`
  obtain ⟨σ, hσ, -⟩ :=
    (isOpen_univ (X := ↥(Limits.pullback g s : Scheme.{u}))).isLocallyClosed.exists_rationalPoint_mem
      (Limits.pullback.snd g s) Set.univ_nonempty
  have hu : (σ ≫ Limits.pullback.fst g s) ≫ g = s := by
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hσ, Category.id_comp]
  generalize σ ≫ Limits.pullback.fst g s = u at hu
  -- the fibre isomorphism `a(s) ≅ b(s)` attached to the section `π.a u`
  obtain ⟨iso, h1, -⟩ := StacksBridge.isomSpace_iso_isomPointwise R
  obtain ⟨i, -⟩ := h1 (op (Spec (.of K))) (π.a.app (op (Spec (.of K))) u)
  have hx : R.isomToBase.app (op (Spec (.of K))) (π.a.app (op (Spec (.of K))) u) = s := by
    have h : (yoneda.map g).app (op (Spec (.of K))) u =
        R.isomToBase.app (op (Spec (.of K))) (π.a.app (op (Spec (.of K))) u) :=
      ConcreteCategory.congr_hom (congrArg (fun η : yoneda.obj π.U ⟶ yoneda.obj T =>
        η.app (op (Spec (.of K)))) hg) u
    rw [← h, ← hu]
    rfl
  rw [hx, StacksBridge.mapObj_eq] at i
  obtain ⟨ha'⟩ := ha
  obtain ⟨e, he⟩ := StacksBridge.pullback_isomToBase_iso_of_etale_cover R s (𝟙 _) R₀ ⟨ha'⟩
    ⟨i.symm ≪≫ ha'⟩
  have : (MorphismProperty.presheaf @Etale.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso _
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    MorphismProperty.relative_isStableUnderBaseChange _
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  have hQ₀ : MorphismProperty.presheaf @Etale
      (Limits.pullback.snd R₀.isomToBase (yoneda.map (𝟙 (Spec (.of K))))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hq
  have hQ : MorphismProperty.presheaf @Etale (Limits.pullback.snd R.isomToBase (yoneda.map s)) := by
    rw [← he]
    exact MorphismProperty.RespectsIso.precomp _ e.hom _ hQ₀
  -- the chart square
  have t := (IsPullback.of_hasPullback R.isomToBase (yoneda.map s)).flip
  have outer := ((IsPullback.of_hasPullback g s).map yoneda).flip
  rw [hg] at outer
  have sq := IsPullback.of_right' outer t
  have hlift := MorphismProperty.of_isPullback sq.flip π.isEtaleAtlas.etale
  have hcomp := MorphismProperty.comp_mem _ _ _ hlift hQ
  rw [t.lift_fst] at hcomp
  exact MorphismProperty.relative_map_iff.mp hcomp

end HodgeAtoms.Stack
