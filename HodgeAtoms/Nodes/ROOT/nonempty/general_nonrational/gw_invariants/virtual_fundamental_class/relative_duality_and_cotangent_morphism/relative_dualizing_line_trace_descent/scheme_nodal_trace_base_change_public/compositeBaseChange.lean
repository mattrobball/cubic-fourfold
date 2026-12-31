module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPushforward.BaseChangePastingOnRingedTopoi
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.paste

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

open scoped MonoidalCategory
open scoped CategoryTheory.TwoSquare

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

/-- Componentwise reading of `u ≪≫ eqToIso e ≪≫ v.symm`. -/
private theorem isoTrans_hom_app {X Y : Scheme.{u}}
    {F G P Q : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules} (u : F ≅ P) (e : P = Q)
    (v : G ≅ Q) (M : DerivedCategory X.Modules) :
    (u ≪≫ eqToIso e ≪≫ v.symm).hom.app M =
      u.hom.app M ≫
        (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans e).app M ≫ v.inv.app M := by
  subst e
  simp

/-- Componentwise reading of the inverse of `u ≪≫ eqToIso e ≪≫ v.symm`. -/
private theorem isoTrans_inv_app {X Y : Scheme.{u}}
    {F G P Q : DerivedCategory X.Modules ⥤ DerivedCategory Y.Modules} (u : F ≅ P) (e : P = Q)
    (v : G ≅ Q) (M : DerivedCategory X.Modules) :
    (u ≪≫ eqToIso e ≪≫ v.symm).inv.app M =
      v.hom.app M ≫
        (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans e.symm).app M ≫
          u.inv.app M := by
  subst e
  simp [eqToIso_refl, Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans_app]

/-- The comparison of the derived pullback of a composite with the composite of the derived
pullbacks, componentwise. -/
private theorem derivedPullbackSquareIso_hom_app {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g : Y' ⟶ Y) (g' : X' ⟶ X) (sq : CommSq g' f' f g) (M : DerivedCategory Y.Modules) :
    (Scheme.Modules.derivedPullbackSquareIso f f' g g' sq).hom.app M =
      (derivedPullbackComp f' g).hom.app M ≫
        (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
          (congrArg (fun j : X' ⟶ Y => L[j]) sq.w.symm)).app M ≫
        (derivedPullbackComp g' f).inv.app M := by
  rw [show Scheme.Modules.derivedPullbackSquareIso f f' g g' sq =
      derivedPullbackComp f' g ≪≫
        eqToIso (congrArg (fun j : X' ⟶ Y => L[j]) sq.w.symm) ≪≫
        (derivedPullbackComp g' f).symm from rfl]
  exact isoTrans_hom_app _ _ _ M

/-- The inverse of the comparison of the derived pullback of a composite with the composite of
the derived pullbacks, componentwise. -/
private theorem derivedPullbackSquareIso_inv_app {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (g : Y' ⟶ Y) (g' : X' ⟶ X) (sq : CommSq g' f' f g) (M : DerivedCategory Y.Modules) :
    (Scheme.Modules.derivedPullbackSquareIso f f' g g' sq).inv.app M =
      (derivedPullbackComp g' f).hom.app M ≫
        (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
          (congrArg (fun j : X' ⟶ Y => L[j]) sq.w)).app M ≫
        (derivedPullbackComp f' g).inv.app M := by
  rw [show Scheme.Modules.derivedPullbackSquareIso f f' g g' sq =
      derivedPullbackComp f' g ≪≫
        eqToIso (congrArg (fun j : X' ⟶ Y => L[j]) sq.w.symm) ≪≫
        (derivedPullbackComp g' f).symm from rfl,
    show congrArg (fun j : X' ⟶ Y => L[j]) sq.w =
      (congrArg (fun j : X' ⟶ Y => L[j]) sq.w.symm).symm from
        Subsingleton.elim _ _]
  exact isoTrans_inv_app _ _ _ M

/-- The transposed first leg square comparison is the transpose of the leg comparison. -/
private theorem derivedPullbackSquareIso_transposed_i {C P C' P' : Scheme.{u}}
    {i : C ⟶ P} {i' : C' ⟶ P'} {h : P' ⟶ P} {g' : C' ⟶ C}
    (wi : CommSq g' i' i h) :
    (Scheme.Modules.derivedPullbackSquareIso h g' i i' ⟨wi.w.symm⟩).hom =
      (Scheme.Modules.derivedPullbackSquareIso i i' h g' wi).inv := by
  ext M
  rw [derivedPullbackSquareIso_hom_app h g' i i' ⟨wi.w.symm⟩ M,
    derivedPullbackSquareIso_inv_app i i' h g' wi M,
    show congrArg (fun j : C' ⟶ P => L[j]) (⟨wi.w.symm⟩ : CommSq i' g' h i).w.symm =
      congrArg (fun j : C' ⟶ P => L[j]) wi.w from Subsingleton.elim _ _]

/-- The transposed second leg square comparison is the transpose of the leg comparison. -/
private theorem derivedPullbackSquareIso_transposed_p {P S P' S' : Scheme.{u}}
    {p : P ⟶ S} {p' : P' ⟶ S'} {g : S' ⟶ S} {h : P' ⟶ P}
    (wp : CommSq h p' p g) :
    (Scheme.Modules.derivedPullbackSquareIso g h p p' ⟨wp.w.symm⟩).hom =
      (Scheme.Modules.derivedPullbackSquareIso p p' g h wp).inv := by
  ext M
  rw [derivedPullbackSquareIso_hom_app g h p p' ⟨wp.w.symm⟩ M,
    derivedPullbackSquareIso_inv_app p p' g h wp M,
    show congrArg (fun j : P' ⟶ S => L[j]) (⟨wp.w.symm⟩ : CommSq p' h g p).w.symm =
      congrArg (fun j : P' ⟶ S => L[j]) wp.w from Subsingleton.elim _ _]

/-- The transposed square comparison of the composites is the transpose of the comparison of
the composites. -/
private theorem derivedPullbackSquareIso_transposed_comp {C P S C' P' S' : Scheme.{u}}
    {i : C ⟶ P} {p : P ⟶ S} {i' : C' ⟶ P'} {p' : P' ⟶ S'} {g : S' ⟶ S} {g' : C' ⟶ C}
    (wf : CommSq g' (i' ≫ p') (i ≫ p) g) :
    (Scheme.Modules.derivedPullbackSquareIso g g' (i ≫ p) (i' ≫ p') ⟨wf.w.symm⟩).hom =
      (Scheme.Modules.derivedPullbackSquareIso (i ≫ p) (i' ≫ p') g g' wf).inv := by
  ext M
  rw [derivedPullbackSquareIso_hom_app g g' (i ≫ p) (i' ≫ p') ⟨wf.w.symm⟩ M,
    derivedPullbackSquareIso_inv_app (i ≫ p) (i' ≫ p') g g' wf M,
    show congrArg (fun j : C' ⟶ S => L[j]) (⟨wf.w.symm⟩ :
        CommSq (i' ≫ p') g' g (i ≫ p)).w.symm =
      congrArg (fun j : C' ⟶ S => L[j]) wf.w from Subsingleton.elim _ _]

/-- The pasted 2-square comparison of the composites, with the three transposed square
comparisons rewritten to the corresponding inverses (kept separate for the kernel). -/
private theorem derivedPullbackSquareIso_paste_it_flips {C P S C' P' S' : Scheme.{u}}
    {i : C ⟶ P} {p : P ⟶ S} {i' : C' ⟶ P'} {p' : P' ⟶ S'} {g : S' ⟶ S} {h : P' ⟶ P} {g' : C' ⟶ C}
    (wf : CommSq g' (i' ≫ p') (i ≫ p) g) (wi : CommSq g' i' i h) (wp : CommSq h p' p g) :
    Functor.whiskerRight (derivedPullbackComp i p).inv
        (((pullback g').mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
          DerivedCategory.Q (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ))) ≫
      ((((pullback p).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
            DerivedCategory.Q (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))).whiskerLeft
        (Scheme.Modules.derivedPullbackSquareIso i i' h g' wi).inv ≫
      Functor.whiskerRight (Scheme.Modules.derivedPullbackSquareIso p p' g h wp).inv
        (((pullback i').mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
          DerivedCategory.Q (HomologicalComplex.quasiIso P'.Modules (ComplexShape.up ℤ)))) ≫
      (((pullback g).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
        DerivedCategory.Q (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))).whiskerLeft
        (derivedPullbackComp i' p').hom =
    (Scheme.Modules.derivedPullbackSquareIso (i ≫ p) (i' ≫ p') g g' wf).inv := by
  have hpsum := Scheme.Modules.derivedPullbackSquareIso_paste g h g' p p' i i'
    wp.w.symm wi.w.symm wf.w.symm
  rw [derivedPullbackSquareIso_transposed_i wi, derivedPullbackSquareIso_transposed_p wp,
    derivedPullbackSquareIso_transposed_comp wf] at hpsum
  exact hpsum

/-- The pasted 2-square comparison, componentwise at the whiskered-composite level: the
comparison of the outer square's components factors through the two leg squares. The proof
goes through the transposed squares and the three transposition lemmas; it is kept in its own
lemma so the kernel checks it in isolation. -/
private theorem derivedPullbackSquareIso_paste_whisker_app {C P S C' P' S' : Scheme.{u}}
    {i : C ⟶ P} {p : P ⟶ S} {i' : C' ⟶ P'} {p' : P' ⟶ S'} {g : S' ⟶ S} {h : P' ⟶ P} {g' : C' ⟶ C}
    (wf : CommSq g' (i' ≫ p') (i ≫ p) g) (wi : CommSq g' i' i h) (wp : CommSq h p' p g)
    (M : DerivedCategory S.Modules) :
    (Functor.whiskerRight (derivedPullbackComp i p).inv
        (((pullback g').mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
          DerivedCategory.Q (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ))) ≫
      ((((pullback p).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
            DerivedCategory.Q (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))).whiskerLeft
        (Scheme.Modules.derivedPullbackSquareIso i i' h g' wi).inv ≫
      Functor.whiskerRight (Scheme.Modules.derivedPullbackSquareIso p p' g h wp).inv
        (((pullback i').mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
          DerivedCategory.Q (HomologicalComplex.quasiIso P'.Modules (ComplexShape.up ℤ)))) ≫
      (((pullback g).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
        DerivedCategory.Q (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))).whiskerLeft
        (derivedPullbackComp i' p').hom).app M =
    (Scheme.Modules.derivedPullbackSquareIso (i ≫ p) (i' ≫ p') g g' wf).inv.app M := by
  have hpsum := derivedPullbackSquareIso_paste_it_flips wf wi wp
  exact congrArg (fun η => η.app M) hpsum

/-- Componentwise expansion of the whiskered pasted comparison (definitional unfolding). -/
private theorem derivedPullbackSquareIso_paste_expanded_app {C P S C' P' S' : Scheme.{u}}
    {i : C ⟶ P} {p : P ⟶ S} {i' : C' ⟶ P'} {p' : P' ⟶ S'} {g : S' ⟶ S} {h : P' ⟶ P} {g' : C' ⟶ C}
    (wi : CommSq g' i' i h) (wp : CommSq h p' p g) (M : DerivedCategory S.Modules) :
    (Functor.whiskerRight (derivedPullbackComp i p).inv
        (((pullback g').mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
          DerivedCategory.Q (HomologicalComplex.quasiIso C.Modules (ComplexShape.up ℤ))) ≫
      ((((pullback p).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
            DerivedCategory.Q (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))).whiskerLeft
        (Scheme.Modules.derivedPullbackSquareIso i i' h g' wi).inv ≫
      Functor.whiskerRight (Scheme.Modules.derivedPullbackSquareIso p p' g h wp).inv
        (((pullback i').mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
          DerivedCategory.Q (HomologicalComplex.quasiIso P'.Modules (ComplexShape.up ℤ)))) ≫
      (((pullback g).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).totalLeftDerived
        DerivedCategory.Q (HomologicalComplex.quasiIso S.Modules (ComplexShape.up ℤ))).whiskerLeft
        (derivedPullbackComp i' p').hom).app M =
    L[g'].map ((derivedPullbackComp i p).inv.app M) ≫
      ((Scheme.Modules.derivedPullbackSquareIso i i' h g' wi).inv.app (L[p].obj M) ≫
        L[i'].map ((Scheme.Modules.derivedPullbackSquareIso p p' g h wp).inv.app M)) ≫
      (derivedPullbackComp i' p').hom.app (L[g].obj M) := rfl

/-- Expand the inverse of the first leg comparison, componentwise. -/
private theorem derivedPullbackSquareIso_paste_expand_i {C P S C' P' S' : Scheme.{u}}
    {i : C ⟶ P} {p : P ⟶ S} {i' : C' ⟶ P'} {p' : P' ⟶ S'} {g : S' ⟶ S} {h : P' ⟶ P} {g' : C' ⟶ C}
    (wi : CommSq g' i' i h) (wp : CommSq h p' p g) (M : DerivedCategory S.Modules) :
    L[g'].map ((derivedPullbackComp i p).inv.app M) ≫
      ((Scheme.Modules.derivedPullbackSquareIso i i' h g' wi).inv.app (L[p].obj M) ≫
        L[i'].map ((Scheme.Modules.derivedPullbackSquareIso p p' g h wp).inv.app M)) ≫
      (derivedPullbackComp i' p').hom.app (L[g].obj M) =
    L[g'].map ((derivedPullbackComp i p).inv.app M) ≫
      (((derivedPullbackComp g' i).hom.app (L[p].obj M) ≫
          (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
            (congrArg (fun j : C' ⟶ P => L[j]) wi.w)).app (L[p].obj M) ≫
          (derivedPullbackComp i' h).inv.app (L[p].obj M)) ≫
        L[i'].map ((Scheme.Modules.derivedPullbackSquareIso p p' g h wp).inv.app M)) ≫
      (derivedPullbackComp i' p').hom.app (L[g].obj M) := by
  rw [derivedPullbackSquareIso_inv_app i i' h g' wi (L[p].obj M)]

/-- Expand the inverse of the second leg comparison, componentwise. -/
private theorem derivedPullbackSquareIso_paste_expand_p {C P S C' P' S' : Scheme.{u}}
    {i : C ⟶ P} {p : P ⟶ S} {i' : C' ⟶ P'} {p' : P' ⟶ S'} {g : S' ⟶ S} {h : P' ⟶ P} {g' : C' ⟶ C}
    (wi : CommSq g' i' i h) (wp : CommSq h p' p g) (M : DerivedCategory S.Modules) :
    L[g'].map ((derivedPullbackComp i p).inv.app M) ≫
      (((derivedPullbackComp g' i).hom.app (L[p].obj M) ≫
          (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
            (congrArg (fun j : C' ⟶ P => L[j]) wi.w)).app (L[p].obj M) ≫
          (derivedPullbackComp i' h).inv.app (L[p].obj M)) ≫
        L[i'].map ((Scheme.Modules.derivedPullbackSquareIso p p' g h wp).inv.app M)) ≫
      (derivedPullbackComp i' p').hom.app (L[g].obj M) =
    L[g'].map ((derivedPullbackComp i p).inv.app M) ≫
      (((derivedPullbackComp g' i).hom.app (L[p].obj M) ≫
          (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
            (congrArg (fun j : C' ⟶ P => L[j]) wi.w)).app (L[p].obj M) ≫
          (derivedPullbackComp i' h).inv.app (L[p].obj M)) ≫
        L[i'].map ((derivedPullbackComp h p).hom.app M ≫
          (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
            (congrArg (fun j : P' ⟶ S => L[j]) wp.w)).app M ≫
          (derivedPullbackComp p' g).inv.app M)) ≫
      (derivedPullbackComp i' p').hom.app (L[g].obj M) := by
  rw [derivedPullbackSquareIso_inv_app p p' g h wp M]

/-- Re-associate the four factors (all three right-nested). -/
private theorem derivedPullbackSquareIso_paste_assoc {C P S C' P' S' : Scheme.{u}}
    {i : C ⟶ P} {p : P ⟶ S} {i' : C' ⟶ P'} {p' : P' ⟶ S'} {g : S' ⟶ S} {h : P' ⟶ P} {g' : C' ⟶ C}
    (wi : CommSq g' i' i h) (wp : CommSq h p' p g) (M : DerivedCategory S.Modules) :
    L[g'].map ((derivedPullbackComp i p).inv.app M) ≫
      (((derivedPullbackComp g' i).hom.app (L[p].obj M) ≫
          (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
            (congrArg (fun j : C' ⟶ P => L[j]) wi.w)).app (L[p].obj M) ≫
          (derivedPullbackComp i' h).inv.app (L[p].obj M)) ≫
        L[i'].map ((derivedPullbackComp h p).hom.app M ≫
          (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
            (congrArg (fun j : P' ⟶ S => L[j]) wp.w)).app M ≫
          (derivedPullbackComp p' g).inv.app M)) ≫
      (derivedPullbackComp i' p').hom.app (L[g].obj M) =
    L[g'].map ((derivedPullbackComp i p).inv.app M) ≫
      ((derivedPullbackComp g' i).hom.app (L[p].obj M) ≫
        (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
          (congrArg (fun j : C' ⟶ P => L[j]) wi.w)).app (L[p].obj M) ≫
        (derivedPullbackComp i' h).inv.app (L[p].obj M)) ≫
      L[i'].map ((derivedPullbackComp h p).hom.app M ≫
        (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
          (congrArg (fun j : P' ⟶ S => L[j]) wp.w)).app M ≫
        (derivedPullbackComp p' g).inv.app M) ≫
      (derivedPullbackComp i' p').hom.app (L[g].obj M) := by
  rw [Category.assoc]

/-- The pasting of the two leg comparisons, read off componentwise (the input to `comp₄_inv`). -/
private theorem derivedPullbackSquareIso_paste_component {C P S C' P' S' : Scheme.{u}}
    {i : C ⟶ P} {p : P ⟶ S} {i' : C' ⟶ P'} {p' : P' ⟶ S'} {g : S' ⟶ S} {h : P' ⟶ P} {g' : C' ⟶ C}
    (wf : CommSq g' (i' ≫ p') (i ≫ p) g) (wi : CommSq g' i' i h) (wp : CommSq h p' p g)
    (M : DerivedCategory S.Modules) :
    L[g'].map ((derivedPullbackComp i p).inv.app M) ≫
      ((derivedPullbackComp g' i).hom.app (L[p].obj M) ≫
        (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
          (congrArg (fun j : C' ⟶ P => L[j]) wi.w)).app (L[p].obj M) ≫
        (derivedPullbackComp i' h).inv.app (L[p].obj M)) ≫
      L[i'].map ((derivedPullbackComp h p).hom.app M ≫
        (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
          (congrArg (fun j : P' ⟶ S => L[j]) wp.w)).app M ≫
        (derivedPullbackComp p' g).inv.app M) ≫
      (derivedPullbackComp i' p').hom.app (L[g].obj M) =
    (derivedPullbackComp g' (i ≫ p)).hom.app M ≫
      (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
        (congrArg (fun j : C' ⟶ S => L[j]) wf.w)).app M ≫
      (derivedPullbackComp (i' ≫ p') g).inv.app M := by
  exact (derivedPullbackSquareIso_paste_assoc wi wp M).symm.trans
    ((derivedPullbackSquareIso_paste_expand_p wi wp M).symm.trans
      ((derivedPullbackSquareIso_paste_expand_i wi wp M).symm.trans
        ((derivedPullbackSquareIso_paste_expanded_app wi wp M).symm.trans
          ((derivedPullbackSquareIso_paste_whisker_app wf wi wp M).trans
            (derivedPullbackSquareIso_inv_app (i ≫ p) (i' ≫ p') g g' wf M)))))

/-- The vertical pasting of the derived pullback square comparisons of a composite
`C → P → S` against `C' → P' → S'`: the comparison for the composite is the paste of the two
leg comparisons, pasted with the derived pullback comparison of the composite. -/
private theorem derivedPullbackSquareIso_comp_paste {C P S C' P' S' : Scheme.{u}}
    {i : C ⟶ P} {p : P ⟶ S} {i' : C' ⟶ P'} {p' : P' ⟶ S'} (g : S' ⟶ S) (h : P' ⟶ P)
    (g' : C' ⟶ C) (wf : CommSq g' (i' ≫ p') (i ≫ p) g) (wi : CommSq g' i' i h)
    (wp : CommSq h p' p g) :
    TwoSquare.mk L[g] (L[i ≫ p]) (L[i' ≫ p']) L[g']
        (Scheme.Modules.derivedPullbackSquareIso (i ≫ p) (i' ≫ p') g g' wf).hom =
      ((TwoSquare.mk L[g] L[p] L[p'] L[h]
            (Scheme.Modules.derivedPullbackSquareIso p p' g h wp).hom ≫ᵥ
          TwoSquare.mk L[h] L[i] L[i'] L[g']
            (Scheme.Modules.derivedPullbackSquareIso i i' h g' wi).hom).whiskerLeft
          (derivedPullbackComp i p).hom).whiskerRight (derivedPullbackComp i' p').inv := by
  have hsqF : (Scheme.Modules.derivedPullbackSquareIso (i ≫ p) (i' ≫ p') g g' wf).hom =
      (derivedPullbackComp (i' ≫ p') g).hom ≫
        Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
          (congrArg (fun j : C' ⟶ S => L[j]) wf.w.symm) ≫
        (derivedPullbackComp g' (i ≫ p)).inv :=
    NatTrans.ext (funext fun M => by
      simp only [NatTrans.comp_app]
      exact derivedPullbackSquareIso_hom_app (i ≫ p) (i' ≫ p') g g' wf M)
  have hsqP : (Scheme.Modules.derivedPullbackSquareIso p p' g h wp).hom =
      (derivedPullbackComp p' g).hom ≫
        Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
          (congrArg (fun j : P' ⟶ S => L[j]) wp.w.symm) ≫
        (derivedPullbackComp h p).inv :=
    NatTrans.ext (funext fun M => by
      simp only [NatTrans.comp_app]
      exact derivedPullbackSquareIso_hom_app p p' g h wp M)
  have hsqI : (Scheme.Modules.derivedPullbackSquareIso i i' h g' wi).hom =
      (derivedPullbackComp i' h).hom ≫
        Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
          (congrArg (fun j : C' ⟶ P => L[j]) wi.w.symm) ≫
        (derivedPullbackComp g' i).inv :=
    NatTrans.ext (funext fun M => by
      simp only [NatTrans.comp_app]
      exact derivedPullbackSquareIso_hom_app i i' h g' wi M)
  rw [hsqF, hsqP, hsqI]
  refine Stacks.Cohomology.DerivedBaseChangePasting.twoSquare_paste_of_app
    (derivedPullbackComp (i' ≫ p') g).hom
    (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
      (congrArg (fun j : C' ⟶ S => L[j]) wf.w.symm))
    (derivedPullbackComp g' (i ≫ p)).inv
    (derivedPullbackComp p' g).hom
    (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
      (congrArg (fun j : P' ⟶ S => L[j]) wp.w.symm))
    (derivedPullbackComp h p).inv
    (derivedPullbackComp i' h).hom
    (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
      (congrArg (fun j : C' ⟶ P => L[j]) wi.w.symm))
    (derivedPullbackComp g' i).inv
    (derivedPullbackComp i p).hom
    (derivedPullbackComp i' p').inv
    (fun M => (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
      (congrArg (fun j : C' ⟶ S => L[j]) wf.w.symm)).app M) (fun _ => rfl)
    (fun M => (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
      (congrArg (fun j : P' ⟶ S => L[j]) wp.w.symm)).app M) (fun _ => rfl)
    (fun N => (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
      (congrArg (fun j : C' ⟶ P => L[j]) wi.w.symm)).app N) (fun _ => rfl)
    ?_
  intro M
  have hres := Stacks.Cohomology.DerivedBaseChangePasting.comp₄_inv
    (L[g'].map ((derivedPullbackComp i p).inv.app M))
    (L[g'].map ((derivedPullbackComp i p).hom.app M))
    (L[i'].map ((derivedPullbackComp h p).hom.app M ≫
      (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
        (congrArg (fun j : P' ⟶ S => L[j]) wp.w)).app M ≫
      (derivedPullbackComp p' g).inv.app M))
    (L[i'].map ((derivedPullbackComp p' g).hom.app M ≫
      (Stacks.Cohomology.DerivedBaseChangePasting.transportNatTrans
        (congrArg (fun j : P' ⟶ S => L[j]) wp.w.symm)).app M ≫
      (derivedPullbackComp h p).inv.app M))
    (by rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id])
    (Stacks.Cohomology.DerivedBaseChangePasting.squareComparison_comp_symm
      (derivedPullbackComp i' h) (derivedPullbackComp g' i)
      (congrArg (fun j : C' ⟶ P => L[j]) wi.w.symm)
      (congrArg (fun j : C' ⟶ P => L[j]) wi.w) (L[p].obj M))
    (by rw [← Functor.map_comp,
      Stacks.Cohomology.DerivedBaseChangePasting.squareComparison_comp_symm
        (derivedPullbackComp p' g) (derivedPullbackComp h p)
        (congrArg (fun j : P' ⟶ S => L[j]) wp.w.symm)
        (congrArg (fun j : P' ⟶ S => L[j]) wp.w) M,
      CategoryTheory.Functor.map_id])
    (Iso.inv_hom_id_app (derivedPullbackComp i' p') (L[g].obj M))
    (Stacks.Cohomology.DerivedBaseChangePasting.squareComparison_comp_symm
      (derivedPullbackComp g' (i ≫ p)) (derivedPullbackComp (i' ≫ p') g)
      (congrArg (fun j : C' ⟶ S => L[j]) wf.w)
      (congrArg (fun j : C' ⟶ S => L[j]) wf.w.symm) M)
    (derivedPullbackSquareIso_paste_component wf wi wp M)
  exact hres.symm

/-- The conjugate of the derived pullback comparison `L[p] ⋙ L[i] ≅ L[i ≫ p]` by the two ways of
pasting the derived adjunction is the forward comparison of the two right adjoints. Proved from the
exposed counit computation for the derived pushforward composition isomorphism. -/
private theorem derivedAdjunction_conjugateEquiv_comp_hom {C P S : Scheme.{u}} (i : C ⟶ P)
    (p : P ⟶ S) :
    CategoryTheory.conjugateEquiv
      (Scheme.Modules.derivedAdjunction (i ≫ p))
      ((Scheme.Modules.derivedAdjunction p).comp (Scheme.Modules.derivedAdjunction i))
      (derivedPullbackComp i p).hom =
      (Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).hom := by
    -- The counit of the adjunction transported along the pullback composite iso,
    -- expanded at a component.
    have hconf : ∀ N : DerivedCategory C.Modules,
        (((Scheme.Modules.derivedAdjunction p).comp
          (Scheme.Modules.derivedAdjunction i)).ofNatIsoLeft
            (derivedPullbackComp i p)).counit.app N =
        (derivedPullbackComp i p).inv.app ((R[i] ⋙ R[p]).obj N) ≫
          L[i].map ((Scheme.Modules.derivedAdjunction p).counit.app (R[i].obj N)) ≫
            (Scheme.Modules.derivedAdjunction i).counit.app N := by
      intro N
      have e : (((Scheme.Modules.derivedAdjunction p).comp
            (Scheme.Modules.derivedAdjunction i)).ofNatIsoLeft
              (derivedPullbackComp i p)).counit =
          Functor.whiskerLeft _ (derivedPullbackComp i p).inv ≫
            ((Scheme.Modules.derivedAdjunction p).comp
              (Scheme.Modules.derivedAdjunction i)).counit := rfl
      rw [e]
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.comp_obj]
      simp [Adjunction.comp_counit_app]
    -- The defining component identity for the inverse of the composition iso.
    have hkey : ∀ N : DerivedCategory C.Modules,
        (((Scheme.Modules.derivedAdjunction (i ≫ p)).homEquiv
            ((R[i] ⋙ R[p]).obj N) N).symm
          ((Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv.app N) =
          (((Scheme.Modules.derivedAdjunction p).comp
            (Scheme.Modules.derivedAdjunction i)).ofNatIsoLeft
              (derivedPullbackComp i p)).counit.app N) := by
      intro N
      have h1 : (((Scheme.Modules.derivedAdjunction (i ≫ p)).homEquiv
            ((R[i] ⋙ R[p]).obj N) N).symm
          ((Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv.app N) =
          L[i ≫ p].map ((Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv.app N) ≫
            (Scheme.Modules.derivedAdjunction (i ≫ p)).counit.app N) := by
        dsimp [Adjunction.homEquiv]
      rw [h1, Scheme.Modules.derivedPushforwardCompIso_inv_counit, hconf]
      rfl
    -- Hence the inverse of the composition iso is the right-adjoint comparison.
    have hDN : (Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv =
        (Adjunction.rightAdjointUniq
          (((Scheme.Modules.derivedAdjunction p).comp
            (Scheme.Modules.derivedAdjunction i)).ofNatIsoLeft
              (derivedPullbackComp i p))
          (Scheme.Modules.derivedAdjunction (i ≫ p))).hom := by
      ext N
      have h2 := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
        (((Scheme.Modules.derivedAdjunction p).comp
          (Scheme.Modules.derivedAdjunction i)).ofNatIsoLeft
            (derivedPullbackComp i p))
        (Scheme.Modules.derivedAdjunction (i ≫ p)) N
      have hh := (Equiv.symm_apply_eq _).mp ((hkey N).trans h2.symm)
      exact hh.trans (Equiv.apply_symm_apply _ _)
    have hE : CategoryTheory.conjugateEquiv
        ((Scheme.Modules.derivedAdjunction p).comp (Scheme.Modules.derivedAdjunction i))
        (Scheme.Modules.derivedAdjunction (i ≫ p))
        (derivedPullbackComp i p).inv =
        (Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv := by
      rw [Stacks.Cohomology.DerivedBaseChangePasting.conjugateEquiv_iso_inv, hDN]
    have hCE := CategoryTheory.conjugateEquiv_comm
      (Scheme.Modules.derivedAdjunction (i ≫ p))
      ((Scheme.Modules.derivedAdjunction p).comp (Scheme.Modules.derivedAdjunction i))
      (α := (derivedPullbackComp i p).hom) (β := (derivedPullbackComp i p).inv)
      (Iso.inv_hom_id _)
    rw [hE] at hCE
    calc CategoryTheory.conjugateEquiv
          (Scheme.Modules.derivedAdjunction (i ≫ p))
          ((Scheme.Modules.derivedAdjunction p).comp (Scheme.Modules.derivedAdjunction i))
          (derivedPullbackComp i p).hom
        = CategoryTheory.conjugateEquiv
          (Scheme.Modules.derivedAdjunction (i ≫ p))
          ((Scheme.Modules.derivedAdjunction p).comp (Scheme.Modules.derivedAdjunction i))
          (derivedPullbackComp i p).hom ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = CategoryTheory.conjugateEquiv
          (Scheme.Modules.derivedAdjunction (i ≫ p))
          ((Scheme.Modules.derivedAdjunction p).comp (Scheme.Modules.derivedAdjunction i))
          (derivedPullbackComp i p).hom ≫
          ((Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv ≫
            (Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).hom) := by
          rw [Iso.inv_hom_id]
      _ = (CategoryTheory.conjugateEquiv
          (Scheme.Modules.derivedAdjunction (i ≫ p))
          ((Scheme.Modules.derivedAdjunction p).comp (Scheme.Modules.derivedAdjunction i))
          (derivedPullbackComp i p).hom ≫
          (Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv) ≫
          (Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).hom := (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ (Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).hom := by rw [hCE]
      _ = _ := Category.id_comp _
/-- The conjugate of the inverse of the derived pullback comparison is the inverse of the derived
pushforward composition isomorphism. -/
private theorem derivedAdjunction_conjugateEquiv_comp_inv {C P S : Scheme.{u}} (i : C ⟶ P)
    (p : P ⟶ S) :
    CategoryTheory.conjugateEquiv
      ((Scheme.Modules.derivedAdjunction p).comp (Scheme.Modules.derivedAdjunction i))
      (Scheme.Modules.derivedAdjunction (i ≫ p))
      (derivedPullbackComp i p).inv =
      (Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv := by
    have hconf : ∀ N : DerivedCategory C.Modules,
        (((Scheme.Modules.derivedAdjunction p).comp
          (Scheme.Modules.derivedAdjunction i)).ofNatIsoLeft
            (derivedPullbackComp i p)).counit.app N =
        (derivedPullbackComp i p).inv.app ((R[i] ⋙ R[p]).obj N) ≫
          L[i].map ((Scheme.Modules.derivedAdjunction p).counit.app (R[i].obj N)) ≫
            (Scheme.Modules.derivedAdjunction i).counit.app N := by
      intro N
      have e : (((Scheme.Modules.derivedAdjunction p).comp
            (Scheme.Modules.derivedAdjunction i)).ofNatIsoLeft
              (derivedPullbackComp i p)).counit =
          Functor.whiskerLeft _ (derivedPullbackComp i p).inv ≫
            ((Scheme.Modules.derivedAdjunction p).comp
              (Scheme.Modules.derivedAdjunction i)).counit := rfl
      rw [e]
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.comp_obj]
      simp [Adjunction.comp_counit_app]
    have hkey : ∀ N : DerivedCategory C.Modules,
        (((Scheme.Modules.derivedAdjunction (i ≫ p)).homEquiv
            ((R[i] ⋙ R[p]).obj N) N).symm
          ((Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv.app N) =
          (((Scheme.Modules.derivedAdjunction p).comp
            (Scheme.Modules.derivedAdjunction i)).ofNatIsoLeft
              (derivedPullbackComp i p)).counit.app N) := by
      intro N
      have h1 : (((Scheme.Modules.derivedAdjunction (i ≫ p)).homEquiv
            ((R[i] ⋙ R[p]).obj N) N).symm
          ((Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv.app N) =
          L[i ≫ p].map ((Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv.app N) ≫
            (Scheme.Modules.derivedAdjunction (i ≫ p)).counit.app N) := by
        dsimp [Adjunction.homEquiv]
      rw [h1, Scheme.Modules.derivedPushforwardCompIso_inv_counit, hconf]
      rfl
    have hDN : (Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).inv =
        (Adjunction.rightAdjointUniq
          (((Scheme.Modules.derivedAdjunction p).comp
            (Scheme.Modules.derivedAdjunction i)).ofNatIsoLeft
              (derivedPullbackComp i p))
          (Scheme.Modules.derivedAdjunction (i ≫ p))).hom := by
      ext N
      have h2 := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
        (((Scheme.Modules.derivedAdjunction p).comp
          (Scheme.Modules.derivedAdjunction i)).ofNatIsoLeft
            (derivedPullbackComp i p))
        (Scheme.Modules.derivedAdjunction (i ≫ p)) N
      have hh := (Equiv.symm_apply_eq _).mp ((hkey N).trans h2.symm)
      exact hh.trans (Equiv.apply_symm_apply _ _)
    rw [Stacks.Cohomology.DerivedBaseChangePasting.conjugateEquiv_iso_inv, hDN]

/-- Derived base change for a composite `C → P → S` is the composite of the two base change maps.
-/
theorem derivedPushforwardBaseChange_comp {C P S C' P' S' : Scheme.{u}} (f : C ⟶ S) (i : C ⟶ P)
    (p : P ⟶ S) (hf : i ≫ p = f) (f' : C' ⟶ S') (i' : C' ⟶ P') (p' : P' ⟶ S')
    (hf' : i' ≫ p' = f') (g : S' ⟶ S) (h : P' ⟶ P) (g' : C' ⟶ C)
    (wf : CommSq g' f' f g) (wi : CommSq g' i' i h) (wp : CommSq h p' p g)
    (K : DerivedCategory C.Modules) :
    (derivedPushforwardBaseChange f f' g g' wf).app K ≫
        (Scheme.Modules.derivedPushforwardCompIso f' i' p' hf').hom.app (L[g'].obj K) =
      L[g].map ((Scheme.Modules.derivedPushforwardCompIso f i p hf).hom.app K) ≫
        (derivedPushforwardBaseChange p p' g h wp).app (R[i].obj K) ≫
          R[p'].map ((derivedPushforwardBaseChange i i' h g' wi).app K) := by
  subst hf hf'
  have hPaste := derivedPullbackSquareIso_comp_paste g h g' wf wi wp
  -- The conjugates of the two leg comparisons are the two pushforward comparisons.
  have hdL := derivedAdjunction_conjugateEquiv_comp_hom i p
  have hdR := derivedAdjunction_conjugateEquiv_comp_inv i' p'
  -- The mate of the pasted 2-square.
  have hmate :
      CategoryTheory.mateEquiv (Scheme.Modules.derivedAdjunction (i ≫ p))
        (Scheme.Modules.derivedAdjunction (i' ≫ p'))
        (Scheme.Modules.derivedPullbackSquareIso (i ≫ p) (i' ≫ p') g g' wf).hom =
      ((CategoryTheory.mateEquiv (Scheme.Modules.derivedAdjunction i)
            (Scheme.Modules.derivedAdjunction i')
            (Scheme.Modules.derivedPullbackSquareIso i i' h g' wi).hom ≫ₕ
          CategoryTheory.mateEquiv (Scheme.Modules.derivedAdjunction p)
            (Scheme.Modules.derivedAdjunction p')
            (Scheme.Modules.derivedPullbackSquareIso p p' g h wp).hom).whiskerTop
          (Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).hom).whiskerBottom
        (Scheme.Modules.derivedPushforwardCompIso (i' ≫ p') i' p' rfl).inv :=
    Stacks.Cohomology.DerivedBaseChangePasting.mate_twoSquare_paste
      (Scheme.Modules.derivedAdjunction p) (Scheme.Modules.derivedAdjunction p')
      (Scheme.Modules.derivedAdjunction i) (Scheme.Modules.derivedAdjunction i')
      (Scheme.Modules.derivedAdjunction (i ≫ p)) (Scheme.Modules.derivedAdjunction (i' ≫ p'))
      (TwoSquare.mk L[g] L[p] L[p'] L[h]
        (Scheme.Modules.derivedPullbackSquareIso p p' g h wp).hom)
      (TwoSquare.mk L[h] L[i] L[i'] L[g']
        (Scheme.Modules.derivedPullbackSquareIso i i' h g' wi).hom)
      (TwoSquare.mk L[g] (L[i ≫ p]) (L[i' ≫ p']) L[g']
        (Scheme.Modules.derivedPullbackSquareIso (i ≫ p) (i' ≫ p') g g' wf).hom)
      (derivedPullbackComp i p).hom
      (derivedPullbackComp i' p').inv
      (Scheme.Modules.derivedPushforwardCompIso (i ≫ p) i p rfl).hom
      (Scheme.Modules.derivedPushforwardCompIso (i' ≫ p') i' p' rfl).inv
      hPaste hdL hdR
  rw [Scheme.Modules.derivedPushforwardBaseChange_eq_mate (i ≫ p) (i' ≫ p') g g' wf,
    Scheme.Modules.derivedPushforwardBaseChange_eq_mate p p' g h wp,
    Scheme.Modules.derivedPushforwardBaseChange_eq_mate i i' h g' wi]
  have hK := congr_app hmate K
  simp only [TwoSquare.whiskerTop, TwoSquare.whiskerBottom, TwoSquare.hComp,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Category.assoc] at hK
  rw [hK]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  cat_disch

/-- The diagram chase behind the base change of a composite trace. -/
theorem nodalTraceComposite_chase {𝒞 𝒟 ℰ 𝒢 : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    [Category 𝒢] (Lg : 𝒞 ⥤ 𝒟) (Rp : ℰ ⥤ 𝒞) (Rp' : 𝒢 ⥤ 𝒟) (Lh : ℰ ⥤ 𝒢)
    (bc : Rp ⋙ Lg ⟶ Lh ⋙ Rp') {e o : 𝒞} {e' e'' o' : 𝒟} {x w : ℰ} {y y' w' : 𝒢}
    (ρ : e ⟶ Rp.obj x) (κ : x ⟶ w) (τP : Rp.obj w ⟶ o) (cn : Lg.obj o ⟶ o')
    (B : Lg.obj e ⟶ e'') (Λ : e'' ⟶ e') (ρ' : e' ⟶ Rp'.obj y') (ρ'' : e'' ⟶ Rp'.obj y)
    (β : Lh.obj x ⟶ y) (μ' : y ⟶ y') (κ' : y' ⟶ w') (Θ : Lh.obj w ⟶ w') (τP' : Rp'.obj w' ⟶ o')
    (hρ : Λ ≫ ρ' = ρ'' ≫ Rp'.map μ') (hV : B ≫ ρ'' = Lg.map ρ ≫ bc.app x ≫ Rp'.map β)
    (hκ : β ≫ μ' ≫ κ' = Lh.map κ ≫ Θ)
    (hN : bc.app w ≫ Rp'.map Θ ≫ τP' = Lg.map τP ≫ cn) :
    (B ≫ Λ) ≫ ρ' ≫ Rp'.map κ' ≫ τP' = Lg.map (ρ ≫ Rp.map κ ≫ τP) ≫ cn := by
  have h1 := bc.naturality κ
  simp only [Functor.comp_map] at h1
  calc (B ≫ Λ) ≫ ρ' ≫ Rp'.map κ' ≫ τP' = B ≫ (Λ ≫ ρ') ≫ Rp'.map κ' ≫ τP' := by simp
    _ = (B ≫ ρ'') ≫ Rp'.map (μ' ≫ κ') ≫ τP' := by rw [hρ]; simp
    _ = Lg.map ρ ≫ bc.app x ≫ Rp'.map (β ≫ μ' ≫ κ') ≫ τP' := by rw [hV]; simp
    _ = Lg.map ρ ≫ (bc.app x ≫ Rp'.map (Lh.map κ)) ≫ Rp'.map Θ ≫ τP' := by rw [hκ]; simp
    _ = Lg.map ρ ≫ Lg.map (Rp.map κ) ≫ bc.app w ≫ Rp'.map Θ ≫ τP' := by rw [← h1]; simp
    _ = _ := by rw [hN]; simp

/-- If two maps correspond under base change, so do their composites to the base. -/
theorem nodalTraceComposite_baseChange {C P S C' P' S' : Scheme.{u}} (f : C ⟶ S) (i : C ⟶ P)
    (p : P ⟶ S) (hf : i ≫ p = f) (f' : C' ⟶ S') (i' : C' ⟶ P') (p' : P' ⟶ S')
    (hf' : i' ≫ p' = f') (g : S' ⟶ S) (h : P' ⟶ P) (g' : C' ⟶ C)
    (wf : CommSq g' f' f g) (wi : CommSq g' i' i h) (wp : CommSq h p' p g)
    {ω : DerivedCategory C.Modules} {ω' : DerivedCategory C'.Modules}
    {W : DerivedCategory P.Modules} {W' : DerivedCategory P'.Modules}
    (κ : R[i].obj ω ⟶ W) (τP : R[p].obj W ⟶ derivedStructureSheaf S)
    (κ' : R[i'].obj ω' ⟶ W') (τP' : R[p'].obj W' ⟶ derivedStructureSheaf S')
    (Λ : L[g'].obj ω ⟶ ω') (Θ : L[h].obj W ⟶ W')
    (hκ : (derivedPushforwardBaseChange i i' h g' wi).app ω ≫ R[i'].map Λ ≫ κ' = L[h].map κ ≫ Θ)
    (hN : (derivedPushforwardBaseChange p p' g h wp).app W ≫ R[p'].map Θ ≫ τP' =
      L[g].map τP ≫ can[g]) :
    L[g].map ((Scheme.Modules.derivedPushforwardCompIso f i p hf).hom.app ω ≫ R[p].map κ ≫ τP) ≫
        can[g] =
      derivedDirectImageMap wf Λ ≫ (Scheme.Modules.derivedPushforwardCompIso f' i' p' hf').hom.app ω' ≫
        R[p'].map κ' ≫ τP' := by
  refine ((derivedDirectImageMap_comp_iff wf Λ _ _).mpr ((Category.assoc _ _ _).symm.trans ?_)).symm
  exact (nodalTraceComposite_chase L[g] R[p] R[p'] L[h]
      (derivedPushforwardBaseChange p p' g h wp)
      ((Scheme.Modules.derivedPushforwardCompIso f i p hf).hom.app ω) κ τP can[g]
      ((derivedPushforwardBaseChange f f' g g' wf).app ω)
      (R[f'].map Λ)
      ((Scheme.Modules.derivedPushforwardCompIso f' i' p' hf').hom.app ω')
      ((Scheme.Modules.derivedPushforwardCompIso f' i' p' hf').hom.app (L[g'].obj ω))
      ((derivedPushforwardBaseChange i i' h g' wi).app ω) (R[i'].map Λ) κ' Θ τP'
      ((Scheme.Modules.derivedPushforwardCompIso f' i' p' hf').hom.naturality Λ)
      (derivedPushforwardBaseChange_comp f i p hf f' i' p' hf' g h g' wf wi wp ω)
      hκ hN)

/-- A map out of a derived direct image has a base change when the base change map is invertible.
-/
theorem exists_directImageMap_baseChange {C P C' P' : Scheme.{u}} (i : C ⟶ P) (i' : C' ⟶ P')
    (h : P' ⟶ P) (g' : C' ⟶ C) (wi : CommSq g' i' i h)
    {ω : DerivedCategory C.Modules} {ω' : DerivedCategory C'.Modules}
    {W : DerivedCategory P.Modules} {W' : DerivedCategory P'.Modules}
    (κ : R[i].obj ω ⟶ W) (Λ : L[g'].obj ω ⟶ ω') (Θ : L[h].obj W ⟶ W')
    (hB : IsIso ((derivedPushforwardBaseChange i i' h g' wi).app ω)) (hΛ : IsIso Λ) :
    ∃ κ' : R[i'].obj ω' ⟶ W',
      (derivedPushforwardBaseChange i i' h g' wi).app ω ≫ R[i'].map Λ ≫ κ' = L[h].map κ ≫ Θ := by
  have hm : IsIso (R[i'].map Λ) := inferInstance
  exact ⟨inv (R[i'].map Λ) ≫ inv ((derivedPushforwardBaseChange i i' h g' wi).app ω) ≫
    L[h].map κ ≫ Θ, by rw [IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]⟩

end HodgeAtoms
