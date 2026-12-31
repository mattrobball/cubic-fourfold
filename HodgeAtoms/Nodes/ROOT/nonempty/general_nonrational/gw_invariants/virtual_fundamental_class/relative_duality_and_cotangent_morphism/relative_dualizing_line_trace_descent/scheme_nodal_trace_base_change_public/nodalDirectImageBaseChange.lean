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
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.paste

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

/-- The derived base change comparison of a commutative square, followed by the direct image of a
map from the pulled-back object. All objects are variables: the maps built from it are compared
by their arguments, and no derived functor is unfolded. -/
noncomputable def derivedDirectImageMap {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S}
    {g' : C' ⟶ C} {f' : C' ⟶ S'} (w : CommSq g' f' f g) {ω : DerivedCategory C.Modules}
    {ω' : DerivedCategory C'.Modules} (d : L[g'].obj ω ⟶ ω') :
    L[g].obj (R[f].obj ω) ⟶ R[f'].obj ω' :=
  (derivedPushforwardBaseChange f f' g g' w).app ω ≫ R[f'].map d

theorem derivedDirectImageMap_comp_iff {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S}
    {g' : C' ⟶ C} {f' : C' ⟶ S'} (w : CommSq g' f' f g) {ω : DerivedCategory C.Modules}
    {ω' : DerivedCategory C'.Modules} (d : L[g'].obj ω ⟶ ω')
    (τ : R[f].obj ω ⟶ derivedStructureSheaf S) (τ' : R[f'].obj ω' ⟶ derivedStructureSheaf S') :
    derivedDirectImageMap w d ≫ τ' = L[g].map τ ≫ can[g] ↔
      (derivedPushforwardBaseChange f f' g g' w).app ω ≫ R[f'].map d ≫ τ' =
        L[g].map τ ≫ can[g] := by
  rw [derivedDirectImageMap, Category.assoc]

theorem derivedDirectImageMap_isIso {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S}
    {g' : C' ⟶ C} {f' : C' ⟶ S'} (w : CommSq g' f' f g) {ω : DerivedCategory C.Modules}
    {ω' : DerivedCategory C'.Modules} (d : L[g'].obj ω ⟶ ω')
    (h₁ : IsIso ((derivedPushforwardBaseChange f f' g g' w).app ω)) (h₂ : IsIso d) :
    IsIso (derivedDirectImageMap w d) := by
  rw [derivedDirectImageMap]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₁ (@Functor.map_isIso _ _ _ _ _ _ _ _ h₂)

/-- Two consecutive base changes: the naturality square between them. -/
theorem baseChange_chase {A B D F : Type*} [Category* A] [Category* B] [Category* D] [Category* F]
    (H : B ⥤ A) (R' : D ⥤ B) (H' : D ⥤ F) (R'' : F ⥤ A) (c' : R' ⋙ H ⟶ H' ⋙ R'')
    {x : B} {p w : D} {q v : F} {z : A} (c : x ⟶ R'.obj p) (d : p ⟶ w) (d' : H'.obj w ⟶ v)
    (κ : H'.obj p ⟶ q) (d'' : q ⟶ v) (a : H.obj x ⟶ z) (c'' : z ⟶ R''.obj q)
    (h₁ : H.map c ≫ c'.app p ≫ R''.map κ = a ≫ c'') (h₂ : H'.map d ≫ d' = κ ≫ d'') :
    H.map (c ≫ R'.map d) ≫ c'.app w ≫ R''.map d' = a ≫ c'' ≫ R''.map d'' := by
  have hn : H.map (R'.map d) ≫ c'.app w = c'.app p ≫ R''.map (H'.map d) := c'.naturality d
  rw [H.map_comp, Category.assoc, reassoc_of% hn, ← R''.map_comp, h₂, R''.map_comp,
    ← Category.assoc a, ← h₁]
  simp only [Category.assoc]

theorem derivedDirectImageMap_comp {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S}
    {g' : C' ⟶ C} {f' : C' ⟶ S'} {h : S'' ⟶ S'} {h' : C'' ⟶ C'} {f'' : C'' ⟶ S''}
    (w : CommSq g' f' f g) (w' : CommSq h' f'' f' h) (w'' : CommSq (h' ≫ g') f'' f (h ≫ g))
    {ω : DerivedCategory C.Modules} {ω' : DerivedCategory C'.Modules}
    {ω'' : DerivedCategory C''.Modules} (d : L[g'].obj ω ⟶ ω') (d' : L[h'].obj ω' ⟶ ω'')
    (d'' : L[h' ≫ g'].obj ω ⟶ ω'')
    (hd : L[h'].map d ≫ d' = (derivedPullbackComp h' g').hom.app ω ≫ d'') :
    L[h].map (derivedDirectImageMap w d) ≫ derivedDirectImageMap w' d' =
      (derivedPullbackComp h g).hom.app (R[f].obj ω) ≫ derivedDirectImageMap w'' d'' := by
  obtain ⟨w⟩ := w
  obtain ⟨w'⟩ := w'
  obtain ⟨w''⟩ := w''
  have h₁ : L[h].map ((derivedPushforwardBaseChange f f' g g' ⟨w⟩).app ω) ≫
      (derivedPushforwardBaseChange f' f'' h h' ⟨w'⟩).app (L[g'].obj ω) ≫
        R[f''].map ((derivedPullbackComp h' g').hom.app ω) =
      (derivedPullbackComp h g).hom.app (R[f].obj ω) ≫
        (derivedPushforwardBaseChange f f'' (h ≫ g) (h' ≫ g') ⟨w''⟩).app ω :=
    (Iso.inv_comp_eq ((derivedPullbackComp h g).app (R[f].obj ω))).mp
        (Scheme.Modules.derivedPushforwardBaseChange_paste f f' f'' g g' h h'
          w w' w'' ω
          (ih := _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor h)
          (ig' := _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor g'))
  rw [derivedDirectImageMap, derivedDirectImageMap, derivedDirectImageMap]
  exact baseChange_chase _ _ _ _ _ _ _ _ _ _ _ _ h₁ hd

/-- The normalized comparison of the nodal lines of a Cartesian square, placed in degree `-1`. -/
noncomputable def nodalShiftedLineMap {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S}
    {g' : C' ⟶ C} {f' : C' ⟶ S'} [hf : PrestableFamily f] [PrestableFamily f']
    (sq : IsPullback g' f' f g) :
    L[g'].obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f]) ⟶
      (DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).obj DualizingLine[f'] :=
  α[g'].app (OneTerm[C].obj DualizingLine[f]) ≫ DerivedCategory.Q.map
      (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
        (ComplexShape.up ℤ) (-1)).app DualizingLine[f]).hom ≫ OneTerm[C'].map
          ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose hf sq).hom)

theorem nodalShiftedLineMap_eq {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S}
    {g' : C' ⟶ C} {f' : C' ⟶ S'} [hf : PrestableFamily f] [PrestableFamily f']
    (sq : IsPullback g' f' f g) :
    nodalShiftedLineMap sq = (α[g'].app (OneTerm[C].obj DualizingLine[f]) ≫ DerivedCategory.Q.map
      (((HomologicalComplex.singleMapHomologicalComplex (pullback g')
        (ComplexShape.up ℤ) (-1)).app DualizingLine[f]).hom ≫ OneTerm[C'].map
          ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose hf sq).hom) :
      L[g'].obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f]) ⟶
      (DerivedCategory.singleFunctor (Scheme.Modules C') (-1)).obj DualizingLine[f']) := by
  rw [nodalShiftedLineMap]

/-- The base change map of the direct image of the shifted nodal line in a Cartesian square: the
derived base change comparison followed by the normalized comparison of the nodal lines. -/
noncomputable def nodalDirectImageBaseChange {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S}
    {g' : C' ⟶ C} {f' : C' ⟶ S'} [hf : PrestableFamily f] [PrestableFamily f']
    (sq : IsPullback g' f' f g) :
    L[g].obj E[C, f] ⟶ E[C', f'] :=
  derivedDirectImageMap (CommSq.mk sq.w) (nodalShiftedLineMap sq)

theorem nodalDirectImageBaseChange_eq {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S}
    {g' : C' ⟶ C} {f' : C' ⟶ S'} [hf : PrestableFamily f] [PrestableFamily f']
    (sq : IsPullback g' f' f g) (w : CommSq g' f' f g) :
    nodalDirectImageBaseChange sq = derivedDirectImageMap w (nodalShiftedLineMap sq) := by
  rw [nodalDirectImageBaseChange]

end HodgeAtoms
