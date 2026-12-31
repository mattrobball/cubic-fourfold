module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction_public.derivedAdjunction
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.etaTranspose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleComp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback pushforward)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f

local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n

/-- Equal maps of schemes give the same pullback of a one-term complex. -/
theorem isSchemeAffinePullSingle_congr {V W : Scheme.{u}} {p p' : V ⟶ W} (h : p = p') (n : ℤ)
    {M : W.Modules} {N : V.Modules} (e : (pullback p').obj M ≅ N) :
    (eqToIso (congrArg (fun j : V ⟶ W => L[j]) h)).hom.app ((D[W, n]).obj M) ≫
        isSchemeAffinePullSingle p' n e =
      isSchemeAffinePullSingle p n ((Scheme.Modules.pullbackCongr h).app M ≪≫ e) := by
  subst h
  have : (Scheme.Modules.pullbackCongr (rfl : p = p)).app M ≪≫ e = e := by
    ext1; simp [Scheme.Modules.pullbackCongr]
  rw [this]
  exact Category.id_comp _

/-- Transposing the restriction of a map to a derived direct image. -/
theorem transpose_chase {X X' Y Y' : Type*} [Category* X] [Category* X'] [Category* Y] [Category* Y']
    {Li : X ⥤ Y} {Ri : Y ⥤ X} {Li' : X' ⥤ Y'} {Ri' : Y' ⥤ X'} {Lj : X ⥤ X'} {Lk : Y ⥤ Y'}
    (adj : Li ⊣ Ri) (adj' : Li' ⊣ Ri') (sq : Lj ⋙ Li' ⟶ Li ⋙ Lk) {S : X} {ω : Y} {ω' : Y'} {S' : X'}
    {s : S ⟶ Ri.obj ω} {d : Lk.obj ω ⟶ ω'}
    {g : Lj.obj S ⟶ S'} {s' : S' ⟶ Ri'.obj ω'}
    {t : Li.obj S ⟶ ω} {t' : Li'.obj S' ⟶ ω'}
    (ht : Li.map s ≫ adj.counit.app ω = t) (ht' : Li'.map s' ≫ adj'.counit.app ω' = t')
    (h : sq.app S ≫ Lk.map t ≫ d = Li'.map g ≫ t') :
    Lj.map s ≫ (mateEquiv adj adj' sq).app ω ≫ Ri'.map d = g ≫ s' := by
  have hb : Li'.map ((mateEquiv adj adj' sq).app ω) ≫ adj'.counit.app (Lk.obj ω) =
      sq.app (Ri.obj ω) ≫ Lk.map (adj.counit.app ω) := mateEquiv_counit adj adj' sq ω
  apply (adj'.homEquiv _ _).symm.injective
  rw [adj'.homEquiv_counit, adj'.homEquiv_counit]
  have hn : sq.app S ≫ Lk.map (Li.map s) = Li'.map (Lj.map s) ≫ sq.app (Ri.obj ω) :=
    (sq.naturality s).symm
  have hd : Li'.map (Ri'.map d) ≫ adj'.counit.app ω' = adj'.counit.app (Lk.obj ω) ≫ d :=
    adj'.counit.naturality d
  simp only [Functor.map_comp, Category.assoc]
  rw [hd, reassoc_of% hb, ← reassoc_of% hn, ht', ← h, ← ht]
  simp only [Functor.map_comp, Category.assoc]

/-- Cancelling the last factor of a composite of three isomorphisms of functors, at an object. -/
theorem comp_symm_app {A B : Type*} [Category* A] [Category* B] {F G H I : A ⥤ B} {s : F ≅ I}
    {a : F ≅ G} {e : G ≅ H} {b : I ≅ H} (h : s = a ≪≫ e ≪≫ b.symm) (K : A) :
    s.hom.app K ≫ b.hom.app K = a.hom.app K ≫ e.hom.app K := by
  subst h; simp

/-- The comparison of the two derived pullbacks around a square, followed by the composition
isomorphism, is the other composition isomorphism. -/
theorem derivedPullbackSquareIso_comp {X Y X' Y' : Scheme.{u}} {i : Y ⟶ X} {j : X' ⟶ X} {k : Y' ⟶ Y}
    {i' : Y' ⟶ X'} (w : k ≫ i = i' ≫ j) (K : DerivedCategory X.Modules) :
    (Scheme.Modules.derivedPullbackSquareIso i i' j k ⟨w⟩).hom.app K ≫
        (Scheme.Modules.derivedPullbackComp k i).hom.app K =
      (Scheme.Modules.derivedPullbackComp i' j).hom.app K ≫
        (eqToIso (congrArg (fun j : Y' ⟶ X => L[j]) w.symm)).hom.app K := by
  have h : Scheme.Modules.derivedPullbackSquareIso i i' j k ⟨w⟩ =
      Scheme.Modules.derivedPullbackComp i' j ≪≫
        eqToIso (congrArg (fun j : Y' ⟶ X => L[j]) w.symm) ≪≫
        (Scheme.Modules.derivedPullbackComp k i).symm := rfl
  exact comp_symm_app h K

/-- The two ways around a square of pulling back a one-term complex agree when the two frames do. -/
theorem isSchemeAffinePullSingle_square {X Y X' Y' : Scheme.{u}} {i : Y ⟶ X} {j : X' ⟶ X}
    {k : Y' ⟶ Y} {i' : Y' ⟶ X'} (w : k ≫ i = i' ≫ j) (n : ℤ) {M : X.Modules} {N : Y.Modules}
    {M' : X'.Modules} {N' : Y'.Modules} (ε : (pullback i).obj M ≅ N) (ε' : (pullback i').obj M' ≅ N')
    (g : (pullback j).obj M ≅ M') (d : (pullback k).obj N ≅ N')
    (h : (Scheme.Modules.pullbackCongr w.symm).app M ≪≫
        ((Scheme.Modules.pullbackComp k i).app M).symm ≪≫ (pullback k).mapIso ε ≪≫ d =
      ((Scheme.Modules.pullbackComp i' j).app M).symm ≪≫ (pullback i').mapIso g ≪≫ ε') :
    (Scheme.Modules.derivedPullbackSquareIso i i' j k ⟨w⟩).hom.app ((D[X, n]).obj M) ≫
        L[k].map (isSchemeAffinePullSingle i n ε) ≫ isSchemeAffinePullSingle k n d =
      L[i'].map (isSchemeAffinePullSingle j n g) ≫ isSchemeAffinePullSingle i' n ε' := by
  rw [isSchemeAffinePullSingle_comp i' j n g ε', isSchemeAffinePullSingle_comp k i n ε d, ← h,
    ← isSchemeAffinePullSingle_congr w.symm, ← Category.assoc, derivedPullbackSquareIso_comp w,
    Category.assoc]

/-- The comparison from a one-term complex to the derived direct image of a one-term complex is
compatible with base change, when the transposed frames are. -/
theorem singleToPushforward_restrict {X Y X' Y' : Scheme.{u}} {i : Y ⟶ X} {j : X' ⟶ X} {k : Y' ⟶ Y}
    {i' : Y' ⟶ X'} (w : k ≫ i = i' ≫ j) (n : ℤ) {M : X.Modules} {N : Y.Modules} {M' : X'.Modules}
    {N' : Y'.Modules} (e : M ⟶ (pushforward i).obj N) (e' : M' ⟶ (pushforward i').obj N')
    (ε : (pullback i).obj M ≅ N) (ε' : (pullback i').obj M' ≅ N')
    (hε : ε.hom = (pullback i).map e ≫ (Scheme.Modules.pullbackPushforwardAdjunction i).counit.app N)
    (hε' : ε'.hom = (pullback i').map e' ≫
      (Scheme.Modules.pullbackPushforwardAdjunction i').counit.app N')
    (g : (pullback j).obj M ≅ M') (d : (pullback k).obj N ≅ N')
    (h : (Scheme.Modules.pullbackCongr w.symm).app M ≪≫
        ((Scheme.Modules.pullbackComp k i).app M).symm ≪≫ (pullback k).mapIso ε ≪≫ d =
      ((Scheme.Modules.pullbackComp i' j).app M).symm ≪≫ (pullback i').mapIso g ≪≫ ε') :
    L[j].map ((D[X, n]).map e ≫ (DerivedCategory.Q (C := X.Modules)).map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward i)
          (ComplexShape.up ℤ) n).app N).inv) ≫ β[i].app ((K[Y, n]).obj N)) ≫
      (derivedPushforwardBaseChange i i' j k ⟨w⟩).app ((D[Y, n]).obj N) ≫
        R[i'].map (isSchemeAffinePullSingle k n d) =
    isSchemeAffinePullSingle j n g ≫ (D[X', n]).map e' ≫ (DerivedCategory.Q (C := X'.Modules)).map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward i')
          (ComplexShape.up ℤ) n).app N').inv) ≫ β[i'].app ((K[Y', n]).obj N') := by
  have t := transpose_chase (Scheme.Modules.derivedAdjunction i)
    (Scheme.Modules.derivedAdjunction i')
    (Scheme.Modules.derivedPullbackSquareIso i i' j k ⟨w⟩).hom
    (singleToPushforward_transpose i n e ε hε) (singleToPushforward_transpose i' n e' ε' hε')
    (isSchemeAffinePullSingle_square w n ε ε' g d h)
  refine Eq.trans (congrArg (fun y => L[j].map _ ≫ y) ?_) t
  exact eq_of_heq (appComp_heq rfl rfl rfl rfl
    (heq_of_eq (Scheme.Modules.derivedPushforwardBaseChange_eq_mate i i' j k ⟨w⟩)) HEq.rfl)

end HodgeAtoms
