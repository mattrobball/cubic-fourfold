module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.schemeNodalTraceBaseChange
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.paste

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "Ls[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "Rs[" f "]" => Stacks.Duality.derivedPushforward f
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]
local notation "Es[" C "," p "]" => Functor.obj Rs[p] As[C,p]

open Scheme.Modules (derivedPullbackComp derivedPushforwardBaseChange)

/-- The chase behind the pasting of trace comparisons. -/
private theorem paste_chase {A A' A'' B B' B'' : Type*} [Category* A] [Category* A']
    [Category* A''] [Category* B] [Category* B'] [Category* B''] (Rf : A ⥤ B) (Lg : B ⥤ B')
    (Lg' : A ⥤ A') (Rf' : A' ⥤ B') (Lh : B' ⥤ B'') (Lh' : A' ⥤ A'') (Rf'' : A'' ⥤ B'')
    (Lk : B ⥤ B'') (Lk' : A ⥤ A'') (cc : Rf ⋙ Lg ⟶ Lg' ⋙ Rf') (cc' : Rf' ⋙ Lh ⟶ Lh' ⋙ Rf'')
    (cc'' : Rf ⋙ Lk ⟶ Lk' ⋙ Rf'') (κ : Lg ⋙ Lh ⟶ Lk) (κ' : Lg' ⋙ Lh' ⟶ Lk')
    {a : A} {a' : A'} {a'' : A''} (d : Lg'.obj a ⟶ a') (d' : Lh'.obj a' ⟶ a'')
    (d'' : Lk'.obj a ⟶ a'') (h1 : Lh'.map d ≫ d' = κ'.app a ≫ d'')
    (h3 : Lh.map (cc.app a) ≫ cc'.app (Lg'.obj a) ≫ Rf''.map (κ'.app a) =
      κ.app (Rf.obj a) ≫ cc''.app a) :
    Lh.map (cc.app a ≫ Rf'.map d) ≫ cc'.app a' ≫ Rf''.map d' =
      κ.app (Rf.obj a) ≫ cc''.app a ≫ Rf''.map d'' := by
  have n : Lh.map (Rf'.map d) ≫ cc'.app a' = cc'.app (Lg'.obj a) ≫ Rf''.map (Lh'.map d) :=
    cc'.naturality d
  have e1 : Lh.map (cc.app a ≫ Rf'.map d) ≫ cc'.app a' ≫ Rf''.map d' =
      Lh.map (cc.app a) ≫ (Lh.map (Rf'.map d) ≫ cc'.app a') ≫ Rf''.map d' := by
    simp only [Functor.map_comp, Category.assoc]
  have e2 : (cc'.app (Lg'.obj a) ≫ Rf''.map (Lh'.map d)) ≫ Rf''.map d' =
      cc'.app (Lg'.obj a) ≫ Rf''.map (Lh'.map d ≫ d') := by
    simp only [Functor.map_comp, Category.assoc]
  have e3 : Lh.map (cc.app a) ≫ cc'.app (Lg'.obj a) ≫ Rf''.map (κ'.app a ≫ d'') =
      (Lh.map (cc.app a) ≫ cc'.app (Lg'.obj a) ≫ Rf''.map (κ'.app a)) ≫ Rf''.map d'' := by
    simp only [Functor.map_comp, Category.assoc]
  exact e1.trans ((congrArg (fun t => Lh.map (cc.app a) ≫ t ≫ Rf''.map d') n).trans
    ((congrArg (Lh.map (cc.app a) ≫ ·) (e2.trans (congrArg (fun t =>
      cc'.app (Lg'.obj a) ≫ Rf''.map t) h1))).trans (e3.trans
        ((congrArg (· ≫ Rf''.map d'') h3).trans (Category.assoc _ _ _)))))

/-- The shifted line comparisons paste along composites of base changes. -/
private theorem shiftedLine_paste {S C S' C' S'' C'' : Scheme.{u}} (f : C ⟶ S)
    [hf : PrestableFamily f] (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S')
    (sq : IsPullback g' f' f g) (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
    (sq' : IsPullback h' f'' f' h) :
    Ls[h'].map (schemeShiftedLinePullback f f' g g' sq hf) ≫
        schemeShiftedLinePullback f' f'' h h' sq' (PrestableFamily.of_isPullback sq) =
      (derivedPullbackComp h' g').hom.app As[C,f] ≫
        schemeShiftedLinePullback f f'' (h ≫ g) (h' ≫ g') (sq'.paste_horiz sq) hf := by
  obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := schemeNodalTraceBaseChange.{u}
  have h1 := (hP f g g' f' sq h h' f'' sq').1
  rw [schemeShiftedLinePullback_def, schemeShiftedLinePullback_def, schemeShiftedLinePullback_def]
  exact h1

/-- The base change comparisons of derived direct images paste, on any complex. -/
private theorem baseChange_paste {S C S' C' S'' C'' : Scheme.{u}} (f : C ⟶ S) (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S')
    (sq : IsPullback g' f' f g) (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
    (sq' : IsPullback h' f'' f' h)
    (M : DerivedCategory C.Modules) :
    Ls[h].map ((derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app M) ≫
        (derivedPushforwardBaseChange f' f'' h h' ⟨sq'.w⟩).app (Ls[g'].obj M) ≫
          Rs[f''].map ((derivedPullbackComp h' g').hom.app M) =
      (derivedPullbackComp h g).hom.app (Rs[f].obj M) ≫
        (derivedPushforwardBaseChange f f'' (h ≫ g) (h' ≫ g')
          ⟨(sq'.paste_horiz sq).w⟩).app M :=
  (Iso.inv_comp_eq ((derivedPullbackComp h g).app (Rs[f].obj M))).mp
    (Scheme.Modules.derivedPushforwardBaseChange_paste f f' f'' g g' h h'
      sq.w sq'.w (sq'.paste_horiz sq).w M
      (ih := (Scheme.Modules.hasAbsoluteLeftDerivedPullback h).choose)
      (ig' := (Scheme.Modules.hasAbsoluteLeftDerivedPullback g').choose))

/-- The comparison maps between the direct images of the shifted dualizing lines paste along
composites of base changes. -/
theorem nodalTraceComparison_paste {S C S' C' S'' C'' : Scheme.{u}} (f : C ⟶ S)
    [hf : PrestableFamily f] (g : S' ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ S')
    (sq : IsPullback g' f' f g) (h : S'' ⟶ S') (h' : C'' ⟶ C') (f'' : C'' ⟶ S'')
    (sq' : IsPullback h' f'' f' h) :
    letI hf' : PrestableFamily f' := PrestableFamily.of_isPullback sq
    letI : PrestableFamily f'' := PrestableFamily.of_isPullback sq'
    Ls[h].map ((derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩).app As[C,f] ≫
          Rs[f'].map (schemeShiftedLinePullback f f' g g' sq hf)) ≫
        (derivedPushforwardBaseChange f' f'' h h' ⟨sq'.w⟩).app As[C',f'] ≫
          Rs[f''].map (schemeShiftedLinePullback f' f'' h h' sq' hf') =
      (derivedPullbackComp h g).hom.app Es[C,f] ≫
        (derivedPushforwardBaseChange f f'' (h ≫ g) (h' ≫ g')
            ⟨(sq'.paste_horiz sq).w⟩).app As[C,f] ≫
          Rs[f''].map (schemeShiftedLinePullback f f'' (h ≫ g) (h' ≫ g')
            (sq'.paste_horiz sq) hf) := by
  have hf' : PrestableFamily f' := PrestableFamily.of_isPullback sq
  have hf'' : PrestableFamily f'' := PrestableFamily.of_isPullback sq'
  exact paste_chase Rs[f] Ls[g] Ls[g'] Rs[f'] Ls[h] Ls[h'] Rs[f''] Ls[h ≫ g] Ls[h' ≫ g']
    (derivedPushforwardBaseChange f f' g g' ⟨sq.w⟩)
    (derivedPushforwardBaseChange f' f'' h h' ⟨sq'.w⟩)
    (derivedPushforwardBaseChange f f'' (h ≫ g) (h' ≫ g') ⟨(sq'.paste_horiz sq).w⟩)
    (derivedPullbackComp h g).hom (derivedPullbackComp h' g').hom
    (schemeShiftedLinePullback f f' g g' sq hf)
    (schemeShiftedLinePullback f' f'' h h' sq' hf')
    (schemeShiftedLinePullback f f'' (h ≫ g) (h' ≫ g') (sq'.paste_horiz sq) hf)
    (shiftedLine_paste f g g' f' sq h h' f'' sq')
    (baseChange_paste f g g' f' sq h h' f'' sq' As[C,f])

end HodgeAtoms
