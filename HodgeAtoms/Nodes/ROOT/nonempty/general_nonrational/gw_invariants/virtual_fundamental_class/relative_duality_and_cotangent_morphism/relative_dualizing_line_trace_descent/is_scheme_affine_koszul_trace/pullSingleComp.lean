module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback pushforward derivedPullbackComp pullbackComp
  derivedPullbackComp_hom_app_counit)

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

/-- The comparison of the one-term complexes of a functor is compatible with composition of functors,
with a map in the given degree at each step. -/
theorem singleMap_comp {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
    [Abelian C] (F : A ⥤ B) (G : B ⥤ C) (H : A ⥤ C) [F.Additive] [G.Additive] [H.Additive]
    (φ : F ⋙ G ≅ H) (n : ℤ) {M : A} {N : B} {N' : C} (e : F.obj M ⟶ N) (e' : G.obj N ⟶ N') :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app M).hom ≫
          (CochainComplex.singleFunctor B n).map e) ≫
      ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) n).app N).hom ≫
        (CochainComplex.singleFunctor C n).map e' =
    (Functor.mapHomologicalComplexCompIso φ (ComplexShape.up ℤ)).hom.app
        ((CochainComplex.singleFunctor A n).obj M) ≫
      ((HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) n).app M).hom ≫
        (CochainComplex.singleFunctor C n).map (φ.inv.app M ≫ G.map e ≫ e') := by
  apply HomologicalComplex.to_single_hom_ext
  simp [CochainComplex.singleFunctor,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self]

/-- Moving a map of the source through a natural transformation, in the form used for the counits of
derived pullbacks. -/
theorem pull_chase {K X Y : Type*} [Category* K] [Category* X] [Category* Y] {Q : K ⥤ X} {Lj : X ⥤ Y}
    {G : K ⥤ Y} (α : Q ⋙ Lj ⟶ G) {A : X} {B : Y} {k k' : K} {N' Z : Y}
    (x : A ⟶ Q.obj k) (f : k ⟶ k') (q : G.obj k' ⟶ N') (c : Lj.obj A ⟶ B)
    {g : G.obj k ⟶ Z} {y : B ⟶ Z} {z : Z ⟶ N'}
    (h2 : Lj.map (Q.map f) ≫ α.app k' = α.app k ≫ G.map f)
    (h1 : c ≫ y = Lj.map x ≫ α.app k ≫ g) (h3 : G.map f ≫ q = g ≫ z) :
    Lj.map (x ≫ Q.map f) ≫ α.app k' ≫ q = c ≫ y ≫ z := by
  rw [Lj.map_comp, Category.assoc, reassoc_of% h2, h3, reassoc_of% h1]

/-- The pullback of a one-term complex along `j ≫ a`, with a frame obtained in two steps, is the
composite of the pullbacks along `a` and along `j`. -/
theorem isSchemeAffinePullSingle_comp {U V W : Scheme.{u}} (j : U ⟶ V) (a : V ⟶ W) (n : ℤ)
    {M : W.Modules} {N : V.Modules} {N' : U.Modules} (e : (pullback a).obj M ≅ N)
    (e' : (pullback j).obj N ≅ N') :
    L[j].map (isSchemeAffinePullSingle a n e) ≫ isSchemeAffinePullSingle j n e' =
      (derivedPullbackComp j a).hom.app ((D[W, n]).obj M) ≫
        isSchemeAffinePullSingle (j ≫ a) n
          (((pullbackComp j a).app M).symm ≪≫ (pullback j).mapIso e ≪≫ e') := by
  rw [isSchemeAffinePullSingle_eq, isSchemeAffinePullSingle_eq, isSchemeAffinePullSingle_eq]
  have h1 := derivedPullbackComp_hom_app_counit j a ((K[W, n]).obj M)
  have h2 := (α[j]).naturality
    (((HomologicalComplex.singleMapHomologicalComplex (pullback a)
        (ComplexShape.up ℤ) n).app M).hom ≫ (K[V, n]).map e.hom)
  have h3 := congrArg (DerivedCategory.Q (C := U.Modules)).map
    (singleMap_comp (pullback a) (pullback j) (pullback (j ≫ a)) (pullbackComp j a) n e.hom e'.hom)
  refine (pull_chase (α[j]) _ _ _ _ h2 h1 ?_)
  refine Eq.trans ?_ (h3.trans ?_)
  · simp only [Functor.map_comp]; rfl
  · exact Functor.map_comp _ _ _

/-- The equation of the affine Koszul trace condition passes through a functor `Lj` when each of its
four maps is compared with the corresponding map after `Lj`. -/
theorem trace_chase {X X' P : Type*} [Category* X] [Category* X'] [Category* P]
    {La : P ⥤ X} {Lj : X ⥤ X'} {La' : P ⥤ X'} (c : La ⋙ Lj ≅ La')
    {S N V : X} {S' N' V' : X'} {Q T : P}
    {n : S ⟶ N} {m : La.obj Q ⟶ N} (hm₀ : IsIso m) {τ : Q ⟶ T} {p : La.obj T ⟶ V} {w : S ⟶ V}
    {n' : S' ⟶ N'} {m' : La'.obj Q ⟶ N'} {p' : La'.obj T ⟶ V'} {w' : S' ⟶ V'}
    {s : Lj.obj S ⟶ S'} {θ : Lj.obj N ⟶ N'} {v : Lj.obj V ⟶ V'} (hs : IsIso s) (hθ : IsIso θ)
    (h : n ≫ inv m ≫ La.map τ ≫ p = w)
    (h1 : Lj.map m ≫ θ = c.hom.app Q ≫ m') (h2 : Lj.map p ≫ v = c.hom.app T ≫ p')
    (h3 : Lj.map n ≫ θ = s ≫ n') (h4 : Lj.map w ≫ v = s ≫ w') :
    ∃ _ : IsIso m', n' ≫ inv m' ≫ La'.map τ ≫ p' = w' := by
  have e : m' = c.inv.app Q ≫ Lj.map m ≫ θ := by
    rw [h1, ← Category.assoc, Iso.inv_hom_id_app]; exact (Category.id_comp _).symm
  have hm : IsIso m' := by rw [e]; exact IsIso.comp_isIso
  refine ⟨hm, ?_⟩
  have h5 : θ ≫ inv m' = Lj.map (inv m) ≫ c.hom.app Q := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← h1, ← Category.assoc, ← Lj.map_comp,
      IsIso.inv_hom_id, Lj.map_id]
    exact (Category.id_comp _).symm
  have h6 : c.hom.app Q ≫ La'.map τ = Lj.map (La.map τ) ≫ c.hom.app T := (c.hom.naturality τ).symm
  rw [← cancel_epi s, ← h4, ← h, ← reassoc_of% h3, reassoc_of% h5, reassoc_of% h6, ← h2]
  simp only [Functor.map_comp, Category.assoc]

end HodgeAtoms
