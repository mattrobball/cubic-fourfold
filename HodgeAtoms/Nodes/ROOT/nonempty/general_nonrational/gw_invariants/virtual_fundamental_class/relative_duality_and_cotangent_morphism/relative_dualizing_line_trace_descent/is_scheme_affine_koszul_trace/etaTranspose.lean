module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.«def».SchemeModuleRightDerivedPushforward.api
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedAdjunction_public.derivedAdjunction
import TauCeti.Algebra.Homology.Adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api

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

/-- The counit of the derived adjunction on a derived direct image that is computed by the direct image
of a complex. -/
theorem derivedAdjunction_counit_unit {X Y : Scheme.{u}} (f : X ⟶ Y) (K : CochainComplex X.Modules ℤ) :
    L[f].map (β[f].app K) ≫ (Scheme.Modules.derivedAdjunction f).counit.app
        ((DerivedCategory.Q (C := X.Modules)).obj K) =
      α[f].app (((pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (DerivedCategory.Q (C := X.Modules)).map
          ((((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex
            (ComplexShape.up ℤ)).counit).app K) := by
  let _ := (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
  have : (R[f] ⋙ L[f]).IsRightDerivedFunctor
      (Functor.whiskerRight β[f] L[f] ≫ (Functor.associator _ _ _).hom)
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    Scheme.Modules.rightDerivedPushforward_comp_isRightDerivedFunctor f L[f]
  exact Adjunction.derivedε_fac_app
    (((Scheme.Modules.pullbackPushforwardAdjunction f).mapHomologicalComplex (ComplexShape.up ℤ)))
    (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) α[f] β[f] K

/-- The counit of an adjunction on a one-term complex. -/
theorem singleMap_counit {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive] (adj : F ⊣ G) (n : ℤ) {M : A} {N : B}
    (e : M ⟶ G.obj N) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((CochainComplex.singleFunctor A n).map e ≫
          ((HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) n).app N).inv) ≫
      ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit).app
        ((CochainComplex.singleFunctor B n).obj N) =
    ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) n).app M).hom ≫
      (CochainComplex.singleFunctor B n).map (F.map e ≫ adj.counit.app N) := by
  apply HomologicalComplex.to_single_hom_ext
  simp [CochainComplex.singleFunctor, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.single_map_f_self, Adjunction.mapHomologicalComplex_counit_app_f]

/-- Moving a map of the source through a natural transformation and a counit. -/
theorem counit_chase {K X Y : Type*} [Category* K] [Category* X] [Category* Y] {Q : K ⥤ X} {Lj : X ⥤ Y}
    {G : K ⥤ Y} (α : Q ⋙ Lj ⟶ G) {k₀ k k' : K} {B : X} {Z : Y} {e : k₀ ⟶ k} {s : k ⟶ k'}
    {b : Q.obj k' ⟶ B} {c : Lj.obj B ⟶ Z} {g : G.obj k' ⟶ Z} {z : G.obj k₀ ⟶ Z}
    (h1 : Lj.map b ≫ c = α.app k' ≫ g)
    (h2 : Lj.map (Q.map (e ≫ s)) ≫ α.app k' = α.app k₀ ≫ G.map (e ≫ s))
    (h3 : G.map (e ≫ s) ≫ g = z) :
    Lj.map (Q.map e ≫ Q.map s ≫ b) ≫ c = α.app k₀ ≫ z := by
  rw [← Category.assoc, ← Q.map_comp, Lj.map_comp, Category.assoc, h1, reassoc_of% h2, h3]

/-- The transpose of the comparison from a one-term complex to the derived direct image of a one-term
complex is the pullback of the one-term complex followed by the transposed frame. -/
theorem singleToPushforward_transpose {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℤ) {M : Y.Modules}
    {N : X.Modules} (e : M ⟶ (pushforward f).obj N) (ε : (pullback f).obj M ≅ N)
    (hε : ε.hom = (pullback f).map e ≫ (Scheme.Modules.pullbackPushforwardAdjunction f).counit.app N) :
    L[f].map ((D[Y, n]).map e ≫ (DerivedCategory.Q (C := Y.Modules)).map
        (((HomologicalComplex.singleMapHomologicalComplex (pushforward f)
          (ComplexShape.up ℤ) n).app N).inv) ≫ β[f].app ((K[X, n]).obj N)) ≫
      (Scheme.Modules.derivedAdjunction f).counit.app ((D[X, n]).obj N) =
    isSchemeAffinePullSingle f n ε := by
  rw [isSchemeAffinePullSingle_eq, hε]
  have h1 := derivedAdjunction_counit_unit f ((K[X, n]).obj N)
  have h2 := α[f].naturality ((K[Y, n]).map e ≫
    ((HomologicalComplex.singleMapHomologicalComplex (pushforward f) (ComplexShape.up ℤ) n).app N).inv)
  have h3 := congrArg (DerivedCategory.Q (C := X.Modules)).map
    (singleMap_counit (Scheme.Modules.pullbackPushforwardAdjunction f) n e)
  exact counit_chase α[f] h1 h2 ((Functor.map_comp _ _ _).symm.trans h3)

end HodgeAtoms
