module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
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

/-- Moving a map of the source through a natural transformation of functors to a common target. -/
theorem natural_comp_chase {K K' X X' : Type*} [Category* K] [Category* K'] [Category* X] [Category* X']
    {Q : K ⥤ X} {Lj : X ⥤ X'} {G : K ⥤ K'} {Q' : K' ⥤ X'} (α : Q ⋙ Lj ⟶ G ⋙ Q') {k k' : K}
    (z : k ⟶ k') {n : K'} (w : G.obj k' ⟶ n) :
    Lj.map (Q.map z) ≫ α.app k' ≫ Q'.map w = α.app k ≫ Q'.map (G.map z ≫ w) := by
  have h := α.naturality z
  dsimp at h
  rw [reassoc_of% h, Functor.map_comp]

/-- The derived pullback of a map to a one-term complex, followed by the pullback of that complex. -/
theorem isSchemeAffinePullSingle_Q_map {V W : Scheme.{u}} (j : V ⟶ W) (n : ℤ) {M : W.Modules}
    {N : V.Modules} (e : (pullback j).obj M ≅ N) {Y : CochainComplex W.Modules ℤ}
    (z : Y ⟶ (K[W, n]).obj M) :
    L[j].map (DerivedCategory.Q.map z) ≫ isSchemeAffinePullSingle j n e =
      α[j].app Y ≫ DerivedCategory.Q.map
        (((pullback j).mapHomologicalComplex (ComplexShape.up ℤ)).map z ≫
          (HomologicalComplex.singleMapHomologicalComplex (pullback j)
            (ComplexShape.up ℤ) n).hom.app M ≫ (K[V, n]).map e.hom) := by
  rw [isSchemeAffinePullSingle_eq]
  exact natural_comp_chase α[j] z _

/-- Cancelling an isomorphism in the comparison of two maps given by maps of complexes. -/
theorem model_chase {X X' : Type*} [Category* X] [Category* X'] (Lj : X ⥤ X') {k b t : X}
    {b' t' m m' : X'} {x : k ⟶ b} {q : k ⟶ t} {σ : b ⟶ t} (hx : x ≫ σ = q) [IsIso x]
    {pb : Lj.obj b ⟶ b'} {pt : Lj.obj t ⟶ t'} {a : Lj.obj k ⟶ m} {κ : m ⟶ m'} {x' : m' ⟶ b'}
    {q' : m' ⟶ t'} {σ' : b' ⟶ t'} (hx' : x' ≫ σ' = q') (h1 : Lj.map x ≫ pb = a ≫ κ ≫ x')
    (h2 : Lj.map q ≫ pt = a ≫ κ ≫ q') : Lj.map σ ≫ pt = pb ≫ σ' := by
  rw [← cancel_epi (Lj.map x), ← Category.assoc, ← Lj.map_comp, hx, h2, reassoc_of% h1, hx']

end HodgeAtoms
