module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pullSingleComp
import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange.paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange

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

/-- Two consecutive base changes of a derived direct image, each followed by a map from the pulled
back object, are the base change along the composite. -/
theorem derivedBaseChangeMap_comp {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S}
    {g' : C' ⟶ C} {f' : C' ⟶ S'} {h : S'' ⟶ S'} {h' : C'' ⟶ C'} {f'' : C'' ⟶ S''}
    (w : g' ≫ f = f' ≫ g) (w' : h' ≫ f' = f'' ≫ h) (w'' : (h' ≫ g') ≫ f = f'' ≫ h ≫ g)
    {ω : DerivedCategory C.Modules} {ω' : DerivedCategory C'.Modules}
    {ω'' : DerivedCategory C''.Modules} (d : L[g'].obj ω ⟶ ω') (d' : L[h'].obj ω' ⟶ ω'')
    (d'' : L[h' ≫ g'].obj ω ⟶ ω'')
    (hd : L[h'].map d ≫ d' = (Scheme.Modules.derivedPullbackComp h' g').hom.app ω ≫ d'') :
    L[h].map ((derivedPushforwardBaseChange f f' g g' ⟨w⟩).app ω ≫ R[f'].map d) ≫
        (derivedPushforwardBaseChange f' f'' h h' ⟨w'⟩).app ω' ≫ R[f''].map d' =
      (Scheme.Modules.derivedPullbackComp h g).hom.app (R[f].obj ω) ≫
        (derivedPushforwardBaseChange f f'' (h ≫ g) (h' ≫ g') ⟨w''⟩).app ω ≫ R[f''].map d'' := by
  have h₁ : L[h].map ((derivedPushforwardBaseChange f f' g g' ⟨w⟩).app ω) ≫
      (derivedPushforwardBaseChange f' f'' h h' ⟨w'⟩).app (L[g'].obj ω) ≫
        R[f''].map ((Scheme.Modules.derivedPullbackComp h' g').hom.app ω) =
      (Scheme.Modules.derivedPullbackComp h g).hom.app (R[f].obj ω) ≫
        (derivedPushforwardBaseChange f f'' (h ≫ g) (h' ≫ g') ⟨w''⟩).app ω :=
    (Iso.inv_comp_eq ((Scheme.Modules.derivedPullbackComp h g).app (R[f].obj ω))).mp
      (Scheme.Modules.derivedPushforwardBaseChange_paste f f' f'' g g' h h' w w' w'' ω
        (ih := (Scheme.Modules.hasAbsoluteLeftDerivedPullback h).choose)
        (ig' := (Scheme.Modules.hasAbsoluteLeftDerivedPullback g').choose))
  exact baseChange_chase _ _ _ _ _ _ _ _ _ _ _ _ h₁ hd

/-- The base-change map of the affine Koszul trace condition over a smaller affine open is obtained
from the one over the larger open and the one of the two affine opens. -/
theorem isSchemeAffineBaseChangeMap_restrict {C P : Scheme.{u}} (i : C ⟶ P) (L : C.Modules)
    {A A' : Type u} [CommRing A] [CommRing A'] {c : ℕ} (φ : A →+* A')
    (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
    (a : Spec (CommRingCat.of A) ⟶ P)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (sq' : IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))))))) i
      (Spec.map (CommRingCat.ofHom φ) ≫ a))
    (sq0 : IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
      (Spec.map (CommRingCat.ofHom φ)))
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) :
    L[Spec.map (CommRingCat.ofHom φ)].map (isSchemeAffineBaseChangeMap i L r a k sq ℓ) ≫
        isSchemeAffineBaseChangeMap _ _ (φ ∘ r) _ _ sq0 (affineUnitFrame _) =
      (Scheme.Modules.derivedPullbackComp (Spec.map (CommRingCat.ofHom φ)) a).hom.app _ ≫
        isSchemeAffineBaseChangeMap i L (φ ∘ r) _ _ sq'
          (((Scheme.Modules.pullbackComp _ k).app L).symm ≪≫ (pullback _).mapIso ℓ ≪≫
            affineUnitFrame _) := by
  have h := derivedBaseChangeMap_comp sq.w sq0.w sq'.w _ _ _
    (isSchemeAffinePullSingle_comp (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI))) k (-1) ℓ
      (affineUnitFrame _))
  refine Eq.trans ?_ (h.trans ?_)
  · refine congrArg₂ (fun x y => L[Spec.map (CommRingCat.ofHom φ)].map x ≫ y) ?_ ?_
    · refine (isSchemeAffineBaseChangeMap_eq i L r a k sq ℓ).trans ?_
      exact eq_of_heq (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)
    · refine (isSchemeAffineBaseChangeMap_eq _ _ (φ ∘ r) _ _ sq0 (affineUnitFrame _)).trans ?_
      exact eq_of_heq (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)
  · refine congrArg (fun y =>
      (Scheme.Modules.derivedPullbackComp (Spec.map (CommRingCat.ofHom φ)) a).hom.app _ ≫ y) ?_
    refine Eq.trans ?_ (isSchemeAffineBaseChangeMap_eq i L (φ ∘ r) _ _ sq' _).symm
    exact eq_of_heq (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)

end HodgeAtoms
