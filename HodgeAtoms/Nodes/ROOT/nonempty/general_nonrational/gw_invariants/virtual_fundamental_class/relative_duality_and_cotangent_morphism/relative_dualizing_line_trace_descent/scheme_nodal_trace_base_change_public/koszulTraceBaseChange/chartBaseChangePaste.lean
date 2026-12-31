module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.pullbackSquareTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.koszulTraceBaseChange.baseChangePaste

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange derivedPullbackSquareIso pullback)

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
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- The affine Koszul base-change map on a base-changed chart agrees with pasting the ambient
derived pushforward base-change map with the affine chart base-change map around the cube. -/
theorem isSchemeAffineBaseChangeMap_baseChange
    {C P C' P' : Scheme.{u}} (i : C ⟶ P) (i' : C' ⟶ P') (h : P' ⟶ P) (g' : C' ⟶ C)
    (sqi : IsPullback g' i' i h) {c : ℕ}
    {A A' : Type u} [CommRing A] [CommRing A'] (χ : A →+* A') (r : Fin c → A)
    (hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))).comap χ)
    (a : Spec (CommRingCat.of A) ⟶ P) (a' : Spec (CommRingCat.of A') ⟶ P')
    (sqa : IsPullback a' (Spec.map (CommRingCat.ofHom χ)) h a)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (k' : Spec (CommRingCat.of (A' ⧸ Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))) ⟶
      C')
    (sq' : IsPullback k' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r))))))) i' a')
    (sq0 : IsPullback
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))) χ hI)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))))))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
      (Spec.map (CommRingCat.ofHom χ)))
    (ek : k' ≫ g' = Spec.map (CommRingCat.ofHom (Ideal.quotientMap
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))) χ hI)) ≫ k)
    (L : C.Modules) (L' : C'.Modules) (lam : (pullback g').obj L ≅ L')
    (ℓ : (pullback k).obj L ≅ tilde (R := CommRingCat.of
        (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))
      (ModuleCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))
        (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) :
    (derivedPullbackSquareIso a a' h (Spec.map (CommRingCat.ofHom χ))
        ⟨sqa.w.symm⟩).hom.app (R[i].obj ((D[C, -1]).obj L)) ≫
      L[Spec.map (CommRingCat.ofHom χ)].map (isSchemeAffineBaseChangeMap i L r a k sq ℓ) ≫
      isSchemeAffineBaseChangeMap _ _ (χ ∘ r) _ _ sq0 (affineUnitFrame _) =
    L[a'].map ((derivedPushforwardBaseChange i i' h g' ⟨sqi.w⟩).app ((D[C, -1]).obj L) ≫
        R[i'].map (isSchemeAffinePullSingle g' (-1) lam)) ≫
      isSchemeAffineBaseChangeMap i' L' (χ ∘ r) a' k' sq'
        (pullbackSquareTransport ek lam ≪≫ lineFrameRestrict _ k ℓ) := by
  have hFrame :
      ((Scheme.Modules.pullbackComp k' g').app L).symm ≪≫ (pullback k').mapIso lam ≪≫
          (pullbackSquareTransport ek lam ≪≫ lineFrameRestrict _ k ℓ) =
        (Scheme.Modules.pullbackCongr ek).app L ≪≫
          ((Scheme.Modules.pullbackComp _ k).app L).symm ≪≫
            (pullback _).mapIso ℓ ≪≫ affineUnitFrame _ := by
    ext1
    simp only [pullbackSquareTransport_eq, lineFrameRestrict_eq, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id, (pullback k').map_id, Category.id_comp,
      Iso.inv_hom_id_assoc]
  have hCube := derivedDirectImage_cube_paste_single i i' h g' a a'
    (Spec.map (CommRingCat.ofHom χ))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))))))
    (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (χ ∘ r)))) χ hI))) k k'
    sqi.w sqa.w sq.w sq'.w sq0.w ek (-1) lam ℓ (affineUnitFrame _)
    (pullbackSquareTransport ek lam ≪≫ lineFrameRestrict _ k ℓ) hFrame
  refine Eq.trans ?_ (hCube.trans ?_)
  · refine congrArg (_ ≫ ·) (congrArg₂
      (fun x y => L[Spec.map (CommRingCat.ofHom χ)].map x ≫ y) ?_ ?_)
    · refine (isSchemeAffineBaseChangeMap_eq i L r a k sq ℓ).trans ?_
      exact eq_of_heq (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)
    · refine (isSchemeAffineBaseChangeMap_eq _ _ (χ ∘ r) _ _ sq0 (affineUnitFrame _)).trans ?_
      exact eq_of_heq (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)
  · refine congrArg (L[a'].map _ ≫ ·) ?_
    refine Eq.trans ?_ (isSchemeAffineBaseChangeMap_eq i' L' (χ ∘ r) a' k' sq' _).symm
    exact eq_of_heq (appComp_heq rfl rfl rfl rfl HEq.rfl HEq.rfl)

end HodgeAtoms
