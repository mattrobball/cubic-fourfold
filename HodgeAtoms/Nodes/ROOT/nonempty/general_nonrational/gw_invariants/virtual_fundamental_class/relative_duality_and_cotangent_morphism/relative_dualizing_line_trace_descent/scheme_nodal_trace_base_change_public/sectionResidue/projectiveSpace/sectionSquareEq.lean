module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedMapClassPullback.sheafUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.pasteFrame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity.api
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnitBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.sectionChase

public section

open CategoryTheory AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- On the structure sheaf in degree zero, `directImageBaseChange` agrees with the derived
pushforward base-change map followed by `R[i']` of `derivedPullbackStructureSheafIso`. -/
theorem directImageBaseChange_unit_eq {C P Y X : Scheme.{u}}
    (i : C ⟶ P) (i' : Y ⟶ X) (a : X ⟶ P) (k : Y ⟶ C) (h : CommSq k i' i a) :
    directImageBaseChange i i' a k h 0 (Scheme.Modules.pullbackObjUnitIso k) =
      (Scheme.Modules.derivedPushforwardBaseChange i i' a k h).app
        ((D[C, 0]).obj (𝟙_ C.Modules)) ≫
        R[i'].map (derivedPullbackStructureSheafIso k).hom := by
  have hcongr {Z : DerivedCategory X.Modules}
      {A B : DerivedCategory Y.Modules} (f : Z ⟶ R[i'].obj A)
      {g₁ g₂ : A ⟶ B} (hg : g₁ = g₂) :
      f ≫ R[i'].map g₁ = f ≫ R[i'].map g₂ := by
    subst hg; rfl
  exact (directImageBaseChange_eq i i' a k h 0 (Scheme.Modules.pullbackObjUnitIso k)).trans
    (hcongr
      ((Scheme.Modules.derivedPushforwardBaseChange i i' a k h).app
        ((D[C, 0]).obj (𝟙_ C.Modules)))
      (isSchemeAffinePullSingle_unit k))

/-- Composing `directImageBaseChange` on the structure sheaf with a morphism `ρ'` agrees with the
standard derived pushforward base-change map on `derivedStructureSheaf C` followed by
`derivedPullbackStructureSheafIso k` and `ρ'`. -/
theorem directImageBaseChange_unit_comp_eq {C P Y X : Scheme.{u}}
    (i : C ⟶ P) (i' : Y ⟶ X) (a : X ⟶ P) (k : Y ⟶ C) (h : CommSq k i' i a)
    {T' : DerivedCategory X.Modules}
    (ρ' : R[i'].obj (derivedStructureSheaf Y) ⟶ T') :
    directImageBaseChange i i' a k h 0 (Scheme.Modules.pullbackObjUnitIso k) ≫ ρ' =
      ((Scheme.Modules.derivedPushforwardBaseChange i i' a k h).app (derivedStructureSheaf C) ≫
        R[i'].map (derivedPullbackStructureSheafIso k).hom) ≫ ρ' := by
  have h1 := congrArg (· ≫ ρ') (directImageBaseChange_unit_eq i i' a k h)
  have hX : (D[C, 0]).obj (𝟙_ C.Modules) = derivedStructureSheaf C :=
    congrArg (D[C, 0]).obj (TauCeti.SheafOfModules.tensorUnit_eq C.sheaf)
  have h2 :
      ((Scheme.Modules.derivedPushforwardBaseChange i i' a k h).app
          ((D[C, 0]).obj (𝟙_ C.Modules)) ≫
        R[i'].map (derivedPullbackStructureSheafIso k).hom) ≫ ρ' =
      ((Scheme.Modules.derivedPushforwardBaseChange i i' a k h).app (derivedStructureSheaf C) ≫
        R[i'].map (derivedPullbackStructureSheafIso k).hom) ≫ ρ' :=
    eq_of_heq <| natTrans_app_comp_right_heq_of_obj_eq
      (Scheme.Modules.derivedPushforwardBaseChange i i' a k h)
      hX
      (R[i'].map (derivedPullbackStructureSheafIso k).hom)
      (R[i'].map (derivedPullbackStructureSheafIso k).hom)
      HEq.rfl
      ρ'
  exact h1.trans h2

/-- Compatibility of derived section pushforwards along a Cartesian square of schemes, given a
section compatibility `h1'` in standard structure-sheaf form. -/
theorem projectiveResidue_sectionSquareEq {S S' P P' : Scheme.{u}}
    (p : P ⟶ S) (p' : P' ⟶ S') (v : S' ⟶ S) (h : P' ⟶ P)
    (sqP : CommSq h p' p v)
    (σ : S ⟶ P) (hσ : σ ≫ p = 𝟙 S)
    (σ' : S' ⟶ P') (hσ' : σ' ≫ p' = 𝟙 S')
    (sqσ : CommSq v σ' σ h)
    {T : DerivedCategory P.Modules} {T' : DerivedCategory P'.Modules}
    (ρ : R[σ].obj (derivedStructureSheaf S) ⟶ T)
    (ρ' : R[σ'].obj (derivedStructureSheaf S') ⟶ T')
    (θ : L[h].obj T ⟶ T')
    (h1' : ((Scheme.Modules.derivedPushforwardBaseChange σ σ' h v sqσ).app
        (derivedStructureSheaf S) ≫
      R[σ'].map (derivedPullbackStructureSheafIso v).hom) ≫ ρ' =
      L[h].map ρ ≫ θ) :
    L[v].map (structureSheafIdentityUnit S ≫
        (derivedPushforwardCompIso (𝟙 S) σ p hσ).hom.app (derivedStructureSheaf S) ≫
        R[p].map ρ) ≫
      (Scheme.Modules.derivedPushforwardBaseChange p p' v h sqP).app T ≫
      R[p'].map θ =
    (derivedPullbackStructureSheafIso v).hom ≫ structureSheafIdentityUnit S' ≫
      (derivedPushforwardCompIso (𝟙 S') σ' p' hσ').hom.app (derivedStructureSheaf S') ≫
      R[p'].map ρ' := by
  have hnat :
      L[v].map (R[p].map ρ) ≫
        (Scheme.Modules.derivedPushforwardBaseChange p p' v h sqP).app T =
      (Scheme.Modules.derivedPushforwardBaseChange p p' v h sqP).app
        (R[σ].obj (derivedStructureSheaf S)) ≫ R[p'].map (L[h].map ρ) :=
    (Scheme.Modules.derivedPushforwardBaseChange p p' v h sqP).naturality ρ
  have hwf : CommSq v (𝟙 S') (𝟙 S) v := ⟨by rw [Category.comp_id, Category.id_comp]⟩
  have hpaste :
      ((Scheme.Modules.derivedPushforwardBaseChange (𝟙 S) (𝟙 S') v v hwf).app
          (derivedStructureSheaf S) ≫
        R[𝟙 S'].map (derivedPullbackStructureSheafIso v).hom) ≫
        (derivedPushforwardCompIso (𝟙 S') σ' p' hσ').hom.app (derivedStructureSheaf S') =
      L[v].map ((derivedPushforwardCompIso (𝟙 S) σ p hσ).hom.app (derivedStructureSheaf S)) ≫
        (Scheme.Modules.derivedPushforwardBaseChange p p' v h sqP).app
          (R[σ].obj (derivedStructureSheaf S)) ≫
        R[p'].map
          ((Scheme.Modules.derivedPushforwardBaseChange σ σ' h v sqσ).app
              (derivedStructureSheaf S) ≫
            R[σ'].map (derivedPullbackStructureSheafIso v).hom) :=
    derivedPushforwardBaseChange_comp_map (𝟙 S) σ p hσ (𝟙 S') σ' p' hσ' v h v
      hwf sqσ sqP (derivedStructureSheaf S) (derivedPullbackStructureSheafIso v).hom
  have hunit :
      L[v].map (structureSheafIdentityUnit S) ≫
        ((Scheme.Modules.derivedPushforwardBaseChange (𝟙 S) (𝟙 S') v v hwf).app
            (derivedStructureSheaf S) ≫
          R[𝟙 S'].map (derivedPullbackStructureSheafIso v).hom) =
      (derivedPullbackStructureSheafIso v).hom ≫ structureSheafIdentityUnit S' := by
    have hs := structureSheafIdentityUnit_eq_derivedStructureSheafUnit S
    have hs' := structureSheafIdentityUnit_eq_derivedStructureSheafUnit S'
    exact (congrArg (fun f => L[v].map f ≫
        ((Scheme.Modules.derivedPushforwardBaseChange (𝟙 S) (𝟙 S') v v hwf).app
            (derivedStructureSheaf S) ≫
          R[𝟙 S'].map (derivedPullbackStructureSheafIso v).hom)) hs).trans <|
      (Scheme.Modules.derivedStructureSheafUnit_baseChange (𝟙 S) (𝟙 S') v v hwf).trans <|
        congrArg ((derivedPullbackStructureSheafIso v).hom ≫ ·) hs'.symm
  exact projectiveResidue_sectionChase L[v] R[p] R[p'] L[h]
    (structureSheafIdentityUnit S)
    ((derivedPushforwardCompIso (𝟙 S) σ p hσ).hom.app (derivedStructureSheaf S))
    ρ
    (structureSheafIdentityUnit S')
    ((derivedPushforwardCompIso (𝟙 S') σ' p' hσ').hom.app (derivedStructureSheaf S'))
    ρ'
    (derivedPullbackStructureSheafIso v).hom
    ((Scheme.Modules.derivedPushforwardBaseChange (𝟙 S) (𝟙 S') v v hwf).app
        (derivedStructureSheaf S) ≫
      R[𝟙 S'].map (derivedPullbackStructureSheafIso v).hom)
    ((Scheme.Modules.derivedPushforwardBaseChange p p' v h sqP).app
      (R[σ].obj (derivedStructureSheaf S)))
    ((Scheme.Modules.derivedPushforwardBaseChange p p' v h sqP).app T)
    ((Scheme.Modules.derivedPushforwardBaseChange σ σ' h v sqσ).app (derivedStructureSheaf S) ≫
      R[σ'].map (derivedPullbackStructureSheafIso v).hom)
    θ
    h1' hnat hpaste hunit

end HodgeAtoms
