module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.chart_pullback_scalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.pushout_sections

/-!
# Flat base change of sections from data on four affine charts
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

local notation "Φ(" h ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism h hX hY

/-- The evaluation of a direct image on a section of the chart is compatible with multiplication by
functions. -/
private theorem evaluation_smul {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hS : IsDeligneMumford S) (hX : IsDeligneMumford X) (M : SheafOfModules.{u + 1} (O(X)))
    (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U)) (g : globalFunctions V.V.obj)
    (y : ((moduleDirectImage Φ(f, hS, hX)).obj M).val.obj (op V)) :
    ((modulePullbackDirectImageAdjunction _ _ Φ(f, hS, hX)).counit.app M).val.app (op U)
        (etaleSectionPullbackPub f hS hX ((moduleDirectImage Φ(f, hS, hX)).obj M) V U s
          (chartRingSection _ V g • y)) =
      chartRingSection _ U (globalFunctionsMap s.1.hom g) •
        ((modulePullbackDirectImageAdjunction _ _ Φ(f, hS, hX)).counit.app M).val.app (op U)
          (etaleSectionPullbackPub f hS hX ((moduleDirectImage Φ(f, hS, hX)).obj M) V U s y) := by
  rw [etaleSectionPullbackPub_smul]
  exact map_smul (((modulePullbackDirectImageAdjunction _ _ Φ(f, hS, hX)).counit.app
    M).val.app (op U)).hom _ _

/-- The map from the functions of a chart to the sections of the structure sheaf. -/
private noncomputable abbrev chartRingHom (Y : StackInGroupoids.{u})
    (T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    globalFunctions T.V.obj →+* (O(Y)).obj.obj (op T) :=
  ((toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor)).app (op T)).hom

/-- Flat base change of sections, from a description of the four charts of a square: rings of
functions forming a pushout, the sections over the upper charts as direct images, and the value of
the base change map on pulled back sections. -/
theorem bijective_app_of_sectionData {X S Z P : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (z : StackInGroupoids.Hom Z S)
    (p : StackInGroupoids.Hom P X) (q : StackInGroupoids.Hom P Z)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hZ : IsDeligneMumford Z)
    (hP : IsDeligneMumford P)
    (M : SheafOfModules.{u + 1} (O(X))) (hM : M.IsQuasicoherent)
    (hfM : ((moduleDirectImage Φ(f, hS, hX)).obj M).IsQuasicoherent)
    (V' : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (hV' : IsAffineEtaleObject V') (hV : IsAffineEtaleObject V)
    (hU : IsAffineEtaleObject U) (hW : IsAffineEtaleObject W)
    (sf : (sectionPairPresheaf f V' hS hX).obj (op U))
    (sa : (sectionPairPresheaf z V' hS hZ).obj (op V))
    (tp : (sectionPairPresheaf p U hX hP).obj (op W))
    (sq : (sectionPairPresheaf q V hZ hP).obj (op W))
    {R A C D : Type u} [CommRing R] [CommRing A] [CommRing C] [CommRing D]
    (θS : R ≃+* globalFunctions V'.V.obj) (θA : A ≃+* globalFunctions V.V.obj)
    (θC : C ≃+* globalFunctions U.V.obj) (θD : D ≃+* globalFunctions W.V.obj)
    (a : R →+* A) (c : R →+* C) (b : A →+* D) (d : C →+* D)
    (hpush : IsPushout (CommRingCat.ofHom c) (CommRingCat.ofHom a) (CommRingCat.ofHom d)
      (CommRingCat.ofHom b))
    (h1 : ∀ r, globalFunctionsMap sa.1.hom (θS r) = θA (a r))
    (h2 : ∀ r, globalFunctionsMap sf.1.hom (θS r) = θC (c r))
    (h3 : ∀ r, globalFunctionsMap tp.1.hom (θC r) = θD (d r))
    (h4 : ∀ r, globalFunctionsMap sq.1.hom (θA r) = θD (b r))
    (evf : ((moduleDirectImage Φ(f, hS, hX)).obj M).val.obj (op V') ≃+ M.val.obj (op U))
    (hevf : ∀ y, evf y = ((modulePullbackDirectImageAdjunction _ _ Φ(f, hS, hX)).counit.app
      M).val.app (op U) (etaleSectionPullbackPub f hS hX
        ((moduleDirectImage Φ(f, hS, hX)).obj M) V' U sf y))
    (evq : ((moduleDirectImage Φ(q, hZ, hP)).obj
        ((modulePullback _ _ Φ(p, hX, hP)).obj M)).val.obj (op V) ≃+
      ((modulePullback _ _ Φ(p, hX, hP)).obj M).val.obj (op W))
    (hevq : ∀ y, evq y = ((modulePullbackDirectImageAdjunction _ _ Φ(q, hZ, hP)).counit.app
      ((modulePullback _ _ Φ(p, hX, hP)).obj M)).val.app (op W) (etaleSectionPullbackPub q hZ hP
        ((moduleDirectImage Φ(q, hZ, hP)).obj ((modulePullback _ _ Φ(p, hX, hP)).obj M))
        V W sq y))
    (m : (modulePullback _ _ Φ(z, hS, hZ)).obj ((moduleDirectImage Φ(f, hS, hX)).obj M) ⟶
      (moduleDirectImage Φ(q, hZ, hP)).obj ((modulePullback _ _ Φ(p, hX, hP)).obj M))
    (hmain : ∀ y, evq (m.val.app (op V) (etaleSectionPullbackPub z hS hZ
        ((moduleDirectImage Φ(f, hS, hX)).obj M) V' V sa y)) =
      etaleSectionPullbackPub p hX hP M U W tp (evf y)) :
    Function.Bijective (m.val.app (op V)) := by
  refine bijective_of_pushout_sections a c b d hpush
    ((chartRingHom _ V').comp θS.toRingHom) ((chartRingHom _ V).comp θA.toRingHom)
    ((chartRingHom _ U).comp θC.toRingHom) ((chartRingHom _ W).comp θD.toRingHom)
    (σS := fun r => chartRingSection _ V' (θS r)) (σA := fun r => chartRingSection _ V (θA r))
    (σC := fun r => chartRingSection _ U (θC r)) (σD := fun r => chartRingSection _ W (θD r))
    (fun r => (chartRingSection_eq _ V' (θS r)).symm)
    (fun r => (chartRingSection_eq _ V (θA r)).symm)
    (fun r => (chartRingSection_eq _ U (θC r)).symm)
    (fun r => (chartRingSection_eq _ W (θD r)).symm)
    (etaleSectionPullbackPub z hS hZ ((moduleDirectImage Φ(f, hS, hX)).obj M) V' V sa)
    (etaleSectionPullbackPub p hX hP M U W tp)
    (fun hs hs' => chartPullback_extensionOfScalars z hS hZ
      ((moduleDirectImage Φ(f, hS, hX)).obj M) hfM V' hV' V hV sa θS θA a h1 hs hs')
    (fun hs hs' => chartPullback_extensionOfScalars p hX hP M hM U hU W hW tp θC θD d h3 hs hs')
    evf ?_ evq ?_ (m.val.app (op V)).hom hmain
  · intro r n
    rw [hevf, hevf, evaluation_smul, h2]
  · intro r n
    rw [hevq, hevq, evaluation_smul, h4]

end HodgeAtoms.Stack
