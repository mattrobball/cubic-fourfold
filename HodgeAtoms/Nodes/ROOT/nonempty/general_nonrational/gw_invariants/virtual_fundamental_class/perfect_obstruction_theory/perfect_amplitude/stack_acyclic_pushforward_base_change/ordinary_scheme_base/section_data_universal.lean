module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.chart_pullback_scalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.pushout_sections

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

/-- Base change of sections from data on four charts, where the two charts of the base are affine
and the pullback of sections between the two upper charts has the universal property of extension
of scalars. -/
theorem bijective_app_of_upper_universal {X S Z P : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (z : StackInGroupoids.Hom Z S)
    (p : StackInGroupoids.Hom P X) (q : StackInGroupoids.Hom P Z)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hZ : IsDeligneMumford Z)
    (hP : IsDeligneMumford P)
    (M : SheafOfModules.{u + 1} (O(X)))
    (hfM : ((moduleDirectImage Φ(f, hS, hX)).obj M).IsQuasicoherent)
    (V' : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (hV' : IsAffineEtaleObject V') (hV : IsAffineEtaleObject V)
    (sf : (sectionPairPresheaf f V' hS hX).obj (op U))
    (sa : (sectionPairPresheaf z V' hS hZ).obj (op V))
    (tp : (sectionPairPresheaf p U hX hP).obj (op W))
    (sq : (sectionPairPresheaf q V hZ hP).obj (op W))
    {R A C D : Type u} [CommRing R] [CommRing A] [CommRing C] [CommRing D]
    (θS : R ≃+* globalFunctions V'.V.obj) (θA : A ≃+* globalFunctions V.V.obj)
    (θC : C →+* globalFunctions U.V.obj) (θD : D →+* globalFunctions W.V.obj)
    (a : R →+* A) (c : R →+* C) (b : A →+* D) (d : C →+* D)
    (hpush : IsPushout (CommRingCat.ofHom c) (CommRingCat.ofHom a) (CommRingCat.ofHom d)
      (CommRingCat.ofHom b))
    (h1 : ∀ r, globalFunctionsMap sa.1.hom (θS r) = θA (a r))
    (h2 : ∀ r, globalFunctionsMap sf.1.hom (θS r) = θC (c r))
    (h3 : ∀ r, globalFunctionsMap tp.1.hom (θC r) = θD (d r))
    (h4 : ∀ r, globalFunctionsMap sq.1.hom (θA r) = θD (b r))
    (huniv : ∀ (T : Type (u + 1)) [AddCommGroup T] [Module D T] (g : M.val.obj (op U) → T),
      (∀ x y, g (x + y) = g x + g y) →
      (∀ (r : C) n, g (chartRingSection X U (θC r) • n) = d r • g n) →
      ∃! g' : ((modulePullback _ _ Φ(p, hX, hP)).obj M).val.obj (op W) → T,
        (∀ x y, g' (x + y) = g' x + g' y) ∧
        (∀ (r : D) w, g' (chartRingSection P W (θD r) • w) = r • g' w) ∧
        ∀ n, g' (etaleSectionPullbackPub p hX hP M U W tp n) = g n)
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
  let ρ : ∀ (Y : StackInGroupoids.{u}) (T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
      globalFunctions T.V.obj →+* (O(Y)).obj.obj (op T) := fun Y T =>
    ((toSheafify (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor)).app (op T)).hom
  have hρ : ∀ (Y : StackInGroupoids.{u}) (T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (g : globalFunctions T.V.obj), ρ Y T g = chartRingSection Y T g := fun Y T g =>
    (chartRingSection_eq Y T g).symm
  refine bijective_of_pushout_sections a c b d hpush
    ((ρ _ V').comp θS.toRingHom) ((ρ _ V).comp θA.toRingHom)
    ((ρ _ U).comp θC) ((ρ _ W).comp θD)
    (σS := fun r => chartRingSection _ V' (θS r)) (σA := fun r => chartRingSection _ V (θA r))
    (σC := fun r => chartRingSection _ U (θC r)) (σD := fun r => chartRingSection _ W (θD r))
    (fun r => hρ _ V' (θS r)) (fun r => hρ _ V (θA r))
    (fun r => hρ _ U (θC r)) (fun r => hρ _ W (θD r))
    (etaleSectionPullbackPub z hS hZ ((moduleDirectImage Φ(f, hS, hX)).obj M) V' V sa)
    (etaleSectionPullbackPub p hX hP M U W tp)
    (fun hs hs' => chartPullback_extensionOfScalars z hS hZ
      ((moduleDirectImage Φ(f, hS, hX)).obj M) hfM V' hV' V hV sa θS θA a h1 hs hs')
    ?_ evf ?_ evq ?_ (m.val.app (op V)).hom hmain
  · intro _ _ hs hs'
    refine ⟨etaleSectionPullbackPub_add p hX hP M U W tp, fun r n => ?_, fun T _ _ g gadd gs => ?_⟩
    · rw [hs, etaleSectionPullbackPub_smul, h3, hs']
    · obtain ⟨g', ⟨g'add, g's, g'g⟩, g'uniq⟩ := huniv T g gadd (fun r n => by rw [← hs, gs])
      refine ⟨g', ⟨g'add, fun r w => ?_, g'g⟩, fun g'' h'' =>
        g'uniq g'' ⟨h''.1, fun r w => ?_, h''.2.2⟩⟩
      · rw [hs', g's]
      · rw [← hs', h''.2.1]
  · intro r n
    rw [hevf, hevf, etaleSectionPullbackPub_smul, h2]
    exact map_smul (((modulePullbackDirectImageAdjunction _ _ Φ(f, hS, hX)).counit.app
      M).val.app (op U)).hom _ _
  · intro r n
    rw [hevq, hevq, etaleSectionPullbackPub_smul, h4]
    exact map_smul (((modulePullbackDirectImageAdjunction _ _ Φ(q, hZ, hP)).counit.app
      ((modulePullback _ _ Φ(p, hX, hP)).obj M)).val.app (op W)).hom _ _

end HodgeAtoms.Stack
