module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.exact_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.cochain
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.exact_pullback
public section
open CategoryTheory CategoryTheory.Sheaf Limits DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w
set_option backward.isDefEq.respectTransparency true
variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K₁ : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K₁ CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

attribute [local irreducible] modulePullback ringedToposTotalLeftPullback
set_option quotPrecheck false
local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "T[" F "," n "]" => Functor.mapDerivedCategoryCompHomologyFunctorIso F n
local notation "m[" a "]" => NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)
local notation "C[" F "]" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- The derived square evaluated on complexes agrees with the ordinary
square on the terms through the pullback comparisons. -/
theorem markedRingedCochainSquare (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI : (modulePullback.{w} R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : (modulePullback.{w} R' S' f').Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose
    letI : (modulePullback.{w} R R' h).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose
    letI : (modulePullback.{w} S S' g).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose
    letI : ((modulePullback.{w} R S' (f.comp g))).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S' (f.comp g)).choose
    letI : ((modulePullback.{w} R S' (h.comp f'))).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S' (h.comp f')).choose
    (ringedToposDerivedPullbackSquareIso f f' h g e).hom.app (Q.obj X) ≫
      (ringedToposTotalLeftPullback.{w} S S' g).map ((ringedToposPullbackCochainComparison.{w} R S f).app X) ≫ (ringedToposPullbackCochainComparison.{w} S S' g).app ((C[(modulePullback.{w} R S f)]).obj X) =
    ((ringedToposTotalLeftPullback.{w} R' S' f').map ((ringedToposPullbackCochainComparison.{w} R R' h).app X) ≫ (ringedToposPullbackCochainComparison.{w} R' S' f').app ((C[(modulePullback.{w} R R' h)]).obj X)) ≫
      Q.map ((mapCochainSquare ((modulePullbackCompIso h f').inv ≫
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).inv ≫
      (modulePullbackCompIso f g).hom)).app X) := by
  let : (modulePullback.{w} R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  let : (modulePullback.{w} R' S' f').Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose
  let : (modulePullback.{w} R R' h).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose
  let : (modulePullback.{w} S S' g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose
  let : ((modulePullback.{w} R S' (f.comp g))).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (f.comp g)).choose
  let : ((modulePullback.{w} R S' (h.comp f'))).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (h.comp f')).choose
  rw [mapCochainSquare_app_comp₃, Functor.map_comp, Functor.map_comp]
  exact ringedToposDerivedPullbackSquareIso_cochain f f' h g e X

/-- A square of ringed topoi with exact module models induces a square on
the derived exact models and realizes the prescribed comparison on homology. -/
theorem markedExactRingedSquare
    (F : (SheafOfModules.{w} (ringCatSheaf R)) ⥤ (SheafOfModules.{w} (ringCatSheaf R')))
    (K : (SheafOfModules.{w} (ringCatSheaf R')) ⥤ (SheafOfModules.{w} (ringCatSheaf S')))
    (G : (SheafOfModules.{w} (ringCatSheaf R)) ⥤ (SheafOfModules.{w} (ringCatSheaf S)))
    (L : (SheafOfModules.{w} (ringCatSheaf S)) ⥤ (SheafOfModules.{w} (ringCatSheaf S')))
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (α : (modulePullback.{w} R R' h) ≅ F) (β : (modulePullback.{w} R' S' f') ≅ K)
    (γ : (modulePullback.{w} R S f) ≅ G) (δ : (modulePullback.{w} S S' g) ≅ L)
    (a : (ringedToposTotalLeftPullback.{w} R R' h) ≅ D[F])
    (b : (ringedToposTotalLeftPullback.{w} R' S' f') ≅ D[K])
    (d : (ringedToposTotalLeftPullback.{w} R S f) ≅ D[G])
    (u : (ringedToposTotalLeftPullback.{w} S S' g) ≅ D[L])
    :
    letI : (modulePullback.{w} R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : (modulePullback.{w} R' S' f').Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose
    letI : (modulePullback.{w} R R' h).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose
    letI : (modulePullback.{w} S S' g).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose
    ∀ (_ha : ∀ X, a.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{w} R R' h).app X ≫ Q.map ((m[α.hom]).app X) ≫
      F.mapDerivedCategoryFactors.inv.app X)
    (_hb : ∀ X, b.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{w} R' S' f').app X ≫ Q.map ((m[β.hom]).app X) ≫
      K.mapDerivedCategoryFactors.inv.app X)
    (_hd : ∀ X, d.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{w} R S f).app X ≫ Q.map ((m[γ.hom]).app X) ≫
      G.mapDerivedCategoryFactors.inv.app X)
    (_hu : ∀ X, u.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison.{w} S S' g).app X ≫ Q.map ((m[δ.hom]).app X) ≫
      L.mapDerivedCategoryFactors.inv.app X)
    (j : F ⋙ K ≅ G ⋙ L)
    (_hj : ∀ X, ((modulePullbackCompIso h f').inv ≫
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).inv ≫
      (modulePullbackCompIso f g).hom).app X ≫ δ.hom.app ((modulePullback.{w} R S f).obj X) ≫ L.map (γ.hom.app X) =
      β.hom.app ((modulePullback.{w} R R' h).obj X) ≫ K.map (α.hom.app X) ≫ j.hom.app X),
    ∃ J : D[F] ⋙ D[K] ≅ D[G] ⋙ D[L],
      (∀ T, (D[K]).map (a.inv.app T) ≫ b.inv.app ((ringedToposTotalLeftPullback.{w} R R' h).obj T) ≫
        (ringedToposDerivedPullbackSquareIso f f' h g e).hom.app T =
        J.hom.app T ≫ (D[L]).map (d.inv.app T) ≫ u.inv.app ((ringedToposTotalLeftPullback.{w} R S f).obj T)) ∧
      ∀ (n : ℤ) (T : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))),
        (homologyFunctor (SheafOfModules.{w} (ringCatSheaf S')) n).map (J.hom.app T) ≫ (T[L,n]).hom.app ((D[G]).obj T) ≫
          L.map ((T[G,n]).hom.app T) =
        (T[K,n]).hom.app ((D[F]).obj T) ≫ K.map ((T[F,n]).hom.app T) ≫
          j.hom.app ((homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) n).obj T) := by
  let : (modulePullback.{w} R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  let : (modulePullback.{w} R' S' f').Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose
  let : (modulePullback.{w} R R' h).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose
  let : (modulePullback.{w} S S' g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose
  intro ha hb hd hu j hj
  refine markedNormalizedExactSquare F K G L α β γ δ a b d u (ringedToposPullbackCochainComparison.{w} R R' h)
    (ringedToposPullbackCochainComparison.{w} R' S' f')
    (ringedToposPullbackCochainComparison.{w} R S f) (ringedToposPullbackCochainComparison.{w} S S' g)
    ha hb hd hu ((modulePullbackCompIso h f').inv ≫
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).inv ≫
      (modulePullbackCompIso f g).hom) j ?_ (ringedToposDerivedPullbackSquareIso f f' h g e)
    (markedRingedCochainSquare f f' h g e)
  intro X
  rw [δ.hom.naturality, β.hom.naturality_assoc]
  exact hj X

end HodgeAtoms.Stack
