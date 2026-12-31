module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.exact_ringed.api
public section
open CategoryTheory Limits DerivedCategory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
universe u v
variable {A B C D : Type v} [Category.{u} A] [Category.{u} B] [Category.{u} C] [Category.{u} D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory.{u} A] [HasDerivedCategory.{u} B]
  [HasDerivedCategory.{u} C] [HasDerivedCategory.{u} D]
  (F : A ⥤ B) (K : B ⥤ D) (G : A ⥤ C) (L : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

local notation "H[" A "," n "]" => DerivedCategory.homologyFunctor A n
local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "T[" F "," n "]" => Functor.mapDerivedCategoryCompHomologyFunctorIso F n
local notation "QF[" F "]" => Functor.mapDerivedCategoryFactors F
local notation "C[" F "]" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

local notation "m[" a "]" => NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)

variable {P : A ⥤ B} {R : B ⥤ D} {S : A ⥤ C} {V : C ⥤ D}
  [P.Additive] [R.Additive] [S.Additive] [V.Additive]
  {p : DerivedCategory A ⥤ DerivedCategory B} {r : DerivedCategory B ⥤ DerivedCategory D}
  {s : DerivedCategory A ⥤ DerivedCategory C} {v : DerivedCategory C ⥤ DerivedCategory D}
  (α : P ≅ F) (β : R ≅ K) (γ : S ≅ G) (δ : V ≅ L)
  (a : p ≅ D[F]) (b : r ≅ D[K]) (d : s ≅ D[G]) (e : v ≅ D[L])
  (η : Q ⋙ p ⟶ C[P] ⋙ Q) (θ : Q ⋙ r ⟶ C[R] ⋙ Q)
  (μ : Q ⋙ s ⟶ C[S] ⋙ Q) (ν : Q ⋙ v ⟶ C[V] ⋙ Q)
  (ha : ∀ X, a.hom.app (Q.obj X) = η.app X ≫ Q.map ((m[α.hom]).app X) ≫ (QF[F]).inv.app X)
  (hb : ∀ X, b.hom.app (Q.obj X) = θ.app X ≫ Q.map ((m[β.hom]).app X) ≫ (QF[K]).inv.app X)
  (hd : ∀ X, d.hom.app (Q.obj X) = μ.app X ≫ Q.map ((m[γ.hom]).app X) ≫ (QF[G]).inv.app X)
  (he : ∀ X, e.hom.app (Q.obj X) = ν.app X ≫ Q.map ((m[δ.hom]).app X) ≫ (QF[L]).inv.app X)

include ha hb hd he in
/-- The normalized comparison of two exact paths realizes the ordinary square on complexes. -/
theorem markedChartNormalizedSquare (σ : P ⋙ R ⟶ S ⋙ V) (j : F ⋙ K ≅ G ⋙ L)
    (hj : ∀ X, σ.app X ≫ V.map (γ.hom.app X) ≫ δ.hom.app (G.obj X) =
      R.map (α.hom.app X) ≫ β.hom.app (F.obj X) ≫ j.hom.app X)
    (i : p ⋙ r ≅ s ⋙ v)
    (hi : ∀ X, i.hom.app (Q.obj X) ≫ v.map (μ.app X) ≫ ν.app ((C[S]).obj X) =
      (r.map (η.app X) ≫ θ.app ((C[P]).obj X)) ≫ Q.map ((mapCochainSquare σ).app X)) :
    ∃ J : D[F] ⋙ D[K] ≅ D[G] ⋙ D[L],
      (∀ T, (D[K]).map (a.inv.app T) ≫ b.inv.app (p.obj T) ≫ i.hom.app T =
        J.hom.app T ≫ (D[L]).map (d.inv.app T) ≫ e.inv.app (s.obj T)) ∧
      ∀ X, J.hom.app (Q.obj X) ≫ (D[L]).map ((QF[G]).hom.app X) ≫
          (QF[L]).hom.app ((C[G]).obj X) =
        ((D[K]).map ((QF[F]).hom.app X) ≫ (QF[K]).hom.app ((C[F]).obj X)) ≫
          Q.map ((mapCochainSquare j.hom).app X) := by
  let u := Functor.isoWhiskerLeft p b ≪≫ Functor.isoWhiskerRight a (D[K])
  let t := Functor.isoWhiskerLeft s e ≪≫ Functor.isoWhiskerRight d (D[L])
  let J := u.symm ≪≫ i ≪≫ t
  refine ⟨J, ?_, ?_⟩
  · intro T
    change _ = (u.inv.app T ≫ i.hom.app T ≫ t.hom.app T) ≫ t.inv.app T
    rw [Category.assoc, Category.assoc, t.hom_inv_id_app, Category.comp_id]
    exact (Category.assoc ((D[K]).map (a.inv.app T)) (b.inv.app (p.obj T)) (i.hom.app T)).symm
  intro X
  have h₁ := markedExactPair F K α β a b η θ ha hb X
  have h₂ := markedExactPair G L γ δ d e μ ν hd he X
  have h₃ := markedExactCochainSquare F K G L α β γ δ σ j hj X
  rw [← Category.assoc] at h₁ h₂
  rw [← Category.assoc _ _ ((mapCochainSquare j.hom).app X)] at h₃
  have h₅ := congrArg (fun z => Q.map z) h₃
  rw [Functor.map_comp, Functor.map_comp _ (_ ≫ _)] at h₅
  exact markedExactSquarePaste (u.app (Q.obj X)) (t.app (Q.obj X)) (i.hom.app (Q.obj X))
    _ _ _ _ _ _ _ _ h₁ h₂ (hi X) h₅

end HodgeAtoms.Stack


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
local notation "QF[" F "]" => Functor.mapDerivedCategoryFactors F
local notation "m[" a "]" => NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)
local notation "C[" F "]" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- A square of ringed topoi with exact module models induces a square on
the derived exact models and realizes the prescribed comparison on complexes. -/
theorem markedExactRingedCochainComparison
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
      ∀ X, J.hom.app (Q.obj X) ≫ (D[L]).map ((QF[G]).hom.app X) ≫
          (QF[L]).hom.app ((C[G]).obj X) =
        ((D[K]).map ((QF[F]).hom.app X) ≫ (QF[K]).hom.app ((C[F]).obj X)) ≫
          Q.map ((mapCochainSquare j.hom).app X) := by
  let : (modulePullback.{w} R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  let : (modulePullback.{w} R' S' f').Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose
  let : (modulePullback.{w} R R' h).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose
  let : (modulePullback.{w} S S' g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose
  intro ha hb hd hu j hj
  refine markedChartNormalizedSquare F K G L α β γ δ a b d u (ringedToposPullbackCochainComparison.{w} R R' h)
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
