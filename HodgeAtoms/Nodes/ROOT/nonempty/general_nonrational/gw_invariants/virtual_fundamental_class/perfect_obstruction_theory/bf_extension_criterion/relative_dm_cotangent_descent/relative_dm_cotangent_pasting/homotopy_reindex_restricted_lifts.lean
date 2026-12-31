module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.chartPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.augmentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.etaleObjectAugmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.degreePasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.of_models.twistedLiftPresheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointFibre

/-! # Restrictions of lifts carried to the doubled degree

If the two twisted pullback lifts of two lifts along the two projections of the
double cover agree over a chart, then the two lifts agree once restricted to the
corresponding chart of the doubled degree. -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Bicategory Opposite Limits TauCeti.AlgebraicGeometry
  HodgeAtoms.Stack TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

open SimplicialSpaceEtaleSite

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
set_option hygiene false in
set_option quotPrecheck false in
local notation "DoubleCover" a:max => (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a a ≫ a)
set_option hygiene false in
set_option quotPrecheck false in
local notation "IdSquare" k:max =>
  ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) k).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) k).symm)
set_option hygiene false in
set_option quotPrecheck false in
local notation "FirstOver" a:max =>
  (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (DoubleCover a)).symm
set_option hygiene false in
set_option quotPrecheck false in
local notation "SecondOver" a:max =>
  ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a a).symm.trans (FirstOver a))

set_option quotPrecheck false in
local notation "pasteLiftIso(" g ", " k ", " e ", " ψ ", " w ")" =>
  (e ≪≫ whiskerLeftIso (SpaceMap (g).hom) ψ ≪≫
    (associator (SpaceMap (g).hom) (SpaceMap (k).hom) w).symm ≪≫
    whiskerRightIso
      (show SpaceMap ((g).hom ≫ (k).hom) ≅ SpaceMap (g).hom ≫ SpaceMap (k).hom from
        Pseudofunctor.ofPresheafMapComp (g).hom (k).hom).symm w)

set_option backward.isDefEq.respectTransparency false in
/-- If two pasted lift comparisons agree as pairs of a map and a comparison, then
their evaluated composites agree at every point. -/
private theorem pasteLiftSigma_app_heq {A B B' C : Spaces.AlgSpace.{u}} {T₀ : SchPseudofunctor.{u}}
    {a₀ : (ofAlgSpace A).toSchPseudofunctor ⟶ T₀}
    {b₀ : (ofAlgSpace B).toSchPseudofunctor ⟶ T₀}
    {b₀' : (ofAlgSpace B').toSchPseudofunctor ⟶ T₀}
    {c₀ : (ofAlgSpace C).toSchPseudofunctor ⟶ T₀}
    (g : A ⟶ B) (k : B ⟶ C) (g' : A ⟶ B') (k' : B' ⟶ C)
    (η : a₀ ≅ SpaceMap g.hom ≫ b₀) (θ : b₀ ≅ SpaceMap k.hom ≫ c₀)
    (η' : a₀ ≅ SpaceMap g'.hom ≫ b₀') (θ' : b₀' ≅ SpaceMap k'.hom ≫ c₀)
    (h : (⟨g ≫ k, pasteLiftIso(g, k, η, θ, c₀)⟩ :
        Σ φ : A ⟶ C, a₀ ≅ SpaceMap φ.hom ≫ c₀) =
      ⟨g' ≫ k', pasteLiftIso(g', k', η', θ', c₀)⟩)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace A).toSchPseudofunctor.obj T) :
    HEq (((η.hom.as.app T).toNatTrans.app x) ≫
        ((θ.hom.as.app T).toNatTrans.app (((SpaceMap g.hom).app T).toFunctor.obj x)))
      (((η'.hom.as.app T).toNatTrans.app x) ≫
        ((θ'.hom.as.app T).toNatTrans.app (((SpaceMap g'.hom).app T).toFunctor.obj x))) := by
  have h1 := pasteLiftComparison_app g k η θ T x
  have h2 := pasteLiftComparison_app g' k' η' θ' T x
  have gen : ∀ L R : Σ φ : A ⟶ C, a₀ ≅ SpaceMap φ.hom ≫ c₀, L = R →
      HEq ((L.2.hom.as.app T).toNatTrans.app x) ((R.2.hom.as.app T).toNatTrans.app x) := by
    rintro _ _ rfl
    exact HEq.rfl
  exact (heq_of_eq h1).symm.trans ((gen _ _ h).trans (heq_of_eq h2))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the comparison that moves a map into a composite over the identity
is evaluating the inverse of the original comparison. -/
private theorem whiskerRight_symm_associator_app {P Q R : SchPseudofunctor.{u}}
    (a : P ⟶ R) (b : Q ⟶ R) (f : P ⟶ Q) (α : f ≫ b ≅ a)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.obj T) :
    ((whiskerRightIso α.symm (𝟙 R) ≪≫ associator f b (𝟙 R)).hom.as.app T).toNatTrans.app x =
      (α.inv.as.app T).toNatTrans.app x := by
  dsimp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom]
  erw [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.associator_hom_app, eqToHom_refl,
    Category.comp_id]

section Lifts
variable {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X)
  (a : SmoothAtlas X.toSchPseudofunctor)
  (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
  (eAm : ∀ n : SemiSimplexCategoryᵒᵖ, Bicategory.Equivalence
    ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) (𝟙 X.toSchPseudofunctor)
      (DoubleCover a.map)).obj ⟨n⟩)
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (Spaces.AlgSpace.toPresheaf.obj (Am n))))

set_option hygiene false in
set_option quotPrecheck false in
local notation "IdX" => 𝟙 (StackInGroupoids.toSchPseudofunctor X)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Mod" n:max =>
  (relativeCechAlgebraicSpaceModels hX IdX (stackIdentity_isRepresentable X) a n)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Aug" => relativeCechSourceAugmentation hX IdX (stackIdentity_isRepresentable X) a
set_option hygiene false in
set_option quotPrecheck false in
local notation "AugAm" => relativeCechSourceAugmentation_ofModels IdX (DoubleCover a.map) Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "DM" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) IdX (DoubleCover a.map)) Am eAm
set_option hygiene false in
set_option quotPrecheck false in
local notation "DA" => strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) IdX a.map)
    (fun n => (Mod n).1.1) (fun n => (Mod n).1.2)
set_option hygiene false in
set_option quotPrecheck false in
local notation "HasPoints" e:max π:max =>
  (∀ (n : SemiSimplexCategoryᵒᵖ) (W : Scheme.{u}ᵒᵖ),
    relativeCechSquareSourceHasPointsAt (fun n => (Mod n).1.2) eAm π
      (fun j V x => relativeCechSquarePoint.{u + 1, u, u, u + 1}
        (IdSquare IdX) e (Fin (j.unop.len + 1)) ⟨V⟩ x) n W)
local notation "Etale" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
set_option hygiene false in
set_option quotPrecheck false in
local notation:max "PullbackLift" e:max π:max v:max =>
  (relativeCechSquarePullbackLift_ofModels hX IdX IdX (stackIdentity_isRepresentable X) IdX IdX
    (IdSquare IdX) a (DoubleCover a.map) Am eAm _ e π v)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Twisted" => restrictTwistedAm IdX IdX (DoubleCover a.map) Am eAm

private theorem ofPresheaf_hom_thin {Y : Scheme.{u}ᵒᵖ ⥤ Type u}
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {p q : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y).obj T} (f g : p ⟶ q) : f = g := by
  rcases f with ⟨f⟩
  rcases g with ⟨g⟩
  rfl

private theorem hom_eq_comp_map_eqToHom_of_heq {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A : D} {p q : C} (hpq : p = q) (f : A ⟶ F.obj p) (g : A ⟶ F.obj q)
    (h : HEq f g) : f = g ≫ F.map (eqToHom hpq.symm) := by
  subst hpq
  simp [eq_of_heq h]

private theorem heq_of_iso_comp_heq {D : Type*} [Category D] {A B C C' : D} (f : A ⟶ B) [IsIso f]
    (g : B ⟶ C) (g' : B ⟶ C') (hC : C = C') (h : HEq (f ≫ g) (f ≫ g')) : HEq g g' := by
  subst hC
  exact heq_of_eq ((cancel_epi f).1 (eq_of_heq h))

private theorem eq_comp_map_eqToHom_symm {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {A : D} {p q : C} (h : p = q) (f : A ⟶ F.obj p) (g : A ⟶ F.obj q)
    (e : g = f ≫ F.map (eqToHom h)) : f = g ≫ F.map (eqToHom h.symm) := by
  subst h
  simpa using e.symm

private theorem map_comp_three_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    (thin : ∀ {p q : C} (f g : p ⟶ q), f = g) {p q₁ q₂ r₁ r₂ t : C}
    (f : p ⟶ q₁) (g : q₁ ⟶ q₂) (h : q₂ ⟶ t) (f' : p ⟶ r₁) (g' : r₁ ⟶ r₂) (h' : r₂ ⟶ t) :
    F.map f ≫ F.map g ≫ F.map h = F.map f' ≫ F.map g' ≫ F.map h' := by
  simp only [← F.map_comp]
  exact congrArg F.map (thin _ _)

private theorem iso_hom_inv_app_point {P S : SchPseudofunctor.{u}} {f g : P ⟶ S} (α : f ≅ g)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.obj T) :
    (α.hom.as.app T).toNatTrans.app x ≫ (α.inv.as.app T).toNatTrans.app x =
      𝟙 ((f.app T).toFunctor.obj x) :=
  congrArg (fun m => (m.as.app T).toNatTrans.app x) α.hom_inv_id

private theorem carried_paste_comp {C : Type*} [Category C]
    {a0 a1 a2 a3 a4 a1' b1 b2 b3 b4 n1 n2 : C}
    {A1 : a0 ⟶ a1} {A2 : a1 ⟶ a2} {A3 : a2 ⟶ a3} {A4 : a3 ⟶ a4}
    {A3' : a1 ⟶ a1'} {M : a1' ⟶ a3} {B1 : a0 ⟶ b1} {N : b1 ⟶ n1} {E0 : n1 ⟶ a1'}
    {B2 : b1 ⟶ b2} {B3 : b2 ⟶ b3} {B4 : b3 ⟶ b4} {B5 : b4 ⟶ a4} {B3i : b3 ⟶ b2}
    {N' : b2 ⟶ n2} {E1 : n2 ⟶ b4} {F : n1 ⟶ n2}
    (hnat : A2 ≫ A3 = A3' ≫ M) (hmid : A1 ≫ A3' = (B1 ≫ N) ≫ E0)
    (hcomp : B4 = (B3i ≫ N') ≫ E1) (hinv : B3 ≫ B3i = 𝟙 b2) (hnat2 : B2 ≫ N' = N ≫ F)
    (hfin : E0 ≫ M ≫ A4 = F ≫ E1 ≫ B5) :
    (A1 ≫ A2) ≫ (A3 ≫ A4) = (B1 ≫ B2 ≫ B3) ≫ (B4 ≫ B5) := by
  subst hcomp
  simp only [Category.assoc] at hmid ⊢
  rw [reassoc_of% hnat, reassoc_of% hmid, reassoc_of% hinv, reassoc_of% hnat2, hfin]

set_option backward.isDefEq.respectTransparency false in
/-- The degree pasting equation of the model augmentations, evaluated at a point. -/
private theorem relativeCechSquare_pasting_app
    {b : (twoFibreProductStack a.map a.map).toSchPseudofunctor ⟶
      (schemeStack a.U).toSchPseudofunctor}
    (e : b ≫ a.map ≅ DoubleCover a.map ≫ IdX) (π : DM ⟶ DA) (v : HasPoints e π)
    {n i : SemiSimplexCategoryᵒᵖ} (s : n ⟶ i)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (y : (ofAlgSpace ((DM).obj n)).toSchPseudofunctor.obj T) :
    HEq ((((relativeCechSourceAugmentationNaturality_ofModels IdX (DoubleCover a.map) Am eAm
            s).inv.as.app T).toNatTrans.app y) ≫
          (((relativeCechSquareAugmentationIso_ofModels hX IdX IdX
              (stackIdentity_isRepresentable X) IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm
              b e π v i).inv.as.app T).toNatTrans.app
            (((SpaceMap ((DM).map s).hom).app T).toFunctor.obj y)))
      ((((relativeCechSquareAugmentationIso_ofModels hX IdX IdX
              (stackIdentity_isRepresentable X) IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm
              b e π v n).inv.as.app T).toNatTrans.app y) ≫
          (((relativeCechSourceAugmentationNaturality hX IdX (stackIdentity_isRepresentable X) a
              s).inv.as.app T).toNatTrans.app
            (((SpaceMap (π.app n).hom).app T).toFunctor.obj y))) := by
  have hpasting := relativeCechSquareAugmentationIso_degreePasting_ofModels hX IdX IdX
    (stackIdentity_isRepresentable X) IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm b e v s
  have hmid := pasteLiftSigma_app_heq ((DM).map s) (π.app i) (π.app n) ((DA).map s)
    _ _ _ _ hpasting T y
  have he₁ := whiskerRight_symm_associator_app _ _ _
    (relativeCechSourceAugmentationNaturality_ofModels IdX (DoubleCover a.map) Am eAm s) T y
  erw [he₁] at hmid
  exact hmid

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a restricted pullback lift is the comparison of augmentations
along the map into the pullback chart, followed by the comparison of the chart and
the comparison of the lift. -/
private theorem restrictTwisted_pullbackLift_comp
    {b : (twoFibreProductStack a.map a.map).toSchPseudofunctor ⟶
      (schemeStack a.U).toSchPseudofunctor}
    (e : b ≫ a.map ≅ DoubleCover a.map ≫ IdX) (π : DM ⟶ DA) (v : HasPoints e π)
    {U : SimplicialSpaceEtaleSite DA} {V : Etale}
    (k : relativeCechEtaleLift hX IdX (stackIdentity_isRepresentable X) a U V)
    {W : SimplicialSpaceEtaleSite DM} (r : W ⟶ pullbackObj π U)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (ofAlgSpace (ObjectProperty.FullSubcategory.obj W).left).toSchPseudofunctor.obj T) :
    HEq (((Twisted r (PullbackLift e π v U V k)).2.hom.as.app T).toNatTrans.app x)
      ((((relativeCechEtaleAugmentationNaturality_ofModels IdX (DoubleCover a.map) Am eAm
            r).hom.as.app T).toNatTrans.app x) ≫
        ((((relativeCechObjectAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X)
            IdX a (DoubleCover a.map) Am eAm π
            (relativeCechSquareAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X)
              IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm b e π v)
            U).hom.as.app T).toNatTrans.app
              (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x)) ≫
          ((k.comparison.hom.as.app T).toNatTrans.app
            (((SpaceMap (pullback.snd (π.app U.obj.right).hom U.obj.hom.hom)).app T).toFunctor.obj
              (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x))))) := by
  rw [relativeCechSquarePullbackLift_ofModels_eq]
  apply heq_of_eq
  have hlift := pasteLiftComparison_app
    (show (pullbackObj π U).obj.left ⟶ U.obj.left from
      ObjectProperty.homMk (pullback.snd (π.app U.obj.right).hom U.obj.hom.hom)) k.liftedMap
    (relativeCechObjectAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X)
      IdX a (DoubleCover a.map) Am eAm π
      (relativeCechSquareAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X)
        IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm b e π v) U) k.comparison T
    (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x)
  refine (twistedRestrictionApp_am IdX IdX (DoubleCover a.map) Am eAm r _ T x).trans ?_
  rw [twistedAugmentationApp_am]
  exact congrArg (_ ≫ ·) hlift

set_option backward.isDefEq.respectTransparency false in
/-- The pasting of augmentation comparisons along an index map, written only with
index maps and points: the two ways of comparing the augmentations of the double
cover and of the atlas agree. -/
private theorem restrictTwisted_augmentation_core
    {b : (twoFibreProductStack a.map a.map).toSchPseudofunctor ⟶
      (schemeStack a.U).toSchPseudofunctor}
    (e : b ≫ a.map ≅ DoubleCover a.map ≫ IdX) (π : DM ⟶ DA) (v : HasPoints e π)
    {m n i : SemiSimplexCategoryᵒᵖ} (s : n ⟶ i) (j₀ : (DM).obj n ⟶ (DA).obj m) (ρ : m ⟶ n)
    (hj : π.app n = j₀ ≫ (DA).map ρ)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (y : (ofAlgSpace ((DM).obj n)).toSchPseudofunctor.obj T)
    {q : (ofAlgSpace ((DM).obj i)).toSchPseudofunctor.obj T}
    (κ1 : ((SpaceMap ((DM).map s).hom).app T).toFunctor.obj y ⟶ q)
    {t : (ofAlgSpace ((DA).obj i)).toSchPseudofunctor.obj T}
    (κ2 : ((SpaceMap (π.app i).hom).app T).toFunctor.obj q ⟶ t)
    (f : m ⟶ i) (hf : f = ρ ≫ s)
    (κ3 : ((SpaceMap ((DA).map f).hom).app T).toFunctor.obj
      (((SpaceMap j₀.hom).app T).toFunctor.obj y) ⟶ t) :
    ((((relativeCechSourceAugmentationNaturality_ofModels IdX (DoubleCover a.map) Am eAm
          s).inv.as.app T).toNatTrans.app y) ≫ ((AugAm i).app T).toFunctor.map κ1) ≫
      (((relativeCechSquareAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X)
        IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm b e π v i).inv.as.app T).toNatTrans.app
          q) ≫ ((Aug i).app T).toFunctor.map κ2 =
    ((((relativeCechSquareAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X)
        IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm b e π v n).inv.as.app T).toNatTrans.app
          y) ≫
        ((Aug n).app T).toFunctor.map
          (((spaceMapFactorCell j₀ ((DA).map ρ) (π.app n) hj).hom.as.app T).toNatTrans.app y) ≫
        (((relativeCechSourceAugmentationNaturality hX IdX (stackIdentity_isRepresentable X) a
          ρ).hom.as.app T).toNatTrans.app (((SpaceMap j₀.hom).app T).toFunctor.obj y))) ≫
      (((relativeCechSourceAugmentationNaturality hX IdX (stackIdentity_isRepresentable X) a
          f).inv.as.app T).toNatTrans.app (((SpaceMap j₀.hom).app T).toFunctor.obj y)) ≫
        ((Aug i).app T).toFunctor.map κ3 := by
  subst hf
  have hmid := relativeCechSquare_pasting_app hX a Am eAm e π v (i := i) s T y
  have hpq : ((SpaceMap (π.app i).hom).app T).toFunctor.obj
        (((SpaceMap ((DM).map s).hom).app T).toFunctor.obj y) =
      ((SpaceMap ((DA).map s).hom).app T).toFunctor.obj
        (((SpaceMap (π.app n).hom).app T).toFunctor.obj y) :=
    congrArg (fun q : (DM).obj n ⟶ (DA).obj i => ((SpaceMap q.hom).app T).toFunctor.obj y)
      (π.naturality s)
  have hmid' := hom_eq_comp_map_eqToHom_of_heq ((Aug i).app T).toFunctor hpq _ _ hmid
  have hc := relativeCechSourceAugmentationNaturality_inv_comp_app hX IdX
    (stackIdentity_isRepresentable X) a ρ s T (j₀.hom.app T.as y.down.as)
  obtain ⟨e₁, he₁⟩ : ∃ e₁, _ = _ ≫ ((Aug i).app T).toFunctor.map e₁ :=
    ⟨_, eq_comp_map_eqToHom_symm _ _ _ hc⟩
  refine carried_paste_comp
    (((relativeCechSquareAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X)
        IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm b e π v i).inv.as.app
          T).toNatTrans.naturality κ1) hmid' he₁
    (iso_hom_inv_app_point (relativeCechSourceAugmentationNaturality hX IdX
      (stackIdentity_isRepresentable X) a ρ) T (((SpaceMap j₀.hom).app T).toFunctor.obj y))
    (((relativeCechSourceAugmentationNaturality hX IdX (stackIdentity_isRepresentable X) a
      s).inv.as.app T).toNatTrans.naturality
        (((spaceMapFactorCell j₀ ((DA).map ρ) (π.app n) hj).hom.as.app T).toNatTrans.app y)) ?_
  exact map_comp_three_eq ((Aug i).app T).toFunctor
    (ofPresheaf_hom_thin T) _ _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of augmentations along a map into a pullback chart, followed by
the comparison of the chart, is the carried comparison followed by naturality of
the augmentation at the corresponding chart. -/
private theorem restrictTwisted_augmentation_app
    {b : (twoFibreProductStack a.map a.map).toSchPseudofunctor ⟶
      (schemeStack a.U).toSchPseudofunctor}
    (e : b ≫ a.map ≅ DoubleCover a.map ≫ IdX) (π : DM ⟶ DA) (v : HasPoints e π)
    {U : SimplicialSpaceEtaleSite DA}
    {W : SimplicialSpaceEtaleSite DM} (r : W ⟶ pullbackObj π U)
    {m : SemiSimplexCategoryᵒᵖ} (j₀ : (DM).obj (ObjectProperty.FullSubcategory.obj W).right ⟶ (DA).obj m) (ρ : m ⟶ (ObjectProperty.FullSubcategory.obj W).right)
    (hj : π.app (ObjectProperty.FullSubcategory.obj W).right = j₀ ≫ (DA).map ρ)
    (hY : IsEtaleSpaceHom ((ObjectProperty.FullSubcategory.obj W).hom ≫ j₀))
    (μ : (⟨⟨(ObjectProperty.FullSubcategory.obj W).left, m, (ObjectProperty.FullSubcategory.obj W).hom ≫ j₀⟩, hY⟩ : SimplicialSpaceEtaleSite DA) ⟶ U)
    (hl : μ.hom.left = r.hom.left ≫ pullbackProj π U)
    (hr : μ.hom.right = ρ ≫ r.hom.right)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (ofAlgSpace (ObjectProperty.FullSubcategory.obj W).left).toSchPseudofunctor.obj T) :
    HEq (((relativeCechEtaleAugmentationNaturality_ofModels IdX (DoubleCover a.map) Am eAm
          r).hom.as.app T).toNatTrans.app x ≫
        (((relativeCechObjectAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X)
          IdX a (DoubleCover a.map) Am eAm π
          (relativeCechSquareAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X)
          IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm b e π v)
          U).hom.as.app T).toNatTrans.app
            (((SpaceMap r.hom.left.hom).app T).toFunctor.obj x)))
      ((((relativeCechSideCell hX a Am eAm e π v j₀ ρ hj).hom.as.app T).toNatTrans.app
          ⟨⟨(ObjectProperty.FullSubcategory.obj W).hom.hom.app T.as x.down.as⟩⟩) ≫
        (((relativeCechEtaleAugmentationNaturality hX IdX (stackIdentity_isRepresentable X) a
          μ).hom.as.app T).toNatTrans.app x)) := by
  generalize hp : pullbackProj π U = p at hl
  rw [pullbackProj_def] at hp
  subst hp
  obtain ⟨⟨l, ρ', w⟩⟩ := μ
  change l = _ at hl
  change ρ' = _ at hr
  subst hl
  subst hr
  apply heq_of_eq
  let y := (ObjectProperty.FullSubcategory.obj W).hom.hom.app T.as x.down.as
  let z := ((SpaceMap r.hom.left.hom).app T).toFunctor.obj x
  let θ := relativeCechSquareAugmentationIso_ofModels hX IdX IdX (stackIdentity_isRepresentable X)
    IdX IdX (IdSquare IdX) a (DoubleCover a.map) Am eAm b e π v
  let Y : SimplicialSpaceEtaleSite DA := ⟨⟨(ObjectProperty.FullSubcategory.obj W).left, m, (ObjectProperty.FullSubcategory.obj W).hom ≫ j₀⟩, hY⟩
  let μ : Y ⟶ U := ⟨⟨_, _, w⟩⟩
  obtain ⟨κ1, hκ1⟩ := relativeCechEtaleAugmentationNaturality_ofModels_app IdX (DoubleCover a.map)
    Am eAm r T x.down.as
  obtain ⟨κ2, hκ2⟩ := relativeCechObjectAugmentationIso_ofModels_app hX IdX
    (stackIdentity_isRepresentable X) a IdX IdX (DoubleCover a.map) Am eAm π θ U T z
  obtain ⟨κ3, hκ3⟩ := relativeCechEtaleAugmentationNaturality_app hX IdX
    (stackIdentity_isRepresentable X) a μ T x.down.as
  rw [relativeCechSideCell_def, relativeCechCarry_app]
  erw [hκ1, hκ2, hκ3]
  exact restrictTwisted_augmentation_core hX a Am eAm e π v
    (i := (ObjectProperty.FullSubcategory.obj U).right) r.hom.right j₀ ρ hj T ⟨⟨y⟩⟩ κ1 κ2 μ.hom.right rfl κ3

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of a restricted pullback lift is the comparison of augmentations
carried along the factorization of `π`, followed by the comparison of the lift
restricted to the corresponding chart. -/
private theorem restrictTwisted_pullbackLift_app
    {b : (twoFibreProductStack a.map a.map).toSchPseudofunctor ⟶
      (schemeStack a.U).toSchPseudofunctor}
    (e : b ≫ a.map ≅ DoubleCover a.map ≫ IdX) (π : DM ⟶ DA) (v : HasPoints e π)
    {U : SimplicialSpaceEtaleSite DA} {V : Etale}
    (k : relativeCechEtaleLift hX IdX (stackIdentity_isRepresentable X) a U V)
    {W : SimplicialSpaceEtaleSite DM} (r : W ⟶ pullbackObj π U)
    {m : SemiSimplexCategoryᵒᵖ} (j₀ : (DM).obj (ObjectProperty.FullSubcategory.obj W).right ⟶ (DA).obj m) (ρ : m ⟶ (ObjectProperty.FullSubcategory.obj W).right)
    (hj : π.app (ObjectProperty.FullSubcategory.obj W).right = j₀ ≫ (DA).map ρ)
    (hY : IsEtaleSpaceHom ((ObjectProperty.FullSubcategory.obj W).hom ≫ j₀))
    (μ : (⟨⟨(ObjectProperty.FullSubcategory.obj W).left, m, (ObjectProperty.FullSubcategory.obj W).hom ≫ j₀⟩, hY⟩ : SimplicialSpaceEtaleSite DA) ⟶ U)
    (hl : μ.hom.left = r.hom.left ≫ pullbackProj π U)
    (hr : μ.hom.right = ρ ≫ r.hom.right)
    (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : (ofAlgSpace (ObjectProperty.FullSubcategory.obj W).left).toSchPseudofunctor.obj T) :
    HEq (((Twisted r (PullbackLift e π v U V k)).2.hom.as.app T).toNatTrans.app x)
      ((((relativeCechSideCell hX a Am eAm e π v j₀ ρ hj).hom.as.app T).toNatTrans.app
          ⟨⟨(ObjectProperty.FullSubcategory.obj W).hom.hom.app T.as x.down.as⟩⟩) ≫
        ((((relativeCechEtalePullbackRepresentable hX IdX (stackIdentity_isRepresentable X) a V).map
            μ.op k).comparison.hom.as.app T).toNatTrans.app x)) := by
  have key := restrictTwisted_augmentation_app hX a Am eAm e π v r j₀ ρ hj hY μ hl hr T x
  generalize hp : pullbackProj π U = p at hl
  rw [pullbackProj_def] at hp
  subst hp
  obtain ⟨⟨l, ρ', w⟩⟩ := μ
  change l = _ at hl
  change ρ' = _ at hr
  subst hl
  subst hr
  let Y : SimplicialSpaceEtaleSite DA := ⟨⟨(ObjectProperty.FullSubcategory.obj W).left, m, (ObjectProperty.FullSubcategory.obj W).hom ≫ j₀⟩, hY⟩
  let μ : Y ⟶ U := ⟨⟨_, _, w⟩⟩
  refine (restrictTwisted_pullbackLift_comp hX a Am eAm e π v k r T x).trans ?_
  apply heq_of_eq
  have hres : ((((relativeCechEtalePullbackRepresentable hX IdX (stackIdentity_isRepresentable X)
        a V).map μ.op k).comparison.hom.as.app T).toNatTrans.app x) =
      (((relativeCechEtaleAugmentationNaturality hX IdX (stackIdentity_isRepresentable X) a
          μ).hom.as.app T).toNatTrans.app x) ≫
        ((k.comparison.hom.as.app T).toNatTrans.app
          (((SpaceMap μ.hom.left.hom).app T).toFunctor.obj x)) := by
    rw [relativeCechEtalePullbackRepresentable_map_comparison]
    exact pasteLiftComparison_app μ.hom.left k.liftedMap _ k.comparison T x
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hres).symm
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (eq_of_heq key)).trans (Category.assoc _ _ _))

set_option backward.isDefEq.respectTransparency false in
/-- If the twisted pullback lifts along the two projections of the double cover
agree over a chart `W`, then the two lifts agree on the chart of the doubled degree
with the same underlying space. -/
theorem relativeCechDoubleRestrictedLift_eq (π₁ π₂ : DM ⟶ DA)
    (v₁ : HasPoints (FirstOver a.map) π₁) (v₂ : HasPoints (SecondOver a.map) π₂)
    {V : Etale} {W : SimplicialSpaceEtaleSite DM}
    {U₁ : SimplicialSpaceEtaleSite DA}
    (k₁ : relativeCechEtaleLift hX IdX (stackIdentity_isRepresentable X) a U₁ V)
    (r₁ : W ⟶ pullbackObj π₁ U₁)
    {U₂ : SimplicialSpaceEtaleSite DA}
    (k₂ : relativeCechEtaleLift hX IdX (stackIdentity_isRepresentable X) a U₂ V)
    (r₂ : W ⟶ pullbackObj π₂ U₂)
    (h : Twisted r₁ (PullbackLift (FirstOver a.map) π₁ v₁ U₁ V k₁) =
      Twisted r₂ (PullbackLift (SecondOver a.map) π₂ v₂ U₂ V k₂))
    (hj₁ : π₁.app (ObjectProperty.FullSubcategory.obj W).right = (relativeCechPairDoubleMap a.map eAm (fun n => (Mod n).1.2)).app
      (ObjectProperty.FullSubcategory.obj W).right ≫ (DA).map (semiSimplexDoubleTheta₁.app (ObjectProperty.FullSubcategory.obj W).right.unop).op)
    (hj₂ : π₂.app (ObjectProperty.FullSubcategory.obj W).right = (relativeCechPairDoubleMap a.map eAm (fun n => (Mod n).1.2)).app
      (ObjectProperty.FullSubcategory.obj W).right ≫ (DA).map (semiSimplexDoubleTheta₂.app (ObjectProperty.FullSubcategory.obj W).right.unop).op)
    (Y : SimplicialSpaceEtaleSite DA)
    (hY : (ObjectProperty.FullSubcategory.obj Y) = ⟨(ObjectProperty.FullSubcategory.obj W).left, semiSimplexDoubleFunctor.op.obj (ObjectProperty.FullSubcategory.obj W).right, (ObjectProperty.FullSubcategory.obj W).hom ≫
      (relativeCechPairDoubleMap a.map eAm (fun n => (Mod n).1.2)).app (ObjectProperty.FullSubcategory.obj W).right⟩)
    (μ₁ : Y ⟶ U₁) (μ₂ : Y ⟶ U₂)
    (hl₁ : HEq μ₁.hom.left (r₁.hom.left ≫ pullbackProj π₁ U₁))
    (hr₁ : HEq μ₁.hom.right ((semiSimplexDoubleTheta₁.app (ObjectProperty.FullSubcategory.obj W).right.unop).op ≫ r₁.hom.right))
    (hl₂ : HEq μ₂.hom.left (r₂.hom.left ≫ pullbackProj π₂ U₂))
    (hr₂ : HEq μ₂.hom.right ((semiSimplexDoubleTheta₂.app (ObjectProperty.FullSubcategory.obj W).right.unop).op ≫ r₂.hom.right)) :
    (relativeCechEtalePullbackRepresentable hX IdX (stackIdentity_isRepresentable X) a V).map
        μ₁.op k₁ =
      (relativeCechEtalePullbackRepresentable hX IdX (stackIdentity_isRepresentable X) a V).map
        μ₂.op k₂ := by
  obtain ⟨Yo, hYp⟩ := Y
  change Yo = _ at hY
  subst hY
  let F := relativeCechEtalePullbackRepresentable hX IdX (stackIdentity_isRepresentable X) a V
  let Y : SimplicialSpaceEtaleSite DA := ⟨_, hYp⟩
  have hl₁' := eq_of_heq hl₁
  have hr₁' := eq_of_heq hr₁
  have hl₂' := eq_of_heq hl₂
  have hr₂' := eq_of_heq hr₂
  change F.map μ₁.op k₁ = F.map μ₂.op k₂
  have hfst : (F.map μ₁.op k₁).liftedMap = (F.map μ₂.op k₂).liftedMap := by
    have h1 := congrArg Sigma.fst h
    rw [relativeCechSquarePullbackLift_ofModels_eq, relativeCechSquarePullbackLift_ofModels_eq] at h1
    have h2 : r₁.hom.left ≫ pullbackProj π₁ U₁ ≫ k₁.liftedMap =
        (r₂.hom.left ≫ pullbackProj π₂ U₂) ≫ k₂.liftedMap := by
      rw [pullbackProj_def, pullbackProj_def]
      exact h1
    rw [← relativeCechEtalePullbackRepresentable_map_liftedMap,
      ← relativeCechEtalePullbackRepresentable_map_liftedMap, hl₁', hl₂']
    exact (Category.assoc _ _ _).trans h2
  have hcomp : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (ofAlgSpace (ObjectProperty.FullSubcategory.obj W).left).toSchPseudofunctor.obj T),
      HEq (((F.map μ₁.op k₁).comparison.hom.as.app T).toNatTrans.app x)
        (((F.map μ₂.op k₂).comparison.hom.as.app T).toNatTrans.app x) := by
    intro T x
    have h1 := restrictTwisted_pullbackLift_app hX a Am eAm (FirstOver a.map) π₁ v₁ k₁ r₁ _ _ hj₁ hYp μ₁ hl₁' hr₁' T x
    have h2 := restrictTwisted_pullbackLift_app hX a Am eAm (SecondOver a.map) π₂ v₂ k₂ r₂ _ _ hj₂ hYp μ₂ hl₂' hr₂' T x
    have hside := relativeCechSideCell_first_eq_second hX a Am eAm π₁ π₂ v₁ v₂ (ObjectProperty.FullSubcategory.obj W).right hj₁ hj₂
    have hgen : ∀ L R : Σ φ : (ObjectProperty.FullSubcategory.obj W).left ⟶ V.V,
          relativeCechEtaleObjectAugmentation_ofModels IdX (DoubleCover a.map) Am eAm W ≫ IdX ≅
            SpaceMap φ.hom ≫ V.v,
        L = R → HEq ((L.2.hom.as.app T).toNatTrans.app x) ((R.2.hom.as.app T).toNatTrans.app x) := by
      rintro _ _ rfl
      exact HEq.rfl
    have hmid := h1.symm.trans ((hgen _ _ h).trans h2)
    rw [hside] at hmid
    have hiso : IsIso ((((relativeCechSideCell hX a Am eAm (SecondOver a.map) π₂ v₂ _ _
        hj₂).hom.as.app T).toNatTrans.app ⟨⟨(ObjectProperty.FullSubcategory.obj W).hom.hom.app T.as x.down.as⟩⟩)) :=
      ⟨(((relativeCechSideCell hX a Am eAm (SecondOver a.map) π₂ v₂ _ _ hj₂).inv.as.app
          T).toNatTrans.app ⟨⟨(ObjectProperty.FullSubcategory.obj W).hom.hom.app T.as x.down.as⟩⟩),
        congrArg (fun m => (m.as.app T).toNatTrans.app ⟨⟨(ObjectProperty.FullSubcategory.obj W).hom.hom.app T.as x.down.as⟩⟩)
          (relativeCechSideCell hX a Am eAm (SecondOver a.map) π₂ v₂ _ _ hj₂).hom_inv_id,
        congrArg (fun m => (m.as.app T).toNatTrans.app ⟨⟨(ObjectProperty.FullSubcategory.obj W).hom.hom.app T.as x.down.as⟩⟩)
          (relativeCechSideCell hX a Am eAm (SecondOver a.map) π₂ v₂ _ _ hj₂).inv_hom_id⟩
    exact heq_of_iso_comp_heq _ _ _ (congrArg (fun q : (ObjectProperty.FullSubcategory.obj W).left ⟶ V.V =>
      ((SpaceMap q.hom ≫ V.v).app T).toFunctor.obj x) hfst) hmid
  have hsigma : (⟨(F.map μ₁.op k₁).liftedMap, (F.map μ₁.op k₁).comparison⟩ :
        Σ φ : (ObjectProperty.FullSubcategory.obj Y).left ⟶ V.V,
          relativeCechEtaleObjectAugmentation hX IdX (stackIdentity_isRepresentable X) a Y ≅
            SpaceMap φ.hom ≫ V.v) =
      ⟨(F.map μ₂.op k₂).liftedMap, (F.map μ₂.op k₂).comparison⟩ :=
    relativeCechAugmentationSigma_ext (B₀ := fun φ : (ObjectProperty.FullSubcategory.obj Y).left ⟶ V.V => SpaceMap φ.hom ≫ V.v) _ _
      hfst hcomp
  exact congrArg (fun p : Σ φ : (ObjectProperty.FullSubcategory.obj Y).left ⟶ V.V,
        relativeCechEtaleObjectAugmentation hX IdX (stackIdentity_isRepresentable X) a Y ≅
          SpaceMap φ.hom ≫ V.v =>
      (⟨p.1, p.2⟩ : relativeCechEtaleLift hX IdX (stackIdentity_isRepresentable X) a Y V)) hsigma

end Lifts
end HodgeAtoms.Stack
