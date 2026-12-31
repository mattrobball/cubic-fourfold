module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_squares_of_unit
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.matching_section_pairs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_points

/-!
# Matching section pairs from maps of schemes

The section pairs which compare a projection and an action map on charts, when the charts of the
products are given by schemes and the maps between them by maps of schemes.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Two maps of schemes followed by a map of algebraic spaces. -/
private theorem ofScheme_map_comp_assoc {A B C : Scheme.{u}} {V : AlgSpace.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (χ : AlgSpace.ofScheme.obj C ⟶ V) :
    AlgSpace.ofScheme.map f ≫ AlgSpace.ofScheme.map g ≫ χ = AlgSpace.ofScheme.map (f ≫ g) ≫ χ := by
  rw [Functor.map_comp, Category.assoc]

/-- A section of a map of schemes, read on an algebraic space isomorphic to the scheme. -/
private theorem ofScheme_section_comp {A C : Scheme.{u}} {V : AlgSpace.{u}}
    (χ : V ≅ AlgSpace.ofScheme.obj C) {s : C ⟶ A} {m : A ⟶ C} (h : s ≫ m = 𝟙 C) :
    (χ.hom ≫ AlgSpace.ofScheme.map s) ≫ AlgSpace.ofScheme.map m ≫ χ.inv = 𝟙 V := by
  rw [Category.assoc, ofScheme_map_comp_assoc, h, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]

/-- The values of a section, read on an algebraic space isomorphic to the scheme. -/
private theorem ofScheme_section_point {A C T : Scheme.{u}} {V : AlgSpace.{u}}
    (χ : V ≅ AlgSpace.ofScheme.obj C) (s : C ⟶ A) (t : T ⟶ C) (e : T ⟶ A) (h : t ≫ s = e) :
    ((ofPresheafHom (χ.hom ≫ AlgSpace.ofScheme.map s).hom).app ⟨op T⟩).toFunctor.obj
        (((ofPresheafHom χ.inv.hom).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t))) =
      (ULift.up (Discrete.mk e) : (schemeStack A).toSchPseudofunctor.obj ⟨op T⟩) := by
  subst h
  exact congrArg (fun m : T ⟶ A =>
      (ULift.up (Discrete.mk m) : (schemeStack A).toSchPseudofunctor.obj ⟨op T⟩))
    (congrArg (fun m : AlgSpace.ofScheme.obj C ⟶ AlgSpace.ofScheme.obj A => m.hom.app (op T) t)
      (Iso.inv_hom_id_assoc χ (AlgSpace.ofScheme.map s)))

/-- Let `p` and `a` be retractions of `uX : X ⟶ X'` with squares over `i : F ⟶ X` which agree along the
unit. Let `V`, `Q`, `K`, `L` be charts of `X`, `F`, `X'`, `F'`, given by schemes, the last one being
`G ×_S U`, with maps of schemes over `p`, `a`, `g` and `i`, a common section of the maps over `p` and
`a`, and a map `gl` over the first square. Then `gl` also lies over the second square, and the maps
underlie matching section pairs along both squares. -/
theorem exists_sectionPairs_of_scheme_maps {S : Scheme.{u}} {G : Grp (Over S)}
    (hG : IsSplitTorusOver G) {X : FppfSliceStack S} {F F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford (OnBase X).X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase X))
    (i : StackInGroupoids.Hom F (OnBase X).X) (p a : StackInGroupoids.Hom X' (OnBase X).X)
    (g : StackInGroupoids.Hom F' F) (j : StackInGroupoids.Hom F' X')
    (hfaith : ∀ T, (p.app T).toFunctor.Faithful)
    (before : Cell(F', (OnBase X).X; g.vcomp i, j.vcomp p))
    (fix : Cell(F', (OnBase X).X; g.vcomp i, j.vcomp a))
    (uF : StackInGroupoids.Hom F F') (uX : StackInGroupoids.Hom (OnBase X).X X')
    (cu : Cell(F, X'; uF.vcomp j, i.vcomp uX))
    (ηp : Cell((OnBase X).X, (OnBase X).X; uX.vcomp p,
      Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor))
    (ηa : Cell((OnBase X).X, (OnBase X).X; uX.vcomp a,
      Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor))
    (hunit : ∀ T (x : F.toSchPseudofunctor.obj T),
      (before.hom.as.app T).toNatTrans.app ((uF.app T).toFunctor.obj x) ≫
          (p.app T).toFunctor.map ((cu.hom.as.app T).toNatTrans.app x) ≫
            (ηp.hom.as.app T).toNatTrans.app ((i.app T).toFunctor.obj x) =
        (fix.hom.as.app T).toNatTrans.app ((uF.app T).toFunctor.obj x) ≫
          (a.app T).toFunctor.map ((cu.hom.as.app T).toNatTrans.app x) ≫
            (ηa.hom.as.app T).toNatTrans.app ((i.app T).toFunctor.obj x))
    (V : SchemeChartEtaleObjectData (OnBase X).X.toSchPseudofunctor) (hV : IsAffine V.U)
    (Q : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (σ : ((sectionPairFunctor i hX hF).obj V.object).obj.obj (op Q.object)) (incl : Q.U ⟶ V.U)
    (hincl : Q.chart.inv ≫ σ.1 = AlgSpace.ofScheme.map incl ≫ V.chart.inv) (U : Over S)
    (L : StackInGroupoids.Hom (schemeStack (G.X ⊗ U).left) F')
    (hL : IsRepresentableWith (HoldsViaSome @Etale) L) {P : Scheme.{u}}
    (K : StackInGroupoids.Hom (schemeStack P) X') (hK : IsRepresentableWith (HoldsViaSome @Etale) K)
    (q : (G.X ⊗ U).left ⟶ Q.U)
    (cg : Cell(schemeStack (G.X ⊗ U).left, F; (ofPresheafHom (yoneda.map q)).vcomp Q.toX, L.vcomp g))
    (m₁ m₂ : P ⟶ V.U)
    (cp : Cell(schemeStack P, (OnBase X).X; (ofPresheafHom (yoneda.map m₁)).vcomp V.toX, K.vcomp p))
    (ca : Cell(schemeStack P, (OnBase X).X; (ofPresheafHom (yoneda.map m₂)).vcomp V.toX, K.vcomp a))
    (gl : (G.X ⊗ U).left ⟶ P) (hgl : gl ≫ m₁ = q ≫ incl)
    (s : V.U ⟶ P) (hs₁ : s ≫ m₁ = 𝟙 V.U) (hs₂ : s ≫ m₂ = 𝟙 V.U)
    (hlift₁ : ∀ α : Cell(ofAlgSpace V.object.V, (OnBase X).X;
        (Pseudofunctor.StrongTrans.vcomp
          (ofPresheafHom (V.chart.hom ≫ AlgSpace.ofScheme.map s).hom) K).vcomp p,
        (V.object.v.vcomp uX).vcomp p),
      ∃ ν : Cell(ofAlgSpace V.object.V, X'; Pseudofunctor.StrongTrans.vcomp
          (ofPresheafHom (V.chart.hom ≫ AlgSpace.ofScheme.map s).hom) K, V.object.v.vcomp uX),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν p = α)
    (hlift₂ : ∀ α : Cell(schemeStack (G.X ⊗ U).left, (OnBase X).X;
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (AlgSpace.ofScheme.map gl).hom) K).vcomp p,
        (L.vcomp j).vcomp p),
      ∃ ν : Cell(schemeStack (G.X ⊗ U).left, X';
          Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (AlgSpace.ofScheme.map gl).hom) K, L.vcomp j),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν p = α)
    (e : U.left ⟶ (G.X ⊗ U).left)
    (he₁ : e ≫ (fst G.X U).left = U.hom ≫ (MonObj.one (X := G.X)).left)
    (he₂ : e ≫ (snd G.X U).left = 𝟙 U.left)
    (x : F.toSchPseudofunctor.obj ⟨op U.left⟩)
    (μ : (L.app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e)) ≅
      (uF.app ⟨op U.left⟩).toFunctor.obj x)
    (t : U.left ⟶ V.U) (ht : t ≫ s = e ≫ gl) {H : Scheme.{u}}
    (rX : StackInGroupoids.Hom X' (schemeStack H)) (rF : StackInGroupoids.Hom F' (schemeStack H))
    (gX : P ⟶ H) (gF : (G.X ⊗ U).left ⟶ H)
    (cX : Cell(schemeStack P, schemeStack H; K.vcomp rX, ofPresheafHom (yoneda.map gX)))
    (cF : Cell(schemeStack (G.X ⊗ U).left, schemeStack H; L.vcomp rF, ofPresheafHom (yoneda.map gF)))
    (hbij : ∀ τ : (sectionPairPresheaf g Q.object hF hF').obj
        (op ⟨AlgSpace.ofScheme.obj (G.X ⊗ U).left, L, hL⟩),
      τ.1 = AlgSpace.ofScheme.map q ≫ Q.chart.inv →
      ∀ W' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor,
        Function.Bijective (fun b : W' ⟶ ⟨AlgSpace.ofScheme.obj (G.X ⊗ U).left, L, hL⟩ =>
          (sectionPairPresheaf g Q.object hF hF').map b.op τ)) :
    gl ≫ m₂ = q ≫ incl ∧
    ∃ (QF : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
      (QX : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
      (eF : QF.V ≅ AlgSpace.ofScheme.obj (G.X ⊗ U).left) (eX : QX.V ≅ AlgSpace.ofScheme.obj P)
      (τ : ((sectionPairFunctor g hF hF').obj Q.object).obj.obj (op QF))
      (σ₁ : ((sectionPairFunctor p hX hX').obj V.object).obj.obj (op QX))
      (σ₂ : ((sectionPairFunctor a hX hX').obj V.object).obj.obj (op QX))
      (τ' : ((sectionPairFunctor j hX' hF').obj QX).obj.obj (op QF)),
      (∀ W' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor,
        Function.Bijective (fun b : W' ⟶ QF =>
          ((sectionPairFunctor g hF hF').obj Q.object).obj.map b.op τ)) ∧
      Nonempty (Cell(ofAlgSpace QX.V, schemeStack H; QX.v.vcomp rX,
        ofPresheafHom (eX.hom.hom ≫ yoneda.map gX))) ∧
      Nonempty (Cell(ofAlgSpace QF.V, schemeStack H; QF.v.vcomp rF,
        ofPresheafHom (eF.hom.hom ≫ yoneda.map gF))) ∧
      σ₁.1 = eX.hom ≫ AlgSpace.ofScheme.map m₁ ≫ V.chart.inv ∧
      σ₂.1 = eX.hom ≫ AlgSpace.ofScheme.map m₂ ≫ V.chart.inv ∧
      τ'.1 = eF.hom ≫ AlgSpace.ofScheme.map gl ≫ eX.inv ∧
      IsSectionPairSquare hF hX hF' hX' i p g j before σ τ σ₁ τ' ∧
      IsSectionPairSquare hF hX hF' hX' i a g j fix σ τ σ₂ τ' := by
  let QF : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (G.X ⊗ U).left, L, hL⟩
  let QX : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj P, K, hK⟩
  let τ : (sectionPairPresheaf g Q.object hF hF').obj (op QF) :=
    ⟨AlgSpace.ofScheme.map q ≫ Q.chart.inv,
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (vcomp_chart_inv Q q).symm ≪≫ cg⟩
  let σ₁ : (sectionPairPresheaf p V.object hX hX').obj (op QX) :=
    ⟨AlgSpace.ofScheme.map m₁ ≫ V.chart.inv,
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (vcomp_chart_inv V m₁).symm ≪≫ cp⟩
  let σ₂ : (sectionPairPresheaf a V.object hX hX').obj (op QX) :=
    ⟨AlgSpace.ofScheme.map m₂ ≫ V.chart.inv,
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (vcomp_chart_inv V m₂).symm ≪≫ ca⟩
  have hw₁ : (AlgSpace.ofScheme.map q ≫ Q.chart.inv) ≫ σ.1 =
      AlgSpace.ofScheme.map (q ≫ incl) ≫ V.chart.inv := by
    rw [Category.assoc, hincl, ofScheme_map_comp_assoc]
  have hgl' : AlgSpace.ofScheme.map gl ≫ AlgSpace.ofScheme.map m₁ ≫ V.chart.inv =
      (AlgSpace.ofScheme.map q ≫ Q.chart.inv) ≫ σ.1 := by
    rw [hw₁, ofScheme_map_comp_assoc, hgl]
  have h := exists_matching_sectionPairs hG hF hX hF' hX' hsep i p a g j hfaith before fix uF uX cu ηp
    ηa hunit V hV (Q := Q.object) (V' := QX) U L hL σ τ σ₁ σ₂ (AlgSpace.ofScheme.map gl) hgl'
    (V.chart.hom ≫ AlgSpace.ofScheme.map s) (ofScheme_section_comp V.chart hs₁)
    (ofScheme_section_comp V.chart hs₂) hlift₁ hlift₂ (w₁ := q ≫ incl) (w₂ := gl ≫ m₂) hw₁
    (ofScheme_map_comp_assoc gl m₂ V.chart.inv) e he₁ he₂ x μ
    (((ofPresheafHom V.chart.inv.hom).app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk t)))
    (ofScheme_section_point V.chart s t (e ≫ gl) ht)
  refine ⟨h.1.symm, ?_⟩
  refine Exists.elim h.2 fun σ₂' h => ?_
  refine Exists.elim h fun τ' h => ?_
  exact ⟨QF, QX, Iso.refl _, Iso.refl _, τ, σ₁, σ₂', τ', hbij τ rfl,
    ⟨cX ≪≫ eqToIso (congrArg ofPresheafHom (Category.id_comp _).symm)⟩,
    ⟨cF ≪≫ eqToIso (congrArg ofPresheafHom (Category.id_comp _).symm)⟩,
    (Category.id_comp _).symm, h.1.trans (Category.id_comp _).symm,
    h.2.1.trans ((Category.id_comp _).trans (Category.comp_id _)).symm, h.2.2.1, h.2.2.2⟩

end HodgeAtoms
