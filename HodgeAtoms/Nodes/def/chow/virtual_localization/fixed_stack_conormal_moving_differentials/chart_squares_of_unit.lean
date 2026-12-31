module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_postcomposition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.unit_square_chase

/-!
# A square of section pairs from the unit section

Two maps `p` and `a` from `X'` to a separated stack `X` which retract the same map `u : X ⟶ X'`, and two
squares over `i : F ⟶ X` which agree along the unit. If section pairs on a chart with scheme `G ×_S U`
match along the square of `p`, and the two section pairs over `p` and `a` agree at the unit section, then
the section pairs match along the square of `a`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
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

/-- The chase of `fix_eq_of_before_eq` with values on a chart `v`. -/
private theorem chase_on_chart {A B P P' C : Type*} [Category A] [Category B] [Category P]
    [Category P'] [Category C] [IsGroupoid B] [IsGroupoid C] {i : A ⥤ B} {pA : P ⥤ A}
    {j : P ⥤ P'} {p a : P' ⥤ B} {u : B ⥤ P'} (hp : p.Faithful) (v : C ⥤ B)
    (before : pA ⋙ i ⟶ j ⋙ p) (fix : pA ⋙ i ⟶ j ⋙ a)
    (ηp : u ⋙ p ⟶ 𝟭 B) (ηa : u ⋙ a ⟶ 𝟭 B) {q q' : P} {b : B} (μ : q ≅ q')
    (c : j.obj q' ⟶ u.obj b)
    (hunit : before.app q' ≫ p.map c ≫ ηp.app b = fix.app q' ≫ a.map c ≫ ηa.app b)
    {y : B} {r : P'} (ν : r ≅ u.obj y) {k₀ k₁ k₂ : C} (s₀ : y ≅ v.obj k₁) (t₀ : y ≅ v.obj k₂)
    {s : v.obj k₁ ⟶ p.obj r} {t : v.obj k₂ ⟶ a.obj r}
    (hs : (s₀.hom ≫ s) ≫ p.map ν.hom ≫ ηp.app y = 𝟙 y)
    (ht : (t₀.hom ≫ t) ≫ a.map ν.hom ≫ ηa.app y = 𝟙 y)
    (d : k₁ ⟶ k₂) (hd : s₀.hom ≫ v.map d = t₀.hom)
    (τ : r ⟶ j.obj q) (l : v.obj k₀ ⟶ i.obj (pA.obj q)) (d₀ : k₀ ⟶ k₁)
    (hl : l ≫ before.app q = v.map d₀ ≫ s ≫ p.map τ) :
    ∃ d' : k₀ ⟶ k₂, l ≫ fix.app q = v.map d' ≫ t ≫ a.map τ := by
  have := hp
  have h := fix_eq_of_before_eq before fix ηp ηa μ c hunit ν hs ht τ
    (s₀.hom ≫ v.map (inv d₀) ≫ l) (by
      rw [Category.assoc, Category.assoc, hl, ← v.map_comp_assoc, IsIso.inv_hom_id, v.map_id,
        Category.id_comp, Category.assoc])
  refine ⟨d₀ ≫ d, ?_⟩
  rw [← hd] at h
  simp only [Category.assoc] at h
  have h' := (cancel_epi _).mp h
  rw [v.map_comp, Category.assoc, ← h', ← v.map_comp_assoc, IsIso.hom_inv_id, v.map_id,
    Category.id_comp]

/-- Let `V` be an affine chart of a separated Deligne-Mumford stack `X` and let `G` be a split torus.
If section pairs on a chart with scheme `G ×_S U` match along the square with cell `before`, whose map
`p` to `X` is faithful, and at the unit section the section pairs over `p` and `a` are both inverse to the
retractions, then they match along the square with cell `fix`. -/
theorem isSectionPairSquare_of_unit {S : Scheme.{u}} {G : Grp (Over S)} (hG : IsSplitTorusOver G)
    {X : FppfSliceStack S} {F F' X' : StackInGroupoids.{u}}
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
    {Q : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (U : Over S)
    (L : StackInGroupoids.Hom (schemeStack (pullback G.X.hom U.hom)) F')
    (hL : IsRepresentableWith (HoldsViaSome @Etale) L)
    (σ : (sectionPairPresheaf i V.object hX hF).obj (op Q))
    (τ : (sectionPairPresheaf g Q hF hF').obj
      (op ⟨AlgSpace.ofScheme.obj (pullback G.X.hom U.hom), L, hL⟩))
    (σ₁ : (sectionPairPresheaf p V.object hX hX').obj (op V'))
    (σ₂ : (sectionPairPresheaf a V.object hX hX').obj (op V'))
    (τ' : (sectionPairPresheaf j V' hX' hF').obj
      (op ⟨AlgSpace.ofScheme.obj (pullback G.X.hom U.hom), L, hL⟩))
    {w₁ w₂ : pullback G.X.hom U.hom ⟶ V.U}
    (hw₁ : τ.1 ≫ σ.1 = AlgSpace.ofScheme.map w₁ ≫ V.chart.inv)
    (hw₂ : τ'.1 ≫ σ₂.1 = AlgSpace.ofScheme.map w₂ ≫ V.chart.inv)
    (hsq : IsSectionPairSquare hF hX hF' hX' i p g j before σ τ σ₁ τ')
    (e : U.left ⟶ pullback G.X.hom U.hom)
    (he₁ : e ≫ pullback.fst _ _ = U.hom ≫ (MonObj.one (X := G.X)).left)
    (he₂ : e ≫ pullback.snd _ _ = 𝟙 U.left)
    (x : F.toSchPseudofunctor.obj ⟨op U.left⟩)
    (μ : (L.app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e)) ≅
      (uF.app ⟨op U.left⟩).toFunctor.obj x)
    (y : (OnBase X).X.toSchPseudofunctor.obj ⟨op U.left⟩)
    (r : (ofAlgSpace V'.V).toSchPseudofunctor.obj ⟨op U.left⟩)
    (hr : r = ((ofPresheafHom τ'.1.hom).app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e)))
    (ν : (V'.v.app ⟨op U.left⟩).toFunctor.obj r ≅ (uX.app ⟨op U.left⟩).toFunctor.obj y)
    (s₀ : y ≅ (V.object.v.app ⟨op U.left⟩).toFunctor.obj
      (((ofPresheafHom σ₁.1.hom).app ⟨op U.left⟩).toFunctor.obj r))
    (t₀ : y ≅ (V.object.v.app ⟨op U.left⟩).toFunctor.obj
      (((ofPresheafHom σ₂.1.hom).app ⟨op U.left⟩).toFunctor.obj r))
    (d : ((ofPresheafHom σ₁.1.hom).app ⟨op U.left⟩).toFunctor.obj r ⟶
      ((ofPresheafHom σ₂.1.hom).app ⟨op U.left⟩).toFunctor.obj r)
    (hd : s₀.hom ≫ (V.object.v.app ⟨op U.left⟩).toFunctor.map d = t₀.hom)
    (hs : (s₀.hom ≫ (σ₁.2.hom.as.app ⟨op U.left⟩).toNatTrans.app r) ≫
      (p.app ⟨op U.left⟩).toFunctor.map ν.hom ≫
        (ηp.hom.as.app ⟨op U.left⟩).toNatTrans.app y = 𝟙 y)
    (ht : (t₀.hom ≫ (σ₂.2.hom.as.app ⟨op U.left⟩).toNatTrans.app r) ≫
      (a.app ⟨op U.left⟩).toFunctor.map ν.hom ≫
        (ηa.hom.as.app ⟨op U.left⟩).toNatTrans.app y = 𝟙 y) :
    w₁ = w₂ ∧ IsSectionPairSquare hF hX hF' hX' i a g j fix σ τ σ₂ τ' := by
  subst hr
  let W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (pullback G.X.hom U.hom), L, hL⟩
  let s : (sectionPairPresheaf (j.vcomp a) V.object hX hF').obj (op W) :=
    ⟨(etaleCompositeSectionPair i g hX hF hF' V.object Q W σ τ).1,
      (etaleCompositeSectionPair i g hX hF hF' V.object Q W σ τ).2 ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v fix⟩
  let t : (sectionPairPresheaf (j.vcomp a) V.object hX hF').obj (op W) :=
    etaleCompositeSectionPair a j hX hX' hF' V.object V' W σ₂ τ'
  have hst : s = t := by
    refine sectionPair_ext_of_unit hG (j.vcomp a) hX hF' hsep V hV U L hL s t hw₁ hw₂ e he₁ he₂ ?_
    let T : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op U.left⟩
    let k : (ofAlgSpace W.V).toSchPseudofunctor.obj T := ULift.up (Discrete.mk e)
    obtain ⟨d₀, hd₀⟩ := (isSectionPairSquare_iff_points hF hX hF' hX' i p g j before σ τ σ₁ τ').mp
      hsq T k
    obtain ⟨d', hd'⟩ := chase_on_chart (hfaith T) (V.object.v.app T).toFunctor
      (before.hom.as.app T).toNatTrans (fix.hom.as.app T).toNatTrans (ηp.hom.as.app T).toNatTrans
      (ηa.hom.as.app T).toNatTrans μ
      ((cu.hom.as.app T).toNatTrans.app x) (hunit T x) ν s₀ t₀ hs ht d
      hd ((τ'.2.hom.as.app T).toNatTrans.app k)
      ((σ.2.hom.as.app T).toNatTrans.app (((ofPresheafHom τ.1.hom).app T).toFunctor.obj k) ≫
        (i.app T).toFunctor.map ((τ.2.hom.as.app T).toNatTrans.app k)) d₀ hd₀
    have hl : (s.2.hom.as.app T).toNatTrans.app k =
        ((σ.2.hom.as.app T).toNatTrans.app (((ofPresheafHom τ.1.hom).app T).toFunctor.obj k) ≫
          (i.app T).toFunctor.map ((τ.2.hom.as.app T).toNatTrans.app k)) ≫
          (fix.hom.as.app T).toNatTrans.app ((W.v.app T).toFunctor.obj k) :=
      congrArg (· ≫ (fix.hom.as.app T).toNatTrans.app ((W.v.app T).toFunctor.obj k))
        (etaleCompositeSectionPair_snd_app i g hX hF hF' V.object Q W σ τ T k)
    have hr := etaleCompositeSectionPair_snd_app a j hX hX' hF' V.object V' W σ₂ τ' T k
    exact ⟨d', hl.trans (hd'.trans (congrArg (_ ≫ ·) hr.symm))⟩
  have h1 : AlgSpace.ofScheme.map w₁ ≫ V.chart.inv = AlgSpace.ofScheme.map w₂ ≫ V.chart.inv :=
    hw₁.symm.trans ((congrArg Sigma.fst hst).trans hw₂)
  exact ⟨AlgSpace.ofScheme.map_injective ((cancel_mono _).mp h1),
    (isSectionPairSquare_iff hF hX hF' hX' i a g j fix σ τ σ₂ τ').mpr hst⟩

end HodgeAtoms
