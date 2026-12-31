module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_squares_of_unit
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.normalized_cells
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

/-!
# Section pairs over a projection and over an action map

Let `p` and `a` be two retractions of a map `uX : X ⟶ X'`, and let two squares over `i : F ⟶ X` agree
along the unit. Charts of `X'` and `F'` with section pairs over `p` have, after a correction of the
2-isomorphism over `a`, matching section pairs along both squares.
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

/-- Maps of algebraic spaces with the same composite have the same composite as maps of stacks. -/
theorem ofPresheafHom_algSpace_comp_eq {A B B' C : AlgSpace.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A ⟶ B'} {g' : B' ⟶ C} (h : f ≫ g = f' ≫ g') :
    Pseudofunctor.StrongTrans.vcomp (ofPresheafHom f.hom) (ofPresheafHom g.hom) =
      Pseudofunctor.StrongTrans.vcomp (ofPresheafHom f'.hom) (ofPresheafHom g'.hom) := by
  apply strongTrans_eq_of_pt
  intro T k
  exact congrArg (fun m : A ⟶ C => m.hom.app (op T) k.down.as) h

/-- A map of algebraic spaces and a retraction of it compose to the identity as maps of stacks. -/
theorem ofPresheafHom_algSpace_retraction {A B : AlgSpace.{u}} {f : A ⟶ B} {g : B ⟶ A}
    (h : f ≫ g = 𝟙 A) :
    Pseudofunctor.StrongTrans.vcomp (ofPresheafHom f.hom) (ofPresheafHom g.hom) =
      Pseudofunctor.StrongTrans.id (ofAlgSpace A).toSchPseudofunctor := by
  apply strongTrans_eq_of_pt
  intro T k
  exact congrArg (fun m : A ⟶ A => m.hom.app (op T) k.down.as) h

/-- Let `V` be an affine chart of a separated Deligne-Mumford stack `X`, let `G` be a split torus, and
let `p` and `a` be retractions of `uX : X ⟶ X'` with squares `before` and `fix` over `i : F ⟶ X` which
agree along the unit. Section pairs `σ`, `τ`, `σ₁`, `σ₂` on charts, where the chart of `F'` has scheme
`G ×_S U`, can be completed to matching section pairs along both squares, after a change of the
2-isomorphism of `σ₂`. -/
theorem exists_matching_sectionPairs {S : Scheme.{u}} {G : Grp (Over S)} (hG : IsSplitTorusOver G)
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
    (gl : AlgSpace.ofScheme.obj (pullback G.X.hom U.hom) ⟶ V'.V) (hgl : gl ≫ σ₁.1 = τ.1 ≫ σ.1)
    (eV : V.object.V ⟶ V'.V) (heV₁ : eV ≫ σ₁.1 = 𝟙 _) (heV₂ : eV ≫ σ₂.1 = 𝟙 _)
    (hlift₁ : ∀ α : Cell(ofAlgSpace V.object.V, (OnBase X).X;
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom eV.hom) V'.v).vcomp p,
        (V.object.v.vcomp uX).vcomp p),
      ∃ ν : Cell(ofAlgSpace V.object.V, X';
          Pseudofunctor.StrongTrans.vcomp (ofPresheafHom eV.hom) V'.v, V.object.v.vcomp uX),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν p = α)
    (hlift₂ : ∀ α : Cell(schemeStack (pullback G.X.hom U.hom), (OnBase X).X;
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom gl.hom) V'.v).vcomp p, (L.vcomp j).vcomp p),
      ∃ ν : Cell(schemeStack (pullback G.X.hom U.hom), X';
          Pseudofunctor.StrongTrans.vcomp (ofPresheafHom gl.hom) V'.v, L.vcomp j),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν p = α)
    {w₁ w₂ : pullback G.X.hom U.hom ⟶ V.U}
    (hw₁ : τ.1 ≫ σ.1 = AlgSpace.ofScheme.map w₁ ≫ V.chart.inv)
    (hw₂ : gl ≫ σ₂.1 = AlgSpace.ofScheme.map w₂ ≫ V.chart.inv)
    (e : U.left ⟶ pullback G.X.hom U.hom)
    (he₁ : e ≫ pullback.fst _ _ = U.hom ≫ (MonObj.one (X := G.X)).left)
    (he₂ : e ≫ pullback.snd _ _ = 𝟙 U.left)
    (x : F.toSchPseudofunctor.obj ⟨op U.left⟩)
    (μ : (L.app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e)) ≅
      (uF.app ⟨op U.left⟩).toFunctor.obj x)
    (k : (ofAlgSpace V.object.V).toSchPseudofunctor.obj ⟨op U.left⟩)
    (hk : ((ofPresheafHom eV.hom).app ⟨op U.left⟩).toFunctor.obj k =
      ((ofPresheafHom gl.hom).app ⟨op U.left⟩).toFunctor.obj (ULift.up (Discrete.mk e))) :
    w₁ = w₂ ∧
      ∃ (σ₂' : (sectionPairPresheaf a V.object hX hX').obj (op V'))
        (τ' : (sectionPairPresheaf j V' hX' hF').obj
          (op ⟨AlgSpace.ofScheme.obj (pullback G.X.hom U.hom), L, hL⟩)),
        σ₂'.1 = σ₂.1 ∧ τ'.1 = gl ∧
          IsSectionPairSquare hF hX hF' hX' i p g j before σ τ σ₁ τ' ∧
            IsSectionPairSquare hF hX hF' hX' i a g j fix σ τ σ₂' τ' := by
  let κ₁ := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
    (ofPresheafHom_algSpace_retraction heV₁)
  let κ₂ := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
    (ofPresheafHom_algSpace_retraction heV₂)
  let κ₃ := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
    (ofPresheafHom_algSpace_comp_eq hgl)
  obtain ⟨ν, hν⟩ := exists_cell_along_section (Y := ofAlgSpace V.object.V) (K := ofAlgSpace V'.V)
    V.object.v (ofPresheafHom eV.hom) (ofPresheafHom σ₁.1.hom) V'.v p uX ηp σ₁.2 κ₁ hlift₁
  obtain ⟨θ, hθ⟩ := exists_normalized_cell (Y := ofAlgSpace V.object.V) (K := ofAlgSpace V'.V)
    V.object.v (ofPresheafHom eV.hom) (ofPresheafHom σ₂.1.hom) V'.v a uX ηa σ₂.2 κ₂ ν
  obtain ⟨τ₂, hτ₂⟩ := exists_cell_over_square (Y := ofAlgSpace V.object.V)
    (YU := ofAlgSpace Q.V) (K := ofAlgSpace V'.V)
    (K' := schemeStack (pullback G.X.hom U.hom)) i p g j before V.object.v Q.v (ofPresheafHom σ.1.hom)
    (ofPresheafHom τ.1.hom) (ofPresheafHom gl.hom) (ofPresheafHom σ₁.1.hom) L V'.v σ.2 τ.2 σ₁.2 κ₃
    hlift₂
  let σ₂' : (sectionPairPresheaf a V.object hX hX').obj (op V') := ⟨σ₂.1, θ⟩
  let τ' : (sectionPairPresheaf j V' hX' hF').obj
    (op ⟨AlgSpace.ofScheme.obj (pullback G.X.hom U.hom), L, hL⟩) := ⟨gl, τ₂⟩
  have hsq : IsSectionPairSquare hF hX hF' hX' i p g j before σ τ σ₁ τ' :=
    (isSectionPairSquare_iff_points hF hX hF' hX' i p g j before σ τ σ₁ τ').mpr
      fun T k => ⟨(κ₃.inv.as.app T).toNatTrans.app k, hτ₂ T k⟩
  let T : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op U.left⟩
  have h := isSectionPairSquare_of_unit hG hF hX hF' hX' hsep i p a g j hfaith before fix uF uX cu ηp
    ηa hunit V hV U L hL σ τ σ₁ σ₂' τ' hw₁ hw₂ hsq e he₁ he₂ x μ ((V.object.v.app T).toFunctor.obj k)
    (((ofPresheafHom eV.hom).app T).toFunctor.obj k) hk
    (asIso ((ν.hom.as.app T).toNatTrans.app k))
    (asIso ((V.object.v.app T).toFunctor.map ((κ₁.inv.as.app T).toNatTrans.app k)))
    (asIso ((V.object.v.app T).toFunctor.map ((κ₂.inv.as.app T).toNatTrans.app k)))
    ((κ₁.hom.as.app T).toNatTrans.app k ≫ (κ₂.inv.as.app T).toNatTrans.app k)
    (((V.object.v.app T).toFunctor.map_comp _ _).symm.trans
      (congrArg (V.object.v.app T).toFunctor.map (hom_ofAlgSpace_eq _ _)))
    ((Category.assoc _ _ _).trans (hν T k)) ((Category.assoc _ _ _).trans (hθ T k))
  exact ⟨h.1, σ₂', τ', rfl, rfl, hsq, h.2⟩

end HodgeAtoms
