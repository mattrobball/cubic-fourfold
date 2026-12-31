module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.chart_product
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import all HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.inverse_image_exact.chart_product

/-!
# Chart product API: the presheaf pullback (step 1 for `inverse_image_exact`)

Transport lemmas for `inverseImageChartProductData`: uniqueness of site arrows over `X`
with given underlying map, and the pullback square of underlying presheaves over `X.obj`,
obtained by pasting the scheme pullback square over `X` with the chart isomorphisms.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Two site arrows over `X` with equal underlying algebraic-space maps are equal:
the fibres over schemes are discrete, so the invertible modifications agree. -/
theorem inverseImageChartProductSiteHom_eq_of_φ_eq {X : AlgSpace.{u}}
    {U V : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor}
    {a b : EtaleSiteHom U V} (hab : a.φ = b.φ) : a = b := by
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ)
      (M N : (ofAlgSpace X).toSchPseudofunctor.obj ⟨C⟩), Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶
        (show ULift (Discrete _) from N).down))
  exact EtaleSiteHom.ext_α hab (fun C x => by
    cases a
    cases b
    dsimp at hab
    subst hab
    exact heq_of_eq ((hsub C _ _).elim _ _))

/-- The underlying presheaves of the chart product square over `X.obj` form a pullback
square: paste the scheme pullback square of the chart schemes over `X` with the two
chart isomorphisms. -/
theorem inverseImageChartProduct_isPullback {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    IsPullback (inverseImageChartProductFst A B).φ.hom
      (inverseImageChartProductSnd A B).φ.hom
      (homOfStrongTrans A.object.v) (homOfStrongTrans B.object.v) := by
  have hBiso : IsIso B.chart.inv.hom :=
    ⟨⟨B.chart.hom.hom, inverseImageChartProductIso_inv_hom_hom B.chart,
      inverseImageChartProductIso_hom_inv_hom B.chart⟩⟩
  have tB : IsPullback (inverseImageChartProductToX B) B.chart.inv.hom
      (𝟙 X.obj) (homOfStrongTrans B.object.v) :=
    @IsPullback.of_vert_isIso _ _ _ _ _ _ _ _ _ _ hBiso _
      ⟨by simp [inverseImageChartProductToX]⟩
  have paste1 : IsPullback (yoneda.map (inverseImageChartProductFstScheme A B))
      (inverseImageChartProductSndSpace A B).hom
      (inverseImageChartProductToX A) (homOfStrongTrans B.object.v) := by
    have h := (inverseImageChartProduct_isPullback_presheaf A B).paste_vert tB
    simpa only [Category.comp_id, inverseImageChartProductSndSpace_hom] using h
  have tA : IsPullback A.chart.inv.hom (inverseImageChartProductToX A)
      (homOfStrongTrans A.object.v) (𝟙 X.obj) :=
    IsPullback.of_horiz_isIso ⟨(CategoryTheory.Category.comp_id _).symm⟩
  have h := paste1.paste_horiz tA
  simp only [CategoryTheory.Category.comp_id] at h
  rw [inverseImageChartProductFst_φ_hom, inverseImageChartProductSnd_φ_hom]
  exact h

/-- For two stored charts `A`, `B` over an algebraic space `X` there is a stored chart
`P` over `X` with site arrows to `A` and `B` whose underlying presheaf maps form a
pullback square over `X.obj`. -/
theorem inverseImageChartProduct {X : AlgSpace.{u}}
    (A B : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    ∃ (P : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor)
      (fst : EtaleSiteHom P.object A.object)
      (snd : EtaleSiteHom P.object B.object),
      IsPullback fst.φ.hom snd.φ.hom
        (homOfStrongTrans A.object.v) (homOfStrongTrans B.object.v) :=
  ⟨inverseImageChartProductData A B, inverseImageChartProductFst A B,
    inverseImageChartProductSnd A B, inverseImageChartProduct_isPullback A B⟩

end HodgeAtoms.Stack
