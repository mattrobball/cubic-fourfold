module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient_public.chosenRelativeConeChartQuotient
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone.chart_change_source
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone.fibre_product_change_base
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childD_chartwiseNormalCone.total_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.cone_consequences
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.api
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence

/-!
# Chart equivalence over `U` from intrinsic cone descent

Given an equivalence `e : M ≃ X` of stacks over `S`, a fiberwise equivalence `s : A ⟶ K`
intertwining `πA : A ⟶ X` and `πK : K ⟶ M` via `e.inv`, and an intrinsic cone descent
realization for `K` over a cotangent normal-sheaf chart model for `e.hom ≫ p : M ⟶ B`, every
relative cone embedding chart `W` for `p : X ⟶ B` yields an equivalence of total categories
`(A ×_X U).CoGrothendieck ≌ (chosenRelativeConeChartQuotient hB a W).CoGrothendieck`
commuting with the projections to `Over W.U`.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Bicategory Opposite
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

/-- Extracting the projection compatibility over `c.U` from `chartClosedImmersionData`. -/
theorem nonempty_iso_forget_of_chartClosedImmersionData
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {Base : Scheme.{0}} {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p)
    (chartQ : LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1}) (Q : StackOver c.U)
    (eQ : Q.X.toSchPseudofunctor.CoGrothendieck ≌ chartQ.CoGrothendieck)
    (ι : Q.X.toSchPseudofunctor ⟶ (model.quotient c).X.toSchPseudofunctor)
    (hci : chartClosedImmersionData model c chartQ Q eQ ι) :
    Nonempty (eQ.functor ⋙ Pseudofunctor.CoGrothendieck.forget chartQ ≅
      Pseudofunctor.CoGrothendieck.map Q.toBase ⋙
        { obj := fun x => Over.mk (pt (yoneda.obj c.U) x.fiber)
          map := fun f => Over.homMk f.base (hom_eq (yoneda.obj c.U) f.fiber).symm
          map_id := fun _ => Over.OverMorphism.ext rfl
          map_comp := fun _ _ => Over.OverMorphism.ext rfl }) := by
  have h := (chartClosedImmersionData_iff model c chartQ Q eQ ι).mp hci
  rcases h with ⟨_, _, _, _, _, hobj, _, hmap, _⟩
  exact nonempty_iso_forget_of_base_eq Q chartQ eQ.functor hobj hmap

/-- From `realizesIntrinsicConeDescent`, every relative cone embedding chart `c` admits a
stack morphism `(C ×_X c.U) ⟶ (loc.Q c).X` inducing an equivalence on total categories and
commuting up to 2-isomorphism with the projections to `c.U`. -/
theorem realizesIntrinsicConeDescent_chart_equiv
    {Base : Scheme.{0}} {X S C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
    (chartModel : CotangentNormalSheafCharts p baseMap)
    (localInclusions : RelativeConeLocalInclusions chartModel)
    (πC : StackInGroupoids.Hom C X) (ι : StackInGroupoids.Hom C chartModel.normal)
    (actC : Cones.PointedContractingA1Action X C πC baseMap)
    (hdesc : realizesIntrinsicConeDescent.{0, 0} chartModel localInclusions πC ι actC)
    (c : RelativeConeEmbeddingChart p) :
    ∃ φ : (twoFibreProductStack πC c.toSource).toSchPseudofunctor ⟶
        (localInclusions.Q c).X.toSchPseudofunctor,
      (Pseudofunctor.CoGrothendieck.map φ).IsEquivalence ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (twoFibreProductStack πC c.toSource).toSchPseudofunctor)
          (G := (schemeStack c.U).toSchPseudofunctor))
        (φ.vcomp (localInclusions.Q c).toBase)
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} πC c.toSource)) := by
  exact Exists.elim hdesc fun incl h =>
    Exists.elim ((equivariantConeChartRestriction_iff incl c.toSource
      (chartModel.ground c) (chartModel.baseOver c) (localInclusions.j c)).mp (h.2.1 c))
      fun w hw =>
        ⟨w.eqLocal.φ,
          hw.1 ▸ coGrothendieckMap_isEquivalence w.equivalence.hom
            (fun T => bicategoryEquivalence_app_isEquivalence w.equivalence T),
          ⟨w.eqLocal.overX⟩⟩

/-- Transporting `IsRelativeConeChartQuotient` along an equality of smooth atlases. -/
theorem isRelativeConeChartQuotient_of_atlas_eq
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {hS₁ hS₂ : IsAlgebraicStack S} {c : RelativeConeEmbeddingChart p}
    {a₁ a₂ : SmoothAtlas S.toSchPseudofunctor} (ha : a₁ = a₂)
    {Q : LocallyDiscrete (Over c.U)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (h : IsRelativeConeChartQuotient hS₁ c a₁ Q) :
    IsRelativeConeChartQuotient hS₂ c a₂ Q := by
  subst ha
  exact h

/-- Composing a chain of two stack-morphism equivalences and a total-category equivalence over a
scheme `U`, and transporting the target pseudofunctor along an equality `hQ`. -/
theorem compose_chart_equivalences_over
    {U : Scheme.{0}}
    (A B QStack : StackInGroupoids.{0})
    (pA : A.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (pB : B.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (pQ : QStack.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (proj : (schemeStack U).toSchPseudofunctor.CoGrothendieck ⥤ Over U)
    (L : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (hL : (Pseudofunctor.CoGrothendieck.map L).IsEquivalence)
    (eLsnd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := A.toSchPseudofunctor) (G := (schemeStack U).toSchPseudofunctor)) (L.vcomp pB) pA)
    (φ : B.toSchPseudofunctor ⟶ QStack.toSchPseudofunctor)
    (hφ : (Pseudofunctor.CoGrothendieck.map φ).IsEquivalence)
    (eφ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := B.toSchPseudofunctor) (G := (schemeStack U).toSchPseudofunctor)) (φ.vcomp pQ) pB)
    (H₁ H₂ : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (hQ : H₁ = H₂)
    (eQ : QStack.toSchPseudofunctor.CoGrothendieck ≌ H₁.CoGrothendieck)
    (heQ : eQ.functor ⋙ Pseudofunctor.CoGrothendieck.forget H₁ ≅
      Pseudofunctor.CoGrothendieck.map pQ ⋙ proj) :
    ∃ E : A.toSchPseudofunctor.CoGrothendieck ≌ H₂.CoGrothendieck,
      Nonempty (E.functor ⋙ Pseudofunctor.CoGrothendieck.forget H₂ ≅
        Pseudofunctor.CoGrothendieck.map pA ⋙ proj) := by
  subst hQ
  let eL := (Pseudofunctor.CoGrothendieck.map L).asEquivalence
  let eW := (Pseudofunctor.CoGrothendieck.map φ).asEquivalence
  have hbase :
      (Pseudofunctor.CoGrothendieck.map L ⋙ Pseudofunctor.CoGrothendieck.map φ) ⋙
        Pseudofunctor.CoGrothendieck.map pQ ≅
      Pseudofunctor.CoGrothendieck.map pA :=
    Functor.associator (Pseudofunctor.CoGrothendieck.map L)
      (Pseudofunctor.CoGrothendieck.map φ)
      (Pseudofunctor.CoGrothendieck.map pQ) ≪≫
    Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map L)
      (eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq φ pQ).symm ≪≫
        coGrothendieckMapIso eφ) ≪≫
    eqToIso (Pseudofunctor.CoGrothendieck.map_comp_eq L pB).symm ≪≫
    coGrothendieckMapIso eLsnd
  refine ⟨(eL.trans eW).trans eQ, ⟨?_⟩⟩
  exact
    Functor.associator
      (Pseudofunctor.CoGrothendieck.map L ⋙ Pseudofunctor.CoGrothendieck.map φ)
      eQ.functor (Pseudofunctor.CoGrothendieck.forget H₁) ≪≫
    Functor.isoWhiskerLeft
      (Pseudofunctor.CoGrothendieck.map L ⋙ Pseudofunctor.CoGrothendieck.map φ)
      heQ ≪≫
    (Functor.associator
      (Pseudofunctor.CoGrothendieck.map L ⋙ Pseudofunctor.CoGrothendieck.map φ)
      (Pseudofunctor.CoGrothendieck.map pQ) proj).symm ≪≫
    Functor.isoWhiskerRight hbase proj

/-- In any bicategory, inserting the inverse counit of an equivalence `e : M ≃ X` yields a
canonical 2-isomorphism `u ≫ p ≅ (u ≫ e.inv) ≫ (e.hom ≫ p)`. -/
def bicatChangeSourceIso {𝓑 : Type*} [Bicategory 𝓑] {U M X B : 𝓑}
    (e : Bicategory.Equivalence M X) (u : U ⟶ X) (p : X ⟶ B) :
    u ≫ p ≅ (u ≫ e.inv) ≫ (e.hom ≫ p) :=
  whiskerRightIso (ρ_ u).symm p ≪≫
  whiskerRightIso (whiskerLeftIso u e.counit.symm) p ≪≫
  whiskerRightIso (α_ u e.inv e.hom).symm p ≪≫
  α_ (u ≫ e.inv) e.hom p

/-- Given an equivalence `e : M ≃ X` over `S`, a fiberwise equivalence `s : A ⟶ K` over `e.inv`,
and an intrinsic cone descent realization for `K` on a chart model for `e.hom ≫ p : M ⟶ B`
with target atlas `a`, every relative cone embedding chart `W` for `p` admits an equivalence
between the total category of `A ×_X U` and that of the chosen relative cone chart quotient
`Q_W`, commuting up to natural isomorphism with the projections to `Over W.U`. -/
theorem exists_chart_equivalence_of_descent {S : Scheme.{0}} {X M B : StackOver S}
    (e : Bicategory.Equivalence M.X.toSchPseudofunctor X.X.toSchPseudofunctor)
    (hB : IsAlgebraicStack B.X)
    (p : StackInGroupoids.Hom X.X B.X)
    (a : SmoothAtlas B.X.toSchPseudofunctor)
    {A K : StackInGroupoids.{0}}
    (πA : StackInGroupoids.Hom A X.X)
    (πK : StackInGroupoids.Hom K M.X)
    (s : StackInGroupoids.Hom A K)
    (hs : s.IsFiberwiseEquiv)
    (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := A.toSchPseudofunctor)
      (G := M.X.toSchPseudofunctor)) (s.vcomp πK) (πA.vcomp e.inv))
    (chartModel : CotangentNormalSheafCharts (e.hom ≫ p) M.toBase)
    (hatlas : chartModel.targetAtlas = a)
    (loc : RelativeConeLocalInclusions chartModel)
    (ι : StackInGroupoids.Hom K chartModel.normal)
    (act : Cones.PointedContractingA1Action M.X K πK M.toBase)
    (hdesc : realizesIntrinsicConeDescent.{0, 0} chartModel loc πK ι act)
    (W : RelativeConeEmbeddingChart p) :
    let chartProjection : (schemeStack W.U).toSchPseudofunctor.CoGrothendieck ⥤ Over W.U :=
      { obj := fun x => Over.mk (pt (yoneda.obj W.U) x.fiber)
        map := fun f => Over.homMk f.base (hom_eq (yoneda.obj W.U) f.fiber).symm
        map_id := fun _ => Over.OverMorphism.ext rfl
        map_comp := fun _ _ => Over.OverMorphism.ext rfl }
    ∃ E : (twoFibreProductStack πA W.toSource).toSchPseudofunctor.CoGrothendieck ≌
        (chosenRelativeConeChartQuotient hB a W).CoGrothendieck,
      Nonempty (E.functor ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
        Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} πA W.toSource) ⋙ chartProjection) := by
  intro chartProjection
  let t : StackInGroupoids.Hom (schemeStack W.U) M.X := W.toSource.vcomp e.inv
  have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
    (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale) e.symm W.toSource).mp
      W.etale
  let σ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack W.U).toSchPseudofunctor) (G := B.X.toSchPseudofunctor))
      (W.toSource.vcomp p) (t.vcomp (e.hom ≫ p)) :=
    bicatChangeSourceIso e W.toSource p
  let W' : RelativeConeEmbeddingChart (e.hom ≫ p) :=
    ⟨W.U, t, ht, W.P, W.toTarget, W.smooth, W.i, W.isClosedImmersion, W.overTarget ≪≫ σ⟩
  have heinv : StackInGroupoids.Hom.IsFiberwiseEquiv (X := X.X) (Y := M.X) e.inv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff (X := X.X) (Y := M.X) e.inv).mpr
      (fun T => bicategoryEquivalence_app_isEquivalence e.symm ⟨op T⟩)
  have h1 := exists_fiberwiseEquiv_twoFibreProduct_changeBase πA πK e.inv heinv s hs θ W.toSource
  have h2 := realizesIntrinsicConeDescent_chart_equiv chartModel loc πK ι act hdesc W'
  have h3 := nonempty_iso_forget_of_chartClosedImmersionData chartModel W'
    (loc.chartQ W') (loc.Q W') (loc.eQ W') (loc.inclusion W') (loc.chartClosedImmersion W')
  have hQrel : IsRelativeConeChartQuotient hB W' a (loc.chartQ W') :=
    isRelativeConeChartQuotient_of_atlas_eq hatlas (loc.chartQuotient W')
  have hQ : loc.chartQ W' = chosenRelativeConeChartQuotient hB a W :=
    relativeConeChartQuotient_eq_chosen_of_same_embedding hB a W t ht σ (loc.chartQ W') hQrel
  exact Exists.elim h1 fun L hL =>
    hL.2.elim fun eLsnd =>
    Exists.elim h2 fun φ hφ =>
    hφ.2.elim fun eφ =>
    h3.elim fun heQ =>
    compose_chart_equivalences_over
      (twoFibreProductStack πA W.toSource)
      (twoFibreProductStack πK t)
      (loc.Q W').X
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} πA W.toSource)
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} πK t)
      (loc.Q W').toBase
      chartProjection
      L
      (coGrothendieckMap_isEquivalence L (fun T =>
        (StackInGroupoids.Hom.isFiberwiseEquiv_iff L).mp hL.1 T.as.unop))
      eLsnd
      φ
      hφ.1
      eφ
      (loc.chartQ W')
      (chosenRelativeConeChartQuotient hB a W)
      hQ
      (loc.eQ W')
      heQ

end HodgeAtoms.Stack
