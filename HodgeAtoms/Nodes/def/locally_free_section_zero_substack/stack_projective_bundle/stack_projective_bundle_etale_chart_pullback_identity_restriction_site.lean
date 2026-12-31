module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

/-- Object part of `etaleChartIdentitySite`: at each open `W`, the slice-composite chart
equals the direct restriction chart. -/
private theorem etaleChartIdentitySite_obj {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    ∀ W : T.Opens,
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
        { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
          v := x
          isEtale := hx }
      ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale ⋙
        sliceChartFunctor hY Z ⋙ Over.forget Z).obj W) =
      (zariskiRestrictionSiteFunctor Y.toSchPseudofunctor T x hx).obj W := by
  intro W chart Z
  have hchartv : chart.v = Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor :=
    schemeEtaleComparisonFunctor_id_obj_v T
  rw [AlgebraicSpaceEtaleObject.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_⟩
  show ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map W.ι)).vcomp chart.v).vcomp x =
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map W.ι)).vcomp x
  rw [hchartv]
  set aHom := HodgeAtoms.Stack.ofPresheafHom (yoneda.map W.ι) with haHom
  set hid := Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor with hhid
  apply HodgeAtoms.cat_strongTrans_ext
  · intro Vb
    rfl
  · intro a b u pnt
    apply heq_of_eq
    change (𝟙 _ ≫ (x.app b).toFunctor.map
        (((aHom.vcomp hid).naturality u).hom.toNatTrans.app pnt)
      ≫ 𝟙 _ ≫ (x.naturality u).hom.toNatTrans.app
        (((aHom.vcomp hid).app a).toFunctor.obj pnt) ≫ 𝟙 _) =
      (𝟙 _ ≫ (x.app b).toFunctor.map ((aHom.naturality u).hom.toNatTrans.app pnt)
      ≫ 𝟙 _ ≫ (x.naturality u).hom.toNatTrans.app
        ((aHom.app a).toFunctor.obj pnt) ≫ 𝟙 _)
    simp only [Category.id_comp, Category.comp_id]
    erw [Category.comp_id]
    change (x.app b).toFunctor.map (𝟙 _
        ≫ (hid.app b).toFunctor.map ((aHom.naturality u).hom.toNatTrans.app pnt)
        ≫ 𝟙 _ ≫ (hid.naturality u).hom.toNatTrans.app _ ≫ 𝟙 _)
      ≫ (x.naturality u).hom.toNatTrans.app
        (((aHom.vcomp hid).app a).toFunctor.obj pnt) =
      (x.app b).toFunctor.map ((aHom.naturality u).hom.toNatTrans.app pnt)
      ≫ (x.naturality u).hom.toNatTrans.app ((aHom.app a).toFunctor.obj pnt)
    simp only [Category.id_comp]
    rfl

/-- The composite site functor from the Zariski site of a scheme along its identity chart,
the slice chart functor of a representable étale chart, and the slice forgetful functor is
the direct Zariski restriction site functor of the chart. -/
@[blueprint "stack_projective_bundle_etale_chart_pullback_identity_restriction_site"]
theorem etaleChartIdentitySite {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y)
    (hx : IsRepresentableWith (HoldsViaSome @Etale) x) :
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
      { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T
        v := x
        isEtale := hx }
    (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale ⋙
      sliceChartFunctor hY Z ⋙ Over.forget Z) =
    zariskiRestrictionSiteFunctor Y.toSchPseudofunctor T x hx := by
  intro chart Z
  have hchartv : chart.v = Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor :=
    schemeEtaleComparisonFunctor_id_obj_v T
  have hZv : Z.v = x := rfl
  have hobj : ∀ W : T.Opens,
      ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale ⋙
        sliceChartFunctor hY Z ⋙ Over.forget Z).obj W) =
      (zariskiRestrictionSiteFunctor Y.toSchPseudofunctor T x hx).obj W :=
    fun W => etaleChartIdentitySite_obj hY x hx W
  have hmap : ∀ (W V : T.Opens) (i : W ⟶ V),
      ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v chart.isEtale ⋙
        sliceChartFunctor hY Z ⋙ Over.forget Z).map i) ≍
      ((zariskiRestrictionSiteFunctor Y.toSchPseudofunctor T x hx).map i) := by
    intro W V i
    have key : ∀ {A₁ A₂ B₁ B₂ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
        (hA : A₁ = A₂) (hB : B₁ = B₂) {f : EtaleSiteHom A₁ B₁} {g : EtaleSiteHom A₂ B₂},
        f.φ ≍ g.φ →
        (∀ (B : Scheme.{u}ᵒᵖ) (y₁ : A₁.V.obj.obj B) (y₂ : A₂.V.obj.obj B), y₁ ≍ y₂ →
          (f.α B y₁).hom ≍ (g.α B y₂).hom) →
        f ≍ g := by
      intro A₁ A₂ B₁ B₂ hA hB f g hφ hα
      cases hA
      cases hB
      apply heq_of_eq
      apply EtaleSiteHom.ext_α
      · exact eq_of_heq hφ
      · intro B y
        exact hα B y y (HEq.refl y)
    apply key (hobj W) (hobj V)
    · apply heq_of_eq
      have hφL : ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v
            chart.isEtale ⋙ sliceChartFunctor hY Z ⋙ Over.forget Z).map i).φ =
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map ((T.restrictFunctor ⋙ Over.forget T).map i) := rfl
      have hφR : ((zariskiRestrictionSiteFunctor Y.toSchPseudofunctor T x hx).map i).φ =
          TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map ((T.restrictFunctor ⋙ Over.forget T).map i) := rfl
      exact hφL.trans hφR.symm
    · intro B y₁ y₂ hy
      have hLmap : ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v
            chart.isEtale ⋙ sliceChartFunctor hY Z ⋙ Over.forget Z).map i) =
          sliceChartMorphism hY Z
            ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v
              chart.isEtale).map i) := rfl
      have hRmap : (zariskiRestrictionSiteFunctor Y.toSchPseudofunctor T x hx).map i =
          zariskiRestrictionMap Y.toSchPseudofunctor T x hx i := rfl
      rw [hLmap, hRmap]
      have hLα : (sliceChartMorphism hY Z
            ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v
              chart.isEtale).map i)).α B y₁ =
          (Z.v.app ⟨B⟩).toFunctor.mapIso
            (((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v
              chart.isEtale).map i).α B y₁) :=
        etaleSiteHom_α_ofComponents _ _ _ _ _
      have hGTα : ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T chart.v
            chart.isEtale).map i).α B y₁ =
          (chart.v.app ⟨B⟩).toFunctor.mapIso
            (eqToIso (congrArg (fun z => ULift.up (Discrete.mk z))
              (HodgeAtoms.DMStackDerived.zariskiOpenTriangle_eq T
                (T.restrictFunctor ⋙ Over.forget T) (fun W => W.ι)
                (fun i => Over.w (T.restrictFunctor.map i)) i B.unop y₁))) :=
        etaleSiteHom_α_ofComponents _ _ _ _ _
      have hRα : (zariskiRestrictionMap Y.toSchPseudofunctor T x hx i).α B y₂ =
          (x.app ⟨B⟩).toFunctor.mapIso
            (eqToIso (congrArg (fun z => ULift.up (Discrete.mk z))
              (HodgeAtoms.DMStackDerived.zariskiOpenTriangle_eq T
                (T.restrictFunctor ⋙ Over.forget T) (fun W => W.ι)
                (fun i => Over.w (T.restrictFunctor.map i)) i B.unop y₂))) :=
        etaleSiteHom_α_ofComponents _ _ _ _ _
      erw [hLα, hGTα, hRα]
      cases hy
      have hEq : (((Z.v.app ⟨B⟩).toFunctor.mapIso ((chart.v.app ⟨B⟩).toFunctor.mapIso
            (eqToIso (congrArg (fun z => ULift.up (Discrete.mk z))
              (HodgeAtoms.DMStackDerived.zariskiOpenTriangle_eq T
                (T.restrictFunctor ⋙ Over.forget T) (fun W => W.ι)
                (fun i => Over.w (T.restrictFunctor.map i)) i B.unop y₁)))))).hom =
          ((x.app ⟨B⟩).toFunctor.mapIso
            (eqToIso (congrArg (fun z => ULift.up (Discrete.mk z))
              (HodgeAtoms.DMStackDerived.zariskiOpenTriangle_eq T
                (T.restrictFunctor ⋙ Over.forget T) (fun W => W.ι)
                (fun i => Over.w (T.restrictFunctor.map i)) i B.unop y₁)))).hom := by
        erw [Functor.mapIso_hom]
      exact heq_of_eq hEq
  exact CategoryTheory.Functor.hext hobj (fun W V i => hmap W V i)

end HodgeAtoms.Stack
