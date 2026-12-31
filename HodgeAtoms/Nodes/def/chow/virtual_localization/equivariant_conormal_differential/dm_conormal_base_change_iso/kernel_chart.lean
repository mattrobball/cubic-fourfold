module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.cartesian_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_affine
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.flat_relations
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_cover_dense

public section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- The étale objects of a Deligne–Mumford stack factoring through a scheme chart over a given
étale object form a covering sieve of it. -/
theorem exists_dmChart_sieve {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ∃ S ∈ etaleTopology X.toSchPseudofunctor V,
      ∀ ⦃A : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄ (a : A ⟶ V), S a →
        ∃ (Q : SchemeChartEtaleObjectData X.toSchPseudofunctor) (π : Q.object ⟶ V)
          (g : A ⟶ Q.object), g ≫ π = a := by
  have := schemeChart_coverDense X.toSchPseudofunctor
  have h := Functor.IsCoverDense.is_cover
    (G := inducedFunctor
      (fun Q : SchemeChartEtaleObjectData X.toSchPseudofunctor => Q.object))
    (K := etaleTopology X.toSchPseudofunctor) V
  refine ⟨_, h, fun A a ha => ?_⟩
  obtain ⟨⟨Q, l, π, fac⟩⟩ := ha
  exact ⟨Q, π, l, fac⟩

/-- A function on a chart pulled back along a restricted point is the restriction of the function
pulled back along the point. -/
theorem pulledBackChartFunction_point_restrict {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {W : SchemeChartEtaleObjectData X.toSchPseudofunctor}
    {V V' : AlgebraicSpaceEtaleObject F.toSchPseudofunctor} (v : V' ⟶ V)
    (q : ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj W.object))).obj.obj
        (op V))
    (z : Γ(W.U, ⊤)) :
    cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF)
        (𝟙 (dmConormalAmbientRing i hX hF))
        (((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
          (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj W.object))).obj.map v.op q) (dmChartFunction W z) =
      (dmConormalAmbientRing i hX hF).obj.map v.op
        (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF)
          (𝟙 (dmConormalAmbientRing i hX hF)) q (dmChartFunction W z)) := by
  have h := pulledBackRingSections_restrict (inducedEtaleGeometricMorphism i hX hF)
    (structureSheafCommRing X.toSchPseudofunctor) (𝟙 W.object) v q
    (((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W.object))).obj.map v.op q)
    (by
      rw [yoneda.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rfl)
    (dmChartFunction W z)
  refine Eq.trans ?_ h.symm
  refine congrArg _ ?_
  rw [op_id, CategoryTheory.Functor.map_id]
  rfl

/-- A function of the inverse image ring killed on the source of a closed immersion is locally a
chart function on an affine chart which vanishes on the source of the Cartesian chart over it. -/
theorem exists_dmKernel_chart {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (hi : Stack.IsClosedImmersion i)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (τ : ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj Z))).obj.obj (op V))
    (d : (dmConormalAmbientRing i hX hF).obj.obj (op V))
    (hd : (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app (op V) d = 0) :
    ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V' : AlgebraicSpaceEtaleObject
        F.toSchPseudofunctor⦄ (v : V' ⟶ V), R v →
      ∃ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
        (_ : IsDmCartesianChart c) (_ : IsAffine c.target.U) (π : c.target.object ⟶ Z)
        (τ' : ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
          (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj c.target.object))).obj.obj (op V'))
        (e : Γ(c.target.U, ⊤)),
        ((inducedEtaleGeometricMorphism i hX hF).L.map ((presheafToSheaf
            (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
              (yoneda.map π))).hom.app (op V') τ' =
          ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
            (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj Z))).obj.map v.op τ ∧
        cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF)
            (𝟙 (dmConormalAmbientRing i hX hF)) τ' (dmChartFunction c.target e) =
          (dmConormalAmbientRing i hX hF).obj.map v.op d ∧
        c.schemeMap.appTop e = 0 := by
  let gi := inducedEtaleGeometricMorphism i hX hF
  let ri := inducedEtaleRingedToposMorphism i hX hF
  let A := dmConormalAmbientRing i hX hF
  obtain ⟨R₁, hR₁, h₁⟩ := exists_dmChartFunctions_data i hX hF Z τ (fun _ : Fin 1 => d)
  refine exists_covering_of_covering _ hR₁ _ fun V₁ v₁ hv₁ => ?_
  obtain ⟨Z₁, π₁, τ₁, e, hτ₁, he⟩ := h₁ v₁ hv₁
  obtain ⟨c₁, rfl, hc₁⟩ := (isClosedImmersion_dmCartesianChart (i := i) (hF := hF) (hX := hX) hi).1 Z₁
  obtain ⟨R₂, hR₂, h₂⟩ := exists_dmChart_sieve hF V₁
  refine exists_covering_of_covering _ hR₂ _ fun V₂ v₂ hv₂ => ?_
  obtain ⟨Q, π', g, hg⟩ := h₂ v₂ hv₂
  -- the point and the function on the scheme chart `Q`
  let τQ := (gi.L.obj ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
    (yoneda.obj c₁.target.object))).obj.map π'.op τ₁
  let dQ := A.obj.map π'.op (A.obj.map v₁.op d)
  have hτQ : cotangentPulledBackRingSections gi (𝟙 A) τQ (dmChartFunction c₁.target (e 0)) = dQ :=
    (pulledBackChartFunction_point_restrict i hX hF π' τ₁ (e 0)).trans
      (congrArg (A.obj.map π'.op) (he 0))
  have hdQ : ri.structureMap.hom.app (op Q.object) dQ = 0 := by
    have h1 : ri.structureMap.hom.app (op V₁) (A.obj.map v₁.op d) = 0 :=
      (NatTrans.naturality_apply ri.structureMap.hom v₁.op d).trans (by rw [hd, map_zero])
    exact (NatTrans.naturality_apply ri.structureMap.hom π'.op _).trans (by rw [h1, map_zero])
  obtain ⟨a, ha⟩ := dmSectionPairPoint_surjective i hX hF c₁.target.object Q.object τQ
  have hrel : (relativeChartMap i hF hX Q c₁.target a).appTop (e 0) = 0 := by
    have h := dmStructureMap_chartFunction i hX hF Q c₁.target a (e 0)
    rw [ha, hτQ, hdQ] at h
    obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv Q
    rw [hρ] at h
    exact ρ.injective (by rw [map_zero]; exact h.symm)
  -- the Cartesian chart over `c₁.target` and the open image of `Q` in its source
  have hcl : AlgebraicGeometry.IsClosedImmersion c₁.schemeMap :=
    (isClosedImmersion_dmCartesianChart hi).2 c₁ hc₁
  obtain ⟨t, ht, htc⟩ := exists_dmCartesianChart_lift c₁ hc₁ Q a
  obtain ⟨U₀, hU₀, hU₀e⟩ := exists_opens_app_eq_zero_of_etale t (c₁.schemeMap.appTop (e 0)) (by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, htc]
    exact hrel)
  obtain ⟨O, hO, hOU⟩ := c₁.schemeMap.isClosedEmbedding.isInducing.isOpen_iff.1 U₀.isOpen
  let O' : c₁.target.U.Opens := ⟨O, hO⟩
  have hmemO : ∀ y : c₁.source.U, y ∈ U₀ → c₁.schemeMap y ∈ O' := by
    intro y hy
    have : y ∈ (c₁.schemeMap ⁻¹' O) := by
      rw [hOU]
      exact hy
    exact this
  have hrange : Set.range (relativeChartMap i hF hX Q c₁.target a) ⊆ Set.range O'.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι, ← htc, Scheme.Hom.comp_apply]
    apply hmemO
    change t y ∈ (U₀ : Set c₁.source.U)
    rw [← hU₀]
    exact ⟨y, rfl⟩
  -- the chart of `X` on the open set
  obtain ⟨Z₃, ρ₃, e₃, hρ₃, hlift⟩ := exists_dmChart_over hX c₁.target O'.ι
  obtain ⟨a₃, ha₃, -⟩ := hlift i hF Q a (IsOpenImmersion.lift O'.ι _ hrange)
    (IsOpenImmersion.lift_fac _ _ _)
  let τ₃ := dmSectionPairPoint i hX hF a₃
  obtain ⟨R₃, hR₃, h₃⟩ := exists_dmAffineChart_lift i hX hF Z₃ τ₃
  refine ⟨R₃.pullback g, (etaleTopology F.toSchPseudofunctor).pullback_stable g hR₃,
    fun V₃ v₃ hv₃ => ?_⟩
  obtain ⟨Z₄, hZ₄, ρ₄, τ₄, hτ₄⟩ := h₃ (v₃ ≫ g) hv₃
  obtain ⟨c₄, rfl, hc₄⟩ := (isClosedImmersion_dmCartesianChart (i := i) (hF := hF) (hX := hX) hi).1 Z₄
  let e₄ : Γ(c₄.target.U, ⊤) :=
    (dmEtaleChartMap ρ₄).appTop ((dmEtaleChartMap ρ₃).appTop (e 0))
  have hτ₃ : (gi.L.map ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
        (yoneda.map ρ₃))).hom.app (op Q.object) τ₃ =
      (gi.L.obj ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj c₁.target.object))).obj.map (𝟙 Q.object).op τQ := by
    rw [op_id, CategoryTheory.Functor.map_id]
    refine (dmSectionPairPoint_map i hX hF ρ₃ a₃).trans ?_
    rw [ha₃]
    exact ha
  refine ⟨c₄, hc₄, hZ₄, ρ₄ ≫ ρ₃ ≫ π₁, τ₄, e₄, ?_, ?_, ?_⟩
  · have e₁ : (gi.L.map ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map (ρ₄ ≫ ρ₃ ≫ π₁)))).hom.app (op V₃) τ₄ =
        (gi.L.map ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map π₁))).hom.app (op V₃)
          ((gi.L.map ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
            (yoneda.map ρ₃))).hom.app (op V₃)
            ((gi.L.map ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
              (yoneda.map ρ₄))).hom.app (op V₃) τ₄)) := by
      simp only [yoneda.map_comp, CategoryTheory.Functor.map_comp]
      rfl
    have e₂ : (gi.L.map ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map ρ₃))).hom.app (op V₃)
          ((gi.L.obj ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj Z₃.object))).obj.map (v₃ ≫ g).op τ₃) =
        (gi.L.obj ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj c₁.target.object))).obj.map (v₃ ≫ g).op τQ := by
      refine (NatTrans.naturality_apply (gi.L.map ((presheafToSheaf
        (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map (yoneda.map ρ₃))).hom
          (v₃ ≫ g).op τ₃).trans (congrArg _ ?_)
      refine hτ₃.trans ?_
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    have e₃' : (gi.L.obj ((presheafToSheaf (etaleTopology X.toSchPseudofunctor)
          (Type (u + 1))).obj (yoneda.obj c₁.target.object))).obj.map (v₃ ≫ g).op τQ =
        (gi.L.obj ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj c₁.target.object))).obj.map (v₃ ≫ v₂).op τ₁ := by
      rw [← hg]
      simp only [τQ, op_comp, CategoryTheory.Functor.map_comp]
      rfl
    rw [e₁, hτ₄, e₂, e₃']
    refine (NatTrans.naturality_apply (gi.L.map ((presheafToSheaf
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map (yoneda.map π₁))).hom
        (v₃ ≫ v₂).op τ₁).trans ?_
    rw [hτ₁]
    simp only [op_comp, CategoryTheory.Functor.map_comp]
    rfl
  · have h4 := pulledBackChartFunction_restrict i hX hF ρ₄ (v₃ ≫ g) τ₃ τ₄ hτ₄
      ((dmEtaleChartMap ρ₃).appTop (e 0))
    have h3 := pulledBackChartFunction_restrict i hX hF ρ₃ (𝟙 Q.object) τQ τ₃ hτ₃ (e 0)
    refine h4.trans ?_
    rw [h3, hτQ]
    change A.obj.map (v₃ ≫ g).op (A.obj.map (𝟙 (op Q.object))
      (A.obj.map π'.op (A.obj.map v₁.op d))) = _
    rw [CategoryTheory.Functor.map_id]
    change A.obj.map (v₃ ≫ g).op (A.obj.map π'.op (A.obj.map v₁.op d)) = _
    have e5 : (v₃ ≫ v₂) ≫ v₁ = (v₃ ≫ g) ≫ π' ≫ v₁ := by
      rw [← hg]
      simp only [Category.assoc]
    rw [e5]
    simp only [op_comp, CategoryTheory.Functor.map_comp]
    rfl
  · obtain ⟨t', -, ht'⟩ := exists_dmCartesianChart_lift c₁ hc₁ c₄.source
      (((sectionPairFunctor i hX hF).map (ρ₄ ≫ ρ₃)).hom.app (op c₄.source.object) c₄.square)
    have hcomp : t' ≫ c₁.schemeMap = c₄.schemeMap ≫ dmEtaleChartMap ρ₄ ≫ dmEtaleChartMap ρ₃ := by
      rw [ht', relativeChartMap_map, dmEtaleChartMap_comp]
    have hr : Set.range t' ⊆ Set.range U₀.ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      change t' y ∈ (U₀ : Set c₁.source.U)
      rw [← hOU]
      change (t' ≫ c₁.schemeMap) y ∈ O
      rw [hcomp, hρ₃]
      exact ((e₃.hom ((dmEtaleChartMap ρ₄) (c₄.schemeMap y)))).2
    have hz : t'.appTop (c₁.schemeMap.appTop (e 0)) = 0 := by
      rw [← IsOpenImmersion.lift_fac U₀.ι t' hr, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        hU₀e, map_zero]
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hcomp, Scheme.Hom.comp_appTop,
      Scheme.Hom.comp_appTop] at hz
    exact hz

end HodgeAtoms
