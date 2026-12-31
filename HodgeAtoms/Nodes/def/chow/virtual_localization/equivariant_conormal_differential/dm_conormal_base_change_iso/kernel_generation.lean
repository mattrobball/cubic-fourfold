module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_affine
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_square_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.cartesian_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.flat_relations
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.kernel_chart
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_descent_tools
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.KoszulRegularSmoothCover

public section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- An invertible modification between two morphisms of stacks. -/
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The étale objects of the source of a morphism which factor through a scheme chart carrying a
point of an affine chart of the target form a covering sieve. -/
theorem exists_dmAffinePoint_sieve {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) :
    ∃ S ∈ etaleTopology F.toSchPseudofunctor V,
      ∀ ⦃B : AlgebraicSpaceEtaleObject F.toSchPseudofunctor⦄ (a : B ⟶ V), S a →
        ∃ (Q : SchemeChartEtaleObjectData F.toSchPseudofunctor) (π : Q.object ⟶ V)
          (g : B ⟶ Q.object) (_ : g ≫ π = a)
          (Z : SchemeChartEtaleObjectData X.toSchPseudofunctor) (_ : IsAffine Z.U),
          Nonempty (((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
            (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj Z.object))).obj.obj (op Q.object)) := by
  obtain ⟨R₁, hR₁, h₁⟩ := exists_dmChartFunctions_cover i hX hF V
    (Fin.elim0 : Fin 0 → (dmConormalAmbientRing i hX hF).obj.obj (op V))
  refine exists_covering_of_covering _ hR₁ _ fun V₁ v₁ hv₁ => ?_
  obtain ⟨Z, q, -, -⟩ := h₁ v₁ hv₁
  obtain ⟨R₂, hR₂, h₂⟩ := exists_dmAffineChart_lift i hX hF Z q
  refine exists_covering_of_covering _ hR₂ _ fun V₂ v₂ hv₂ => ?_
  obtain ⟨Za, hZa, -, qa, -⟩ := h₂ v₂ hv₂
  obtain ⟨R₃, hR₃, h₃⟩ := exists_dmChart_sieve hF V₂
  refine ⟨R₃, hR₃, fun B a ha => ?_⟩
  obtain ⟨Q, π, g, hg⟩ := h₃ a ha
  refine ⟨Q, π ≫ v₂ ≫ v₁, g, by rw [← Category.assoc, hg, Category.assoc], Za, hZa,
    ⟨((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj Za.object))).obj.map π.op qa⟩⟩

/-- For a 2-Cartesian square over a closed immersion, the functions vanishing on the new source are
locally combinations of pullbacks of functions vanishing on the old source. -/
theorem exists_dmConormal_kernel_generators {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c₀ : Cell(F', X; g.vcomp i, i'.vcomp f))
    (hi : Stack.IsClosedImmersion i) (hi' : Stack.IsClosedImmersion i')
    (hc : IsTwoCartesianWithCell i f g i' c₀)
    (U : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (d : (dmConormalAmbientRing i' hX' hF').obj.obj (op U))
    (hd : (inducedEtaleRingedToposMorphism i' hX' hF').structureMap.hom.app (op U) d = 0) :
    ∃ R ∈ etaleTopology F'.toSchPseudofunctor U, ∀ ⦃W : AlgebraicSpaceEtaleObject
        F'.toSchPseudofunctor⦄ (h : W ⟶ U), R h →
      ∃ (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
        (p : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj ((presheafToSheaf
          (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V))).obj.obj
            (op W)) (n : ℕ)
        (r : Fin n → (dmConormalAmbientRing i hX hF).obj.obj (op V))
        (c : Fin n → (dmConormalAmbientRing i' hX' hF').obj.obj (op W)),
        (∀ k, (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom.app (op V) (r k) = 0) ∧
        (dmConormalAmbientRing i' hX' hF').obj.map h.op d =
          ∑ k, c k * cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism g hF hF').geometric
            (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c₀) p (r k) := by
  let ri := inducedEtaleRingedToposMorphism i hX hF
  let rg := inducedEtaleRingedToposMorphism g hF hF'
  let ri' := inducedEtaleRingedToposMorphism i' hX' hF'
  let A := dmConormalAmbientRing i hX hF
  let A' := dmConormalAmbientRing i' hX' hF'
  let b := dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c₀
  have hmapA' : ∀ {W₁ W₂ W₃ : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
      (x : W₂ ⟶ W₁) (y : W₃ ⟶ W₂) (z : A'.obj.obj (op W₁)),
      A'.obj.map (y ≫ x).op z = A'.obj.map y.op (A'.obj.map x.op z) := by
    intro W₁ W₂ W₃ x y z
    rw [op_comp, Functor.map_comp]
    rfl
  -- a point of a chart of `F`, and then of an affine chart of `X` over a scheme chart of `F`
  obtain ⟨R₁, hR₁, h₁⟩ := exists_dmChartFunctions_cover g hF hF' U
    (Fin.elim0 : Fin 0 → (dmConormalAmbientRing g hF hF').obj.obj (op U))
  refine exists_covering_of_covering _ hR₁ _ fun U₁ u₁ hu₁ => ?_
  obtain ⟨W₁, q₁, -, -⟩ := h₁ u₁ hu₁
  obtain ⟨S, hS, hS'⟩ := exists_dmAffinePoint_sieve i hX hF W₁.object
  obtain ⟨R₂, hR₂, h₂⟩ := inverseImage_representable_locally_lifts rg.geometric hS q₁
  refine exists_covering_of_covering _ hR₂ _ fun U₂ u₂ hu₂ => ?_
  obtain ⟨B, a, ha, p₀, -⟩ := h₂ u₂ hu₂
  obtain ⟨Q, -, g₀, -, Za, hZa, ⟨qa⟩⟩ := hS' a ha
  let p := (rg.geometric.L.map ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
    (Type (u + 1))).map (yoneda.map g₀))).hom.app (op U₂) p₀
  -- the Cartesian chart of `i` over the affine chart
  obtain ⟨c, rfl, hcc⟩ :=
    (isClosedImmersion_dmCartesianChart (i := i) (hF := hF) (hX := hX) hi).1 Za
  obtain ⟨bb, rfl⟩ := dmSectionPairPoint_surjective i hX hF c.target.object Q.object qa
  obtain ⟨t, -, ht⟩ := exists_dmCartesianChart_lift c hcc Q bb
  have hker : ∀ z : Γ(c.target.U, ⊤), c.schemeMap.appTop z = 0 →
      ri.structureMap.hom.app (op Q.object)
        (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF) (𝟙 A)
          (dmSectionPairPoint i hX hF bb) (dmChartFunction c.target z)) = 0 := by
    intro z hz
    refine (dmStructureMap_chartFunction i hX hF Q c.target bb z).trans ?_
    rw [← ht, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hz, map_zero]
    obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv Q
    rw [hρ, map_zero]
  obtain ⟨R₃, hR₃, h₃⟩ := exists_dmChart_square_lift hF hX hF' hX' i f g i' c₀ c.target p
    (dmSectionPairPoint i hX hF bb)
  refine exists_covering_of_covering _ hR₃ _ fun U₃ u₃ hu₃ => ?_
  obtain ⟨Z', τ, m, hsq⟩ := h₃ u₃ hu₃
  have hd₃ : ri'.structureMap.hom.app (op U₃) (A'.obj.map (u₃ ≫ u₂ ≫ u₁).op d) = 0 :=
    (NatTrans.naturality_apply ri'.structureMap.hom (u₃ ≫ u₂ ≫ u₁).op d).trans (by
      rw [hd, map_zero])
  obtain ⟨R₄, hR₄, h₄⟩ := exists_dmKernel_chart i' hX' hF' hi' Z'.object τ _ hd₃
  refine ⟨R₄, hR₄, fun U₄ u₄ hu₄ => ?_⟩
  obtain ⟨c', hcc', hAff, π, τ₄, e, hτ₄, he, hzero⟩ := h₄ u₄ hu₄
  -- the two Cartesian charts and the map between them form a Cartesian square of schemes
  let m' := ((sectionPairFunctor f hX hX').obj c.target.object).obj.map π.op m
  obtain ⟨q, hq⟩ := (dmChartSquare_isPullback hi c₀ hc c hcc c' hcc' m').1.exists
  have hP := (dmChartSquare_isPullback hi c₀ hc c hcc c' hcc' m').2 q hq
  have hcl : AlgebraicGeometry.IsClosedImmersion c.schemeMap :=
    (isClosedImmersion_dmCartesianChart (i := i) (hF := hF) (hX := hX) hi).2 c hcc
  let φ := relativeChartMap f hX' hX c'.target c.target m'
  have hmem : e ∈ Ideal.map φ.appTop.hom (RingHom.ker c.schemeMap.appTop.hom) := by
    rw [← Stacks.AlgebraicGeometry.ker_appTop_pullback_snd c.schemeMap φ, RingHom.mem_ker]
    let θ := hP.flip.isoPullback
    have hθ : θ.hom ≫ pullback.snd c.schemeMap φ = c'.schemeMap :=
      hP.flip.isoPullback_hom_snd
    have h0 : θ.hom.appTop ((pullback.snd c.schemeMap φ).appTop e) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hθ]
      exact hzero
    have h2 := congrArg θ.inv.appTop h0
    rw [map_zero, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, θ.inv_hom_id,
      Scheme.Hom.id_appTop] at h2
    exact h2
  rw [Ideal.map, Ideal.span, Submodule.mem_span_set'] at hmem
  obtain ⟨n, α, s, hs⟩ := hmem
  have hs' : ∀ k, ∃ z, z ∈ RingHom.ker c.schemeMap.appTop.hom ∧ φ.appTop z = (s k).1 :=
    fun k => (s k).2
  choose z hz hzs using hs'
  let p₄ := (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
    (Type (u + 1))).obj (yoneda.obj Q.object))).obj.map (u₄ ≫ u₃).op p
  refine ⟨Q.object, p₄, n,
    fun k => cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF) (𝟙 A)
      (dmSectionPairPoint i hX hF bb) (dmChartFunction c.target (z k)),
    fun k => cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF') (𝟙 A')
      τ₄ (dmChartFunction c'.target (α k)),
    fun k => hker _ (hz k), ?_⟩
  have key : ∀ k, cotangentPulledBackRingSections rg.geometric b p₄
        (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF) (𝟙 A)
          (dmSectionPairPoint i hX hF bb) (dmChartFunction c.target (z k))) =
      cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF') (𝟙 A') τ₄
        (dmChartFunction c'.target (φ.appTop (z k))) := by
    intro k
    let r := cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF) (𝟙 A)
      (dmSectionPairPoint i hX hF bb) (dmChartFunction c.target (z k))
    have h1 : cotangentPulledBackRingSections rg.geometric b p₄ r =
        A'.obj.map (u₄ ≫ u₃).op (cotangentPulledBackRingSections rg.geometric b p r) := by
      have h := pulledBackRingSections_restrict_map rg.geometric A b (𝟙 Q.object) (u₄ ≫ u₃) p p₄
        (by
          rw [yoneda.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          rfl) r
      refine (h.trans (congrArg _ ?_)).symm
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    have hφ : φ.appTop (z k) = (dmEtaleChartMap π).appTop
        ((relativeChartMap f hX' hX Z' c.target m).appTop (z k)) := by
      have h : φ = dmEtaleChartMap π ≫ relativeChartMap f hX' hX Z' c.target m :=
        relativeChartMap_restrict f hX' hX π c.target m
      rw [h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    change cotangentPulledBackRingSections rg.geometric b p₄ r = _
    rw [h1, hmapA', hφ]
    refine Eq.trans (congrArg (A'.obj.map u₄.op) (hsq (z k))) ?_
    exact (pulledBackChartFunction_restrict i' hX' hF' π u₄ τ τ₄ hτ₄ _).symm
  have e' : (((u₄ ≫ u₃) ≫ u₂) ≫ u₁) = u₄ ≫ (u₃ ≫ u₂ ≫ u₁) := by
    simp only [Category.assoc]
  change A'.obj.map (((u₄ ≫ u₃) ≫ u₂) ≫ u₁).op d = _
  rw [e', hmapA' (u₃ ≫ u₂ ≫ u₁) u₄]
  refine he.symm.trans ?_
  obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv c'.target
  rw [← hs, hρ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, map_mul, map_mul, ← hρ, ← hρ, ← hzs k]
  exact congrArg _ (key k).symm

end HodgeAtoms
