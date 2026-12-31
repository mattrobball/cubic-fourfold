module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.open_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_affine
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_map_flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_square_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_descent_tools

public section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- A function pulled back along a point, restricted, is the restricted function pulled back along
a point lying over the restricted point. -/
theorem pulledBackRingSections_restrict_map.{w} {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} (g : GeometricMorphism J K)
    (A : Sheaf J CommRingCat.{w}) {A' : Sheaf K CommRingCat.{w}}
    (b : (ringedInverseImage g).obj A ⟶ A') {V V' : C} (v : V' ⟶ V) {W W' : D} (h : W' ⟶ W)
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op W))
    (p' : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V'))).obj.obj (op W'))
    (hp : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.map h.op p =
      (g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map v))).hom.app (op W') p')
    (x : A.obj.obj (op V)) :
    A'.obj.map h.op (cotangentPulledBackRingSections g b p x) =
      cotangentPulledBackRingSections g b p' (A.obj.map v.op x) := by
  have h1 := pulledBackRingSections_restrict g A v h p p' hp x
  have hb1 := (ringedInverseImage_sections_locally_pulledBack g A).2 b p x
  have hb2 := (ringedInverseImage_sections_locally_pulledBack g A).2 b p' (A.obj.map v.op x)
  refine (congrArg (A'.obj.map h.op) hb1).trans ?_
  refine (NatTrans.naturality_apply b.hom h.op _).symm.trans ?_
  exact (congrArg (b.hom.app (op W')) h1).trans hb2.symm

/-- A chart function pulled back along a point, restricted, is the pulled back chart function on a
chart over the given one, along a point over the restricted point. -/
theorem pulledBackChartFunction_restrict {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {W W' : SchemeChartEtaleObjectData X.toSchPseudofunctor} (π : W'.object ⟶ W.object)
    {V V' : AlgebraicSpaceEtaleObject F.toSchPseudofunctor} (v : V' ⟶ V)
    (q : ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj W.object))).obj.obj
        (op V))
    (q' : ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj W'.object))).obj.obj
        (op V'))
    (hq : ((inducedEtaleGeometricMorphism i hX hF).L.map ((presheafToSheaf
          (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map (yoneda.map π))).hom.app
          (op V') q' =
        ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
          (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj W.object))).obj.map v.op q)
    (z : Γ(W.U, ⊤)) :
    cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF)
        (𝟙 (dmConormalAmbientRing i hX hF)) q' (dmChartFunction W' ((dmEtaleChartMap π).appTop z)) =
      (dmConormalAmbientRing i hX hF).obj.map v.op
        (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF)
          (𝟙 (dmConormalAmbientRing i hX hF)) q (dmChartFunction W z)) := by
  rw [← dmChartFunction_map]
  exact (pulledBackRingSections_restrict (inducedEtaleGeometricMorphism i hX hF)
    (structureSheafCommRing X.toSchPseudofunctor) π v q q' hq.symm (dmChartFunction W z)).symm

/-- Relations between the pulled back functions of the source of a closed immersion, with
coefficients in the functions of its flat base change, are locally trivial. -/
theorem exists_dmConormal_trivial_relation {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c₀ : @CategoryTheory.Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp i) (i'.vcomp f))
    (hf : IsFlatMorphismDMStacks f)
    (W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (p : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj ((presheafToSheaf
      (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
    (n : ℕ) (r : Fin n → (dmConormalAmbientRing i hX hF).obj.obj (op V))
    (c : Fin n → (dmConormalAmbientRing i' hX' hF').obj.obj (op W))
    (hrel : ∑ k, c k * cotangentPulledBackRingSections
      (inducedEtaleRingedToposMorphism g hF hF').geometric
      (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c₀) p (r k) = 0) :
    ∃ R ∈ etaleTopology F'.toSchPseudofunctor W, ∀ ⦃W' : AlgebraicSpaceEtaleObject
        F'.toSchPseudofunctor⦄ (h : W' ⟶ W), R h →
      ∃ (V' : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) (v : V' ⟶ V)
        (p' : ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj ((presheafToSheaf
          (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj V'))).obj.obj
            (op W')) (m : ℕ)
        (α : Fin n → Fin m → (dmConormalAmbientRing i hX hF).obj.obj (op V'))
        (β : Fin m → (dmConormalAmbientRing i' hX' hF').obj.obj (op W')),
        ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.map ((presheafToSheaf
            (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).map (yoneda.map v))).hom.app
            (op W') p' =
          ((inducedEtaleRingedToposMorphism g hF hF').geometric.L.obj ((presheafToSheaf
            (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj V))).obj.map h.op p ∧
        (∀ k, (dmConormalAmbientRing i' hX' hF').obj.map h.op (c k) =
          ∑ l, β l * cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism g hF hF').geometric
            (dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c₀) p' (α k l)) ∧
        ∀ l, ∑ k, α k l * (dmConormalAmbientRing i hX hF).obj.map v.op (r k) = 0 := by
  let rg := inducedEtaleRingedToposMorphism g hF hF'
  let A := dmConormalAmbientRing i hX hF
  let A' := dmConormalAmbientRing i' hX' hF'
  let b := dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c₀
  have hmapA' : ∀ {W₁ W₂ W₃ : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
      (x : W₂ ⟶ W₁) (y : W₃ ⟶ W₂) (z : A'.obj.obj (op W₁)),
      A'.obj.map (y ≫ x).op z = A'.obj.map y.op (A'.obj.map x.op z) := by
    intro W₁ W₂ W₃ x y z
    rw [op_comp, Functor.map_comp]
    rfl
  have hmapA : ∀ {V₁ V₂ V₃ : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
      (x : V₂ ⟶ V₁) (y : V₃ ⟶ V₂) (z : A.obj.obj (op V₁)),
      A.obj.map (y ≫ x).op z = A.obj.map y.op (A.obj.map x.op z) := by
    intro V₁ V₂ V₃ x y z
    rw [op_comp, Functor.map_comp]
    rfl
  -- chart functions for the `r k`
  obtain ⟨R₁, hR₁, h₁⟩ := exists_dmChartFunctions_cover i hX hF V r
  obtain ⟨R₂, hR₂, h₂⟩ := inverseImage_representable_locally_lifts rg.geometric hR₁ p
  refine exists_covering_of_covering _ hR₂ _ fun W₁ w₁ hw₁ => ?_
  obtain ⟨V₁, a, ha, p₁, hp₁⟩ := h₂ w₁ hw₁
  obtain ⟨Z, q, h₀, hh₀⟩ := h₁ a ha
  obtain ⟨Ra, hRa, hla⟩ := exists_dmAffineChart_lift i hX hF Z q
  obtain ⟨R₃, hR₃, h₃⟩ := inverseImage_representable_locally_lifts rg.geometric hRa p₁
  refine exists_covering_of_covering _ hR₃ _ fun W₂ w₂ hw₂ => ?_
  obtain ⟨V₂, a', ha', p₂, hp₂⟩ := h₃ w₂ hw₂
  obtain ⟨Za, hZa, π₀, qa, hqa⟩ := hla a' ha'
  let ha₀ : Fin n → Γ(Za.U, ⊤) := fun k => (dmEtaleChartMap π₀).appTop (h₀ k)
  have hha : ∀ k, cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF)
      (𝟙 A) qa (dmChartFunction Za (ha₀ k)) = A.obj.map (a' ≫ a).op (r k) := by
    intro k
    refine (pulledBackChartFunction_restrict i hX hF π₀ a' q qa hqa (h₀ k)).trans ?_
    rw [hmapA]
    exact congrArg (A.obj.map a'.op) (hh₀ k)
  have hpV : (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj V))).obj.map (w₂ ≫ w₁).op p =
      (rg.geometric.L.map ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
        (Type (u + 1))).map (yoneda.map (a' ≫ a)))).hom.app (op W₂) p₂ := by
    have e : (rg.geometric.L.map ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
          (Type (u + 1))).map (yoneda.map (a' ≫ a)))).hom.app (op W₂) p₂ =
        (rg.geometric.L.map ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
          (Type (u + 1))).map (yoneda.map a))).hom.app (op W₂)
          ((rg.geometric.L.map ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
            (Type (u + 1))).map (yoneda.map a'))).hom.app (op W₂) p₂) := by
      rw [yoneda.map_comp, Functor.map_comp, Functor.map_comp]
      rfl
    rw [e, hp₂]
    refine Eq.trans ?_ (NatTrans.naturality_apply (rg.geometric.L.map ((presheafToSheaf
      (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).map (yoneda.map a))).hom w₂.op p₁).symm
    rw [hp₁, op_comp, Functor.map_comp]
    rfl
  -- the chart of `X'` over the chart of `X`
  obtain ⟨R₅, hR₅, h₅⟩ := exists_dmChart_square_lift hF hX hF' hX' i f g i' c₀ Za p₂ qa
  refine exists_covering_of_covering _ hR₅ _ fun W₃ w₃ hw₃ => ?_
  obtain ⟨Z', τ, m, hsq⟩ := h₅ w₃ hw₃
  -- chart functions for the `c k`
  obtain ⟨R₆, hR₆, h₆⟩ := exists_dmChartFunctions_data i' hX' hF' Z'.object τ
    (fun k => A'.obj.map (w₃ ≫ w₂ ≫ w₁).op (c k))
  refine exists_covering_of_covering _ hR₆ _ fun W₄ w₄ hw₄ => ?_
  obtain ⟨Z₂, π, τ₂, e, hτ₂, he⟩ := h₆ w₄ hw₄
  let φ := relativeChartMap f hX' hX Z' Za m
  let hz : Fin n → Γ(Z₂.U, ⊤) := fun k => (dmEtaleChartMap π).appTop (φ.appTop (ha₀ k))
  have hr : ∀ k, cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF')
        (𝟙 A') τ₂ (dmChartFunction Z₂ (hz k)) =
      A'.obj.map (w₄ ≫ w₃ ≫ w₂ ≫ w₁).op
        (cotangentPulledBackRingSections rg.geometric b p (r k)) := by
    intro k
    refine (pulledBackChartFunction_restrict i' hX' hF' π w₄ τ τ₂ hτ₂ _).trans ?_
    rw [hmapA']
    refine congrArg (A'.obj.map w₄.op) ((hsq (ha₀ k)).symm.trans ?_)
    rw [hmapA' (w₂ ≫ w₁) w₃]
    refine congrArg (A'.obj.map w₃.op) ?_
    exact (congrArg (cotangentPulledBackRingSections rg.geometric b p₂) (hha k)).trans
      (pulledBackRingSections_restrict_map rg.geometric A b (a' ≫ a) (w₂ ≫ w₁) p p₂ hpV
        (r k)).symm
  obtain ⟨ρ₂, hρ₂⟩ := exists_dmChartFunction_equiv Z₂
  have hzero : cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF')
        (𝟙 A') τ₂ (dmChartFunction Z₂ (∑ k, e k * hz k)) =
      cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF')
        (𝟙 A') τ₂ (dmChartFunction Z₂ 0) := by
    have h0 := congrArg (A'.obj.map (w₄ ≫ w₃ ≫ w₂ ≫ w₁).op) hrel
    rw [map_sum, map_zero] at h0
    rw [hρ₂, hρ₂, map_sum, map_zero, map_zero, map_sum]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans h0
    rw [map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [← hρ₂]
      exact (he k).trans (hmapA' (w₃ ≫ w₂ ≫ w₁) w₄ (c k)).symm
    · rw [← hρ₂]
      exact hr k
  obtain ⟨R₇, hR₇, h₇⟩ := dmPoint_function_eq_data i' hX' hF' Z₂ τ₂ _ _ hzero
  refine exists_covering_of_covering _ hR₇ _ fun W₅ w₅ hw₅ => ?_
  obtain ⟨Z₃, ρ, τ₃, hτ₃, hvan⟩ := h₇ w₅ hw₅
  obtain ⟨R₈, hR₈, h₈⟩ := exists_dmAffineChart_lift i' hX' hF' Z₃ τ₃
  refine ⟨R₈, hR₈, fun W₆ w₆ hw₆ => ?_⟩
  obtain ⟨Z₄, hZ₄, ρ', τ₄, hτ₄⟩ := h₈ w₆ hw₆
  -- the flat map of affine chart schemes
  let ψ : Z₄.U ⟶ Za.U :=
    dmEtaleChartMap ρ' ≫ dmEtaleChartMap ρ ≫ dmEtaleChartMap π ≫ φ
  have hψ : Flat ψ := by
    have h := flat_relativeChartMap_of_isFlatMorphismDMStacks hX' hX f hf Z₄ Za
      (((sectionPairFunctor f hX hX').obj Za.object).obj.map (ρ' ≫ ρ ≫ π).op m)
    rw [relativeChartMap_restrict f hX' hX, dmEtaleChartMap_comp, dmEtaleChartMap_comp,
      Category.assoc, Category.assoc] at h
    exact h
  have hψr : ψ.appTop.hom.Flat := (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp hψ
  let E : Fin n → Γ(Z₄.U, ⊤) := fun k =>
    (dmEtaleChartMap ρ').appTop ((dmEtaleChartMap ρ).appTop (e k))
  have hsum : ∑ k, ψ.appTop (ha₀ k) * E k = 0 := by
    have h := congrArg (dmEtaleChartMap ρ').appTop hvan
    rw [map_zero, map_zero, map_sum, map_sum] at h
    refine (Finset.sum_congr rfl fun k _ => ?_).trans h
    rw [map_mul, map_mul, mul_comm]
    rfl
  obtain ⟨m', α₀, y, hE, hα⟩ : ∃ (m' : ℕ) (α₀ : Fin n → Fin m' → Γ(Za.U, ⊤))
      (y : Fin m' → Γ(Z₄.U, ⊤)), (∀ k, E k = ∑ l, ψ.appTop (α₀ k l) * y l) ∧
        ∀ l, ∑ k, ha₀ k * α₀ k l = 0 := by
    let : Algebra Γ(Za.U, ⊤) Γ(Z₄.U, ⊤) := ψ.appTop.hom.toAlgebra
    have : Module.Flat Γ(Za.U, ⊤) Γ(Z₄.U, ⊤) := hψr
    have hsum' : ∑ k, ha₀ k • E k = 0 := hsum
    exact Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := Γ(Za.U, ⊤))
      (M := Γ(Z₄.U, ⊤)) (f := ha₀) (x := E) hsum'
  -- the values along the points
  let P := (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
    (Type (u + 1))).obj (yoneda.obj V₂)))
  let p' : P.obj.obj (op W₆) := P.obj.map (w₆ ≫ w₅ ≫ w₄ ≫ w₃).op p₂
  obtain ⟨ρ₄, hρ₄⟩ := exists_dmChartFunction_equiv Z₄
  obtain ⟨ρa, hρa⟩ := exists_dmChartFunction_equiv Za
  have hchain : ∀ z : Γ(Z₂.U, ⊤),
      cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF') (𝟙 A') τ₄
          (dmChartFunction Z₄ ((dmEtaleChartMap ρ').appTop ((dmEtaleChartMap ρ).appTop z))) =
        A'.obj.map (w₆ ≫ w₅).op
          (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF') (𝟙 A') τ₂
            (dmChartFunction Z₂ z)) := by
    intro z
    rw [hmapA']
    refine (pulledBackChartFunction_restrict i' hX' hF' ρ' w₆ τ₃ τ₄ hτ₄ _).trans ?_
    exact congrArg (A'.obj.map w₆.op)
      (pulledBackChartFunction_restrict i' hX' hF' ρ w₅ τ₂ τ₃ hτ₃ z)
  refine ⟨V₂, a' ≫ a,
    p', m', fun k l => cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF)
      (𝟙 A) qa (dmChartFunction Za (α₀ k l)),
    fun l => cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF')
      (𝟙 A') τ₄ (dmChartFunction Z₄ (y l)), ?_, fun k => ?_, fun l => ?_⟩
  · have e₁ : (rg.geometric.L.map ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
          (Type (u + 1))).map (yoneda.map (a' ≫ a)))).hom.app (op W₆) p' =
        (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
          (Type (u + 1))).obj (yoneda.obj V))).obj.map (w₆ ≫ w₅ ≫ w₄ ≫ w₃).op
          ((rg.geometric.L.map ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
            (Type (u + 1))).map (yoneda.map (a' ≫ a)))).hom.app (op W₂) p₂) :=
      NatTrans.naturality_apply (rg.geometric.L.map ((presheafToSheaf
        (etaleTopology F.toSchPseudofunctor) (Type (u + 1))).map (yoneda.map (a' ≫ a)))).hom
        (w₆ ≫ w₅ ≫ w₄ ≫ w₃).op p₂
    rw [e₁, ← hpV]
    simp only [op_comp, Functor.map_comp, Category.assoc]
    rfl
  · have hα' : ∀ l, cotangentPulledBackRingSections rg.geometric b p'
          (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF) (𝟙 A) qa
            (dmChartFunction Za (α₀ k l))) =
        cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF') (𝟙 A') τ₄
          (dmChartFunction Z₄ (ψ.appTop (α₀ k l))) := by
      intro l
      have h1 : cotangentPulledBackRingSections rg.geometric b p'
            (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF) (𝟙 A) qa
              (dmChartFunction Za (α₀ k l))) =
          A'.obj.map (w₆ ≫ w₅ ≫ w₄ ≫ w₃).op
            (cotangentPulledBackRingSections rg.geometric b p₂
              (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF) (𝟙 A) qa
                (dmChartFunction Za (α₀ k l)))) := by
        have h := pulledBackRingSections_restrict_map rg.geometric A b (𝟙 V₂)
          (w₆ ≫ w₅ ≫ w₄ ≫ w₃) p₂ p' (by
            rw [yoneda.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
            rfl)
          (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF) (𝟙 A) qa
            (dmChartFunction Za (α₀ k l)))
        refine (h.trans (congrArg _ ?_)).symm
        rw [op_id, CategoryTheory.Functor.map_id]
        rfl
      have h2 : A'.obj.map (w₆ ≫ w₅ ≫ w₄ ≫ w₃).op
            (cotangentPulledBackRingSections rg.geometric b p₂
              (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF) (𝟙 A) qa
                (dmChartFunction Za (α₀ k l)))) =
          A'.obj.map (w₆ ≫ w₅ ≫ w₄).op
            (cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF') (𝟙 A') τ
              (dmChartFunction Z' (φ.appTop (α₀ k l)))) := by
        have e : (w₆ ≫ w₅ ≫ w₄ ≫ w₃) = (w₆ ≫ w₅ ≫ w₄) ≫ w₃ := by
          simp only [Category.assoc]
        rw [e, hmapA']
        exact congrArg _ (hsq (α₀ k l))
      refine h1.trans (h2.trans ?_)
      have e : (w₆ ≫ w₅ ≫ w₄) = (w₆ ≫ w₅) ≫ w₄ := by simp only [Category.assoc]
      rw [e, hmapA']
      refine Eq.trans ?_ (hchain ((dmEtaleChartMap π).appTop (φ.appTop (α₀ k l)))).symm
      exact congrArg _
        (pulledBackChartFunction_restrict i' hX' hF' π w₄ τ τ₂ hτ₂ _).symm
    have hc : A'.obj.map (w₆ ≫ w₅ ≫ w₄ ≫ w₃ ≫ w₂ ≫ w₁).op (c k) =
        cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i' hX' hF') (𝟙 A') τ₄
          (dmChartFunction Z₄ (E k)) := by
      refine Eq.trans ?_ (hchain (e k)).symm
      rw [he k]
      have e' : (w₆ ≫ w₅ ≫ w₄ ≫ w₃ ≫ w₂ ≫ w₁) =
          ((w₆ ≫ w₅) ≫ w₄) ≫ (w₃ ≫ w₂ ≫ w₁) := by simp only [Category.assoc]
      rw [e', hmapA', hmapA' w₄ (w₆ ≫ w₅)]
    have e'' : ((((( w₆ ≫ w₅) ≫ w₄) ≫ w₃) ≫ w₂) ≫ w₁) =
        (w₆ ≫ w₅ ≫ w₄ ≫ w₃ ≫ w₂ ≫ w₁) := by simp only [Category.assoc]
    refine Eq.trans (by simp only [Category.assoc]; rfl) (hc.trans ?_)
    rw [hE k, hρ₄, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, map_mul, mul_comm, ← hρ₄, ← hρ₄]
    exact congrArg _ (hα' l).symm
  · have h := congrArg (fun z => cotangentPulledBackRingSections
      (inducedEtaleGeometricMorphism i hX hF) (𝟙 A) qa (dmChartFunction Za z)) (hα l)
    simp only [hρa, map_sum, map_zero, map_mul] at h
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
    rw [← hha k, mul_comm, ← hρa, ← hρa]

end HodgeAtoms
