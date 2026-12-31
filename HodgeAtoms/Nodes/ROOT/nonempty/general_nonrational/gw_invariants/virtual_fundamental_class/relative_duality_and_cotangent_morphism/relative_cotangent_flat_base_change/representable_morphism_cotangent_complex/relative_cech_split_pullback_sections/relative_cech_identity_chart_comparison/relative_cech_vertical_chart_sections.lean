module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.relative_cech_lift_combination
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_sections_of_vertical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_restrict_chart_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_restrict_chart_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.relative_cech_vertical_chart_sections.lift_combination_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.relative_cech_vertical_chart_sections.degree_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_section_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_wrap

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)

set_option quotPrecheck false in
local notation "D" => strictifyRepresentedDiagram
  (relativeCechDiagram f a.map)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
local notation "Tot" => SimplicialSpaceEtaleSite D
local notation "Et" => AlgebraicSpaceEtaleObject X.toSchPseudofunctor
local notation "Lift" => relativeCechEtaleLift hS f hf a
local notation "P" => relativeCechEtalePullbackRepresentable hS f hf a
local notation "O" => structureSheafCommRing X.toSchPseudofunctor
local notation "RTot" => SimplicialSpaceEtaleSite.structureSheaf D
local notation "ε" => relativeCotangentAugmentation hS f hf a hX
local notation "J" => etaleTopology X.toSchPseudofunctor
local notation "K" => SimplicialSpaceEtaleSite.topology D
local notation "ιL" => relativeCechLiftIdentification hS f hf a hX
local notation "post" => relativeCechEtaleLiftPostcompose hS f hf a hX
variable (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
set_option quotPrecheck false in
local notation "N" => (Sheaf.modulePullback O RTot ε).obj M
local notation "lin" => relativeCechLiftCombination hS f hf a hX M

/-- Restricting a linear combination of restricted sections is the linear combination of the
sections restricted in one step, with pulled-back coefficients. -/
private theorem spCompApp_linearCombination {A B C E : Spaces.AlgSpace.{u}}
    (MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing E))) (t : B ⟶ A) (r : A ⟶ C) (κ : C ⟶ E)
    {q : B ⟶ C} {s : B ⟶ E} (htr : t ≫ r = q) (ht : t ≫ r ≫ κ = s) (hk : q ≫ κ = s) (m : ℕ)
    (l : Fin m → globalFunctions A.obj) (z : Fin m → chartSections ((spModPbDef κ).obj MW)) :
    ∑ i, chartFunction B (globalFunctionsMap t.hom (l i)) • spCompApp MW q hk (z i) =
      spCompApp MW t ht (∑ i, chartFunction A (l i) • spCompApp MW r rfl (z i)) := by
  rw [spCompApp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spCompApp_smul, spCompApp_comp MW t r rfl ht htr hk]

/-- An additive function with known values on finitely many elements has the expected value at
their sum. -/
private theorem additive_value_sum {F G : Type*} [AddCommGroup F] [AddCommGroup G] (e : F → G)
    (hadd : ∀ y w, e (y + w) = e y + e w) {m : ℕ} (w : Fin m → F) (z : Fin m → G)
    (hz : ∀ i, e (w i) = z i) {y : F} (hy : y = ∑ i, w i) : e y = ∑ i, z i := by
  rw [hy]
  exact (map_sum (AddMonoidHom.mk' e hadd) w Finset.univ).trans
    (Finset.sum_congr rfl fun i _ => hz i)

/-- On each individual degree, use the same chart values for finite
linear combinations. No transition between distinct degrees is assumed. -/
@[blueprint "relative_cech_vertical_chart_sections"]
theorem relativeCechVerticalChartSections (W : Et) :
    let MW : SheafOfModules.{u + 1} (ringCatSheaf (spRing W.V)) :=
      (restrictChartFunctor hX W).obj M
    let F := SheafOfModules.toSheaf (ringCatSheaf O) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})
    let B := (SheafOfModules.toSheaf (ringCatSheaf RTot) ⋙
      sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N
    let μ := (modulePullbackDirectImageAdjunction O RTot ε).unit.app M
    let η := F.map μ ≫ eqToHom (Functor.congr_obj
      (moduleDirectImage_comp_underlying (R := O) (S := RTot) ε) N)
    let tr := (((ε).geometric.adj.homEquiv
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj W)) B).trans
      (((sheafificationAdjunction J (Type (u + 1))).homEquiv
        (yoneda.obj W) ((ε).geometric.R.obj B)).trans yonedaEquiv)).symm
    ∃ (eW : (F.obj M).obj.obj (op W) ≃ chartSections MW)
      (z : ∀ (A : Spaces.AlgSpace.{u}) (V : Et) (k : V ⟶ W) (r : A ⟶ V.V)
        (m : ℕ) (x : Fin m → M.val.obj (op V)) (l : Fin m → globalFunctions A.obj),
        chartSections ((spModPbDef (r ≫ k.φ)).obj MW)),
      ∀ n : SemiSimplexCategoryᵒᵖ,
      ∃ e : ∀ U : Tot, U.obj.right = n → ∀ p : Lift U W,
        B.obj.obj (op U) ≃ chartSections ((spModPbDef p.liftedMap).obj MW),
      (∀ (U : Tot) (hn : U.obj.right = n) (p : Lift U W) (x : (F.obj M).obj.obj (op W)),
        e U hn p (((ιL W).inv ≫ (tr (η.hom.app (op W) x)).hom).app (op U) p) =
          spSectionPullbackDef p.liftedMap (eW x)) ∧
      (∀ (U E : Tot) (hu : U.obj.right = n) (he : E.obj.right = n)
        (p : Lift U W) (d : E ⟶ U) (y : B.obj.obj (op U)),
        e E he ((P W).map d.op p) (B.obj.map d.op y) =
          spCompApp MW d.hom.left (relativeCechEtalePullbackRepresentable_map_liftedMap hS f hf a p d)
            (e U hu p y)) ∧
      (∀ (A : Spaces.AlgSpace.{u}) (V : Et) (k : V ⟶ W) (r : A ⟶ V.V)
        (m : ℕ) (x : Fin m → M.val.obj (op V)) (l : Fin m → globalFunctions A.obj)
        (U : Tot) (hn : U.obj.right = n) (p : Lift U W) (q : Lift U V)
        (t : U.obj.left ⟶ A), post k q = p → t ≫ r = q.liftedMap →
        ∀ ht : t ≫ r ≫ k.φ = p.liftedMap,
          e U hn p (lin x l t q) = spCompApp MW t ht (z A V k r m x l)) := by
  intro MW F B μ η tr
  let e := fun n => (exists_totalChartValue hS f hf a hX M W n).choose
  have he := fun n => (exists_totalChartValue hS f hf a hX M W n).choose_spec
  refine ⟨chartRestrictionSectionEquiv hX W M, fun A V k r m x l =>
    ∑ i : Fin m, chartFunction A (l i) • spCompApp MW r rfl (chartPostSection hX M k (x i)), ?_⟩
  intro n
  obtain ⟨h1, h2, h3, h4, h5⟩ := he n
  refine ⟨fun U hn p => Equiv.ofBijective (e n U hn p) (h1 U hn p), ?_, ?_, ?_⟩
  · intro U hn p x
    refine (congrArg (e n U hn p) ?_).trans (h3 U hn p x)
    have h := relativeCechLiftSection_eq_pointValue hS f hf a hX M W U p x
    dsimp only [tr, η, μ, B, F] at h ⊢
    convert h using 1
  · intro U E hu hE p d y
    exact h4 U E hu hE d p y
  · intro A V k r m x l U hn p q t hp ht ht'
    have hk : q.liftedMap ≫ k.φ = p.liftedMap := by rw [← ht, Category.assoc, ht']
    refine (additive_value_sum (e n U hn p) (h2 U hn p) _ _
      (fun i => h5 U hn p V k q hp hk (globalFunctionsMap t.hom (l i)) (x i))
      (relativeCechLiftCombination_eq_pointValue hS f hf a hX M x l t q)).trans ?_
    exact spCompApp_linearCombination MW t r k.φ ht ht' hk m l _

end HodgeAtoms.Stack
