module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_section_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.relative_cech_lift_combination
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.relative_cech_vertical_chart_sections.degree_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.relativeCechDegreeAugmentation_ringed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.ThickeningPushoutModuleCharts
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences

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

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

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
set_option quotPrecheck false in
local notation "gen" => fun {V : Et} {U : Tot} (q : Lift U V) (x : M.val.obj (op V)) =>
  modulePullbackPointValue ε M ((ιL V).inv.app (op U) q) x

/-- The degree value: a section of the total pullback at a degree chart, as a section of the
pullback of `M` to the degree. -/
private noncomputable def levelValue (n : SemiSimplexCategoryᵒᵖ)
    (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
    (y : (N).val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c))) :
    ↥(((etalePullback hX (algebraicSpace_isDeligneMumford ((D).obj n))
      (relativeCechSourceAugmentation hS f hf a n)).obj M).val.obj (op c)) :=
  (exists_degreeValue hS f hf a hX M n).choose c y

/-- The chart value of a section of the total pullback at a degree chart with a lift. -/
private noncomputable def degreeChartValue (W : Et) (n : SemiSimplexCategoryᵒᵖ)
    (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
    (p : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) W) (y : (N).val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c))) :
    chartSections ((spModPbDef p.liftedMap).obj ((restrictChartFunctor hX W).obj M)) :=
  chartSectionValue hX (algebraicSpace_isDeligneMumford ((D).obj n)) M
    (relativeCechSourceAugmentation hS f hf a n) (relativeCechDegreeLiftPair hX hS f hf a n W c p)
    (relativeCechDegreeLiftPair_fst hX hS f hf a n W c p) (levelValue hS f hf a hX M n c y)

private theorem degreeChartValue_bijective (W : Et) (n : SemiSimplexCategoryᵒᵖ)
  (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
  (p : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) W) :
    Function.Bijective (degreeChartValue hS f hf a hX M W n c p) :=
  (chartSectionValue_bijective hX (algebraicSpace_isDeligneMumford ((D).obj n)) M
    (relativeCechSourceAugmentation hS f hf a n) _
    (relativeCechDegreeLiftPair_fst hX hS f hf a n W c p)).comp
    ((exists_degreeValue hS f hf a hX M n).choose_spec.1 c)

private theorem degreeChartValue_add (W : Et) (n : SemiSimplexCategoryᵒᵖ)
  (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
  (p : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) W) (y w : (N).val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c))) :
    degreeChartValue hS f hf a hX M W n c p (y + w) =
      degreeChartValue hS f hf a hX M W n c p y + degreeChartValue hS f hf a hX M W n c p w :=
  (congrArg _ ((exists_degreeValue hS f hf a hX M n).choose_spec.2.2.2.1 c y w)).trans
    (chartSectionValue_add hX (algebraicSpace_isDeligneMumford ((D).obj n)) M
      (relativeCechSourceAugmentation hS f hf a n) _ _ _ _)

private theorem levelValue_gen (n : SemiSimplexCategoryᵒᵖ)
  (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor) (V : Et) (q : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) V) (x : M.val.obj (op V)) :
    levelValue hS f hf a hX M n c (gen q x) =
      etaleSectionPullbackPub (relativeCechSourceAugmentation hS f hf a n) hX
        (algebraicSpace_isDeligneMumford ((D).obj n)) M V c
        (relativeCechDegreeLiftPair hX hS f hf a n V c q) x :=
  (exists_degreeValue hS f hf a hX M n).choose_spec.2.2.1 c V q x

private theorem degreeChartValue_gen (W : Et) (n : SemiSimplexCategoryᵒᵖ)
  (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
  (p : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) W) (x : M.val.obj (op W)) :
    degreeChartValue hS f hf a hX M W n c p (gen p x) =
      spSectionPullbackDef p.liftedMap (chartRestrictionSectionEquiv hX W M x) := by
  rw [degreeChartValue, levelValue_gen]
  exact chartSectionValue_pullback hX (algebraicSpace_isDeligneMumford ((D).obj n)) M
    (relativeCechSourceAugmentation hS f hf a n) _ _ x

private theorem degreeChartValue_map (W : Et) (n : SemiSimplexCategoryᵒᵖ)
  (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
  (p : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) W)
    {c' : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor} (d : c' ⟶ c)
    (y : (N).val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c))) :
    degreeChartValue hS f hf a hX M W n c' ((P W).map ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d).op p)
        ((N).val.map ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d).op y) =
      spCompApp ((restrictChartFunctor hX W).obj M) ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d).hom.left
        (relativeCechEtalePullbackRepresentable_map_liftedMap hS f hf a p ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d))
        (degreeChartValue hS f hf a hX M W n c p y) := by
  refine (congrArg _ ((exists_degreeValue hS f hf a hX M n).choose_spec.2.1 c c' d y)).trans ?_
  exact chartSectionValue_restrict hX (algebraicSpace_isDeligneMumford ((D).obj n)) M
    (relativeCechSourceAugmentation hS f hf a n) d _ _
    (relativeCechDegreeLiftPair_map hX hS f hf a n W d p)
    (relativeCechDegreeLiftPair_fst hX hS f hf a n W c p)
    (relativeCechDegreeLiftPair_fst hX hS f hf a n W c' ((P W).map ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d).op p))
    (relativeCechEtalePullbackRepresentable_map_liftedMap hS f hf a p ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d)) _

/-- The class of a global function in the structure sheaf of the total site. -/
private noncomputable def totalClass (U : Tot) (g : globalFunctions U.obj.left.obj) :
    (ringCatSheaf RTot).obj.obj (op U) :=
  (toSheafify K (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
    commRingUniverseLift.{0, u + 1})).app (op U) (ULift.up g)

private theorem degreeChartValue_smul (W : Et) (n : SemiSimplexCategoryᵒᵖ)
  (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
  (p : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) W) 
    (g : globalFunctions ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c).obj.left.obj)
    (y : (N).val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c))) :
    degreeChartValue hS f hf a hX M W n c p (totalClass hS f hf a ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) g • y) =
      chartFunction ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c).obj.left g • degreeChartValue hS f hf a hX M W n c p y :=
  (congrArg _ ((exists_degreeValue hS f hf a hX M n).choose_spec.2.2.2.2 c g y)).trans
    (chartSectionValue_smul hX (algebraicSpace_isDeligneMumford ((D).obj n)) M
      (relativeCechSourceAugmentation hS f hf a n) _ _ g _)

private theorem degreeChartValue_post (W : Et) (n : SemiSimplexCategoryᵒᵖ)
  (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
  (p : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) W) {V : Et} (k : V ⟶ W) (q : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) V)
    (hp : post k q = p) (hk : q.liftedMap ≫ k.φ = p.liftedMap) (x : M.val.obj (op V)) :
    degreeChartValue hS f hf a hX M W n c p (gen q x) =
      spCompApp ((restrictChartFunctor hX W).obj M) q.liftedMap hk (chartPostSection hX M k x) := by
  rw [degreeChartValue, levelValue_gen]
  exact chartSectionValue_post hX (algebraicSpace_isDeligneMumford ((D).obj n)) M
    (relativeCechSourceAugmentation hS f hf a n) k _ _
    ((congrArg _ hp.symm).trans (relativeCechDegreeLiftPair_postcompose hX hS f hf a n k c q))
    (relativeCechDegreeLiftPair_fst hX hS f hf a n V c q)
    (relativeCechDegreeLiftPair_fst hX hS f hf a n W c p) hk x

private theorem degreeChartValue_smul_gen (W : Et) (n : SemiSimplexCategoryᵒᵖ)
  (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
  (p : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) W) {V : Et} (k : V ⟶ W) (q : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) V)
    (hp : post k q = p) (hk : q.liftedMap ≫ k.φ = p.liftedMap)
    (g : globalFunctions ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c).obj.left.obj) (x : M.val.obj (op V)) :
    degreeChartValue hS f hf a hX M W n c p (totalClass hS f hf a ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) g • gen q x) =
      chartFunction ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c).obj.left g •
        spCompApp ((restrictChartFunctor hX W).obj M) q.liftedMap hk (chartPostSection hX M k x) :=
  (degreeChartValue_smul hS f hf a hX M W n c p g _).trans
    (congrArg _ (degreeChartValue_post hS f hf a hX M W n c p k q hp hk x))

/-- In each degree, sections of the total pullback at a degree chart with a lift are sections
of the pullback of the chart restriction along the lifted map. -/
private theorem exists_degreeChartValue (W : Et) (n : SemiSimplexCategoryᵒᵖ) :
    ∃ e : ∀ (c : AlgebraicSpaceEtaleObject (ofAlgSpace ((D).obj n)).toSchPseudofunctor)
        (p : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) W),
        (N).val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) →
          chartSections ((spModPbDef p.liftedMap).obj ((restrictChartFunctor hX W).obj M)),
      (∀ c p, Function.Bijective (e c p)) ∧
      (∀ c p y w, e c p (y + w) = e c p y + e c p w) ∧
      (∀ c p (x : M.val.obj (op W)), e c p (gen p x) =
        spSectionPullbackDef p.liftedMap (chartRestrictionSectionEquiv hX W M x)) ∧
      (∀ c c' (d : c' ⟶ c) p y,
        e c' ((P W).map ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d).op p)
            ((N).val.map ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d).op y) =
          spCompApp ((restrictChartFunctor hX W).obj M)
            ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d).hom.left
            (relativeCechEtalePullbackRepresentable_map_liftedMap hS f hf a p
              ((SimplicialSpaceEtaleSite.degreeInclusion D n).map d)) (e c p y)) ∧
      (∀ c p (V : Et) (k : V ⟶ W)
        (q : Lift ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c) V),
        post k q = p → ∀ (hk : q.liftedMap ≫ k.φ = p.liftedMap)
        (g : globalFunctions ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c).obj.left.obj)
        (x : M.val.obj (op V)),
        e c p ((show (ringCatSheaf RTot).obj.obj
            (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) from
          (toSheafify K (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
            commRingUniverseLift.{0, u + 1})).app
            (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj c)) (ULift.up g)) • gen q x) =
          chartFunction _ g • spCompApp ((restrictChartFunctor hX W).obj M) q.liftedMap hk
            (chartPostSection hX M k x)) := by
  refine ⟨degreeChartValue hS f hf a hX M W n, degreeChartValue_bijective hS f hf a hX M W n,
    fun c p y w => degreeChartValue_add hS f hf a hX M W n c p y w,
    fun c p x => degreeChartValue_gen hS f hf a hX M W n c p x,
    fun c c' d p y => degreeChartValue_map hS f hf a hX M W n c p d y, ?_⟩
  intro c p V k q hp hk g x
  exact degreeChartValue_smul_gen hS f hf a hX M W n c p k q hp hk g x

/-- In each degree, sections of the total pullback at a total chart with a lift are sections
of the pullback of the chart restriction along the lifted map, compatibly with pulled-back
sections, restriction inside the degree and multiples of sections from smaller charts. -/
theorem exists_totalChartValue (W : Et) (n : SemiSimplexCategoryᵒᵖ) :
    ∃ e : ∀ (U : Tot), U.obj.right = n → ∀ (p : Lift U W), (N).val.obj (op U) →
          chartSections ((spModPbDef p.liftedMap).obj ((restrictChartFunctor hX W).obj M)),
      (∀ U hn p, Function.Bijective (e U hn p)) ∧
      (∀ U hn p y w, e U hn p (y + w) = e U hn p y + e U hn p w) ∧
      (∀ U hn p (x : M.val.obj (op W)), e U hn p (gen p x) =
        spSectionPullbackDef p.liftedMap (chartRestrictionSectionEquiv hX W M x)) ∧
      (∀ (U E : Tot) (hn : U.obj.right = n) (hE : E.obj.right = n) (d : E ⟶ U) p y,
        e E hE ((P W).map d.op p) ((N).val.map d.op y) =
          spCompApp ((restrictChartFunctor hX W).obj M) d.hom.left
            (relativeCechEtalePullbackRepresentable_map_liftedMap hS f hf a p d) (e U hn p y)) ∧
      (∀ U hn p (V : Et) (k : V ⟶ W) (q : Lift U V), post k q = p →
        ∀ (hk : q.liftedMap ≫ k.φ = p.liftedMap) (g : globalFunctions U.obj.left.obj)
          (x : M.val.obj (op V)),
        e U hn p ((show (ringCatSheaf RTot).obj.obj (op U) from
          (toSheafify K (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
            commRingUniverseLift.{0, u + 1})).app (op U) (ULift.up g)) • gen q x) =
          chartFunction _ g • spCompApp ((restrictChartFunctor hX W).obj M) q.liftedMap hk
            (chartPostSection hX M k x)) := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := exists_degreeChartValue hS f hf a hX M W n
  let F := SimplicialSpaceEtaleSite.degreeInclusion D n
  have hF : ∀ U : Tot, U.obj.right = n → ∃ c, F.obj c = U := by
    intro U hn
    subst hn
    exact ⟨_, SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total U⟩
  have hfull := degreeInclusion_full D n
  let val : ∀ (c) (U : Tot) (_ : F.obj c = U) (p : Lift U W), (N).val.obj (op U) →
      chartSections ((spModPbDef p.liftedMap).obj ((restrictChartFunctor hX W).obj M)) :=
    fun c U h => Eq.rec (motive := fun U _ => ∀ p : Lift U W, (N).val.obj (op U) →
      chartSections ((spModPbDef p.liftedMap).obj ((restrictChartFunctor hX W).obj M))) (e c) h
  refine ⟨fun U hn => val (hF U hn).choose U (hF U hn).choose_spec, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hn
    beta_reduce
    generalize (hF U hn).choose_spec = h
    generalize (hF U hn).choose = c at h ⊢
    subst h
    exact h1 c
  · intro U hn
    beta_reduce
    generalize (hF U hn).choose_spec = h
    generalize (hF U hn).choose = c at h ⊢
    subst h
    exact h2 c
  · intro U hn
    beta_reduce
    generalize (hF U hn).choose_spec = h
    generalize (hF U hn).choose = c at h ⊢
    subst h
    exact h3 c
  · intro U E hn hE
    beta_reduce
    generalize (hF U hn).choose_spec = h
    generalize (hF U hn).choose = c at h ⊢
    generalize (hF E hE).choose_spec = h'
    generalize (hF E hE).choose = c' at h' ⊢
    subst h h'
    intro d p y
    obtain ⟨d, rfl⟩ := F.map_surjective d
    exact h4 c c' d p y
  · intro U hn
    beta_reduce
    generalize (hF U hn).choose_spec = h
    generalize (hF U hn).choose = c at h ⊢
    subst h
    exact h5 c

end HodgeAtoms.Stack
