module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.chart_h1_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.chart_twist_generation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_twist_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_index_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_index_chart_data
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import Mathlib.Analysis.Complex.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_index_chart_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.space_rep_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.OpenImmersion

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Cell(" A "," B ";" u "," v ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A)
    (G := StackInGroupoids.toSchPseudofunctor B)) u v

local notation "𝒪(" A ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)
local notation "dm(" T ")" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option quotPrecheck false in
local notation "Mod(" A ")" => SheafOfModules.{1} (ringCatSheaf 𝒪(A))

/-- A single representable étale surjective scheme chart `t : schemeStack T ⟶ X` covers the
final object of the small étale site of `X`. -/
theorem coversTop_of_etale_surjective_schemeChart
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) t) :
    (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun _ : PUnit.{1} => (⟨AlgSpace.ofScheme.obj T, t, ht⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor)) := by
  refine HodgeAtoms.jointEtaleCharts_coversTop hX
    (fun _ : PUnit.{1} => T) (fun _ => t) (fun _ => ht) (fun S s x => ?_)
  obtain ⟨R, π, hπ⟩ := ((isRepresentableWith_iff t).mp hsurj).2.2 S s
  obtain ⟨u, hu⟩ := hπ.surj x
  refine ⟨PUnit.unit, R, Points.map π.a (schemePoint π.U u), ?_⟩
  rw [← pointsMap_comp, ← yoneda.map_preimage (π.a ≫ R.toBase), schemePoint_map, hu]

/-- If `(D, p, q, α)` presents the 2-fibre product `U ×_X T`, then any base-change-invariant
representable property `P` on `t : T → X` transfers to `q : D → U`. -/
theorem isRepresentableWith_of_curveChartPresents
    {U X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U X)
    {T D : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) X) (p : D ⟶ T)
    (q : StackInGroupoids.Hom (schemeStack D) U)
    (α : Cell(schemeStack D, X; q.vcomp f, (schemeStackMap p).vcomp t))
    (hpres : curveChartPresents f t p q α)
    {P : BaseHomProperty.{0}} (ht : IsRepresentableWith P t) :
    IsRepresentableWith P q := by
  obtain ⟨e, he_eq⟩ := curveChartPresents_exists_bicatEquiv f t p q α hpres
  have hfst : IsRepresentableWith P (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f t) :=
    twoFiberProductFst_isRepresentableWith_gen f t U.isGroupoid (schemeStack T).isGroupoid ht
  have hcomp : IsRepresentableWith P
      (e.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f t)) :=
    IsRepresentableWith.comp_equivalence e hfst
  let θfst : Cell(schemeStack D, U;
      e.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f t), q) := by
    rw [he_eq]
    exact twoFibreProductLift_fstIso.{0, 1, 0, 1} f t q (schemeStackMap p) α
  exact isRepresentableWith_of_iso θfst hcomp

/-- Precomposing a chart `(D, p, q, α)` presenting `U ×_X T` with a scheme isomorphism
`i : Y ⟶ D` still presents `U ×_X T`. -/
theorem curveChartPresents_precomp_iso
    {U X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U X)
    {T D Y : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) X) (p : D ⟶ T)
    (q : StackInGroupoids.Hom (schemeStack D) U)
    (α : Cell(schemeStack D, X; q.vcomp f, (schemeStackMap p).vcomp t))
    (hpres : curveChartPresents f t p q α)
    (i : Y ⟶ D) [IsIso i] :
    ∃ αY : Cell(schemeStack Y, X;
        ((schemeStackMap i).vcomp q).vcomp f, (schemeStackMap (i ≫ p)).vcomp t),
      curveChartPresents f t (i ≫ p) ((schemeStackMap i).vcomp q) αY := by
  rcases (curveChartPresents_iff f t p q α).mp hpres with ⟨C, hapex, hfst, hsnd, hcomm⟩
  rcases C with ⟨hg1, hg2, hg3, apex, fstC, sndC, commC, isEqC⟩
  dsimp only at hapex hfst hsnd hcomm
  subst hapex
  obtain rfl : q = fstC := (eq_of_heq hfst).symm
  obtain rfl : schemeStackMap p = sndC := (eq_of_heq hsnd).symm
  obtain rfl : α = commC := (eq_of_heq hcomm).symm
  have haux : ∀ (sndY : StackInGroupoids.Hom (schemeStack Y) (schemeStack T)),
      sndY = (schemeStackMap i).vcomp (schemeStackMap p) →
      ∃ (αY : Cell(schemeStack Y, X; ((schemeStackMap i).vcomp q).vcomp f, sndY.vcomp t))
        (C' : TwoCartesianSquare f t),
        C'.apex = (schemeStack Y).toSchPseudofunctor ∧
          HEq C'.fst ((schemeStackMap i).vcomp q) ∧ HEq C'.snd sndY ∧ HEq C'.comm αY := by
    intro sndY hsndY
    subst hsndY
    let αY : Cell(schemeStack Y, X;
        ((schemeStackMap i).vcomp q).vcomp f,
        ((schemeStackMap i).vcomp (schemeStackMap p)).vcomp t) :=
      Pseudofunctor.StrongTrans.associator (schemeStackMap i) q f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap i) α ≪≫
      (Pseudofunctor.StrongTrans.associator (schemeStackMap i) (schemeStackMap p) t).symm
    refine ⟨αY,
      { isGroupoidValued_source := hg1
        isGroupoidValued_target := hg2
        isGroupoidValued_base := hg3
        apex := (schemeStack Y).toSchPseudofunctor
        fst := (schemeStackMap i).vcomp q
        snd := (schemeStackMap i).vcomp (schemeStackMap p)
        comm := αY
        isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
    let Fi := ((schemeStackMap i).app ⟨b⟩).toFunctor
    have : Fi.IsEquivalence := schemeStackMap_isEquivalence i ⟨b⟩
    let GD := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ((schemeStack D).toSchPseudofunctor.obj ⟨b⟩)).obj
      { fst := (q.app ⟨b⟩).toFunctor
        snd := ((schemeStackMap p).app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨b⟩) }
    have : GD.IsEquivalence := isEqC b
    let GY := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ((schemeStack Y).toSchPseudofunctor.obj ⟨b⟩)).obj
      { fst := (((schemeStackMap i).vcomp q).app ⟨b⟩).toFunctor
        snd := (((schemeStackMap i).vcomp (schemeStackMap p)).app ⟨b⟩).toFunctor
        iso := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αY ⟨b⟩) }
    have hIsoApp : ∀ x, ((GY.obj x).iso.hom) = ((Fi ⋙ GD).obj x).iso.hom := by
      intro x
      change (Pseudofunctor.StrongTrans.isoApp αY ⟨b⟩).hom.toNatTrans.app x =
        (Pseudofunctor.StrongTrans.isoApp α ⟨b⟩).hom.toNatTrans.app (Fi.obj x)
      rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      simp [αY, Pseudofunctor.StrongTrans.associator, Bicategory.whiskerLeftIso, Fi]
      exact (Category.id_comp _).trans (Category.comp_id _)
    let eNat : Fi ⋙ GD ≅ GY :=
      NatIso.ofComponents
        (fun x =>
          { hom :=
              { fst := 𝟙 _
                snd := 𝟙 _
                w := by
                  change (f.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ (GY.obj x).iso.hom =
                    ((Fi ⋙ GD).obj x).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
                  simp [hIsoApp x] }
            inv :=
              { fst := 𝟙 _
                snd := 𝟙 _
                w := by
                  change (f.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ ((Fi ⋙ GD).obj x).iso.hom =
                    (GY.obj x).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
                  simp [hIsoApp x] }
            hom_inv_id := by ext <;> simp
            inv_hom_id := by ext <;> simp })
        (fun {x y} m => by
          obtain ⟨⟨x'⟩⟩ := x
          obtain ⟨⟨y'⟩⟩ := y
          obtain rfl : x' = y' := Discrete.eq_of_hom m
          have hm : m = 𝟙 _ := Subsingleton.elim (α := Discrete.mk x' ⟶ Discrete.mk x') m (𝟙 _)
          subst hm
          ext <;> simp)
    exact Functor.isEquivalence_of_iso eNat
  obtain ⟨αY, C', h1, h2, h3, h4⟩ := haux (schemeStackMap (i ≫ p)) (schemeStackMap_comp_eq i p)
  exact ⟨αY, (curveChartPresents_iff f t (i ≫ p) ((schemeStackMap i).vcomp q) αY).mpr
    ⟨C', h1, h2, h3, h4⟩⟩

/-- Global twist choice for a family of prestable curves `π : U → X` over a finite-type
Deligne–Mumford stack `X / Spec ℂ` with `π`-ample invertible sheaf `L` and finite locally free
sheaf `V`: there is `N ≥ 1` such that for every `n ≥ N`, the first direct image
`R^1 π_* (V ⊗ L^{⊗ n})` vanishes, the adjunction counit `π^* π_* (V ⊗ L^{⊗ n}) ⟶ V ⊗ L^{⊗ n}`
is an epimorphism, and the twisted evaluation `curveTwistEvaluation φ L V n` is an epimorphism. -/
theorem exists_global_curve_twist
    {U X : StackOver (Spec (CommRingCat.of ℂ))}
    (π : StackOver.Hom U X)
    (hU : IsDeligneMumford U.X) (hX : IsDeligneMumford X.X)
    (hXft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hproper : IsProperStack π.left)
    (L V : Mod(U.X))
    (hL : TauCeti.SheafOfModules.IsInvertible.{1} L)
    (hV : SheafOfModules.isFiniteLocallyFree.{1} _ V)
    (hCharts : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X.X),
      ∃ (D : Scheme.{0}) (p : D ⟶ T) (q : StackInGroupoids.Hom (schemeStack D) U.X),
        (∃ α, curveChartPresents π.left t p q α) ∧ PrestableFamily p)
    (hAmple : ∀ (T D : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X.X)
        (p : D ⟶ T) (q : StackInGroupoids.Hom (schemeStack D) U.X),
      (∃ α, curveChartPresents π.left t p q α) →
      ∀ B : T.Opens, IsAffineOpen B →
        let Y := (p ⁻¹ᵁ B).toScheme
        let hY := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)
        let Yₒ := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
        let qB : StackInGroupoids.Hom (schemeStack Y) U.X :=
          Pseudofunctor.StrongTrans.vcomp (schemeStackMap (p ⁻¹ᵁ B).ι) q
        let Lₑ := (Sheaf.modulePullback 𝒪(U.X) Yₒ
          (inducedEtaleRingedToposMorphism qB hU hY)).obj L
        let Lᵣ := (SheafOfModules.restrictScalars.{1}
          (structureSheafComparison (schemeStack Y)).inv).obj Lₑ
        let chart := ((schemeEtaleComparisonFunctor Y).obj (Scheme.Etale.mk (𝟙 Y))).object
        let Lz := (zariskiRestriction (schemeStack Y).toSchPseudofunctor
          Y chart.v chart.isEtale).obj Lᵣ
        ∃ M : InvertibleSheaf Y, HodgeAtoms.IsAmple Y M ∧
          Nonempty (Lz.val ≅ uliftModulePresheaf.{1} _
            ((Scheme.Modules.toPresheafOfModules Y).obj M.obj))) :
    let φ := inducedEtaleRingedToposMorphism π.left hX hU
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      IsZero ((curveFirstDirectImage φ).obj (V ⊗ TauCeti.tensorPow L n)) ∧
      Epi ((Sheaf.modulePullbackDirectImageAdjunction 𝒪(X.X) 𝒪(U.X) φ).counit.app
        (V ⊗ TauCeti.tensorPow L n)) ∧
      Epi (curveTwistEvaluation φ L V n) := by
  classical
  have hfRep : IsRepresentableWith (fun _ _ _ => True) π.left := by
    rcases (isRepresentableWith_iff π.left).mp ((IsProperStack.iff_representable π.left).mp hproper)
      with ⟨h1, h2, h3⟩
    exact (isRepresentableWith_iff π.left).mpr ⟨h1, h2, fun T t =>
      let ⟨R, _⟩ := h3 T t
      ⟨R, trivial⟩⟩
  -- Pick a single affine étale surjective atlas `T → X` locally of finite type over `Spec ℂ`.
  obtain ⟨T_over, t_over, hTaff, hTlft, htEt, htSurj⟩ :=
    exists_affine_etale_atlas X hX hXft
  have : IsAffine T_over.left := hTaff
  have : LocallyOfFiniteType T_over.hom := hTlft
  have : IsLocallyNoetherian (Spec (CommRingCat.of ℂ)) := inferInstance
  have : IsLocallyNoetherian T_over.left :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian T_over.hom
  -- Obtain a prestable chart `(D, p, q, α)` over `T` and restrict to the top affine open `B = ⊤`.
  obtain ⟨D, p, q, ⟨α, hpres⟩, hpPrest⟩ := hCharts T_over.left t_over.left
  let Y := (p ⁻¹ᵁ (⊤ : T_over.left.Opens)).toScheme
  let iY : Y ⟶ D := (p ⁻¹ᵁ (⊤ : T_over.left.Opens)).ι
  have hiY : IsIso iY :=
    AlgebraicGeometry.isIso_of_isOpenImmersion_of_opensRange_eq_top iY (by simp [iY])
  let pY : Y ⟶ T_over.left := iY ≫ p
  let qY : StackInGroupoids.Hom (schemeStack Y) U.X := (schemeStackMap iY).vcomp q
  have : PrestableFamily pY :=
    MorphismProperty.RespectsIso.precomp (@PrestableFamily) iY p hpPrest
  obtain ⟨αY, hpresY⟩ := curveChartPresents_precomp_iso π.left t_over.left p q α hpres iY
  obtain ⟨M, hM, hLM⟩ := hAmple T_over.left D t_over.left p q ⟨α, hpres⟩ ⊤
    (isAffineOpen_top T_over.left)
  -- Apply chartwise H^1 vanishing (c1) and chartwise generation (c2).
  obtain ⟨N₁, hN₁, hVan⟩ := exists_twist_chart_h1_vanishing π.left hU hX hfRep
    t_over.left htEt pY qY αY hpresY L V hL hV M hM hLM
  obtain ⟨N₂, hN₂, hGen⟩ := exists_twist_chart_generation π.left hU hX hfRep
    t_over.left htEt pY qY αY hpresY L V hL hV M hM hLM
  have hcovX := coversTop_of_etale_surjective_schemeChart hX T_over.left t_over.left htEt htSurj
  have hqYEt : IsRepresentableWith (HoldsViaSome @Etale) qY :=
    isRepresentableWith_of_curveChartPresents π.left t_over.left pY qY αY hpresY htEt
  have hqYSurj : IsRepresentableWith (HoldsViaSome @Surjective) qY :=
    isRepresentableWith_of_curveChartPresents π.left t_over.left pY qY αY hpresY htSurj
  have hcovU := coversTop_of_etale_surjective_schemeChart hU Y qY hqYEt hqYSurj
  refine ⟨max N₁ N₂, le_trans hN₁ (le_max_left _ _), fun n hn => ?_⟩
  have hH1 : IsZero ((curveFirstDirectImage (inducedEtaleRingedToposMorphism π.left hX hU)).obj
      (V ⊗ TauCeti.tensorPow L n)) :=
    isZero_of_etaleSchemeCover_modulePullback hX _ (fun _ : PUnit.{1} => T_over.left)
      (fun _ => t_over.left) (fun _ => htEt) hcovX
      (fun _ => hVan n (le_trans (le_max_left _ _) hn))
  have hCounit : Epi ((Sheaf.modulePullbackDirectImageAdjunction 𝒪(X.X) 𝒪(U.X)
      (inducedEtaleRingedToposMorphism π.left hX hU)).counit.app (V ⊗ TauCeti.tensorPow L n)) :=
    epi_of_etaleSchemeCover_modulePullback hU _ (fun _ : PUnit.{1} => Y)
      (fun _ => qY) (fun _ => hqYEt) hcovU
      (fun _ => hGen n (le_trans (le_max_right _ _) hn))
  have : Epi (((structureSheafCommRing X.toOver.left.toSchPseudofunctor).modulePullbackDirectImageAdjunction
      (structureSheafCommRing U.toOver.left.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (Over.Hom.left π) hX hU)).counit.app
      (V ⊗ TauCeti.tensorPow L n)) := hCounit
  have : HasPullbacks (AlgebraicSpaceEtaleObject U.X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks U.X.toSchPseudofunctor
  have : HasPullbacks (AlgebraicSpaceEtaleObject U.toOver.left.toSchPseudofunctor) :=
    etaleSite_hasPullbacks U.toOver.left.toSchPseudofunctor
  have : HasBinaryProducts (AlgebraicSpaceEtaleObject U.X.toSchPseudofunctor) :=
    etaleSite_hasBinaryProducts U.X hU
  have : TauCeti.SheafOfModules.IsInvertible.{1} L := hL
  have : TauCeti.SheafOfModules.IsInvertible.{1} (TauCeti.tensorPow L n) :=
    curveTwistPowerInvertible L n
  have hEval : Epi (curveTwistEvaluation (inducedEtaleRingedToposMorphism π.left hX hU) L V n) :=
    curveTwistEvaluation_epi_of_counit_epi (inducedEtaleRingedToposMorphism π.left hX hU) L V n
  exact ⟨hH1, hCounit, hEval⟩

end HodgeAtoms.Stack
