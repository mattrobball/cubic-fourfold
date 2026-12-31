module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothRelativeCotangentOnCech
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsEtaleLocalization
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import Mathlib.Algebra.Homology.ShortComplex.Exact

public noncomputable section

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)


local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- For composable morphisms `α : A ⟶ B` and `β : B ⟶ R` of commutative ring sheaves with
`α ≫ β = γ`, there is a canonical map `Ω_γ ⟶ Ω_β` taking `d_γ x` to `d_β x`, and a map out of
`Ω_γ` factors uniquely through it if and only if it kills `d_γ (β b)` on every local section `b`. -/
private theorem sheafDifferentialPair_comp_factor
    {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B R : Sheaf J CommRingCat.{u}} {α : A ⟶ B} {β : B ⟶ R} {γ : A ⟶ R}
    (hfac : α ≫ β = γ) :
    ∃ q : (sheafDifferentialPair γ).1 ⟶ (sheafDifferentialPair β).1,
      (∀ (T : Cᵒᵖ) (x : R.obj.obj T),
        q.val.app T ((sheafDifferentialPair γ).2.d x) = (sheafDifferentialPair β).2.d x) ∧
      ∀ (N : SheafOfModules.{u} (ringCatSheaf R)) (g : (sheafDifferentialPair γ).1 ⟶ N),
        (∃! l : (sheafDifferentialPair β).1 ⟶ N, q ≫ l = g) ↔
          ∀ (T : Cᵒᵖ) (b : B.obj.obj T),
            g.val.app T ((sheafDifferentialPair γ).2.d (β.hom.app T b)) = 0 := by
  have hfac_pres : α.hom ≫ β.hom = γ.hom := congrArg (fun x => x.hom) hfac
  obtain ⟨q, hq⟩ := (sheafDifferentialPair_universal γ (sheafDifferentialPair β).1).2
    (Stacks.PresheafOfModulesOfCommRing.Derivation'.precompBase α.hom hfac_pres
      (sheafDifferentialPair β).2)
  have hq_d : ∀ (T : Cᵒᵖ) (x : R.obj.obj T),
      q.val.app T ((sheafDifferentialPair γ).2.d x) = (sheafDifferentialPair β).2.d x := fun T x =>
    congrArg (fun D : PresheafOfModulesOfCommRing.Derivation' (sheafDifferentialPair β).1.val γ.hom =>
      D.d x) hq
  refine ⟨q, hq_d, fun N g => ?_⟩
  constructor
  · rintro ⟨l, hl, -⟩ T b
    have hql : g.val.app T ((sheafDifferentialPair γ).2.d (β.hom.app T b)) =
        l.val.app T (q.val.app T ((sheafDifferentialPair γ).2.d (β.hom.app T b))) := by
      rw [← hl]; rfl
    rw [hql, hq_d, PresheafOfModulesOfCommRing.Derivation'.d_app, map_zero]
  · intro hg
    let D : PresheafOfModulesOfCommRing.Derivation' N.val γ.hom :=
      (sheafDifferentialPair γ).2.postcomp g.val
    let Dβ : PresheafOfModulesOfCommRing.Derivation' N.val β.hom :=
      { d := D.d
        d_mul := D.d_mul
        d_map := D.d_map
        d_app := fun {T} b => hg T b }
    obtain ⟨l, hl⟩ := (sheafDifferentialPair_universal β N).2 Dβ
    have hql : q ≫ l = g := by
      apply (sheafDifferentialPair_universal γ N).1
      apply PresheafOfModulesOfCommRing.Derivation.ext
      funext T
      apply AddMonoidHom.ext
      intro x
      change l.val.app T (q.val.app T ((sheafDifferentialPair γ).2.d x)) =
        g.val.app T ((sheafDifferentialPair γ).2.d x)
      rw [hq_d]
      exact congrArg (fun E : PresheafOfModulesOfCommRing.Derivation' N.val β.hom => E.d x) hl
    refine ⟨l, hql, fun l' hl' => ?_⟩
    apply (sheafDifferentialPair_universal β N).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext T
    apply AddMonoidHom.ext
    intro x
    change l'.val.app T ((sheafDifferentialPair β).2.d x) =
      l.val.app T ((sheafDifferentialPair β).2.d x)
    rw [← hq_d T x]
    have h1 : (q ≫ l').val.app T ((sheafDifferentialPair γ).2.d x) =
        l'.val.app T (q.val.app T ((sheafDifferentialPair γ).2.d x)) := rfl
    have h2 : (q ≫ l).val.app T ((sheafDifferentialPair γ).2.d x) =
        l.val.app T (q.val.app T ((sheafDifferentialPair γ).2.d x)) := rfl
    rw [← h1, ← h2, hl', hql]

/-- Given a ringed-topos morphism `r : RY ⟶ RX`, a left adjoint `F ⊣ moduleDirectImage r`, and a
morphism `d : F Ω_φ ⟶ Ω_ψ` acting on generators by pulling back ring sections along `r`, a
morphism `g : Ω_ψ ⟶ N` satisfies `d ≫ g = 0` if and only if `g` annihilates `d_ψ (r.structureMap b)`
on every local section `b` of `r⁻¹ RY`. -/
private theorem ringedTopos_differential_comp_zero_iff
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A RY : Sheaf J CommRingCat.{w}} {A' RX : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ RY) (ψ : A' ⟶ RX) (r : Sheaf.RingedToposMorphism RY RX)
    {F : SheafOfModules.{w} (ringCatSheaf RY) ⥤ SheafOfModules.{w} (ringCatSheaf RX)}
    (adj : F ⊣ Sheaf.moduleDirectImage r)
    (d : F.obj (sheafDifferentialPair φ).1 ⟶ (sheafDifferentialPair ψ).1)
    (hd : ∀ (V : C) (U : D)
      (p : (r.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (y : RY.obj.obj (op V)),
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf RX) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj (sheafDifferentialPair ψ).1)
        r.geometric p
        ((adj.homEquiv (sheafDifferentialPair φ).1 (sheafDifferentialPair ψ).1 d).val.app (op V)
          ((sheafDifferentialPair φ).2.d y)) =
      (sheafDifferentialPair ψ).2.d
        (cotangentPulledBackRingSections r.geometric r.structureMap p y))
    (N : SheafOfModules.{w} (ringCatSheaf RX)) (g : (sheafDifferentialPair ψ).1 ⟶ N) :
    d ≫ g = 0 ↔
      ∀ (T : Dᵒᵖ) (b : ((Sheaf.ringedInverseImage r.geometric).obj RY).obj.obj T),
        g.val.app T ((sheafDifferentialPair ψ).2.d (r.structureMap.hom.app T b)) = 0 := by
  let FX := SheafOfModules.toSheaf (ringCatSheaf RX) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  let FY := SheafOfModules.toSheaf (ringCatSheaf RY) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  have heval_comp : ∀ (h : (sheafDifferentialPair ψ).1 ⟶ N) (V : C) (U : D)
      (p : (r.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (y : RY.obj.obj (op V)),
      evaluateDirectImageSection (F := FX.obj N) r.geometric p
        ((adj.homEquiv (sheafDifferentialPair φ).1 N (d ≫ h)).val.app (op V)
          ((sheafDifferentialPair φ).2.d y)) =
      h.val.app (op U) ((sheafDifferentialPair ψ).2.d
        (cotangentPulledBackRingSections r.geometric r.structureMap p y)) := by
    intro h V U p y
    have hnat_adj : adj.homEquiv (sheafDifferentialPair φ).1 N (d ≫ h) =
        adj.homEquiv (sheafDifferentialPair φ).1 (sheafDifferentialPair ψ).1 d ≫
          (Sheaf.moduleDirectImage r).map h :=
      adj.homEquiv_naturality_right d h
    have hnat_F : FY.map ((Sheaf.moduleDirectImage r).map h) =
        r.geometric.R.map (FX.map h) := by
      let i := eqToIso (Sheaf.moduleDirectImage_comp_underlying r)
      exact (Category.comp_id _).symm.trans ((i.hom.naturality h).trans (Category.id_comp _))
    have hm : (adj.homEquiv (sheafDifferentialPair φ).1 N (d ≫ h)).val.app (op V)
          ((sheafDifferentialPair φ).2.d y) =
        (r.geometric.R.map (FX.map h)).hom.app (op V)
          ((adj.homEquiv (sheafDifferentialPair φ).1 (sheafDifferentialPair ψ).1 d).val.app (op V)
            ((sheafDifferentialPair φ).2.d y)) := by
      have h1 : FY.map (adj.homEquiv (sheafDifferentialPair φ).1 N (d ≫ h)) =
          FY.map (adj.homEquiv (sheafDifferentialPair φ).1 (sheafDifferentialPair ψ).1 d) ≫
            r.geometric.R.map (FX.map h) := by
        rw [hnat_adj, FY.map_comp, hnat_F]
        rfl
      exact congrArg (fun m => m.hom.app (op V) ((sheafDifferentialPair φ).2.d y)) h1
    refine (congrArg (evaluateDirectImageSection (F := FX.obj N) r.geometric p) hm).trans ?_
    refine (evaluateDirectImageSection_map r.geometric (FX.map h) p _).trans ?_
    exact congrArg (fun z => h.val.app (op U) z) (hd V U p y)
  have hpb := ringedInverseImage_sections_locally_pulledBack r.geometric RY
  constructor
  · intro hdg T b
    induction T with | op U =>
    have hsep : Presieve.IsSeparated K (N.val.presheaf ⋙ forget AddCommGrpCat.{w}) := by
      apply Presieve.IsSheaf.isSeparated
      rw [← isSheaf_iff_isSheaf_of_type]
      exact (FX.obj N).property
    obtain ⟨S, hS, hloc⟩ := hpb.1 U b
    refine (hsep S hS).ext fun U' f hf => ?_
    change N.val.map f.op (g.val.app (op U) ((sheafDifferentialPair ψ).2.d
      (r.structureMap.hom.app (op U) b))) = N.val.map f.op 0
    rw [map_zero]
    obtain ⟨V, p, y, hy⟩ := hloc f hf
    have hstep1 : N.val.map f.op (g.val.app (op U) ((sheafDifferentialPair ψ).2.d
          (r.structureMap.hom.app (op U) b))) =
        g.val.app (op U') ((sheafDifferentialPair ψ).2.d
          (RX.obj.map f.op (r.structureMap.hom.app (op U) b))) :=
      (PresheafOfModules.naturality_apply g.val f.op _).symm.trans
        (congrArg (g.val.app (op U'))
          (PresheafOfModulesOfCommRing.Derivation.d_map (sheafDifferentialPair ψ).2 f.op _).symm)
    refine hstep1.trans ?_
    have hβnat : RX.obj.map f.op (r.structureMap.hom.app (op U) b) =
        r.structureMap.hom.app (op U')
          (((Sheaf.ringedInverseImage r.geometric).obj RY).obj.map f.op b) :=
      (congrArg (fun m => m b) (r.structureMap.hom.naturality f.op)).symm
    rw [hβnat, ← hy, ← hpb.2 r.structureMap p y]
    have hdg0 : d ≫ g = d ≫ (0 : (sheafDifferentialPair ψ).1 ⟶ N) :=
      hdg.trans (Limits.comp_zero).symm
    have h1 := heval_comp g V U' p y
    have h0 := heval_comp (0 : (sheafDifferentialPair ψ).1 ⟶ N) V U' p y
    rw [← h1, hdg0, h0]
    change ((0 : (sheafDifferentialPair ψ).1 ⟶ N).val.app (op U')) _ = 0
    rw [show (0 : (sheafDifferentialPair ψ).1 ⟶ N).val = 0 from rfl, PresheafOfModules.zero_app]
    rfl
  · intro hg
    suffices d ≫ g = d ≫ (0 : (sheafDifferentialPair ψ).1 ⟶ N) from this.trans Limits.comp_zero
    apply (adj.homEquiv (sheafDifferentialPair φ).1 N).injective
    apply (sheafDifferentialPair_universal φ ((Sheaf.moduleDirectImage r).obj N)).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext V
    induction V with | op V =>
    apply AddMonoidHom.ext
    intro y
    simp only [PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
    refine evaluateDirectImageSection_ext r.geometric (F := FX.obj N) fun U p => ?_
    rw [heval_comp g V U p y, heval_comp (0 : (sheafDifferentialPair ψ).1 ⟶ N) V U p y,
      hpb.2 r.structureMap p y,
      hg (op U) (cotangentPulledBackRingSections r.geometric (𝟙 _) p y)]
    change 0 = ((0 : (sheafDifferentialPair ψ).1 ⟶ N).val.app (op U)) _
    rw [show (0 : (sheafDifferentialPair ψ).1 ⟶ N).val = 0 from rfl, PresheafOfModules.zero_app]
    rfl

/-- Right exactness of the transitivity sequence for relative Kähler differentials on ringed
topoi whenever the composite ring-sheaf map factors through `r.structureMap`. -/
private theorem ringedTopos_differential_relativeQuotient
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A RY : Sheaf J CommRingCat.{w}} {A' RX : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ RY) (ψ : A' ⟶ RX) (r : Sheaf.RingedToposMorphism RY RX)
    (α : A' ⟶ (Sheaf.ringedInverseImage r.geometric).obj RY)
    (hfac : α ≫ r.structureMap = ψ)
    {F : SheafOfModules.{w} (ringCatSheaf RY) ⥤ SheafOfModules.{w} (ringCatSheaf RX)}
    (adj : F ⊣ Sheaf.moduleDirectImage r)
    (d : F.obj (sheafDifferentialPair φ).1 ⟶ (sheafDifferentialPair ψ).1)
    (hd : ∀ (V : C) (U : D)
      (p : (r.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
      (y : RY.obj.obj (op V)),
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf (ringCatSheaf RX) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj (sheafDifferentialPair ψ).1)
        r.geometric p
        ((adj.homEquiv (sheafDifferentialPair φ).1 (sheafDifferentialPair ψ).1 d).val.app (op V)
          ((sheafDifferentialPair φ).2.d y)) =
      (sheafDifferentialPair ψ).2.d
        (cotangentPulledBackRingSections r.geometric r.structureMap p y)) :
    ∃ (q : (sheafDifferentialPair ψ).1 ⟶ (sheafDifferentialPair r.structureMap).1)
      (w : d ≫ q = 0), (ShortComplex.mk d q w).Exact ∧ Epi q ∧
      ∀ (T : Dᵒᵖ) (x : RX.obj.obj T),
        q.val.app T ((sheafDifferentialPair ψ).2.d x) =
          (sheafDifferentialPair r.structureMap).2.d x := by
  obtain ⟨q, hq_d, hfactor⟩ := sheafDifferentialPair_comp_factor hfac
  have hzero_iff := ringedTopos_differential_comp_zero_iff φ ψ r adj d hd
  have w : d ≫ q = 0 :=
    (hzero_iff (sheafDifferentialPair r.structureMap).1 q).2 fun T b => by
      rw [hq_d T (r.structureMap.hom.app T b), PresheafOfModulesOfCommRing.Derivation'.d_app]
  have huniq : ∀ {N : SheafOfModules.{w} (ringCatSheaf RX)}
      (g : (sheafDifferentialPair ψ).1 ⟶ N),
      d ≫ g = 0 → ∃! l : (sheafDifferentialPair r.structureMap).1 ⟶ N, q ≫ l = g :=
    fun g hg => (hfactor _ g).2 ((hzero_iff _ g).1 hg)
  have hc : IsColimit (CokernelCofork.ofπ q w) :=
    CokernelCofork.IsColimit.ofπ q w
      (fun g hg => (huniq g hg).choose)
      (fun g hg => (huniq g hg).choose_spec.1)
      (fun g hg m hm => (huniq g hg).choose_spec.2 m hm)
  exact ⟨q, w, ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk d q w) hc,
    epi_of_isColimit_cofork hc, hq_d⟩

section
attribute [local irreducible] HodgeAtoms.sheafDifferentialPair
attribute [local irreducible] HodgeAtoms.Stack.inducedEtaleRingedToposMorphism
attribute [local irreducible] HodgeAtoms.Stack.structureSheafCommRing

/-- The relative differential of a composite modulo differentials coming
from the intermediate space is the relative differential of the first map,
with quotient map preserving universal differentials of local sections. -/
theorem algSpaceEtaleDifferentials_relativeQuotient_derivation
    {X Y Z : AlgSpace.{u}} (r : X ⟶ Y) (s : Y ⟶ Z)
    {d} (hd : DmRelativeDifferentialOnSections (algebraicSpace_isDeligneMumford Z)
      (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford Z)
      (algebraicSpace_isDeligneMumford X)
      (SpaceMap s) (SpaceMap (r ≫ s)) (SpaceMap r) d) :
    let mrs := inducedEtaleRingedToposMorphism (SpaceMap (r ≫ s))
      (algebraicSpace_isDeligneMumford Z) (algebraicSpace_isDeligneMumford X)
    let mr := inducedEtaleRingedToposMorphism (SpaceMap r)
      (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)
    let Ωs := sheafDifferentialPair mrs.structureMap
    let Ωr := sheafDifferentialPair mr.structureMap
    ∃ (q : Ωs.1 ⟶ Ωr.1) (w : d ≫ q = 0),
      (ShortComplex.mk d q w).Exact ∧ Epi q ∧
      ∀ (V : AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (b : (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor).obj.obj (op V)),
        q.val.app (op V) (Ωs.2.d b) = Ωr.2.d b := by
  intro mrs mr Ωs Ωr
  let hX := algebraicSpace_isDeligneMumford X
  let hY := algebraicSpace_isDeligneMumford Y
  let hZ := algebraicSpace_isDeligneMumford Z
  let ms := inducedEtaleRingedToposMorphism (SpaceMap s) hZ hY
  let RZ := structureSheafCommRing (ofAlgSpace Z).toSchPseudofunctor
  have hcomp : SpaceMap (r ≫ s) = (SpaceMap r).vcomp (SpaceMap s) :=
    ofPresheafHom_comp_algSpace (A := X) (B := Y) (C := Z) r.hom s.hom
  have eComp := etaleRingedToposCompositionIso (SpaceMap s) (SpaceMap r) hZ hY hX
  have e : Sheaf.RingedToposMorphism.Iso
      (inducedEtaleRingedToposMorphism (SpaceMap (r ≫ s)) hZ hX) (ms.comp mr) :=
    hcomp ▸ eComp
  let u1 := (Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).hom.app RZ
  let u2 := (Sheaf.RingedToposMorphism.inverseImageCompositionComparison ms.geometric mr.geometric).hom.app RZ
  let u3 := (Sheaf.ringedInverseImage mr.geometric).map ms.structureMap
  let α : (Sheaf.ringedInverseImage mrs.geometric).obj RZ ⟶
      (Sheaf.ringedInverseImage mr.geometric).obj
        (structureSheafCommRing (ofAlgSpace Y).toSchPseudofunctor) :=
    u1 ≫ u2 ≫ u3
  have hfac : α ≫ mr.structureMap = mrs.structureMap :=
    (Category.assoc u1 (u2 ≫ u3) mr.structureMap).trans
      ((congrArg (u1 ≫ ·) (Category.assoc u2 u3 mr.structureMap)).trans
        ((congrArg (u1 ≫ ·) (Sheaf.RingedToposMorphism.comp_structureMap ms mr).symm).trans
          e.structureMap_compat))
  let adj := dmModulePullbackAdj (SpaceMap r) hY hX
  have hd_sec := (dmRelativeDifferentialOnSections_iff hZ hY hZ hX
    (SpaceMap s) (SpaceMap (r ≫ s)) (SpaceMap r) d).1 hd
  obtain ⟨q, w, hex, hepi, hq⟩ := ringedTopos_differential_relativeQuotient
    ms.structureMap mrs.structureMap mr α hfac adj d hd_sec
  exact ⟨q, w, hex, hepi, fun V b => hq (op V) b⟩

/-- The relative differential of a composite modulo differentials coming
from the intermediate space is the relative differential of the first map. -/
theorem algSpaceEtaleDifferentials_relativeQuotient
    {X Y Z : AlgSpace.{u}} (r : X ⟶ Y) (s : Y ⟶ Z)
    {d} (hd : DmRelativeDifferentialOnSections (algebraicSpace_isDeligneMumford Z)
      (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford Z)
      (algebraicSpace_isDeligneMumford X)
      (SpaceMap s) (SpaceMap (r ≫ s)) (SpaceMap r) d) :
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (SpaceMap r)
      (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)).structureMap).1
    ∃ (q : _ ⟶ Ω) (w : d ≫ q = 0), (ShortComplex.mk d q w).Exact ∧ Epi q := by
  obtain ⟨q, w, hex, hepi, -⟩ := algSpaceEtaleDifferentials_relativeQuotient_derivation r s hd
  exact ⟨q, w, hex, hepi⟩

end

end HodgeAtoms.Stack
