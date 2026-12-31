module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_of_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

/-!
# Section pairs between étale charts of schemes

For a morphism `i : T ⟶ T'` of schemes and étale schemes `A` over `T` and `B` over `T'`, the
section pairs of `i` with source `A` and values in `B` are the morphisms `A ⟶ B` over `i`. The pair
of a cartesian square is universal.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "SchemeDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Chart" T:max A:max => ((schemeEtaleComparisonFunctor T).obj A).object

/-- A section pair with values in an étale object of a scheme is determined by its morphism of
algebraic spaces. -/
theorem sectionPair_ext_of_scheme {X : StackInGroupoids.{u}} {T' : Scheme.{u}}
    (g : X.Hom (schemeStack T')) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject (schemeStack T').toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s t : (sectionPairPresheaf g V (SchemeDM T') hX).obj (op W)) (h : s.1 = t.1) : s = t := by
  obtain ⟨φ, ε⟩ := s
  obtain ⟨ψ, δ⟩ := t
  change φ = ψ at h
  subst h
  have hsub : ∀ (C : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (M N : (schemeStack T').toSchPseudofunctor.obj C), Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have hεδ : ε = δ := by
    apply Iso.ext
    ext C x
    exact (hsub C _ _).elim _ _
  rw [hεδ]

/-- A morphism of étale charts over a morphism of schemes is the first component of a section
pair. -/
theorem exists_sectionPair_of_scheme {T T' : Scheme.{u}} (i : T ⟶ T') (A : T.Etale) (B : T'.Etale)
    (c : A.left ⟶ B.left) (hc : c ≫ B.hom = A.hom ≫ i) :
    ∃ p : (sectionPairPresheaf (schemeStackMap i) (Chart T' B) (SchemeDM T') (SchemeDM T)).obj
        (op (Chart T A)), p.1 = AlgSpace.ofScheme.map c := by
  have hcomp : (schemeStackMap c).vcomp (schemeStackMap B.hom) =
      (schemeStackMap A.hom).vcomp (schemeStackMap i) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, hc]
  exact ⟨⟨AlgSpace.ofScheme.map c, eqToIso hcomp⟩, rfl⟩

/-- The section pair of a cartesian square of étale charts over `i : T ⟶ T'` is universal: every
section pair with values in the chart of `T'` is its restriction along a unique morphism. -/
theorem sectionPair_bijective_of_isPullback {T T' : Scheme.{u}} (i : T ⟶ T') {A : T.Etale}
    {B : T'.Etale} {c : A.left ⟶ B.left} (h : IsPullback c A.hom B.hom i)
    (p : (sectionPairPresheaf (schemeStackMap i) (Chart T' B) (SchemeDM T') (SchemeDM T)).obj
      (op (Chart T A))) (hp : p.1 = AlgSpace.ofScheme.map c)
    (W : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor) :
    Function.Bijective (fun a : W ⟶ Chart T A =>
      (sectionPairPresheaf (schemeStackMap i) (Chart T' B) (SchemeDM T') (SchemeDM T)).map
        a.op p) := by
  have hsub : ∀ (X : Scheme.{u}) (C : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (M N : (schemeStack X).toSchPseudofunctor.obj C), Subsingleton (M ⟶ N) :=
    fun _ _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have hpc : ∀ (Z : Scheme.{u}ᵒᵖ) (q : Z.unop ⟶ A.left), p.1.hom.app Z q = q ≫ c := by
    intro Z q
    rw [hp]
    rfl
  refine sectionPair_cartesian_of_pointwise (schemeStackMap i) (SchemeDM T') (SchemeDM T)
    (Chart T' B) (Chart T A) p ?_ W
  intro W τ Z x
  let t : Z.unop ⟶ T := pt (yoneda.obj T) (T := Z.unop)
    ((W.v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk x)))
  let b : Z.unop ⟶ B.left := τ.1.hom.app Z x
  have hbt : b ≫ B.hom = t ≫ i := hom_eq (yoneda.obj T') (T := Z.unop)
    ((τ.2.hom.as.app ⟨Z⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
  have hq : t = h.lift b t hbt ≫ A.hom := (h.lift_snd b t hbt).symm
  let α : (W.v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
      ((Chart T A).v.app ⟨Z⟩).toFunctor.obj (ULift.up (Discrete.mk (h.lift b t hbt))) :=
    ⟨homOfEq (yoneda.obj T) (T := Z.unop) hq, homOfEq (yoneda.obj T) (T := Z.unop) hq.symm,
      (hsub T _ _ _).elim _ _, (hsub T _ _ _).elim _ _⟩
  refine ⟨⟨h.lift b t hbt, α⟩,
    ⟨(hpc Z _).trans (h.lift_fst b t hbt), (hsub T' _ _ _).elim _ _⟩, ?_⟩
  rintro ⟨q', α'⟩ ⟨h₁, -⟩
  have hq' : q' = h.lift b t hbt := by
    refine h.hom_ext ?_ ?_
    · exact ((hpc Z q').symm.trans h₁).trans (h.lift_fst b t hbt).symm
    · exact (hom_eq (yoneda.obj T) (T := Z.unop) α'.hom).symm.trans hq
  subst hq'
  have hα : α' = α := Iso.ext ((hsub T _ _ _).elim _ _)
  rw [hα]

/-- Section pairs of morphisms of charts are compatible with morphisms of charts on both sides. -/
theorem sectionPair_restrict_eq_map {T T' : Scheme.{u}} (i : T ⟶ T') {A₁ A₂ : T.Etale}
    {B₁ B₂ : T'.Etale} (m : A₁ ⟶ A₂) (k : B₁ ⟶ B₂) {c₁ : A₁.left ⟶ B₁.left} {c₂ : A₂.left ⟶ B₂.left}
    (hmk : m.left ≫ c₂ = c₁ ≫ k.left)
    (p₁ : (sectionPairPresheaf (schemeStackMap i) (Chart T' B₁) (SchemeDM T') (SchemeDM T)).obj
      (op (Chart T A₁))) (hp₁ : p₁.1 = AlgSpace.ofScheme.map c₁)
    (p₂ : (sectionPairPresheaf (schemeStackMap i) (Chart T' B₂) (SchemeDM T') (SchemeDM T)).obj
      (op (Chart T A₂))) (hp₂ : p₂.1 = AlgSpace.ofScheme.map c₂) :
    (sectionPairPresheaf (schemeStackMap i) (Chart T' B₂) (SchemeDM T') (SchemeDM T)).map
        ((inducedFunctor (fun Q : SchemeChartEtaleObjectData
          (schemeStack T).toSchPseudofunctor => Q.object)).map
            ((schemeEtaleComparisonFunctor T).map m)).op p₂ =
      ((sectionPairFunctor (schemeStackMap i) (SchemeDM T') (SchemeDM T)).map
        ((inducedFunctor (fun Q : SchemeChartEtaleObjectData
          (schemeStack T').toSchPseudofunctor => Q.object)).map
            ((schemeEtaleComparisonFunctor T').map k))).hom.app (op (Chart T A₁)) p₁ := by
  refine sectionPair_ext_of_scheme _ _ _ _ _ _ ?_
  refine Eq.trans ?_ (sectionPairFunctor_map_fst (schemeStackMap i) (SchemeDM T') (SchemeDM T)
    _ (Chart T A₁) p₁).symm
  refine Eq.trans (b := AlgSpace.ofScheme.map m.left ≫ p₂.1) rfl ?_
  rw [hp₂, hp₁, schemeEtaleComparisonFunctor_map_φ]
  exact (AlgSpace.ofScheme.map_comp _ _).symm.trans
    ((congrArg AlgSpace.ofScheme.map hmk).trans (AlgSpace.ofScheme.map_comp _ _))

end HodgeAtoms.Stack
