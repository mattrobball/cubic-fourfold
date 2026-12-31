module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.cell_change
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.uniqueness
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.transport
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_naturality.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_composition.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Compatibility in degree zero does not depend on the restricted descent isomorphism

Two restrictions of one descent isomorphism to a stack with trivial action differ by an automorphism
of the restriction map. If one of them satisfies the unit law and the other one is compatible with a
linearized module in degree zero, then the first one is compatible with it as well.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let `W` be a retraction of `P` up to natural isomorphism. If `δ₂` followed by the image of an
endomorphism `γ` is `δ₁`, which `W` sends to the identity, a square for `δ₂` gives one for `δ₁`. -/
theorem square_of_unit {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D) (W : D ⥤ C)
    (S : ∀ U : C, W.obj (P.obj U) ≅ U)
    (hS : ∀ {U V : C} (f : U ⟶ V), W.map (P.map f) ≫ (S V).hom = (S U).hom ≫ f)
    {K M : C} (κ : K ⟶ M) {s : D} (z : P.obj M ⟶ s) (b : s ⟶ s) {t : C} (y : W.obj s ⟶ t)
    (hb : W.map b ≫ y = y) (hm : Mono ((S M).inv ≫ W.map z ≫ y))
    (δ₁ δ₂ : P.obj K ≅ P.obj K) (γ : K ⟶ K) (hγ : δ₂.hom ≫ P.map γ = δ₁.hom)
    (hu : W.map δ₁.hom = 𝟙 _) (h : P.map κ ≫ z ≫ b = δ₂.hom ≫ P.map κ ≫ z) :
    P.map κ ≫ z ≫ b = δ₁.hom ≫ P.map κ ≫ z := by
  have h₁ : W.map δ₂.hom ≫ W.map (P.map γ) = 𝟙 _ := by rw [← Functor.map_comp, hγ, hu]
  have h₂ : W.map (P.map κ) ≫ W.map z ≫ y = W.map δ₂.hom ≫ W.map (P.map κ) ≫ W.map z ≫ y := by
    have e := congrArg (fun f => W.map f ≫ y) h
    simpa only [Functor.map_comp, Category.assoc, hb] using e
  have h₃ : W.map (P.map γ) ≫ W.map (P.map κ) ≫ W.map z ≫ y =
      W.map (P.map κ) ≫ W.map z ≫ y := by
    rw [← cancel_epi (W.map δ₂.hom), reassoc_of% h₁, ← h₂]
  have h₄ : γ ≫ κ = κ := by
    rw [← cancel_mono ((S M).inv ≫ W.map z ≫ y), ← cancel_epi (S K).hom]
    calc (S K).hom ≫ (γ ≫ κ) ≫ (S M).inv ≫ W.map z ≫ y
        = W.map (P.map (γ ≫ κ)) ≫ (S M).hom ≫ (S M).inv ≫ W.map z ≫ y := by
          rw [← Category.assoc, ← hS, Category.assoc]
      _ = W.map (P.map κ) ≫ (S M).hom ≫ (S M).inv ≫ W.map z ≫ y := by
          rw [Iso.hom_inv_id_assoc, Functor.map_comp, Functor.map_comp, Category.assoc, h₃]
      _ = (S K).hom ≫ κ ≫ (S M).inv ≫ W.map z ≫ y := by
          rw [← Category.assoc, hS, Category.assoc]
  rw [h, ← hγ, Category.assoc, ← Functor.map_comp_assoc, h₄]

/-- A map between modules in degree zero of the derived category is an isomorphism if it is one on
cohomology in degree zero. -/
theorem isIso_of_isIso_homology_zero {X : StackInGroupoids.{u}} {M N : DifferentialStackModules X}
    (f : dmDegreeZero M ⟶ dmDegreeZero N)
    (h : IsIso ((DerivedCategory.homologyFunctor _ 0).map f)) : IsIso f := by
  obtain ⟨g, rfl⟩ := (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).map_surjective f
  have hn := (DerivedCategory.singleFunctorCompHomologyFunctorIso
    (DifferentialStackModules X) 0).hom.naturality g
  have : IsIso g := by
    refine (NatIso.isIso_map_iff (DerivedCategory.singleFunctorCompHomologyFunctorIso
      (DifferentialStackModules X) 0) g).mp ?_
    exact h
  infer_instance

/-- The two comparisons of a module in degree zero with its pullbacks along a map and along a section
of it compose to an isomorphism on the pullback of the module. -/
theorem isIso_degreeZero_section {F TF : StackInGroupoids.{u}} (hF : IsDeligneMumford F)
    (hTF : IsDeligneMumford TF) {w : StackInGroupoids.Hom F TF} {p : StackInGroupoids.Hom TF F}
    (Hp : w.vcomp p = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (N : DifferentialStackModules F) :
    IsIso ((dmDerivedPullbackSectionIso hF hTF Hp (dmDegreeZero N)).inv ≫
      (dmStackDerivedPullback w hTF hF).map (dmDegreeZeroPullback p hF hTF N) ≫
        dmDegreeZeroPullback w hTF hF ((dmModulePullback p hF hTF).obj N)) := by
  refine isIso_of_isIso_homology_zero _ ?_
  have hc := dmDegreeZeroPullback_comp p w hF hTF hF N (𝟙 _)
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hc
  replace hc := hc.trans (congrArg (fun t => dmDegreeZeroPullback (w.vcomp p) hF hF N ≫
    (DerivedCategory.singleFunctor (DifferentialStackModules F) 0).map t) (Category.comp_id _))
  have h₁ := isIso_homologyFunctor_zero_dmDegreeZeroPullback (w.vcomp p) hF hF N
  have hc' : (dmStackDerivedPullback w hTF hF).map (dmDegreeZeroPullback p hF hTF N) ≫
        dmDegreeZeroPullback w hTF hF ((dmModulePullback p hF hTF).obj N) =
      ((dmDerivedPullbackCompIso p w hF hTF hF).app (dmDegreeZero N)).inv ≫
        dmDegreeZeroPullback (w.vcomp p) hF hF N ≫
        (DerivedCategory.singleFunctor _ 0).map ((dmModulePullbackComp w p hF hTF hF).inv.app N) :=
    (Iso.eq_inv_comp _).mpr hc
  rw [hc', Functor.map_comp, Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Suppose the restriction `δ₁` of a descent isomorphism satisfies the unit law along a section `w`
of the projection, which is also the action map. If the restriction given by some cells is compatible
with a map `κ` to a module in degree zero and with an endomorphism `β` of its pullback which is the
identity along `w`, then `δ₁` is compatible with `κ` and `β`. -/
theorem IsRestrictedActionGroupoidIso.degreeZero_square
    {F X TF TX A U : StackInGroupoids.{u}} {g : StackInGroupoids.Hom TX A}
    {i : StackInGroupoids.Hom F X} {coord : StackInGroupoids.Hom U A}
    {g' : StackInGroupoids.Hom TF U} {p a : StackInGroupoids.Hom TX X}
    {p' a' : StackInGroupoids.Hom TF F} {w : StackInGroupoids.Hom F TF}
    (lift : ∀ (m₁ m₂ : StackInGroupoids.Hom TF TX) (_ : m₁.vcomp g = m₂.vcomp g)
      (b : Cell(TF, X; m₁.vcomp p, m₂.vcomp p)), ∃ s : Cell(TF, TX; m₁, m₂),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p = b)
    (hs : a' = p')
    (Ep : w.vcomp p' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (Ea : w.vcomp a' = Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    (rigid : ∀ α β : Cell(TF, X; a'.vcomp i, a'.vcomp i),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w α =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) w β → α = β)
    {hX : IsDeligneMumford X} {hF : IsDeligneMumford F}
    {hTX : IsDeligneMumford TX} {hTF : IsDeligneMumford TF}
    {K : DerivedCategory (DifferentialStackModules X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K}
    {δ₁ : (dmStackDerivedPullback p' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K) ≅
      (dmStackDerivedPullback a' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K)}
    (h₁ : IsRestrictedActionGroupoidIso i coord g g' p a p' a' hX hF hTX hTF K δ δ₁)
    (hu : (dmStackDerivedPullback w hTF hF).mapIso δ₁ =
      dmDerivedUnitIso hF hTF inferInstance inferInstance Ep Ea _)
    (m₂ : StackInGroupoids.Hom TF TX) (e₂ : m₂.vcomp g = g'.vcomp coord)
    (b₂ : Cell(TF, X; p'.vcomp i, m₂.vcomp p)) (c₂ : Cell(TF, X; a'.vcomp i, m₂.vcomp a))
    {N : DifferentialStackModules F}
    (κ : (dmStackDerivedPullback i hX hF).obj K ⟶ dmDegreeZero N)
    (β : (dmModulePullback p' hF hTF).obj N ⟶ (dmModulePullback a' hF hTF).obj N)
    (hβ : (dmModulePullback w hTF hF).map
      (β ≫ (dmModulePullbackCongr hF hTF hs).hom.app N) = 𝟙 _)
    (h₂ : (dmStackDerivedPullback p' hF hTF).map κ ≫ dmDegreeZeroPullback p' hF hTF N ≫
        (DerivedCategory.singleFunctor _ 0).map β =
      (fixedObstructionDescentIso i m₂ p a p' a' b₂ c₂ hX hF hTX hTF K δ).hom ≫
        (dmStackDerivedPullback a' hF hTF).map κ ≫ dmDegreeZeroPullback a' hF hTF N) :
    (dmStackDerivedPullback p' hF hTF).map κ ≫ dmDegreeZeroPullback p' hF hTF N ≫
        (DerivedCategory.singleFunctor _ 0).map β =
      δ₁.hom ≫ (dmStackDerivedPullback a' hF hTF).map κ ≫ dmDegreeZeroPullback a' hF hTF N := by
  subst hs
  obtain ⟨m₁, e₁, b₁, c₁, rfl⟩ := (isRestrictedActionGroupoidIso_iff ..).mp h₁
  obtain ⟨s, hs⟩ := lift m₁ m₂ (e₁.trans e₂.symm) (b₁.symm ≪≫ b₂)
  let sa := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s a
  let c : Cell(TF, X; a'.vcomp i, m₁.vcomp a) := c₂ ≪≫ sa.symm
  have hb : b₁ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s p = b₂ := by
    rw [hs, Iso.self_symm_id_assoc]
  have hc : c ≪≫ sa = c₂ := by
    change (c₂ ≪≫ sa.symm) ≪≫ sa = c₂
    rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have hm := fixedObstructionDescentIso_change_map i hX hF hTX hTF p a a' a' s b₁ c K δ
  rw [hb, hc] at hm
  obtain ⟨γ, hγ⟩ := exists_whiskerLeft_section_eq (B := SchPseudofunctor.{u}) w a' i Ea
    (c ≪≫ c₁.symm)
  have hγ' : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' γ = c ≪≫ c₁.symm :=
    rigid _ _ hγ
  have hc' : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a' γ ≪≫ c₁ = c := by
    rw [hγ', Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have ha := fixedObstructionDescentIso_change_after i hX hF hTX hTF m₁ p a a' a' γ b₁ c₁ K δ
  rw [hc', ← hm] at ha
  have hu' : (dmStackDerivedPullback w hTF hF).map
      (fixedObstructionDescentIso i m₁ p a a' a' b₁ c₁ hX hF hTX hTF K δ).hom = 𝟙 _ := by
    refine (congrArg Iso.hom hu).trans ?_
    rw [dmDerivedUnitIso_eq]
    exact Iso.hom_inv_id _
  have hβ' : (dmModulePullback w hTF hF).map β = 𝟙 _ := by
    refine Eq.trans (congrArg _ ?_) hβ
    rw [dmModulePullbackCongr_def]
    exact (Category.comp_id _).symm
  have hiso := isIso_degreeZero_section hF hTF Ep N
  refine square_of_unit (dmStackDerivedPullback a' hF hTF) (dmStackDerivedPullback w hTF hF)
    (dmDerivedPullbackSectionIso hF hTF Ep) (dmDerivedPullbackSectionIso_naturality hF hTF Ep) κ
    (dmDegreeZeroPullback a' hF hTF N) ((DerivedCategory.singleFunctor _ 0).map β)
    (dmDegreeZeroPullback w hTF hF _) ?_ inferInstance _ _ _ ha hu' h₂
  rw [dmDegreeZeroPullback_naturality, hβ']
  exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

end HodgeAtoms
