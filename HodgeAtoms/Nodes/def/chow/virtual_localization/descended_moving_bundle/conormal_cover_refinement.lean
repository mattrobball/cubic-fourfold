module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.conormal_chart_descent
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.descent
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_comp
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import StacksFrontier.AlgebraicGeometry.Descent.DescentDataReindex
import StacksFrontier.AlgebraicGeometry.Groupoids.QuasicoherentFromBase
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

/-!
# Conormal surjections from a covering class of smooth charts
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

attribute [local irreducible] AlgebraicGeometry.Scheme.Modules.pullbackComp
  AlgebraicGeometry.Scheme.Modules.pullbackCongr HodgeAtoms.Stack.dualPullbackIsoOfIso

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- A morphism of test points of the bases of two closed base change charts lifts uniquely
to a morphism of the chart test points. -/
theorem exists_chartMap_of_pointMap {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X}
    {B A : ClosedBaseChangeChart f}
    (b : schemePointObject B.t ⟶ schemePointObject A.t) :
    ∃ a : B.u ⟶ A.u,
      (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = B.arrow ≫ b ∧
      ∀ a' : B.u ⟶ A.u, (Pseudofunctor.CoGrothendieck.map f).map a' ≫ A.arrow = B.arrow ≫ b →
        a' = a := by
  obtain ⟨a, ha, hu⟩ := (terminal_arrow_iff A.arrow).1 A.cartesian B.u (B.arrow ≫ b)
  exact ⟨a, ha, fun a' ha' => hu a' ha'⟩

/-- Compatible arrows of two closed base change charts give a Cartesian square of the
closed immersions of their schemes. -/
theorem isPullback_chartMap {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X}
    {B A : ClosedBaseChangeChart f} {a : B.u ⟶ A.u}
    {b : schemePointObject B.t ⟶ schemePointObject A.t}
    (h : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow = B.arrow ≫ b) :
    IsPullback B.immersion a.base b.base A.immersion :=
  (isPullback_of_terminal_arrows A.arrow A.cartesian B.arrow B.cartesian b a h.symm).flip

/-- The first projection of a Cartesian square of schemes is smooth and surjective when
the second map of the square is. -/
theorem smooth_surjective_fst_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback fst snd f g) [Smooth g] [Surjective g] :
    Smooth fst ∧ Surjective fst := by
  rw [← sq.isoPullback_hom_fst]
  exact ⟨inferInstance, inferInstance⟩

/-- The second projection of a Cartesian square of schemes is smooth and surjective when
the first map of the square is. -/
theorem smooth_surjective_snd_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback fst snd f g) [Smooth f] [Surjective f] :
    Smooth snd ∧ Surjective snd := by
  rw [← sq.isoPullback_hom_snd]
  exact ⟨inferInstance, inferInstance⟩

/-- The second projection of a Cartesian square of schemes is a closed immersion when
the first map of the square is. -/
theorem isClosedImmersion_snd_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback fst snd f g) [IsClosedImmersion f] :
    IsClosedImmersion snd := by
  rw [← sq.isoPullback_hom_snd]
  infer_instance

/-- A smooth surjective morphism of schemes is an fpqc covering family of one arrow. -/
theorem sieve_ofArrows_singleton_mem_fpqc_of_smooth {X Y : Scheme.{u}} (e : X ⟶ Y)
    [Smooth e] [Surjective e] :
    Sieve.ofArrows (fun _ : PUnit.{1} => X) (fun _ => e) ∈ Scheme.fpqcTopology Y := by
  have hf := generate_singleton_mem_fppf e
  have hle := Scheme.fppfTopology_le_fpqcTopology Y hf
  have heq : Sieve.ofArrows (fun _ : PUnit.{1} => X) (fun _ => e) =
      Sieve.generate (Presieve.singleton e) := by
    simp only [Sieve.ofArrows]
    rw [Stacks.AlgebraicGeometry.DescentData.ofArrows_const_eq_singleton]
  rwa [heq]

/-- Pullback of quasi-coherent modules along an fpqc covering morphism is faithful on
morphisms. -/
theorem pullback_map_injective_of_fpqc_singleton {X Y : Scheme.{u}} (e : Y ⟶ X)
    (he : Sieve.ofArrows (fun _ : PUnit.{1} => Y) (fun _ => e) ∈ Scheme.fpqcTopology X)
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    {φ ψ : M ⟶ N}
    (h : (Scheme.Modules.pullback e).map φ = (Scheme.Modules.pullback e).map ψ) : φ = ψ := by
  let F := Descent.qcohPseudofunctor.toDescentData (fun _ : PUnit.{1} => e)
  haveI : F.IsEquivalence := Descent.qcohPseudofunctor.isEquivalence_toDescentData
    (f := fun _ : PUnit.{1} => e) he
  let Mq : ObjectProperty.FullSubcategory (SheafOfModules.isQuasicoherent X.ringCatSheaf) :=
    ⟨M, inferInstance⟩
  let Nq : ObjectProperty.FullSubcategory (SheafOfModules.isQuasicoherent X.ringCatSheaf) :=
    ⟨N, inferInstance⟩
  have hEqSub : (ObjectProperty.homMk φ : Mq ⟶ Nq) = ObjectProperty.homMk ψ := by
    apply F.map_injective
    ext _
    apply ObjectProperty.hom_ext
    dsimp only [F]
    simp only [Pseudofunctor.toDescentData_map_hom,
      Descent.qcohPseudofunctor_map_toFunctor_map_hom, ObjectProperty.homMk_hom]
    exact h
  have h2 := congrArg (fun k : Mq ⟶ Nq => k.hom) hEqSub
  simpa only [ObjectProperty.homMk_hom] using h2

/-- Two closed base change charts over a common chart have a common refinement: a chart
over the pullback of the two base schemes, whose source scheme is the pullback of the two
source schemes, mapping to both charts over the two projections. -/
theorem exists_commonClosedBaseChangeChart {F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} {A B₁ B₂ : ClosedBaseChangeChart f}
    (b₁ : schemePointObject B₁.t ⟶ schemePointObject A.t)
    (b₂ : schemePointObject B₂.t ⟶ schemePointObject A.t)
    (a₁ : B₁.u ⟶ A.u) (a₂ : B₂.u ⟶ A.u)
    (h₁ : (Pseudofunctor.CoGrothendieck.map f).map a₁ ≫ A.arrow = B₁.arrow ≫ b₁)
    (h₂ : (Pseudofunctor.CoGrothendieck.map f).map a₂ ≫ A.arrow = B₂.arrow ≫ b₂)
    (sq₁ : IsPullback B₁.immersion a₁.base b₁.base A.immersion)
    (sq₂ : IsPullback B₂.immersion a₂.base b₂.base A.immersion) :
    ∃ (D : ClosedBaseChangeChart f) (a₁D : D.u ⟶ B₁.u) (a₂D : D.u ⟶ B₂.u)
      (b₁D : schemePointObject D.t ⟶ schemePointObject B₁.t)
      (b₂D : schemePointObject D.t ⟶ schemePointObject B₂.t),
      (Pseudofunctor.CoGrothendieck.map f).map a₁D ≫ B₁.arrow = D.arrow ≫ b₁D ∧
      (Pseudofunctor.CoGrothendieck.map f).map a₂D ≫ B₂.arrow = D.arrow ≫ b₂D ∧
      IsPullback D.immersion a₁D.base b₁D.base B₁.immersion ∧
      IsPullback D.immersion a₂D.base b₂D.base B₂.immersion ∧
      IsPullback a₁D.base a₂D.base a₁.base a₂.base ∧
      IsPullback b₁D.base b₂D.base b₁.base b₂.base ∧
      a₁D ≫ a₁ = a₂D ≫ a₂ ∧ b₁D ≫ b₁ = b₂D ≫ b₂ ∧
      D.u.base = pullback a₁.base a₂.base ∧
      HEq a₁D.base (pullback.fst a₁.base a₂.base) ∧
      HEq a₂D.base (pullback.snd a₁.base a₂.base) := by
  have hw : pullback.fst a₁.base a₂.base ≫ B₁.immersion ≫ b₁.base =
      pullback.snd a₁.base a₂.base ≫ B₂.immersion ≫ b₂.base := by
    calc pullback.fst a₁.base a₂.base ≫ B₁.immersion ≫ b₁.base
        = pullback.fst a₁.base a₂.base ≫ (a₁.base ≫ A.immersion) := by
          simp only [Category.assoc, sq₁.w]
      _ = pullback.snd a₁.base a₂.base ≫ (a₂.base ≫ A.immersion) := by
          simp only [← Category.assoc, pullback.condition]
      _ = pullback.snd a₁.base a₂.base ≫ B₂.immersion ≫ b₂.base := by
          simp only [Category.assoc, sq₂.w]
  let immD : pullback a₁.base a₂.base ⟶ pullback b₁.base b₂.base :=
    pullback.lift (pullback.fst a₁.base a₂.base ≫ B₁.immersion)
      (pullback.snd a₁.base a₂.base ≫ B₂.immersion) hw
  have himm_fst : immD ≫ pullback.fst b₁.base b₂.base =
      pullback.fst a₁.base a₂.base ≫ B₁.immersion := pullback.lift_fst _ _ _
  have himm_snd : immD ≫ pullback.snd b₁.base b₂.base =
      pullback.snd a₁.base a₂.base ≫ B₂.immersion := pullback.lift_snd _ _ _
  have sqUD₁ : IsPullback (pullback.fst a₁.base a₂.base) immD B₁.immersion
      (pullback.fst b₁.base b₂.base) := by
    refine IsPullback.mk' himm_fst.symm ?_ ?_
    · intro T φ φ' hφ himm
      apply pullback.hom_ext
      · exact hφ
      · apply sq₂.flip.hom_ext
        · calc φ ≫ pullback.snd a₁.base a₂.base ≫ a₂.base
              = φ ≫ pullback.fst a₁.base a₂.base ≫ a₁.base := by
                simp only [Category.assoc, pullback.condition]
            _ = φ' ≫ pullback.fst a₁.base a₂.base ≫ a₁.base := by simp only [← Category.assoc, hφ]
            _ = φ' ≫ pullback.snd a₁.base a₂.base ≫ a₂.base := by
                simp only [Category.assoc, pullback.condition]
        · calc φ ≫ pullback.snd a₁.base a₂.base ≫ B₂.immersion
              = φ ≫ immD ≫ pullback.snd b₁.base b₂.base := by
                simp only [Category.assoc, himm_snd]
            _ = φ' ≫ immD ≫ pullback.snd b₁.base b₂.base := by simp only [← Category.assoc, himm]
            _ = φ' ≫ pullback.snd a₁.base a₂.base ≫ B₂.immersion := by
                simp only [Category.assoc, himm_snd]
    · intro T x₁ x₂ hx
      have hy : (x₁ ≫ a₁.base) ≫ A.immersion =
          (x₂ ≫ pullback.snd b₁.base b₂.base) ≫ b₂.base := by
        calc (x₁ ≫ a₁.base) ≫ A.immersion
            = x₁ ≫ B₁.immersion ≫ b₁.base := by simp only [Category.assoc, sq₁.w]
          _ = x₂ ≫ pullback.fst b₁.base b₂.base ≫ b₁.base := by
              calc x₁ ≫ B₁.immersion ≫ b₁.base = (x₁ ≫ B₁.immersion) ≫ b₁.base :=
                    (Category.assoc _ _ _).symm
                _ = (x₂ ≫ pullback.fst b₁.base b₂.base) ≫ b₁.base := congrArg (· ≫ b₁.base) hx
                _ = x₂ ≫ pullback.fst b₁.base b₂.base ≫ b₁.base := Category.assoc _ _ _
          _ = (x₂ ≫ pullback.snd b₁.base b₂.base) ≫ b₂.base := by
              simp only [Category.assoc, pullback.condition]
      let y : T ⟶ B₂.u.base :=
        sq₂.flip.lift (x₁ ≫ a₁.base) (x₂ ≫ pullback.snd b₁.base b₂.base) hy
      have hyimm : y ≫ B₂.immersion = x₂ ≫ pullback.snd b₁.base b₂.base :=
        sq₂.flip.lift_snd _ _ _
      have hyα : y ≫ a₂.base = x₁ ≫ a₁.base := sq₂.flip.lift_fst _ _ _
      refine ⟨pullback.lift x₁ y hyα.symm, pullback.lift_fst _ _ _, ?_⟩
      apply pullback.hom_ext
      · calc (pullback.lift x₁ y hyα.symm ≫ immD) ≫ pullback.fst b₁.base b₂.base
            = pullback.lift x₁ y hyα.symm ≫ (immD ≫ pullback.fst b₁.base b₂.base) :=
              Category.assoc _ _ _
          _ = pullback.lift x₁ y hyα.symm ≫ (pullback.fst a₁.base a₂.base ≫ B₁.immersion) :=
              congrArg _ himm_fst
          _ = (pullback.lift x₁ y hyα.symm ≫ pullback.fst a₁.base a₂.base) ≫ B₁.immersion :=
              (Category.assoc _ _ _).symm
          _ = x₁ ≫ B₁.immersion :=
              congrArg (· ≫ B₁.immersion) (pullback.lift_fst _ _ _)
          _ = x₂ ≫ pullback.fst b₁.base b₂.base := hx
      · calc (pullback.lift x₁ y hyα.symm ≫ immD) ≫ pullback.snd b₁.base b₂.base
            = pullback.lift x₁ y hyα.symm ≫ (immD ≫ pullback.snd b₁.base b₂.base) :=
              Category.assoc _ _ _
          _ = pullback.lift x₁ y hyα.symm ≫ (pullback.snd a₁.base a₂.base ≫ B₂.immersion) :=
              congrArg _ himm_snd
          _ = (pullback.lift x₁ y hyα.symm ≫ pullback.snd a₁.base a₂.base) ≫ B₂.immersion :=
              (Category.assoc _ _ _).symm
          _ = y ≫ B₂.immersion :=
              congrArg (· ≫ B₂.immersion) (pullback.lift_snd _ _ _)
          _ = x₂ ≫ pullback.snd b₁.base b₂.base := hyimm
  let pD : X.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.domainCartesianLift (schemePointObject B₁.t).fiber
      (pullback.fst b₁.base b₂.base)
  let r₁ : pD ⟶ schemePointObject B₁.t :=
    Pseudofunctor.CoGrothendieck.cartesianLift (schemePointObject B₁.t).fiber _
  have hr₁ : r₁.base = pullback.fst b₁.base b₂.base := rfl
  obtain ⟨dFib, muA, c', hmu, hc'b, hc'comm, hc'term⟩ :=
    exists_terminal_arrow_base_change B₁.arrow B₁.cartesian r₁ sqUD₁
  obtain ⟨tD, mD, m'D, hmD, hm'D, hmm'D, hm'mD⟩ := exists_schemePointObject_of_point pD
  have harrbase : (c' ≫ mD).base = immD := by
    have hbase : (c' ≫ mD).base = c'.base ≫ mD.base := rfl
    rw [hbase, hc'b, hmD, Category.comp_id]
  have hclosed : IsClosedImmersion (c' ≫ mD).base := by
    rw [harrbase]
    exact isClosedImmersion_snd_of_isPullback sqUD₁
  haveI : Mono (c' ≫ mD).base := by
    rw [harrbase]
    haveI := isClosedImmersion_snd_of_isPullback sqUD₁
    infer_instance
  have hcart : Nonempty (IsTerminal (CostructuredArrow.mk (c' ≫ mD))) := by
    refine (terminal_arrow_iff (c' ≫ mD)).2 fun ept gam => ?_
    obtain ⟨δ, hδ, hu⟩ := (terminal_arrow_iff c').1 hc'term ept (gam ≫ m'D)
    refine ⟨δ, ?_, fun δ' hδ' => hu δ' ?_⟩
    · calc (Pseudofunctor.CoGrothendieck.map f).map δ ≫ (c' ≫ mD)
          = ((Pseudofunctor.CoGrothendieck.map f).map δ ≫ c') ≫ mD :=
            (Category.assoc _ _ _).symm
        _ = (gam ≫ m'D) ≫ mD := congrArg (· ≫ mD) hδ
        _ = gam := by rw [Category.assoc, hm'mD, Category.comp_id]
    · have h2 := congrArg (· ≫ m'D) hδ'
      simp only [Category.assoc, hmm'D, Category.comp_id] at h2
      exact h2
  let D : ClosedBaseChangeChart f :=
    { T := pullback b₁.base b₂.base
      t := tD
      u := ⟨pullback a₁.base a₂.base, dFib⟩
      arrow := c' ≫ mD
      closed := hclosed
      cartesian := hcart }
  let b₁D : schemePointObject tD ⟶ schemePointObject B₁.t := m'D ≫ r₁
  have hb₁D : b₁D.base = pullback.fst b₁.base b₂.base := by
    have hbase : b₁D.base = m'D.base ≫ r₁.base := rfl
    rw [hbase, hm'D, hr₁, Category.id_comp]
  have hcomm₁D : (Pseudofunctor.CoGrothendieck.map f).map muA ≫ B₁.arrow = D.arrow ≫ b₁D := by
    calc (Pseudofunctor.CoGrothendieck.map f).map muA ≫ B₁.arrow = c' ≫ r₁ := hc'comm.symm
      _ = c' ≫ mD ≫ m'D ≫ r₁ := by
          rw [← Category.assoc c' mD (m'D ≫ r₁), ← Category.assoc (c' ≫ mD) m'D r₁,
            Category.assoc c' mD m'D, hmm'D, Category.comp_id]
      _ = D.arrow ≫ b₁D := by
          show c' ≫ mD ≫ m'D ≫ r₁ = (c' ≫ mD) ≫ (m'D ≫ r₁)
          simp only [Category.assoc]
  obtain ⟨b₂p, hb₂pb, hb₂pcomp⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor
    X.isGroupoid (r₁ ≫ b₁) b₂ (pullback.snd b₁.base b₂.base)
    (pullback.condition (f := b₁.base) (g := b₂.base)).symm
  let b₂D : schemePointObject tD ⟶ schemePointObject B₂.t := m'D ≫ b₂p
  have hb₂D : b₂D.base = pullback.snd b₁.base b₂.base := by
    have hbase : b₂D.base = m'D.base ≫ b₂p.base := rfl
    rw [hbase, hm'D, hb₂pb, Category.id_comp]
  have hbcomp : b₁D ≫ b₁ = b₂D ≫ b₂ := by
    calc b₁D ≫ b₁ = m'D ≫ (r₁ ≫ b₁) := by
          show (m'D ≫ r₁) ≫ b₁ = m'D ≫ (r₁ ≫ b₁)
          simp only [Category.assoc]
      _ = m'D ≫ (b₂p ≫ b₂) := by rw [hb₂pcomp]
      _ = b₂D ≫ b₂ := by
          show m'D ≫ (b₂p ≫ b₂) = (m'D ≫ b₂p) ≫ b₂
          simp only [Category.assoc]
  obtain ⟨a₂D, ha₂comm, -⟩ := (terminal_arrow_iff B₂.arrow).1 B₂.cartesian D.u (D.arrow ≫ b₂D)
  have hcompA : a₂D ≫ a₂ = muA ≫ a₁ := by
    apply ((terminal_arrow_iff A.arrow).1 A.cartesian D.u (D.arrow ≫ (b₁D ≫ b₁))).unique
    · calc (Pseudofunctor.CoGrothendieck.map f).map (a₂D ≫ a₂) ≫ A.arrow
          = (Pseudofunctor.CoGrothendieck.map f).map a₂D ≫ (B₂.arrow ≫ b₂) := by
            rw [Functor.map_comp, Category.assoc, h₂]
        _ = D.arrow ≫ (b₂D ≫ b₂) := by rw [← Category.assoc, ha₂comm, Category.assoc]
        _ = D.arrow ≫ (b₁D ≫ b₁) := congrArg (D.arrow ≫ ·) hbcomp.symm
    · calc (Pseudofunctor.CoGrothendieck.map f).map (muA ≫ a₁) ≫ A.arrow
          = (Pseudofunctor.CoGrothendieck.map f).map muA ≫ (B₁.arrow ≫ b₁) := by
            rw [Functor.map_comp, Category.assoc, h₁]
        _ = D.arrow ≫ (b₁D ≫ b₁) := by rw [← Category.assoc, hcomm₁D, Category.assoc]
  have ha₂base : a₂D.base = pullback.snd a₁.base a₂.base := by
    apply sq₂.hom_ext
    · have h : a₂D.base ≫ B₂.immersion = D.arrow.base ≫ b₂D.base :=
        congrArg (fun k : _ ⟶ schemePointObject B₂.t => k.base) ha₂comm
      calc a₂D.base ≫ B₂.immersion = D.arrow.base ≫ b₂D.base := h
        _ = immD ≫ pullback.snd b₁.base b₂.base := by
            rw [show D.arrow.base = immD from harrbase, hb₂D]
        _ = pullback.snd a₁.base a₂.base ≫ B₂.immersion := himm_snd
    · have h : a₂D.base ≫ a₂.base = muA.base ≫ a₁.base :=
        congrArg (fun k : D.u ⟶ A.u => k.base) hcompA
      calc a₂D.base ≫ a₂.base = muA.base ≫ a₁.base := h
        _ = pullback.fst a₁.base a₂.base ≫ a₁.base := by rw [hmu]
        _ = pullback.snd a₁.base a₂.base ≫ a₂.base :=
            pullback.condition (f := a₁.base) (g := a₂.base)
  have hsq₁D : IsPullback D.immersion muA.base b₁D.base B₁.immersion :=
    (isPullback_of_terminal_arrows B₁.arrow B₁.cartesian D.arrow D.cartesian b₁D muA
      hcomm₁D.symm).flip
  have hsq₂D : IsPullback D.immersion a₂D.base b₂D.base B₂.immersion :=
    (isPullback_of_terminal_arrows B₂.arrow B₂.cartesian D.arrow D.cartesian b₂D a₂D
      ha₂comm.symm).flip
  have hsqDU : IsPullback muA.base a₂D.base a₁.base a₂.base := by
    rw [hmu, ha₂base]
    refine IsPullback.mk' pullback.condition ?_ ?_
    · intro T φ φ' h₁ h₂
      exact pullback.hom_ext h₁ h₂
    · intro T a b hab
      exact ⟨pullback.lift a b hab, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hsqDT : IsPullback b₁D.base b₂D.base b₁.base b₂.base := by
    rw [hb₁D, hb₂D]
    refine IsPullback.mk' pullback.condition ?_ ?_
    · intro T φ φ' h₁ h₂
      exact pullback.hom_ext h₁ h₂
    · intro T a b hab
      exact ⟨pullback.lift a b hab, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  exact ⟨D, muA, a₂D, b₁D, b₂D, hcomm₁D, ha₂comm, hsq₁D, hsq₂D, hsqDU, hsqDT,
    hcompA.symm, hbcomp, rfl, heq_of_eq hmu, heq_of_eq ha₂base⟩

end HodgeAtoms
