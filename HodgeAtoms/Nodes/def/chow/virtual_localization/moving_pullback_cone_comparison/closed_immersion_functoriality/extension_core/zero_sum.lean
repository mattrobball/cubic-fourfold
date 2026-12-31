module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_component
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_unit_square
import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_pullbackAdditive
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
open CategoryTheory.Limits
open Scheme.Modules
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "δ(" Q "," f ")" => dualPullbackIsoOfIso ((f).base)
  _ _ (stackFiniteLocallyFree_trans Q f)

theorem coneSpecialization_zeroSum {W V : StackInGroupoids.{u}}
    (z : StackInGroupoids.Hom W V) (E F : StackFiniteLocallyFreeModule W)
    (f : ∀ A : ClosedBaseChangeChart z, IsRepresentableWith (HoldsViaSome @Smooth) A.t →
      ((E.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (g : ∀ A : ClosedBaseChangeChart z, IsRepresentableWith (HoldsViaSome @Smooth) A.t →
      ((F.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (hep : ∀ (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (Z : A.u.base.Modules) (p q : A.immersion.conormal.obj ⟶ Z),
      f A hA ≫ p = f A hA ≫ q → g A hA ≫ p = g A hA ≫ q → p = q)
    (hf : ∀ (A' A : ClosedBaseChangeChart z)
      (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : A'.u ⟶ A.u) (b : schemePointObject A'.t ⟶ schemePointObject A.t),
      (map z).map a ≫ A.arrow = A'.arrow ≫ b →
      ∀ sq : IsPullback A'.immersion a.base b.base A.immersion,
      (Scheme.Modules.pullback a.base).map (f A hA) ≫ conormalCartesianMap sq = δ(E,a).hom ≫ f A' hA')
    (hg : ∀ (A' A : ClosedBaseChangeChart z)
      (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : A'.u ⟶ A.u) (b : schemePointObject A'.t ⟶ schemePointObject A.t),
      (map z).map a ≫ A.arrow = A'.arrow ≫ b →
      ∀ sq : IsPullback A'.immersion a.base b.base A.immersion,
      (Scheme.Modules.pullback a.base).map (g A hA) ≫ conormalCartesianMap sq = δ(F,a).hom ≫ g A' hA') :
    ∃ lam : StackConormalSurjection z (stackFiniteLocallyFree_biprod E F),
      ∀ (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      let X := E.pullback A.u
      let Y := F.pullback A.u
      (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom ≫ lam.map A hA = f A hA ∧
      (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom ≫ lam.map A hA = g A hA := by
  let N := stackFiniteLocallyFree_biprod E F
  let m : ∀ A : ClosedBaseChangeChart z, IsRepresentableWith (HoldsViaSome @Smooth) A.t →
      ((N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj) := fun A hA =>
    (FiniteLocallyFreeSheaf.dualFunctor.map
      (biprod.inl : E.pullback A.u ⟶ E.pullback A.u ⊞ F.pullback A.u).op).hom ≫ f A hA +
    (FiniteLocallyFreeSheaf.dualFunctor.map
      (biprod.inr : F.pullback A.u ⟶ E.pullback A.u ⊞ F.pullback A.u).op).hom ≫ g A hA
  have comp {T : Scheme.{u}} {X Y Z : FiniteLocallyFreeSheaf T} (i : X ⟶ Y) (p : Y ⟶ Z) :
      (FiniteLocallyFreeSheaf.dualFunctor.map p.op).hom ≫
        (FiniteLocallyFreeSheaf.dualFunctor.map i.op).hom =
      (FiniteLocallyFreeSheaf.dualFunctor.map (i ≫ p).op).hom := by
    rw [op_comp, Functor.map_comp]
    rfl
  have zero {T : Scheme.{u}} {X Y : FiniteLocallyFreeSheaf T} :
      (FiniteLocallyFreeSheaf.dualFunctor.map (0 : X ⟶ Y).op).hom = 0 := by
    have : MonoidalPreadditive T.Modules :=
      TauCeti.SheafOfModules.monoidalPreadditive (R := T.sheaf)
    change (MonoidalClosed.pre (0 : X.obj ⟶ Y.obj)).app (𝟙_ T.Modules) = 0
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq]
    simp
  have pieces (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) :
      let X := E.pullback A.u
      let Y := F.pullback A.u
      (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom ≫ m A hA = f A hA ∧
      (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom ≫ m A hA = g A hA := by
    dsimp only [m]
    constructor <;> rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, comp, comp]
    · rw [biprod.inl_fst, biprod.inr_fst, zero, op_id, CategoryTheory.Functor.map_id, zero_comp, add_zero]
      exact Category.id_comp _
    · rw [biprod.inl_snd, biprod.inr_snd, zero, op_id, CategoryTheory.Functor.map_id, zero_comp, zero_add]
      exact Category.id_comp _
  refine ⟨⟨m, ?_, ?_⟩, pieces⟩
  · intro A hA
    constructor
    intro Z p q h
    apply hep A hA Z p q
    · rw [← (pieces A hA).1, Category.assoc, Category.assoc, h]
    · rw [← (pieces A hA).2, Category.assoc, Category.assoc, h]
  intro A' A hA' hA a b h sq
  have left : (FiniteLocallyFreeSheaf.pullback a.base).map
      (biprod.inl : E.pullback A.u ⟶ E.pullback A.u ⊞ F.pullback A.u) ≫
      (stackFiniteLocallyFree_trans N a).hom =
      (stackFiniteLocallyFree_trans E a).hom ≫ biprod.inl := by
    unfold N stackFiniteLocallyFree_biprod
    rw [stackFiniteLocallyFree_trans_ofTrans]
    dsimp only [Iso.trans_hom, biprod.mapIso_hom]
    rw [finiteLocallyFree_pullbackBiprodIso_hom]
    apply biprod.hom_ext <;> simp
  have right : (FiniteLocallyFreeSheaf.pullback a.base).map
      (biprod.inr : F.pullback A.u ⟶ E.pullback A.u ⊞ F.pullback A.u) ≫
      (stackFiniteLocallyFree_trans N a).hom =
      (stackFiniteLocallyFree_trans F a).hom ≫ biprod.inr := by
    unfold N stackFiniteLocallyFree_biprod
    rw [stackFiniteLocallyFree_trans_ofTrans]
    dsimp only [Iso.trans_hom, biprod.mapIso_hom]
    rw [finiteLocallyFree_pullbackBiprodIso_hom]
    apply biprod.hom_ext <;> simp
  have l := dualPullbackIsoOfIso_naturality a.base _ _ _ _ left
  have r := dualPullbackIsoOfIso_naturality a.base _ _ _ _ right
  dsimp only [m]
  rw [Functor.map_add, Functor.map_comp, Functor.map_comp, Preadditive.add_comp,
    Category.assoc, Category.assoc, hf A' A hA' hA a b h sq, hg A' A hA' hA a b h sq,
    Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  exact congrArg₂ (· + ·) (congrArg (· ≫ f A' hA') l.symm) (congrArg (· ≫ g A' hA') r.symm)
end HodgeAtoms
