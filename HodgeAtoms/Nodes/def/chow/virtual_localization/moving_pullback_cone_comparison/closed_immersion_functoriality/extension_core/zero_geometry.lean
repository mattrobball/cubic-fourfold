module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_component
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
import HodgeAtoms.Nodes.def.chow.bundle_space_rep_bridge
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "δ(" Q "," f ")" => dualPullbackIsoOfIso ((f).base)
  _ _ (stackFiniteLocallyFree_trans Q f)
open TauCeti.AlgebraicGeometry.Spaces Opposite
variable {W M : StackInGroupoids.{u}} {hM : IsDeligneMumford M}
  {r : ℕ} {Q : StackFiniteLocallyFreeModule M} {N : StackFiniteLocallyFreeModule W}
  (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM r Q)
  (w : StackInGroupoids.Hom W M)

theorem coneSpecialization_zeroGeometry :
    Stack.IsClosedImmersion D.zero ∧ IsRepresentableWith (HoldsViaSome @Smooth) D.proj := by
  constructor
  · refine ⟨M.isGroupoid, D.total.isGroupoid, fun T t => ?_⟩
    obtain ⟨Z, j, hjCI, R, hSpace, hBase⟩ :=
      bundle_zero_spaceRep D.toBundleTotalGeography T t
    refine ⟨R, ?_⟩
    have hYon : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (yoneda.map j) :=
      MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion) (F := yoneda) hjCI
    have hBase' : R.toBase = eqToHom hSpace ≫ yoneda.map j := by
      erw [← hBase, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    have hTransport : ∀ {F G : Schemeᵒᵖ ⥤ Type _} (h : F = G) (f : G ⟶ yoneda.obj T),
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion f →
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (eqToHom h ≫ f) := by
      rintro F _ rfl f hf
      simpa using hf
    rw [hBase']
    exact hTransport hSpace (yoneda.map j) hYon
  · refine ⟨D.total.isGroupoid, M.isGroupoid, fun T t => ?_⟩
    let x : Pseudofunctor.CoGrothendieck M.toSchPseudofunctor :=
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    let YObj := (MorphismProperty.Over.forget _ _ T).obj
      ((totalSpaceScheme T).obj (Q.pullback x))
    obtain ⟨R, hSpace, hBase⟩ := bundle_spaceRep D.toBundleTotalGeography T t
    let π : EtalePresentation R.space :=
      { U := YObj.left
        a := eqToHom hSpace.symm
        isEtaleAtlas := EtaleAtlas.of_isIso (eqToHom hSpace.symm) }
    refine ⟨R, π, ?_⟩
    have hpre : yoneda.preimage (π.a ≫ R.toBase) = YObj.hom := by
      apply yoneda.map_injective
      rw [yoneda.map_preimage]
      exact hBase
    rw [hpre]
    have hSm : SmoothOfRelativeDimension r YObj.hom :=
      totalSpaceScheme_smoothOfRelativeDimension (Q.pullback x) (D.rank_eq x)
    exact SmoothOfRelativeDimension.smooth r YObj.hom

theorem coneSpecialization_zeroArrows (z : StackInGroupoids.Hom W D.total) (hz : z = w.vcomp D.zero) :
  let e : map z = map w ⋙ map D.zero :=
    (congrArg map hz).trans (Pseudofunctor.CoGrothendieck.map_comp_eq w D.zero)
  let d : map D.zero ⋙ map D.proj = 𝟭 _ :=
    (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
      ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
  let m := fun A : ClosedBaseChangeChart z => eqToHom (Functor.congr_obj e A.u).symm ≫ A.arrow
  let n := fun A : ClosedBaseChangeChart z =>
    eqToHom (Functor.congr_obj d ((map w).obj A.u)).symm ≫ (map D.proj).map (m A)
  (∀ A, A.immersion = (m A).base ∧ A.immersion = (n A).base) ∧
  ∀ (A' A : ClosedBaseChangeChart z) (a : A'.u ⟶ A.u)
    (b : schemePointObject A'.t ⟶ schemePointObject A.t),
    (map z).map a ≫ A.arrow = A'.arrow ≫ b →
    (map D.zero).map ((map w).map a) ≫ m A = m A' ≫ b ∧
      (map w).map a ≫ n A = n A' ≫ (map D.proj).map b := by
  intro e d m n
  have aux {X : StackInGroupoids.{u}} {x y : X.toSchPseudofunctor.CoGrothendieck} (h : x = y) :
      (eqToHom h).base = eqToHom (congrArg (fun z => z.base) h) := by subst h; rfl
  have cb {X : StackInGroupoids.{u}} {x y z : X.toSchPseudofunctor.CoGrothendieck}
      (a : x ⟶ y) (b : y ⟶ z) : (a ≫ b).base = a.base ≫ b.base := rfl
  constructor
  · intro A
    have hm : A.immersion = (m A).base := by
      unfold m
      rw [cb, aux]
      exact (Category.id_comp A.immersion).symm
    refine ⟨hm, ?_⟩
    unfold n
    rw [cb, aux]
    exact hm.trans (Category.id_comp (m A).base).symm
  intro A' A a b h
  have nat {C D : Type (u+1)} [Category.{u} C] [Category.{u} D] {F G : C ⥤ D} (u : F = G) {x y : C} (k : x ⟶ y) :
      G.map k ≫ eqToHom (Functor.congr_obj u y).symm =
        eqToHom (Functor.congr_obj u x).symm ≫ F.map k := by subst G; simp
  have he := nat e a
  have hd := nat d ((map w).map a)
  rw [Functor.comp_map] at he hd
  rw [Functor.id_map] at hd
  have hm : (map D.zero).map ((map w).map a) ≫ m A = m A' ≫ b := by
    unfold m
    erw [← Category.assoc, he, Category.assoc, h, Category.assoc]
  refine ⟨hm, ?_⟩
  unfold n
  erw [← Category.assoc, hd, Category.assoc, Category.assoc,
    ← Functor.map_comp, hm, Functor.map_comp]
end HodgeAtoms
