module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.pseudofunctor_is_stack_iff_forget
import TauCeti.CategoryTheory.Category.ULift
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverStack.IsStack
import StacksFrontier.CategoryTheory.Sites.Stack.InheritedSite
import StacksFrontier.CategoryTheory.Sites.Stack.InheritedCoveringPullbacks
import StacksFrontier.CategoryTheory.Sites.Stack.Transport
import StacksFrontier.AlgebraicGeometry.Stacks.Localization.InheritedTopology
import StacksFrontier.AlgebraicGeometry.Stacks.Sheaves.AffineSiteEquivalence
import StacksFrontier.CategoryTheory.FiberedInGroupoids.LocallyGroupoid
import StacksFrontier.CategoryTheory.Sites.Gerbe.Equivalence
import StacksFrontier.CategoryTheory.Sites.Gerbe.EquivalenceStack
import StacksFrontier.CategoryTheory.Sites.Descent.CoGrothendieckStack
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality
import StacksFrontier.CategoryTheory.Sites.Stack.StackBridge.ReverseEffective

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

/-- Step of `dual_picard_total_model`: the groupoid and stack conclusions for the
slice model, from its total-category equivalence over the base and the groupoid
and stack conclusions for the Picard stack. -/
@[blueprint "dual_picard_total_model_properties"]
theorem dualPicardTotalModelProperties
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (G : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (e : G.CoGrothendieck ≌ (dmStackDualPicard F hF hStk site hDM v E).CoGrothendieck)
    (hover : e.functor ⋙ (Pseudofunctor.CoGrothendieck.forget
        (dmStackDualPicard F hF hStk site hDM v E) ⋙ AsSmall.down ⋙
          Pseudofunctor.CoGrothendieck.forget F) =
        Pseudofunctor.CoGrothendieck.forget G)
    (hPgroupoid : ∀ U : (AsSmall.{1} (Pseudofunctor.CoGrothendieck F))ᵒᵖ,
      IsGroupoid ((dmStackDualPicard F hF hStk site hDM v E).obj ⟨U⟩))
    (hPstack : (dmStackDualPicard F hF hStk site hDM v E).IsStack
      (FlatTopology(F, site))) :
    (∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩)) ∧
      G.IsStack (Scheme.fppfTopology.over S) := by
  let P := dmStackDualPicard F hF hStk site hDM v E
  let Q : P.CoGrothendieck ⥤ Over S :=
    Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget F
  haveI : ∀ U : Over S, IsGroupoid (F.obj ⟨op U⟩) := fun U => hF (op U)
  have hFfibT : Functor.IsFiberedInGroupoids
      (Pseudofunctor.CoGrothendieck.forget F) :=
    Pseudofunctor.CoGrothendieck.isFiberedInGroupoids_forget
  have hFfib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Pseudofunctor.CoGrothendieck.forget F)) :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.iff_isFibered_and_fiber_isGroupoid.mpr
      ((CategoryTheory.Functor.isFiberedInGroupoids_iff _).mp hFfibT)
  have hInducedEqF : (Pseudofunctor.CoGrothendieck.forget F).inducedTopology
      (Scheme.fppfTopology.over S) =
      (Stacks.CategoryTheory.Functor.inheritedTopology (Pseudofunctor.CoGrothendieck.forget F))
        (Scheme.fppfTopology.over S) := by
    haveI : (Pseudofunctor.CoGrothendieck.forget F).IsFibered := hFfib.isFibered
    have hle : (Pseudofunctor.CoGrothendieck.forget F).restrictedTopology
        (Scheme.fppfTopology.over S) ≤
        (Stacks.CategoryTheory.Functor.inheritedTopology (Pseudofunctor.CoGrothendieck.forget F))
          (Scheme.fppfTopology.over S) := by
      unfold CategoryTheory.Functor.restrictedTopology
      rw [CategoryTheory.Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
      intro Y R hR
      rw [CategoryTheory.GrothendieckTopology.toPrecoverage]
      change Sieve.generate R ∈
        (Stacks.CategoryTheory.Functor.inheritedTopology (Pseudofunctor.CoGrothendieck.forget F))
          (Scheme.fppfTopology.over S) Y
      rw [Stacks.CategoryTheory.Functor.mem_inheritedTopology_iff_functorPushforward _ _ hFfib,
        ← CategoryTheory.Sieve.generate_map_eq_functorPushforward]
      exact hR
    exact le_antisymm
      (CategoryTheory.Functor.inducedTopology_le_restrictedTopology.trans hle)
      ((CategoryTheory.Functor.le_inducedTopology_iff).mpr
        (Stacks.CategoryTheory.Functor.isContinuous_inheritedTopology _ _))
  have hdownFib :
      (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _)) := by
    apply Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.of_isEquivalenceOver
      (p := CategoryTheory.Functor.id (Pseudofunctor.CoGrothendieck F))
      (a := AsSmall.up) (by exact CategoryTheory.AsSmall.up_comp_down _)
    · exact (by
        refine {
          inv := AsSmall.down
          inv_over := rfl
          unitIso := eqToIso (CategoryTheory.AsSmall.up_comp_down _)
          counitIso := eqToIso (by rfl)
          unit_vertical := ?_
          counit_vertical := ?_ }
        · intro X
          rw [Stacks.CategoryTheory.IsHomLift.id_iff_exists_eqToHom]
          exact ⟨rfl, rfl⟩
        · intro X
          rw [Stacks.CategoryTheory.IsHomLift.id_iff_exists_eqToHom]
          exact ⟨rfl, rfl⟩)
    · exact Stacks.CategoryTheory.Functor.isFiberedInGroupoids_id
  haveI : ∀ U : AsSmall.{1} (Pseudofunctor.CoGrothendieck F),
      IsGroupoid (P.obj ⟨op U⟩) := fun U => hPgroupoid (op U)
  have hPfibT : Functor.IsFiberedInGroupoids
      (Pseudofunctor.CoGrothendieck.forget P) :=
    Pseudofunctor.CoGrothendieck.isFiberedInGroupoids_forget
  have hPfib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Pseudofunctor.CoGrothendieck.forget P)) :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.iff_isFibered_and_fiber_isGroupoid.mpr
      ((CategoryTheory.Functor.isFiberedInGroupoids_iff _).mp hPfibT)
  have hQFib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids Q) := by
    change (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget F))
    exact Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.comp
      (Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down)
      (Pseudofunctor.CoGrothendieck.forget F)
      (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.comp
        (Pseudofunctor.CoGrothendieck.forget P)
        (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _)
        hPfib hdownFib) hFfib
  have hGGrp : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩) := by
    intro U
    let U' := U.unop
    change IsGroupoid (G.obj ⟨op U'⟩)
    refine ⟨fun {X Y} f => ?_⟩
    let Ff : (⟨U', X⟩ : G.CoGrothendieck) ⟶ ⟨U', Y⟩ :=
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.vertHom G U' f
    have hGvert : (Pseudofunctor.CoGrothendieck.forget G).IsHomLift (𝟙 U') Ff := by
      apply CategoryTheory.IsHomLift.of_fac' _ _ _ rfl rfl
      rfl
    rw [← hover] at hGvert
    have hQvert : Q.IsHomLift (𝟙 U') (e.functor.map Ff) :=
      (Stacks.CategoryTheory.Functor.isHomLift_comp_iff e.functor Q (𝟙 U') Ff).mp hGvert
    have hIso1 : IsIso (e.functor.map Ff) :=
      hQFib.isIso_of_isHomLift_id _ hQvert
    haveI : IsIso (e.functor.map Ff) := hIso1
    have hIso2 : IsIso Ff := isIso_of_reflects_iso Ff e.functor
    haveI : IsIso Ff := hIso2
    have hIso3 : IsIso Ff.fiber :=
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_fiber_of_isIso Ff
    change IsIso (f ≫ (G.mapId ⟨op U'⟩).inv.toNatTrans.app Y) at hIso3
    haveI : IsIso (f ≫ (G.mapId ⟨op U'⟩).inv.toNatTrans.app Y) := hIso3
    exact IsIso.of_isIso_comp_right f
      ((G.mapId ⟨op U'⟩).inv.toNatTrans.app Y)
  haveI : ∀ U : Over S, IsGroupoid (G.obj ⟨op U⟩) := fun U => hGGrp (op U)
  have hGFibT : Functor.IsFiberedInGroupoids
      (Pseudofunctor.CoGrothendieck.forget G) :=
    Pseudofunctor.CoGrothendieck.isFiberedInGroupoids_forget
  have hGFib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Pseudofunctor.CoGrothendieck.forget G)) :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.iff_isFibered_and_fiber_isGroupoid.mpr
      ((CategoryTheory.Functor.isFiberedInGroupoids_iff _).mp hGFibT)
  have hFforget : (Stacks.CategoryTheory.Functor.IsStack (Pseudofunctor.CoGrothendieck.forget F))
      (Scheme.fppfTopology.over S) :=
    (HodgeAtoms.Stack.pseudofunctor_isStack_iff_forget F _).mp hStk
  have hPforget : (Stacks.CategoryTheory.Functor.IsStack (Pseudofunctor.CoGrothendieck.forget P))
      (FlatTopology(F, site)) :=
    (HodgeAtoms.Stack.pseudofunctor_isStack_iff_forget P _).mp hPstack
  let r : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ Over S :=
    AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F
  have hrstk : (Stacks.CategoryTheory.Functor.IsStack r) (Scheme.fppfTopology.over S) := by
    let X : BasedCategory (Over S) :=
      { obj := AsSmall.{1} (Pseudofunctor.CoGrothendieck F), p := r }
    let Y : BasedCategory (Over S) :=
      { obj := Pseudofunctor.CoGrothendieck F,
        p := Pseudofunctor.CoGrothendieck.forget F }
    let eXY : (Stacks.CategoryTheory.BasedCategory.Equivalence X) Y :=
      { functor := { toFunctor := AsSmall.down, w := rfl }
        inverse := { toFunctor := AsSmall.up, w := (by
          change AsSmall.up ⋙
            (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F) =
            Pseudofunctor.CoGrothendieck.forget F
          rw [← Functor.assoc, CategoryTheory.AsSmall.up_comp_down,
            CategoryTheory.Functor.id_comp]) }
        unitIso := eqToIso (Stacks.CategoryTheory.BasedFunctor.eq_of_toFunctor_eq (by rfl))
        counitIso := eqToIso (Stacks.CategoryTheory.BasedFunctor.eq_of_toFunctor_eq (by rfl)) }
    exact (Stacks.CategoryTheory.BasedCategory.isStack_iff_of_equivalence eXY _).mpr hFforget
  have hsiteEq : StackBigFlatSite.siteTopology site =
      (Stacks.CategoryTheory.Functor.inheritedTopology (Pseudofunctor.CoGrothendieck.forget F))
        (Scheme.fppfTopology.over S) := by
    rw [site.siteTopology_eq]
    exact hInducedEqF
  haveI : (AsSmall.down :
      AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).IsEquivalence :=
    (CategoryTheory.AsSmall.equiv
      (C := Pseudofunctor.CoGrothendieck F)).isEquivalence_inverse
  have hmem (Y : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)) (T : Sieve Y) :
      T ∈ FlatTopology(F, site) Y ↔
        T.functorPushforward r ∈ (Scheme.fppfTopology.over S) (r.obj Y) := by
    change T ∈ (AsSmall.down :
      AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
        (StackBigFlatSite.siteTopology site) Y ↔ _
    rw [CategoryTheory.Functor.mem_inducedTopology_iff_of_isCoverDense, hsiteEq,
      Stacks.CategoryTheory.Functor.mem_inheritedTopology_iff_functorPushforward _ _ hFfib]
    rw [show r = AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F from rfl,
      CategoryTheory.Sieve.functorPushforward_comp]
    rfl
  haveI : (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).IsFibered :=
    hdownFib.isFibered
  haveI : (Pseudofunctor.CoGrothendieck.forget F).IsFibered := hFfib.isFibered
  haveI : r.IsFibered := by
    dsimp [r]
    exact Stacks.CategoryTheory.Functor.IsFibered.comp_functor _ _
  have hrinh : (Stacks.CategoryTheory.Functor.IsInheritedTopology r) (Scheme.fppfTopology.over S)
      (FlatTopology(F, site)) := by
    intro Y I Y' g hg
    rw [hmem Y, CategoryTheory.Sieve.functorPushforward_ofArrows]
  have hQStk : (Stacks.CategoryTheory.Functor.IsStack Q) (Scheme.fppfTopology.over S) := by
    have hcomp := Stacks.CategoryTheory.Functor.isStack_comp_of_isInheritedTopology
      (p := r) (q := Pseudofunctor.CoGrothendieck.forget P)
      (J := Scheme.fppfTopology.over S) (J𝒳 := FlatTopology(F, site))
      hrstk hrinh hPforget
    exact hcomp.1
  obtain ⟨eOver⟩ := Stacks.StacksRepresentableCFG.nonempty_isEquivalenceOver_of_isEquivalence
    hGFib hQFib _ hover (by infer_instance)
  have hQStkG : (Stacks.CategoryTheory.Functor.IsStackInGroupoids Q) (Scheme.fppfTopology.over S) :=
    hQStk.isStackInGroupoids hQFib
  have hGStkG : (Stacks.CategoryTheory.Functor.IsStackInGroupoids (Pseudofunctor.CoGrothendieck.forget G))
      (Scheme.fppfTopology.over S) :=
    (Stacks.CategoryTheory.Functor.IsStackInGroupoids.iff_of_isEquivalenceOver hover eOver).mpr
      hQStkG
  have hGStk : (Stacks.CategoryTheory.Functor.IsStack (Pseudofunctor.CoGrothendieck.forget G))
      (Scheme.fppfTopology.over S) :=
    Stacks.CategoryTheory.Functor.isStack_of_isStackInGroupoids hGStkG
  exact ⟨hGGrp, (HodgeAtoms.Stack.pseudofunctor_isStack_iff_forget G _).mpr hGStk⟩

end HodgeAtoms