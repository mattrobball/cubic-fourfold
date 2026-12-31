module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.slice_chart_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Sheaf

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the descended lift at any object of the slice, using
a section pair whose map of algebraic spaces is the identity. -/
theorem traceKernel_slice_values (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    let x := Z.v
    let J := etaleTopology Y.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism x hY (algebraicSpace_isDeligneMumford Z.V)
    let H := Sheaf.ringedInverseImage η.geometric
    let P := J.overPullback CommRingCat.{u+1} Z
    ∀ {A B T R : Sheaf J CommRingCat.{u+1}} (a : A ⟶ B) (l : A ⟶ T) (g : B ⟶ R) (φ : T ⟶ R)
      (s : H.obj B ⟶ H.obj T), s ≫ H.map φ = H.map g →
    ∃ t : P.obj B ⟶ P.obj T, t ≫ P.map φ = P.map g ∧
      (P.map a ≫ t = P.map l ↔ H.map a ≫ s = H.map l) ∧
    ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (m : V ⟶ Z),
      let W := (sliceForgetFunctor hY Z).obj (Over.mk m)
      ∃ r : ((sectionPairFunctor x hY (algebraicSpace_isDeligneMumford Z.V)).obj V).obj.obj (op W),
      r.1 = 𝟙 V.V ∧ ∀ (b : B.obj.obj (op V)) (y : T.obj.obj (op V)),
      let p := (sectionPairsToEtaleInverseImage hY (algebraicSpace_isDeligneMumford Z.V) x V).hom.app
        (op W) r
      s.hom.app (op W) (cotangentPulledBackRingSections η.geometric (𝟙 (H.obj B)) p b) =
        cotangentPulledBackRingSections η.geometric (𝟙 (H.obj T)) p y →
      t.hom.app (op (Over.mk m)) b = y := by
  intro x J η H P A B T R a l g φ s hs
  obtain ⟨t,ht,hb,he⟩ := traceKernel_slice_chart_section hY Z a l g φ s hs
  refine ⟨t,ht,hb,?_⟩
  intro V m W
  obtain ⟨_, ε, _, hε⟩ := sliceSiteInverse hY Z
  let e := ε.app (Over.mk m)
  let i : V ⟶ sliceChartObj Z W := e.inv.left
  let k : sliceChartObj Z W ⟶ V := e.hom.left
  have hik : i ≫ k = 𝟙 V := congrArg (fun f => f.left) e.inv_hom_id
  have hi : i.φ = 𝟙 V.V := (hε (Over.mk m)).1
  have hk : k.φ = 𝟙 V.V := by
    have hh : i.φ ≫ k.φ = 𝟙 V.V := congrArg EtaleSiteHom.φ hik
    rwa [hi, Category.id_comp] at hh
  let r : ((sectionPairFunctor x hY (algebraicSpace_isDeligneMumford Z.V)).obj V).obj.obj (op W) :=
    ⟨k.φ,k.iso.symm⟩
  refine ⟨r,hk,?_⟩
  intro b y p h
  have ht' : t.hom.app (op ((sliceChartFunctor hY Z).obj W)) (B.obj.map k.op b) =
      T.obj.map k.op y := (he V W r b y).mp h
  have hn := NatTrans.naturality_apply t.hom e.inv.op (B.obj.map k.op b)
  have hr (M : Sheaf J CommRingCat.{u+1}) (z : M.obj.obj (op V)) :
      M.obj.map i.op (M.obj.map k.op z) = z := by
    rw [← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← op_comp, hik, op_id, M.obj.map_id]
    rfl
  change t.hom.app (op (Over.mk m)) (B.obj.map i.op (B.obj.map k.op b)) =
    T.obj.map i.op (t.hom.app (op ((sliceChartFunctor hY Z).obj W)) (B.obj.map k.op b)) at hn
  rwa [ht', hr, hr] at hn

end HodgeAtoms.Stack
