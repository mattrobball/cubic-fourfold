module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import StacksFrontier.AlgebraicGeometry.Stacks.ProperAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.StructureMorphism
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_presentation
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import StacksFrontier.AlgebraicGeometry.Stacks.UniversallyClosedSmoothLocal
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothTwoFibreProductComparison
import StacksFrontier.AlgebraicGeometry.Stacks.SchemePullbackTwoFibreProduct
import StacksFrontier.AlgebraicGeometry.Stacks.ObjectMorphismFactor
import StacksFrontier.AlgebraicGeometry.Stacks.PointsTopologyRepresentable
import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
import StacksFrontier.CategoryTheory.TwoFibreProduct.Pasting
import StacksFrontier.CategoryTheory.TwoFibreProduct.CospanReindex
import StacksFrontier.AlgebraicGeometry.Stacks.NoetherianValuativeCriterionUniversallyClosed
import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import StacksFrontier.AlgebraicGeometry.Stacks.ClosureImageValuativePoint
import StacksFrontier.AlgebraicGeometry.Stacks.ValuativeExistenceUniversallyClosed
import StacksFrontier.AlgebraicGeometry.Stacks.InnerSquareOfOuterTwoFibreProduct
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothAlgebraicStackBaseChange
import StacksFrontier.AlgebraicGeometry.Stacks.SurjectiveBaseChange

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.scheme_stack_points_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.scheme_stack_two_cells
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.two_fibre_product_lift_iso_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.small_field_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_homeomorph_of_factors
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_atlasB_smooth_surjective
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import StacksFrontier.CategoryTheory.TwoYoneda.Basic
import StacksFrontier.CategoryTheory.TwoYoneda.RepresentedPoint

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Any two 1-morphisms from a scheme stack to the scheme stack of `S` itself are equal:
the target is terminal among algebraic stacks over `S`, since morphisms of the site into
`Over.mk (𝟙 (B.obj hS))` are unique and 1-morphisms out of a scheme stack are determined
by their values on objects and morphisms of the slice, both read off the left component. -/
private theorem eq_to_terminal (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {V : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (f g : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS V ⟶
      Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS (Over.mk (𝟙 (B.obj hS)))) :
    f = g := by
  apply Bicategory.InducedBicategory.hom_ext
  apply Bicategory.InducedBicategory.hom_ext
  apply Stacks.CategoryTheory.BasedCategory.BasedFunctor.ext'
  have hobj : ∀ A, f.hom.hom.toFunctor.obj A = g.hom.hom.toFunctor.obj A := by
    intro A
    cases hF : f.hom.hom.toFunctor.obj A
    cases hG : g.hom.hom.toFunctor.obj A
    have hleft : (f.hom.hom.toFunctor.obj A).left = (g.hom.hom.toFunctor.obj A).left := by
      have hf : (f.hom.hom.toFunctor.obj A).left = A.left := by
        have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.obj ⥤
          Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj A) f.hom.hom.w
        simp only [Functor.comp_obj] at h
        exact h
      have hg : (g.hom.hom.toFunctor.obj A).left = A.left := by
        have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.obj ⥤
          Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj A) g.hom.hom.w
        simp only [Functor.comp_obj] at h
        exact h
      exact hf.trans hg.symm
    congr 1
    · rw [hF, hG] at hleft
      exact hleft
    · exact Subsingleton.elim _ _
    · rename_i l₁ r₁ h₁ l₂ r₂ h₂
      rw [hF, hG] at hleft
      have hl : l₁ = l₂ := hleft
      cases hl
      have hr : r₁ = r₂ := Subsingleton.elim _ _
      cases hr
      apply heq_of_eq
      exact Limits.IsTerminal.hom_ext Over.mkIdTerminal _ _
  refine CategoryTheory.Functor.ext hobj ?_
  intro A A' α
  apply Over.OverMorphism.ext
  have hFA : (f.hom.hom.toFunctor.obj A).left = A.left := by
    have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.obj ⥤
      Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj A) f.hom.hom.w
    simp only [Functor.comp_obj] at h
    exact h
  have hFA' : (f.hom.hom.toFunctor.obj A').left = A'.left := by
    have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.obj ⥤
      Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj A') f.hom.hom.w
    simp only [Functor.comp_obj] at h
    exact h
  have hGA : (g.hom.hom.toFunctor.obj A).left = A.left := by
    have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.obj ⥤
      Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj A) g.hom.hom.w
    simp only [Functor.comp_obj] at h
    exact h
  have hGA' : (g.hom.hom.toFunctor.obj A').left = A'.left := by
    have h := congrArg (fun F : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V).val.obj ⥤
      Stacks.AlgebraicGeometry.BigFppfOver B S hS => F.obj A') g.hom.hom.w
    simp only [Functor.comp_obj] at h
    exact h
  have hf : CommaMorphism.left (f.hom.hom.toFunctor.map α) =
      eqToHom hFA ≫ α.left ≫ eqToHom hFA'.symm := by
    have h := CategoryTheory.Functor.congr_hom f.hom.hom.w α
    simp only [Functor.comp_map] at h
    exact h
  have hg : CommaMorphism.left (g.hom.hom.toFunctor.map α) =
      eqToHom hGA ≫ α.left ≫ eqToHom hGA'.symm := by
    have h := CategoryTheory.Functor.congr_hom g.hom.hom.w α
    simp only [Functor.comp_map] at h
    exact h
  show CommaMorphism.left (f.hom.hom.toFunctor.map α) =
    CommaMorphism.left (eqToHom (hobj A) ≫ g.hom.hom.toFunctor.map α ≫ eqToHom (hobj A').symm)
  calc CommaMorphism.left (f.hom.hom.toFunctor.map α)
      = eqToHom hFA ≫ α.left ≫ eqToHom hFA'.symm := hf
    _ = CommaMorphism.left (eqToHom (hobj A)) ≫ CommaMorphism.left (g.hom.hom.toFunctor.map α) ≫
          CommaMorphism.left (eqToHom (hobj A').symm) := by
        have e1 : CommaMorphism.left (eqToHom (hobj A)) =
            eqToHom (congrArg Over.left (hobj A)) :=
          Comma.eqToHom_left _ _ _ _ (hobj A)
        have e1' : CommaMorphism.left (eqToHom (hobj A').symm) =
            eqToHom (congrArg Over.left (hobj A').symm) :=
          Comma.eqToHom_left _ _ _ _ (hobj A').symm
        rw [e1, e1', hg]
        simp [eqToHom_trans, Category.assoc]
    _ = CommaMorphism.left (eqToHom (hobj A) ≫ g.hom.hom.toFunctor.map α ≫
          eqToHom (hobj A').symm) := by
        have e2 : CommaMorphism.left
              (eqToHom (hobj A) ≫ g.hom.hom.toFunctor.map α ≫ eqToHom (hobj A').symm) =
            CommaMorphism.left (eqToHom (hobj A) ≫ g.hom.hom.toFunctor.map α) ≫
              CommaMorphism.left (eqToHom (hobj A').symm) :=
          Comma.comp_left
        have e3 : CommaMorphism.left (eqToHom (hobj A) ≫ g.hom.hom.toFunctor.map α) =
            CommaMorphism.left (eqToHom (hobj A)) ≫
              CommaMorphism.left (g.hom.hom.toFunctor.map α) :=
          Comma.comp_left
        rw [e2, e3, Category.assoc]

/-- Composition of scheme-stack 1-morphisms is the scheme-stack 1-morphism of the composite. -/
private theorem schemeStackMap_comp_eq (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U V W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (φ : U ⟶ V) (ψ : V ⟶ W) :
    Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS φ ≫
        Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS ψ =
      Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (φ ≫ ψ) := by
  apply Bicategory.InducedBicategory.hom_ext
  apply Bicategory.InducedBicategory.hom_ext
  apply Stacks.CategoryTheory.BasedCategory.BasedFunctor.ext'
  exact (Over.mapComp_eq φ ψ).symm

/-- The point space of the scheme stack of `T` (TauCeti `Points` of its functor of points)
is homeomorphic to `T` itself, via `schemePoint`. -/
private theorem schemePoint_homeomorph (T : Scheme.{u}) :
    ∃ e : ↥T ≃ₜ Points (yoneda.obj T), ∀ s, e s = schemePoint T s := by
  have hfield : ∀ {L : Scheme.{u}}, IsSpecOfField L → Subsingleton L ∧ Nonempty L := by
    intro L hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let _ := hK.toField
    let e : L ≅ Spec (CommRingCat.of K) := eK
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  let morOf : ∀ (a : FieldPoint (yoneda.obj T)), a.S ⟶ T := fun a => a.x
  let invFun : Points (yoneda.obj T) → ↥T :=
    Points.lift (fun a => letI := (hfield a.isSpecOfField).2; morOf a (Classical.arbitrary _)) (by
      rintro a b ⟨L, hL, i, j, hij⟩
      obtain ⟨hsub, hne⟩ := hfield hL
      obtain ⟨hsuba, _⟩ := hfield a.isSpecOfField
      obtain ⟨hsubb, _⟩ := hfield b.isSpecOfField
      letI := hne
      letI := hsuba
      letI := hsubb
      have hmor : i ≫ morOf a = j ≫ morOf b :=
        congrArg (fun z : (yoneda.obj T).obj (Opposite.op L) => (z : L ⟶ T)) hij
      calc morOf a (Classical.arbitrary a.S)
          = (i ≫ morOf a) (Classical.arbitrary L) := by
            have h1 : (Classical.arbitrary a.S) = i (Classical.arbitrary L) :=
              Subsingleton.elim _ _
            rw [h1]
            rfl
        _ = (j ≫ morOf b) (Classical.arbitrary L) := by rw [hmor]
        _ = morOf b (Classical.arbitrary b.S) := by
            have h2 : (Classical.arbitrary b.S) = j (Classical.arbitrary L) :=
              Subsingleton.elim _ _
            rw [h2]
            rfl)
  have hleft : Function.LeftInverse invFun (schemePoint T) := by
    intro s
    rw [schemePoint_eq]
    show Points.lift _ _ (Points.mk _) = s
    rw [Points.lift_mk]
    exact Scheme.fromSpecResidueField_apply _ _
  have hright : Function.RightInverse invFun (schemePoint T) := by
    intro x
    induction x using Points.ind with
    | mk a =>
      obtain ⟨K, hK, ⟨eK⟩⟩ := a.isSpecOfField
      let _ := hK.toField
      let e : a.S ≅ Spec (CommRingCat.of K) := eK
      let f : Spec (CommRingCat.of K) ⟶ T := e.inv ≫ morOf a
      obtain ⟨hsuba, hnea⟩ := hfield a.isSpecOfField
      letI := hnea
      letI := hsuba
      have h1 : invFun (Points.mk a) = morOf a (Classical.arbitrary _) := by
        show Points.lift _ _ (Points.mk a) = _
        simp only [Points.lift_mk]
      rw [h1]
      set u : ↥T := morOf a (Classical.arbitrary _) with hu
      have hu2 : u = f (IsLocalRing.closedPoint K) := by
        have h1 : (Classical.arbitrary a.S) = e.inv (IsLocalRing.closedPoint K) :=
          Subsingleton.elim _ _
        show morOf a _ = (e.inv ≫ morOf a) _
        rw [h1]
        rfl
      rw [hu2]
      apply Points.sound
      refine ⟨a.S, a.isSpecOfField, e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f)),
        𝟙 a.S, ?_⟩
      have hmor : (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
            T.fromSpecResidueField (f (IsLocalRing.closedPoint K)) = morOf a := by
        calc (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
              T.fromSpecResidueField (f (IsLocalRing.closedPoint K))
            = e.hom ≫ (Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f)) ≫
                T.fromSpecResidueField (f (IsLocalRing.closedPoint K))) := Category.assoc _ _ _
          _ = e.hom ≫ f := by
              rw [AlgebraicGeometry.Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
          _ = morOf a := by
              show e.hom ≫ e.inv ≫ morOf a = _
              rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
      show (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
          T.fromSpecResidueField (f (IsLocalRing.closedPoint K)) = 𝟙 a.S ≫ morOf a
      rw [Category.id_comp]
      exact hmor
  have hform : ∀ (W : Scheme.{u}) (u : yoneda.obj W ⟶ yoneda.obj T) (y : W),
      Points.map u (schemePoint W y) = schemePoint T ((yoneda.preimage u) y) := by
    intro W u y
    have hu : u.app (Opposite.op (Spec (W.residueField y))) (W.fromSpecResidueField y) =
        W.fromSpecResidueField y ≫ yoneda.preimage u := by
      have h1 : (yoneda.map (yoneda.preimage u)).app
            (Opposite.op (Spec (W.residueField y))) (W.fromSpecResidueField y) =
          W.fromSpecResidueField y ≫ yoneda.preimage u := rfl
      rwa [yoneda.map_preimage] at h1
    show Points.map u (Points.mk ⟨Spec (W.residueField y),
        ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, W.fromSpecResidueField y⟩) = _
    rw [Points.map_mk, hu]
    apply Eq.symm
    apply Points.sound
    refine ⟨Spec (W.residueField y), ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map ((yoneda.preimage u).residueFieldMap y), 𝟙 _, ?_⟩
    show Spec.map ((yoneda.preimage u).residueFieldMap y) ≫
        T.fromSpecResidueField ((yoneda.preimage u) y) =
      𝟙 _ ≫ W.fromSpecResidueField y ≫ yoneda.preimage u
    rw [Category.id_comp]
    exact AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (yoneda.preimage u) y
  have htop : (inferInstance : TopologicalSpace (Points (yoneda.obj T))) =
      TopologicalSpace.coinduced (schemePoint T) inferInstance := by
    show (⨆ (W : Scheme.{u}) (u : yoneda.obj W ⟶ yoneda.obj T),
        TopologicalSpace.coinduced (fun y : W => Points.map u (schemePoint W y))
          inferInstance) = _
    apply le_antisymm
    · apply iSup_le
      intro W
      apply iSup_le
      intro u
      have hfun : (fun y : W => Points.map u (schemePoint W y)) =
          schemePoint T ∘ (yoneda.preimage u) := funext fun y => hform W u y
      rw [hfun]
      exact (coinduced_compose).symm.le.trans
          (coinduced_mono
            (continuous_iff_coinduced_le.mp (yoneda.preimage u).continuous))
    · calc TopologicalSpace.coinduced (schemePoint T) inferInstance
          = TopologicalSpace.coinduced (fun y : T => Points.map (𝟙 _) (schemePoint T y))
              inferInstance := by
            congr 1
            exact (funext fun y => pointsMap_id _ _).symm
        _ ≤ ⨆ u : yoneda.obj T ⟶ yoneda.obj T,
              TopologicalSpace.coinduced (fun y : T => Points.map u (schemePoint T y))
                inferInstance :=
            le_iSup (fun u : yoneda.obj T ⟶ yoneda.obj T =>
              TopologicalSpace.coinduced (fun y : T => Points.map u (schemePoint T y))
                inferInstance) (𝟙 (yoneda.obj T))
        _ ≤ _ := le_iSup (fun W : Scheme.{u} => ⨆ u : yoneda.obj W ⟶ yoneda.obj T,
              TopologicalSpace.coinduced (fun y : W => Points.map u (schemePoint W y))
                inferInstance) T
  have hbij : Function.Bijective (schemePoint T) :=
    ⟨hleft.injective, hright.surjective⟩
  refine ⟨(Equiv.ofBijective (schemePoint T) hbij).toHomeomorphOfContinuousOpen
    (by
      have hc : @Continuous _ _ _ (TopologicalSpace.coinduced (schemePoint T) inferInstance)
          (schemePoint T) := continuous_coinduced_rng
      rwa [← htop] at hc) (by
      intro V hV
      have ho : @IsOpen _ (TopologicalSpace.coinduced (schemePoint T) inferInstance)
          (schemePoint T '' V) := by
        show IsOpen (schemePoint T ⁻¹' (schemePoint T '' V))
        rwa [hleft.injective.preimage_image]
      rwa [← htop] at ho), fun s => rfl⟩

/-- The StacksFrontier point space of the scheme stack of a site object `V` is
homeomorphic to the underlying scheme of `V`, via `Stack.schemePoint`. -/
private theorem schemePointB_homeomorph (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) :
    ∃ e : @Homeomorph (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS V)) ↥V.left.obj
        (Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS V).val) inferInstance,
      ∀ p, e p = Stacks.AlgebraicGeometry.Stack.schemePoint B S hS V p :=
  ⟨Stacks.AlgebraicGeometry.Stack.pointsHomeomorphScheme B S hS V,
    fun p => Stacks.AlgebraicGeometry.Stack.pointsHomeomorphScheme_eq_schemePoint B S hS V p⟩

/-- **Base change of an atlas to a scheme over the base.** For a stack `𝒳` over `S`, a smooth
atlas `A` of `𝒳` and a scheme `T` with `q : T ⟶ S`, the lift
`h_{A.U ×_S T} ⟶ 𝒳 ×_S h_T` of the two projections (with any filling 2-cell `θ`) is
representable by algebraic spaces with every property `P` that `A.map` has: it is, up to an
equivalence on every fibre, the first projection of `(𝒳 ×_S h_T) ×_𝒳 h_{A.U}`. -/
private theorem atlasPullbackLift_isRepresentableWith {S T : Scheme.{u}} (𝒳 : StackOver S)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (q : T ⟶ S)
    (θ : (((HodgeAtoms.schemeStackMap (Limits.pullback.fst (𝒳.atlasStr A) q) :
          (schemeStack (Limits.pullback (𝒳.atlasStr A) q)).toSchPseudofunctor ⟶
            (schemeStack A.U).toSchPseudofunctor) ≫ A.map :
          (schemeStack (Limits.pullback (𝒳.atlasStr A) q)).toSchPseudofunctor ⟶
            𝒳.X.toSchPseudofunctor) ≫ 𝒳.toBase ≅
        (HodgeAtoms.schemeStackMap (Limits.pullback.snd (𝒳.atlasStr A) q) :
          (schemeStack (Limits.pullback (𝒳.atlasStr A) q)).toSchPseudofunctor ⟶
            (schemeStack T).toSchPseudofunctor) ≫
          (HodgeAtoms.schemeStackMap q : (schemeStack T).toSchPseudofunctor ⟶
            (schemeStack S).toSchPseudofunctor)))
    {P : BaseHomProperty.{u}} (hP : IsRepresentableWith P A.map) :
    IsRepresentableWith P (twoFibreProductLift.{u, u + 1} 𝒳.toBase
      (HodgeAtoms.schemeStackMap q)
      ((HodgeAtoms.schemeStackMap (Limits.pullback.fst (𝒳.atlasStr A) q) :
          (schemeStack (Limits.pullback (𝒳.atlasStr A) q)).toSchPseudofunctor ⟶
            (schemeStack A.U).toSchPseudofunctor) ≫ A.map)
      (HodgeAtoms.schemeStackMap (Limits.pullback.snd (𝒳.atlasStr A) q)) θ) := by
  let W : Scheme.{u} := Limits.pullback (𝒳.atlasStr A) q
  let π₁ : StackInGroupoids.Hom (twoFibreProductStack 𝒳.toBase (HodgeAtoms.schemeStackMap q)) 𝒳.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} 𝒳.toBase (HodgeAtoms.schemeStackMap q)
  let L := twoFibreProductLift.{u, u + 1} 𝒳.toBase (HodgeAtoms.schemeStackMap q)
    ((HodgeAtoms.schemeStackMap (Limits.pullback.fst (𝒳.atlasStr A) q) :
        (schemeStack W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor) ≫ A.map)
    (HodgeAtoms.schemeStackMap (Limits.pullback.snd (𝒳.atlasStr A) q)) θ
  let pr1 : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap (Limits.pullback.fst (𝒳.atlasStr A) q)
  let θ' : L ≫ π₁ ≅ pr1 ≫ A.map :=
    twoFibreProductLift_fstIso 𝒳.toBase (HodgeAtoms.schemeStackMap q) _ _ θ
  let e : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack π₁ A.map) :=
    twoFibreProductLift.{u, u + 1} π₁ A.map L pr1 θ'
  have hFst := twoFibreProductFst_isRepresentableWith
    (X' := twoFibreProductStack 𝒳.toBase (HodgeAtoms.schemeStackMap q)) (S' := 𝒳.X)
    (F' := schemeStack A.U) π₁ A.map hP
  -- objects of a scheme stack joined by an arrow are equal; arrows there are unique
  have hobj : ∀ {Z T' : Scheme.{u}} {M N : (schemeStack Z).toSchPseudofunctor.obj ⟨Opposite.op T'⟩},
      (M ⟶ N) → M = N := by
    intro Z T' M N φ
    rcases M with ⟨⟨m⟩⟩
    rcases N with ⟨⟨n⟩⟩
    have h : m = n := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom φ
    subst h
    rfl
  have hsubS : ∀ {Z T' : Scheme.{u}} {M N : (schemeStack Z).toSchPseudofunctor.obj ⟨Opposite.op T'⟩}
      (φ ψ : M ⟶ N), φ = ψ := by
    intro Z T' M N φ ψ
    exact Subsingleton.elim (α := M.down ⟶ N.down) φ ψ
  have hstr_iso : ∀ {T' : Scheme.{u}} {a b : 𝒳.X.toSchPseudofunctor.obj (.mk (Opposite.op T'))}
      (φ : a ⟶ b), 𝒳.str a = 𝒳.str b := by
    intro T' a b φ
    show pt (yoneda.obj S) ((𝒳.toBase.app (.mk (Opposite.op T'))).toFunctor.obj a) =
      pt (yoneda.obj S) ((𝒳.toBase.app (.mk (Opposite.op T'))).toFunctor.obj b)
    exact hom_eq (yoneda.obj S) (((𝒳.toBase.app (.mk (Opposite.op T'))).toFunctor.map φ))
  have hcomp : (A.map ≫ 𝒳.toBase :
        (schemeStack A.U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) =
      Pseudofunctor.ofPresheafMap (yoneda.map (𝒳.atlasStr A)) := by
    apply strongTrans_eq_of_pt
    intro T' y
    show 𝒳.str ((A.map.app (.mk (Opposite.op T'))).toFunctor.obj y) =
      (ULift.down y).as ≫ 𝒳.atlasStr A
    have e := (Cat.Hom.toNatIso
      (A.map.naturality ((ULift.down y).as).op.toLoc)).hom.app
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
    have h1 : 𝒳.str ((A.map.app (.mk (Opposite.op T'))).toFunctor.obj y) =
        𝒳.str ((𝒳.X.toSchPseudofunctor.map ((ULift.down y).as).op.toLoc).toFunctor.obj
          ((A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) :=
      hstr_iso e
    rw [h1, str_pullback]
  have hstrA : ∀ {T' : Scheme.{u}} (a : (schemeStack A.U).toSchPseudofunctor.obj (.mk (Opposite.op T'))),
      𝒳.str ((A.map.app (.mk (Opposite.op T'))).toFunctor.obj a) = (ULift.down a).as ≫ 𝒳.atlasStr A := by
    intro T' a
    show pt (yoneda.obj S) (((A.map ≫ 𝒳.toBase :
        (schemeStack A.U).toSchPseudofunctor ⟶
          (schemeStack S).toSchPseudofunctor).app (.mk (Opposite.op T'))).toFunctor.obj a) = _
    rw [hcomp]
    rfl
  have he : StackInGroupoids.Hom.IsFiberwiseEquiv e := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr fun T' => ?_
    let F := (e.app ⟨Opposite.op T'⟩).toFunctor
    have hsubF : ∀ (a b : (schemeStack W).toSchPseudofunctor.obj ⟨Opposite.op T'⟩)
        (m m' : F.obj a ⟶ F.obj b), m = m' := by
      intro a b m m'
      have hs : m.snd = m'.snd := hsubS _ _
      have hfs : m.fst.snd = m'.fst.snd := hsubS _ _
      have hff : m.fst.fst = m'.fst.fst := by
        have w := m.w
        have w' := m'.w
        rw [hs] at w
        exact ((F.obj b).iso.cancel_iso_hom_right _ _).1 (w.trans w'.symm)
      exact Limits.CategoricalPullback.hom_ext (Limits.CategoricalPullback.hom_ext hff hfs) hs
    have hfaith : F.Faithful := ⟨fun {a b} m m' _ => hsubS m m'⟩
    have hfull : F.Full := ⟨fun {a b} m => by
      have h1 : (ULift.down a).as ≫ Limits.pullback.fst (𝒳.atlasStr A) q =
          (ULift.down b).as ≫ Limits.pullback.fst (𝒳.atlasStr A) q :=
        congrArg (fun z => (ULift.down z).as) (hobj m.snd)
      have h2 : (ULift.down a).as ≫ Limits.pullback.snd (𝒳.atlasStr A) q =
          (ULift.down b).as ≫ Limits.pullback.snd (𝒳.atlasStr A) q :=
        congrArg (fun z => (ULift.down z).as) (hobj m.fst.snd)
      have hab : a = b := by
        rcases a with ⟨⟨a⟩⟩
        rcases b with ⟨⟨b⟩⟩
        have h : a = b := Limits.pullback.hom_ext h1 h2
        subst h
        rfl
      subst hab
      exact ⟨𝟙 a, hsubF _ _ _ _⟩⟩
    have hess : F.EssSurj := ⟨fun z => by
      obtain ⟨y, a, j⟩ := z
      obtain ⟨x, t, i⟩ := y
      have hi : 𝒳.str x = (ULift.down t).as ≫ q := hom_eq (yoneda.obj S) i.hom
      have hj : 𝒳.str x = (ULift.down a).as ≫ 𝒳.atlasStr A :=
        (hstr_iso j.hom).trans (hstrA a)
      let w : T' ⟶ W := Limits.pullback.lift (ULift.down a).as (ULift.down t).as (hj.symm.trans hi)
      have hwa : (show (schemeStack A.U).toSchPseudofunctor.obj ⟨Opposite.op T'⟩ from
          ⟨⟨w ≫ Limits.pullback.fst (𝒳.atlasStr A) q⟩⟩) = a := by
        rcases a with ⟨⟨a⟩⟩
        exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (T' ⟶ A.U))))
          (Limits.pullback.lift_fst _ _ _)
      have hwt : (show (schemeStack T).toSchPseudofunctor.obj ⟨Opposite.op T'⟩ from
          ⟨⟨w ≫ Limits.pullback.snd (𝒳.atlasStr A) q⟩⟩) = t := by
        rcases t with ⟨⟨t⟩⟩
        exact congrArg (fun g => (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (T' ⟶ T))))
          (Limits.pullback.lift_snd _ _ _)
      let x₀ : (schemeStack W).toSchPseudofunctor.obj ⟨Opposite.op T'⟩ := ⟨⟨w⟩⟩
      let e₁ := (F.obj x₀).iso ≪≫ (A.map.app ⟨Opposite.op T'⟩).toFunctor.mapIso (eqToIso hwa) ≪≫ j.symm
      refine ⟨x₀, ⟨Limits.CategoricalPullback.mkIso
        (Limits.CategoricalPullback.mkIso e₁ (eqToIso hwt) (hsubS _ _)) (eqToIso hwa) ?_⟩⟩
      show e₁.hom ≫ j.hom = _
      simp only [e₁, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]⟩
    exact { faithful := hfaith, full := hfull, essSurj := hess }
  exact isRepresentableWith_of_iso
    (twoFibreProductLift_fstIso π₁ A.map L pr1 θ')
    (IsRepresentableWith.precomp_fiberwiseEquiv e he _ hFst)

/-- For a scheme `U` of the big fppf site of `S` and any 1-morphism `g` from its algebraic stack
to that of `S`, the points (StacksFrontier) of the 2-fibre product of `g` with the structure
morphism of `toAlgebraicStack B S hS 𝒳` are homeomorphic to the base-change points
(dmFiniteTypeProperStacks) of `𝒳` along `U ⟶ S`, the points of the algebraic stack of `U` are
homeomorphic to the points of `U`, and the two homeomorphisms intertwine the projections. -/
@[blueprint "def.stack_layer.stacks_bridge.base_change_points_homeomorph"]
theorem exists_homeomorph_baseChangePoints
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (g : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U ⟶
      Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS (Over.mk (𝟙 (B.obj hS)))) :
    letI := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
      (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
          (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA))).pt.val
    letI := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U).val
    letI := dmFiniteTypeProperStacks.baseChangePointsTopology 𝒳 (Over.mk U.hom.hom)
    ∃ (φ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS
          (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g
            (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
              (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA))).pt ≃ₜ
          dmFiniteTypeProperStacks.baseChangePoints 𝒳 (Over.mk U.hom.hom))
      (ψ : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U) ≃ₜ
          Points (yoneda.obj U.left.obj)),
      ∀ p, ψ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
          (Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g
            (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
              (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA))).fst p) =
        dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 (Over.mk U.hom.hom) (φ p) := by
  have hAex := hA
  obtain ⟨A, R, π, hAU, hπU⟩ := hAex
  obtain ⟨atlasB, hatlasBsm, hatlasBsurj, hatlasBiso⟩ :
      ∃ f₀ : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS
          (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) ⟶
          toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA,
        Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B S hS f₀ ∧
          Stacks.AlgebraicGeometry.Stack.IsSurjective B S hS f₀ ∧
          ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
              (s₁ s₂ : T ⟶ Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)),
            Nonempty (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS s₁ ≫ f₀ ≅
                Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS s₂ ≫ f₀) ↔
              Nonempty ((A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ A.U)) from
                    ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s₁⟩⟩) ≅
                (A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ A.U)) from
                    ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s₂⟩⟩)) := by
    rw [toAlgebraicStack_eq.{u, w} B S hS 𝒳 h𝒳 hA]
    obtain ⟨f₀, hsm, hsurj, hiso, -⟩ :=
      exists_atlasB_smooth_surjective.{u, w} B S hS 𝒳 h𝒳 hA A hAU
    exact ⟨f₀, hsm, hsurj, hiso⟩
  have hg : g = Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (Over.mkIdTerminal.from U) :=
    eq_to_terminal B S hS g _
  subst hg
  -- the atlas pulled back to `U`: the scheme `W = A.U ×_S U`, in `B`
  let W : Scheme.{u} := Limits.pullback (𝒳.atlasStr A) U.hom.hom
  have hW : B.Contains W :=
    Stacks.AlgebraicGeometry.Scheme.size_pullback_lt (𝒳.atlasStr A) U.hom.hom hAU U.left.property
  let WB : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
    Stacks.AlgebraicGeometry.siteObject B S hS hW (Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom ≫ 𝒳.atlasStr A)
  let projA : WB ⟶ Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A) :=
    Over.homMk (ObjectProperty.homMk (Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom))
      (ObjectProperty.hom_ext _ rfl)
  let projT : WB ⟶ U :=
    Over.homMk (ObjectProperty.homMk (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom))
      (ObjectProperty.hom_ext _ (Limits.pullback.condition (f := 𝒳.atlasStr A) (g := U.hom.hom)).symm)
  -- the atlas 1-morphism `aB : schemeStack WB ⟶ P.pt` from the terminal cone
  let P := Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS
    (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (Over.mkIdTerminal.from U))
    (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
      (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA))
  have hP : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct P :=
    Stacks.AlgebraicGeometry.Stack.isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks B S hS _ _
  -- `WB` is the fibre product of `U` and the atlas over `S`, in the site
  have e1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projT =
      Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom := rfl
  have e2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projA =
      Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom := rfl
  have eT : ∀ V : Stacks.AlgebraicGeometry.BigFppfOver B S hS,
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (Over.mkIdTerminal.from V) = V.hom.hom := by
    intro V
    have h : (Over.mkIdTerminal.from V).left ≫ 𝟙 _ = V.hom := Over.w _
    rw [Category.comp_id] at h
    exact congrArg (fun f => f.hom) h
  have e3 := eT U
  have e4 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map
      (Over.mkIdTerminal.from (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))) = 𝒳.atlasStr A :=
    (eT _).trans rfl
  have hpb : IsPullback projT projA (Over.mkIdTerminal.from U)
      (Over.mkIdTerminal.from (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))) :=
    IsPullback.of_map_of_faithful (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS) (by
      rw [e1, e2, e3, e4]
      exact (IsPullback.of_hasPullback (𝒳.atlasStr A) U.hom.hom).flip)
  have hθ : atlasB ≫ Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS
        (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA) =
      Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS
        (Over.mkIdTerminal.from (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))) :=
    eq_to_terminal B S hS _ _
  -- the atlas 1-morphism `aB : schemeStack WB ⟶ P.pt`: the base change of `atlasB` along
  -- `P.snd`, recognised on the outer fibre product `WB` (Stacks 02XD backwards)
  let Q := Stacks.AlgebraicGeometry.Stack.innerSquareOfOuter B S hS P hP (eqToIso hθ)
    (Stacks.AlgebraicGeometry.Stack.schemeStackSquare.{u, w} B S hS hpb.w)
  have hQ : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct Q :=
    Stacks.AlgebraicGeometry.Stack.isTwoFibreProduct_innerSquareOfOuter B S hS P hP (eqToIso hθ) _
      (Stacks.AlgebraicGeometry.Stack.isTwoFibreProduct_schemeStackSquare.{u, w} B S hS hpb)
  let aB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS WB ⟶ P.pt := Q.fst
  have haBfst : aB ≫ P.fst ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projT :=
    (Stacks.AlgebraicGeometry.Stack.innerSquareOfOuter_fst_comp_iso B S hS P hP (eqToIso hθ)
      (Stacks.AlgebraicGeometry.Stack.schemeStackSquare.{u, w} B S hS hpb.w)).symm
  have haBsm : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B S hS aB :=
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isSmooth_baseChange B S hS atlasB P.snd Q hQ
      hatlasBsm
  have haBsurj : Function.Surjective
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB) := by
    intro z
    obtain ⟨x, hx⟩ := hatlasBsurj
      (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS P.snd z)
    obtain ⟨p, hp, -⟩ := Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.exists_point_of_isTwoFibreProduct
      B S hS Q hQ z x hx.symm
    exact ⟨p, hp⟩
  letI := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
    (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS WB).val
  letI := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS P.pt.val
  letI := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
    (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U).val
  letI := dmFiniteTypeProperStacks.baseChangePointsTopology 𝒳 (Over.mk U.hom.hom)
  -- the TauCeti atlas pulled back to `U`
  let fDM : (schemeStack W).toSchPseudofunctor ⟶ 𝒳.X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap (Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom) :
        (schemeStack W).toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor) ≫ A.map
  let pDM : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map
        (Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom ≫ 𝒳.atlasStr A)))) 𝒳 :=
    StackOver.Hom.mk' fDM (by
        intro T x
        let morx : T ⟶ W := (ULift.down x).as
        have hstr_iso : ∀ {T' : Scheme.{u}} {a b : 𝒳.X.toSchPseudofunctor.obj (.mk (Opposite.op T'))}
            (e : a ⟶ b), 𝒳.str a = 𝒳.str b := by
          intro T' a b e
          show pt (yoneda.obj S) ((𝒳.toBase.app (.mk (Opposite.op T'))).toFunctor.obj a) =
            pt (yoneda.obj S) ((𝒳.toBase.app (.mk (Opposite.op T'))).toFunctor.obj b)
          exact hom_eq (yoneda.obj S)
            (((𝒳.toBase.app (.mk (Opposite.op T'))).toFunctor.map e))
        have hcomp : (A.map ≫ 𝒳.toBase :
              (schemeStack A.U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) =
            Pseudofunctor.ofPresheafMap (yoneda.map (𝒳.atlasStr A)) := by
          apply strongTrans_eq_of_pt
          intro T' y
          show 𝒳.str ((A.map.app (.mk (Opposite.op T'))).toFunctor.obj y) =
            (ULift.down y).as ≫ 𝒳.atlasStr A
          have e := (Cat.Hom.toNatIso
            (A.map.naturality ((ULift.down y).as).op.toLoc)).hom.app
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
          have h1 : 𝒳.str ((A.map.app (.mk (Opposite.op T'))).toFunctor.obj y) =
              𝒳.str ((𝒳.X.toSchPseudofunctor.map ((ULift.down y).as).op.toLoc).toFunctor.obj
                ((A.map.app (.mk (Opposite.op A.U))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) :=
            hstr_iso e
          rw [h1, str_pullback]
        show 𝒳.str ((A.map.app (.mk (Opposite.op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from
              ⟨⟨morx ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom⟩⟩)) =
          morx ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom ≫ 𝒳.atlasStr A
        have hz : 𝒳.str ((A.map.app (.mk (Opposite.op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from
                ⟨⟨morx ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom⟩⟩)) =
            (morx ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom) ≫
              𝒳.atlasStr A := by
          show pt (yoneda.obj S) (((A.map ≫ 𝒳.toBase :
              (schemeStack A.U).toSchPseudofunctor ⟶
                (schemeStack S).toSchPseudofunctor).app (.mk (Opposite.op T))).toFunctor.obj _) = _
          rw [hcomp]
          rfl
        rw [hz]
        exact Category.assoc _ _ _)
  let ΦDM : ↥W → dmFiniteTypeProperStacks.baseChangePoints 𝒳 (Over.mk U.hom.hom) :=
    fun s => dmFiniteTypeProperStacks.baseChangePointOfScheme 𝒳 (Over.mk U.hom.hom)
      (Over.mk (Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom ≫ 𝒳.atlasStr A)) pDM
      (Over.homMk (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom)
        Limits.pullback.condition.symm) s
  let θDM : fDM ≫ 𝒳.toBase ≅
      (HodgeAtoms.schemeStackMap (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom) :
          (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U.left.obj).toSchPseudofunctor) ≫
        HodgeAtoms.schemeStackMap U.hom.hom :=
    eqToIso (strongTrans_eq_of_pt fun T' x => by
      let morx' : T' ⟶ W := (ULift.down x).as
      show 𝒳.str (fDM.app (.mk (Opposite.op T')) |>.toFunctor.obj x) =
        morx' ≫ Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom ≫ U.hom.hom
      calc 𝒳.str (fDM.app (.mk (Opposite.op T')) |>.toFunctor.obj x)
          = 𝒳.str ((pDM.left).app (.mk (Opposite.op T')) |>.toFunctor.obj x) := rfl
        _ = morx' ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom ≫
              𝒳.atlasStr A := pDM.str_app T' x
        _ = morx' ≫ Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom ≫
              U.hom.hom :=
            congrArg (morx' ≫ ·) Limits.pullback.condition)
  -- the TauCeti atlas of the base change `𝒳 ×_S U`: the lift from `W`
  let A' : SmoothAtlas
      (twoFibreProductStack 𝒳.toBase (HodgeAtoms.schemeStackMap U.hom.hom)).toSchPseudofunctor :=
    { U := W
      map := twoFibreProductLift.{u, u + 1} 𝒳.toBase (HodgeAtoms.schemeStackMap U.hom.hom) fDM
        (HodgeAtoms.schemeStackMap (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom)) θDM
      isSmooth := atlasPullbackLift_isRepresentableWith 𝒳 A U.hom.hom θDM A.isSmooth
      isSurjective := atlasPullbackLift_isRepresentableWith 𝒳 A U.hom.hom θDM A.isSurjective }
  have hΦDM : Continuous ΦDM ∧ IsOpenMap ΦDM ∧ Function.Surjective ΦDM :=
    ⟨smoothAtlas_pointOfScheme_continuous _ A', smoothAtlas_pointOfScheme_isOpenMap _ A',
      smoothAtlas_pointOfScheme_surjective _ A'⟩
  obtain ⟨ψB_W, hψB_W⟩ := schemePointB_homeomorph.{u, w} B S hS WB
  obtain ⟨ψB_U, hψB_U⟩ := schemePointB_homeomorph.{u, w} B S hS U
  obtain ⟨eT, heT⟩ := schemePoint_homeomorph.{u} U.left.obj
  let ψ := ψB_U.trans eT
  let ΦB : ↥W → Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.points B S hS P.pt :=
    fun s => Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB (ψB_W.symm s)
  have hΦBcont : Continuous ΦB :=
    (Stacks.AlgebraicGeometry.Stack.continuous_pointsMap B S hS _ _ aB.hom.hom).comp
      ψB_W.symm.continuous
  have hΦBopen : IsOpenMap ΦB :=
    (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isOpenMap_pointsMap_of_isSmooth B S hS aB
      haBsm).comp ψB_W.symm.isOpenMap
  have hΦBsurj : Function.Surjective ΦB :=
    haBsurj.comp ψB_W.symm.surjective
  have hfibre : ∀ s₁ s₂, ΦB s₁ = ΦB s₂ ↔ ΦDM s₁ = ΦDM s₂ := by
    intro s₁ s₂
    have hΦDMdef : ∀ s : ↥W, ΦDM s = StackPoints.ofScheme A'.map s := fun s => rfl
    have haBsnd : aB ≫ P.snd ≅
        Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projA ≫ atlasB :=
      Q.iso ≪≫ Bicategory.whiskerRightIso
        (Stacks.AlgebraicGeometry.Stack.innerSquareOfOuter_snd_iso B S hS P hP (eqToIso hθ)
          (Stacks.AlgebraicGeometry.Stack.schemeStackSquare.{u, w} B S hS hpb.w)).symm atlasB
    have hspt : ∀ s : ↥W, Stacks.AlgebraicGeometry.Stack.schemePoint B S hS WB (ψB_W.symm s) = s := by
      intro s
      rw [← hψB_W]
      exact ψB_W.apply_symm_apply s
    constructor
    · intro h
      rw [hΦDMdef s₁, hΦDMdef s₂]
      have h' : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB (ψB_W.symm s₁) =
          Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS aB (ψB_W.symm s₂) := h
      obtain ⟨T, K, hKf, eK, l, t₁, t₂, ht₁, ht₂, ⟨his⟩⟩ :=
        (pointsMap_schemeStack_eq_iff B S hS aB (ψB_W.symm s₁) (ψB_W.symm s₂)).mp h'
      letI := hKf
      have ht₁' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁ l = s₁ := by
        rw [ht₁, hspt]
      have ht₂' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂ l = s₂ := by
        rw [ht₂, hspt]
      obtain ⟨his_fst, his_snd⟩ :=
        (nonempty_iso_iff_of_isTwoFibreProduct P hP
          (fun e e' => schemeStack_twoCell_ext B S hS e e')
          (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₁ ≫ aB)
          (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₂ ≫ aB)).mp ⟨his⟩
      obtain ⟨his_fst⟩ := his_fst
      obtain ⟨his_snd⟩ := his_snd
      have hfstiso : Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁ ≫
            Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projT ≅
          Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂ ≫
            Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projT :=
        Bicategory.whiskerLeftIso _ haBfst.symm ≪≫ (α_ _ _ _).symm ≪≫ his_fst ≪≫
          α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ haBfst
      have htT : t₁ ≫ projT = t₂ ≫ projT := by
        have h1 : Nonempty (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS (t₁ ≫ projT) ≅
            Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS (t₂ ≫ projT)) := by
          rw [← schemeStackMap_comp_eq B S hS t₁ projT,
            ← schemeStackMap_comp_eq B S hS t₂ projT]
          exact ⟨hfstiso⟩
        exact (nonempty_schemeStackMap_iso_iff B S hS (t₁ ≫ projT) (t₂ ≫ projT)).mp h1
      have hpr2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁ ≫
            Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂ ≫
            Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom := by
        have h2 := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map htT
        rw [Functor.map_comp, Functor.map_comp, e1] at h2
        exact h2
      have hsndiso' : Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₁ ≫ projA) ≫ atlasB ≅
          Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₂ ≫ projA) ≫ atlasB :=
        eqToIso (congrArg (· ≫ atlasB) (schemeStackMap_comp_eq B S hS t₁ projA).symm) ≪≫
          α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ haBsnd.symm ≪≫ (α_ _ _ _).symm ≪≫
          his_snd ≪≫ α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ haBsnd ≪≫ (α_ _ _ _).symm ≪≫
          eqToIso (congrArg (· ≫ atlasB) (schemeStackMap_comp_eq B S hS t₂ projA))
      have hAiso := (hatlasBiso T (t₁ ≫ projA) (t₂ ≫ projA)).mp ⟨hsndiso'⟩
      have eA1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₁ ≫ projA) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁ ≫
            Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom := by
        rw [Functor.map_comp, e2]
      have eA2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₂ ≫ projA) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂ ≫
            Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom := by
        rw [Functor.map_comp, e2]
      have hAisoS : Nonempty ((A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ A.U)) from
              ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁ ≫
                Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom⟩⟩) ≅
          (A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T)))).toFunctor.obj
            (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ A.U)) from
              ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂ ≫
                Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom⟩⟩)) := by
        rw [← eA1, ← eA2]
        exact hAiso
      apply (StackPoints.ofScheme_eq_iff A'.map s₁ s₂).mpr
      refine ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T, ⟨CommRingCat.of K, hKf.toIsField, ⟨eK⟩⟩, l,
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁, (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂, ht₁', ht₂', ?_⟩
      exact (twoFibreProductLift_obj_iso_iff 𝒳.toBase
        (HodgeAtoms.schemeStackMap U.hom.hom) fDM
        (HodgeAtoms.schemeStackMap (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom)) θDM _ _ _).mpr
        ⟨hAisoS, congrArg
          (fun h : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ U.left.obj =>
            (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T ⟶ U.left.obj)) from
              ⟨⟨h⟩⟩)) hpr2⟩
    · intro h
      rw [hΦDMdef s₁, hΦDMdef s₂] at h
      obtain ⟨L, hL, l, t₁, t₂, ht₁, ht₂, ⟨hiso⟩⟩ :=
        (StackPoints.ofScheme_eq_iff A'.map s₁ s₂).mp h
      obtain ⟨hAisoL, hpr2L⟩ :=
        (twoFibreProductLift_obj_iso_iff 𝒳.toBase (HodgeAtoms.schemeStackMap U.hom.hom) fDM
          (HodgeAtoms.schemeStackMap (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom)) θDM L
          (show ULift.{u + 1} (Discrete (L ⟶ W)) from ⟨⟨t₁⟩⟩)
          (show ULift.{u + 1} (Discrete (L ⟶ W)) from ⟨⟨t₂⟩⟩)).mp ⟨hiso⟩
      obtain ⟨hAisoL⟩ := hAisoL
      have hpr2 : t₁ ≫ Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom =
          t₂ ≫ Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom :=
        congrArg (fun x : ULift.{u + 1} (Discrete (L ⟶ U.left.obj)) => (ULift.down x).as) hpr2L
      let Z : Scheme.{u} := Limits.pullback (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom)
        (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom)
      have hZ : B.Contains Z := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hW hW
      let b₁ : Z ⟶ A.U := Limits.pullback.fst _ _ ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom
      let b₂ : Z ⟶ A.U := Limits.pullback.snd _ _ ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom
      let z : L ⟶ Z := Limits.pullback.lift t₁ t₂ hpr2
      have hz1 : z ≫ b₁ = t₁ ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom := by
        show z ≫ (Limits.pullback.fst _ _ ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom) = _
        rw [← Category.assoc, Limits.pullback.lift_fst]
      have hz2 : z ≫ b₂ = t₂ ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom := by
        show z ≫ (Limits.pullback.snd _ _ ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom) = _
        rw [← Category.assoc, Limits.pullback.lift_snd]
      obtain ⟨K, hKf, hKspec, z', hz'hit, ⟨hAisoK⟩⟩ :=
        exists_small_field_iso B A R π hπU hZ b₁ b₂ hL z l (by
          rw [hz1, hz2]
          exact ⟨hAisoL⟩)
      letI := hKf
      have hc1 : Limits.pullback.fst (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom)
            (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom) ≫
          Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom =
        Limits.pullback.snd (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom)
            (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom) ≫
          Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom :=
        Limits.pullback.condition
      let T' : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hKspec
        (z' ≫ Limits.pullback.fst (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom)
            (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom) ≫
          Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom ≫ U.hom.hom)
      let t₁' : T' ⟶ WB := Over.homMk (ObjectProperty.homMk (z' ≫ Limits.pullback.fst _ _))
        (ObjectProperty.hom_ext _ (by
          calc (z' ≫ Limits.pullback.fst _ _) ≫
                (Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom ≫ 𝒳.atlasStr A)
              = (z' ≫ Limits.pullback.fst _ _) ≫
                  (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom ≫ U.hom.hom) := by
                rw [Limits.pullback.condition]
            _ = z' ≫ Limits.pullback.fst _ _ ≫
                  Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom ≫ U.hom.hom :=
                Category.assoc _ _ _))
      let t₂' : T' ⟶ WB := Over.homMk (ObjectProperty.homMk (z' ≫ Limits.pullback.snd _ _))
        (ObjectProperty.hom_ext _ (by
          calc (z' ≫ Limits.pullback.snd _ _) ≫
                (Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom ≫ 𝒳.atlasStr A)
              = (z' ≫ Limits.pullback.snd _ _) ≫
                  (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom ≫ U.hom.hom) := by
                rw [Limits.pullback.condition]
            _ = z' ≫ Limits.pullback.snd _ _ ≫
                  Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom ≫ U.hom.hom :=
                Category.assoc _ _ _
            _ = z' ≫ Limits.pullback.fst _ _ ≫
                  Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom ≫ U.hom.hom :=
                congrArg (fun h => z' ≫ h ≫ U.hom.hom) hc1.symm))
      have ht₁'' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₁' (IsLocalRing.closedPoint K) = s₁ := by
        show (z' ≫ (Limits.pullback.fst _ _ : Z ⟶ W)) (IsLocalRing.closedPoint K) = s₁
        calc (z' ≫ (Limits.pullback.fst _ _ : Z ⟶ W)) (IsLocalRing.closedPoint K)
            = (Limits.pullback.fst _ _ : Z ⟶ W) (z' (IsLocalRing.closedPoint K)) :=
              AlgebraicGeometry.Scheme.Hom.comp_apply _ _ _
          _ = (Limits.pullback.fst _ _ : Z ⟶ W) (z l) := by rw [hz'hit]
          _ = t₁ l := by
              rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, Limits.pullback.lift_fst]
          _ = s₁ := ht₁
      have ht₂'' : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t₂' (IsLocalRing.closedPoint K) = s₂ := by
        show (z' ≫ (Limits.pullback.snd _ _ : Z ⟶ W)) (IsLocalRing.closedPoint K) = s₂
        calc (z' ≫ (Limits.pullback.snd _ _ : Z ⟶ W)) (IsLocalRing.closedPoint K)
            = (Limits.pullback.snd _ _ : Z ⟶ W) (z' (IsLocalRing.closedPoint K)) :=
              AlgebraicGeometry.Scheme.Hom.comp_apply _ _ _
          _ = (Limits.pullback.snd _ _ : Z ⟶ W) (z l) := by rw [hz'hit]
          _ = t₂ l := by
              rw [← AlgebraicGeometry.Scheme.Hom.comp_apply, Limits.pullback.lift_snd]
          _ = s₂ := ht₂
      have htT' : t₁' ≫ projT = t₂' ≫ projT := by
        apply Over.OverMorphism.ext
        apply CategoryTheory.ObjectProperty.hom_ext
        show (z' ≫ Limits.pullback.fst _ _) ≫ Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom =
          (z' ≫ Limits.pullback.snd _ _) ≫ Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom
        simp only [Category.assoc, hc1]
      have hiso' : Nonempty (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₁' ≫ aB ≅
          Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS t₂' ≫ aB) := by
        apply (nonempty_iso_iff_of_isTwoFibreProduct P hP
          (fun e e' => schemeStack_twoCell_ext B S hS e e') _ _).mpr
        constructor
        · refine ⟨?_⟩
          calc (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫ aB) ≫ P.fst
              ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫ (aB ≫ P.fst) := α_ _ _ _
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫
                  Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projT :=
                Bicategory.whiskerLeftIso _ haBfst
            _ = Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₁' ≫ projT) :=
                schemeStackMap_comp_eq B S hS t₁' projT
            _ = Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₂' ≫ projT) := by rw [htT']
            _ = Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫
                  Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projT :=
                (schemeStackMap_comp_eq B S hS t₂' projT).symm
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫ (aB ≫ P.fst) :=
                Bicategory.whiskerLeftIso _ haBfst.symm
            _ ≅ (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫ aB) ≫ P.fst :=
                (α_ _ _ _).symm
        · have eA1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₁' ≫ projA) = z' ≫ b₁ := by
            show (z' ≫ Limits.pullback.fst _ _) ≫
                Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom =
              z' ≫ (Limits.pullback.fst _ _ ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom)
            exact Category.assoc _ _ _
          have eA2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₂' ≫ projA) = z' ≫ b₂ := by
            show (z' ≫ Limits.pullback.snd _ _) ≫
                Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom =
              z' ≫ (Limits.pullback.snd _ _ ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom)
            exact Category.assoc _ _ _
          have hAiso' : Nonempty ((A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T')))).toFunctor.obj
                (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T' ⟶ A.U)) from
                  ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₁' ≫ projA)⟩⟩) ≅
              (A.map.app (.mk (Opposite.op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T')))).toFunctor.obj
                (show ULift.{u + 1} (Discrete ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T' ⟶ A.U)) from
                  ⟨⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (t₂' ≫ projA)⟩⟩)) := by
            rw [eA1, eA2]
            exact ⟨hAisoK⟩
          refine ⟨?_⟩
          calc (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫ aB) ≫ P.snd
              ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫ (aB ≫ P.snd) := α_ _ _ _
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫
                  (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projA ≫ atlasB) :=
                Bicategory.whiskerLeftIso _ haBsnd
            _ ≅ (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₁' ≫
                  Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projA) ≫ atlasB :=
                (α_ _ _ _).symm
            _ = Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₁' ≫ projA) ≫ atlasB := by
                rw [schemeStackMap_comp_eq B S hS t₁' projA]
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS (t₂' ≫ projA) ≫ atlasB :=
                ((hatlasBiso T' (t₁' ≫ projA) (t₂' ≫ projA)).mpr hAiso').some
            _ = (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫
                  Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projA) ≫ atlasB := by
                rw [schemeStackMap_comp_eq B S hS t₂' projA]
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫
                  (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS projA ≫ atlasB) := α_ _ _ _
            _ ≅ Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫ (aB ≫ P.snd) :=
                Bicategory.whiskerLeftIso _ haBsnd.symm
            _ ≅ (Stacks.AlgebraicGeometry.Stack.schemeStackMap B S hS t₂' ≫ aB) ≫ P.snd :=
                (α_ _ _ _).symm
      exact (pointsMap_schemeStack_eq_iff B S hS aB (ψB_W.symm s₁) (ψB_W.symm s₂)).mpr
        ⟨T', K, hKf, Iso.refl _, IsLocalRing.closedPoint K, t₁', t₂',
          ht₁''.trans (hspt s₁).symm, ht₂''.trans (hspt s₂).symm, hiso'⟩

  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_factors hΦBcont hΦBopen hΦBsurj
    hΦDM.1 hΦDM.2.1 hΦDM.2.2 hfibre
  refine ⟨φ, ψ, ?_⟩
  intro p
  obtain ⟨s, rfl⟩ := hΦBsurj p
  rw [hφ s]
  have hproj : dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 (Over.mk U.hom.hom)
        (ΦDM s) =
      schemePoint U.left.obj (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom s) := by
    let liftHomDM := twoFibreProductLift.{u, u + 1} 𝒳.toBase (HodgeAtoms.schemeStackMap U.hom.hom) fDM
      (HodgeAtoms.schemeStackMap (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom))
      (eqToIso (strongTrans_eq_of_pt fun T' x => by
        let morx' : T' ⟶ W := (ULift.down x).as
        show 𝒳.str (fDM.app (.mk (Opposite.op T')) |>.toFunctor.obj x) =
          morx' ≫ Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom ≫ U.hom.hom
        calc 𝒳.str (fDM.app (.mk (Opposite.op T')) |>.toFunctor.obj x)
            = 𝒳.str ((pDM.left).app (.mk (Opposite.op T')) |>.toFunctor.obj x) := rfl
          _ = morx' ≫ Limits.pullback.fst (𝒳.atlasStr A) U.hom.hom ≫
                𝒳.atlasStr A := pDM.str_app T' x
          _ = morx' ≫ Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom ≫
                U.hom.hom :=
              congrArg (morx' ≫ ·) Limits.pullback.condition))
    have step1 : ΦDM s = StackPoints.ofScheme liftHomDM s := rfl
    rw [step1]
    let sndBC := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} 𝒳.toBase
      (HodgeAtoms.schemeStackMap U.hom.hom)
    let a₀ : StackFieldPoint
        (twoFibreProductStack 𝒳.toBase (HodgeAtoms.schemeStackMap U.hom.hom)).toSchPseudofunctor :=
      ⟨Spec (W.residueField s), ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        ((twoFibreProductStack 𝒳.toBase (HodgeAtoms.schemeStackMap U.hom.hom)).toSchPseudofunctor.map
          (W.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((liftHomDM.app (.mk (Opposite.op W))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))⟩
    let f₀ : StackFieldPoint
          (twoFibreProductStack 𝒳.toBase (HodgeAtoms.schemeStackMap U.hom.hom)).toSchPseudofunctor →
        StackFieldPoint (schemeStack U.left.obj).toSchPseudofunctor :=
      fun a => ⟨a.S, a.isSpecOfField, (sndBC.app (.mk (Opposite.op a.S))).toFunctor.obj a.x⟩
    let g₀ : StackFieldPoint (schemeStack U.left.obj).toSchPseudofunctor →
        Points (yoneda.obj U.left.obj) :=
      fun a => Points.mk ⟨a.S, a.isSpecOfField, pt (yoneda.obj U.left.obj) a.x⟩
    calc dmFiniteTypeProperStacks.baseChangePointsProjection 𝒳 (Over.mk U.hom.hom)
          (StackPoints.ofScheme liftHomDM s)
        = (StackPoints.lift g₀ (by
            intro a b hab
            obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp hab
            exact Points.sound ⟨L, hL, i, j, hom_eq (yoneda.obj U.left.obj) e.hom⟩) ∘
          StackPoints.map f₀ (by
            intro a b hab
            obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp hab
            refine StackPoints.rel_iff.mpr ⟨L, hL, i, j, ⟨?_⟩⟩
            exact (Cat.Hom.toNatIso (sndBC.naturality i.op.toLoc)).symm.app a.x ≪≫
              (sndBC.app (.mk (Opposite.op L))).toFunctor.mapIso e ≪≫
              (Cat.Hom.toNatIso (sndBC.naturality j.op.toLoc)).app b.x)) (StackPoints.mk a₀) := rfl
      _ = Points.mk ⟨a₀.S, a₀.isSpecOfField,
            pt (yoneda.obj U.left.obj) ((sndBC.app (.mk (Opposite.op a₀.S))).toFunctor.obj a₀.x)⟩ := by
          rw [Function.comp_apply, StackPoints.map_mk, StackPoints.lift_mk]
      _ = Points.mk ⟨Spec (W.residueField s), ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            W.fromSpecResidueField s ≫ Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom⟩ := rfl
      _ = schemePoint U.left.obj (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom s) := by
          apply Points.sound
          refine ⟨Spec (W.residueField s), ⟨W.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            𝟙 _, Spec.map ((Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom).residueFieldMap s), ?_⟩
          show 𝟙 _ ≫ W.fromSpecResidueField s ≫ Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom =
            Spec.map ((Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom).residueFieldMap s) ≫
              U.left.obj.fromSpecResidueField (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom s)
          rw [Category.id_comp]
          exact (AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField _ _).symm
  rw [hproj]
  have h1 : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS P.fst (ΦB s) =
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
        (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projT) (ψB_W.symm s) := by
    calc Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS P.fst (ΦB s)
        = Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS (aB ≫ P.fst)
            (ψB_W.symm s) :=
          (congrFun (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap_comp B S hS aB P.fst)
            (ψB_W.symm s)).symm
      _ = Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projT) (ψB_W.symm s) :=
          congrFun (Stacks.AlgebraicGeometry.Stack.pointsMap_eq_of_basedNatTrans B S hS _ _ _
            (haBfst.hom.hom.hom : BasedNatTrans (aB ≫ P.fst).hom.hom
              (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projT).hom.hom)) _
  calc ψ (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS P.fst (ΦB s))
      = eT (ψB_U (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projT) (ψB_W.symm s))) := by
        rw [h1]; rfl
    _ = eT (Stacks.AlgebraicGeometry.Stack.schemePoint.{u} B S hS U
          (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeStackMap.{u, w} B S hS projT) (ψB_W.symm s))) := by
        rw [hψB_U]
    _ = eT ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map projT
          (Stacks.AlgebraicGeometry.Stack.schemePoint.{u} B S hS WB (ψB_W.symm s))) := by
        congr 1
        have hnat := Stacks.AlgebraicGeometry.Stack.schemePoint_naturality.{u} B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projT).hom (ψB_W.symm s)
        have hmap : Stacks.AlgebraicGeometry.Stack.schemeMapOfFunctor B S hS
            (Stacks.AlgebraicGeometry.Stack.schemeFibredCategoryMap B S hS projT).hom = projT :=
          Stacks.AlgebraicGeometry.Stack.schemeMapOfFunctor_overMapBased B S hS projT
        rwa [hmap] at hnat
    _ = eT (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom s) := by
        congr 1
        have hpt : Stacks.AlgebraicGeometry.Stack.schemePoint.{u} B S hS WB (ψB_W.symm s) = s := by
          rw [← hψB_W]
          exact ψB_W.apply_symm_apply s
        rw [hpt]
        rfl
    _ = schemePoint U.left.obj (Limits.pullback.snd (𝒳.atlasStr A) U.hom.hom s) := heT _


end HodgeAtoms.Stack.StacksBridge


