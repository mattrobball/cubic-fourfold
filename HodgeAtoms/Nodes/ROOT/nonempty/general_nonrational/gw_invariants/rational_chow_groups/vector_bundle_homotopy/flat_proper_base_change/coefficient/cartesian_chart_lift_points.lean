module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Projection
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory TensorProduct
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The lifts of the points `z`, `z'` of `Z` to `W ×_Y T` along the
comparison map `L : W ×_Y T ⟶ X ×_Y Y'` of `cartesian_chart_lift_map`:
points of `W ×_Y T` projecting to `ηW` and to `φ z`, `φ z'` along the two
projections, with image `z`, `z'` in `X ×_Y Y'` under `L`. Step of
`cartesian_chart_lift_package`. -/
@[blueprint "cartesian_chart_lift_points"]
theorem cartesianChartLift_points {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W : IntegralClosedSubstack X) (T : IntegralClosedSubstack Y')
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (ηW : dmFiniteTypeProperStacks.points W.W.toStack)
    (φ : dmFiniteTypeProperStacks.points Z.1.W.toStack →
      dmFiniteTypeProperStacks.points T.W.toStack)
    (hφ : ∀ z, T.W.pointsMap (φ z) =
      stackPointsMap (StackOver.twoFibreProductSnd p g).left
        (Z.1.W.pointsMap z))
    (z z' : dmFiniteTypeProperStacks.points Z.1.W.toStack)
    (hz : stackPointsMap g'.left (Z.1.W.pointsMap z) = W.W.pointsMap ηW)
    (hz' : stackPointsMap g'.left (Z.1.W.pointsMap z') = W.W.pointsMap ηW)
    (hg'proj : g'.left =
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (L : StackInGroupoids.Hom
      (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left))
      (StackOver.twoFibreProduct p g).X)
    (hL : L = TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)).vcomp
          (W.W.inclusionOver X).left)
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)).vcomp
          (T.W.inclusionOver Y').left)
      ((α_
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left))
          (W.W.inclusionOver X).left
          p.left) ≪≫
        TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left) ≪≫
        (α_
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left))
          (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
            (T.W.inclusionOver Y').left)
          g.left).symm)) :
    ∃ (wz wz' : StackPoints
        (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left))),
      stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)) wz =
        ηW ∧
      stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)) wz' =
        ηW ∧
      stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)) wz =
        φ z ∧
      stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)) wz' =
        φ z' ∧
      stackPointsMap L wz = Z.1.W.pointsMap z ∧
      stackPointsMap L wz' = Z.1.W.pointsMap z' := by

  classical
  -- Equality of stack points gives agreement over a common field, by transitivity.
  have rel_of_eq : ∀ {F : StackInGroupoids.{u}} {a b : StackFieldPoint F.toSchPseudofunctor},
      (Quot.mk _ a : StackPoints F) = Quot.mk _ b →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
        Nonempty ((F.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
          (F.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
    intro F a b h
    have heqv := Quot.eq.mp h
    clear h
    induction heqv with
    | rel x y hxy => exact hxy
    | refl x => exact ⟨x.S, x.isSpecOfField, 𝟙 x.S, 𝟙 x.S, ⟨Iso.refl _⟩⟩
    | symm x y _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
      exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans x y z _ _ ih1 ih2 => exact StackPoints.rel_trans ih1 ih2
  have key : ∀ (pt : dmFiniteTypeProperStacks.points Z.1.W.toStack),
      stackPointsMap g'.left (Z.1.W.pointsMap pt) = W.W.pointsMap ηW →
      ∃ wz : StackPoints
          (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left)),
        stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left)) wz = ηW ∧
        stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left)) wz = φ pt ∧
        stackPointsMap L wz = Z.1.W.pointsMap pt := by
    intro pt hpt
    have hLmap := hL
    obtain ⟨az, haz⟩ := Quot.exists_rep pt
    obtain ⟨azS, hazS, xaz⟩ := az
    obtain ⟨aw, haw⟩ := Quot.exists_rep ηW
    obtain ⟨awS, hawS, xaw⟩ := aw
    obtain ⟨atp, hat⟩ := Quot.exists_rep (φ pt)
    obtain ⟨atpS, hatpS, xatp⟩ := atp
    have eZ : Z.1.W.pointsMap (Quot.mk _ ⟨azS, hazS, xaz⟩) =
        (Quot.mk _ ⟨azS, hazS, xaz.obj⟩ :
          StackPoints (StackOver.twoFibreProduct p g).X) := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver _ Z.1.W]
      exact stackPointsMap_mk _ _ _ _
    have eW : W.W.pointsMap (Quot.mk _ ⟨awS, hawS, xaw⟩) =
        (Quot.mk _ ⟨awS, hawS, xaw.obj⟩ : StackPoints X.X) := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver _ W.W]
      exact stackPointsMap_mk _ _ _ _
    have eT : T.W.pointsMap (Quot.mk _ ⟨atpS, hatpS, xatp⟩) =
        (Quot.mk _ ⟨atpS, hatpS, xatp.obj⟩ : StackPoints Y'.X) := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver _ T.W]
      exact stackPointsMap_mk _ _ _ _
    have hwzWprop : W.W.objects.prop ⟨op azS⟩
        ((g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj) :=
      isContainedInInverseImage_apply
        (IsInverseImageComponent.isContainedInInverseImage g' W Z.1 Z.2) _ _
        xaz.property
    let wzW : W.W.toStack.toSchPseudofunctor.obj ⟨op azS⟩ :=
      ⟨(g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj, hwzWprop⟩
    have hptW : (Quot.mk _
        ⟨azS, hazS,
          (g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj⟩ : StackPoints X.X) =
        Quot.mk _ ⟨awS, hawS, xaw.obj⟩ := by
      have step1 : stackPointsMap g'.left
            (Quot.mk _ ⟨azS, hazS, xaz.obj⟩ :
              StackPoints (StackOver.twoFibreProduct p g).X) =
          (Quot.mk _ ⟨azS, hazS,
            (g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj⟩ : StackPoints X.X) :=
        stackPointsMap_mk _ _ _ _
      rw [← step1, ← eZ, ← eW, haz, haw]
      exact hpt
    obtain ⟨L1, hL1, i1, j1, ⟨eX1⟩⟩ := rel_of_eq hptW
    have hptT : (Quot.mk _
        ⟨azS, hazS,
          ((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
            xaz.obj⟩ : StackPoints Y'.X) =
        Quot.mk _ ⟨atpS, hatpS, xatp.obj⟩ := by
      have h1 := (hφ pt).symm
      have step2 : stackPointsMap (StackOver.twoFibreProductSnd p g).left
            (Quot.mk _ ⟨azS, hazS, xaz.obj⟩ :
              StackPoints (StackOver.twoFibreProduct p g).X) =
          (Quot.mk _ ⟨azS, hazS,
            ((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
              xaz.obj⟩ : StackPoints Y'.X) :=
        stackPointsMap_mk _ _ _ _
      rw [← step2, ← eZ, ← eT, haz, hat]
      exact h1
    obtain ⟨L2, hL2, i2, j2, ⟨eY2⟩⟩ := rel_of_eq hptT
    obtain ⟨L, hL, p1, p2, πS, hπS1, hπS2⟩ :
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (p1 : L ⟶ L1) (p2 : L ⟶ L2)
          (πS : L ⟶ azS), πS = p1 ≫ i1 ∧ πS = p2 ≫ i2 := by
      -- A residue field of the tensor product of the fields of `L1` and `L2` over the
      -- field of `azS` (the argument of `StackPoints.rel_trans`).
      obtain ⟨k₀, hk₀, ⟨eb⟩⟩ := hazS
      obtain ⟨k₁, hk₁, ⟨eL⟩⟩ := hL1
      obtain ⟨k₂, hk₂, ⟨eM⟩⟩ := hL2
      let : Field k₀ := hk₀.toField
      let : Field k₁ := hk₁.toField
      let : Field k₂ := hk₂.toField
      obtain ⟨φ₁_op, hφ₁_op⟩ := Scheme.Spec.map_surjective (eL.inv ≫ i1 ≫ eb.hom)
      obtain ⟨φ₂_op, hφ₂_op⟩ := Scheme.Spec.map_surjective (eM.inv ≫ i2 ≫ eb.hom)
      let φ₁ : k₀ →+* k₁ := φ₁_op.unop.hom
      let φ₂ : k₀ →+* k₂ := φ₂_op.unop.hom
      have hφ₁ : Spec.map (CommRingCat.ofHom φ₁) = eL.inv ≫ i1 ≫ eb.hom := hφ₁_op
      have hφ₂ : Spec.map (CommRingCat.ofHom φ₂) = eM.inv ≫ i2 ≫ eb.hom := hφ₂_op
      let : Algebra k₀ k₁ := φ₁.toAlgebra
      let : Algebra k₀ k₂ := φ₂.toAlgebra
      have hnontriv : Nontrivial (k₁ ⊗[k₀] k₂) := by
        have h1 : Function.Injective (Algebra.linearMap k₀ k₁) :=
          (algebraMap k₀ k₁).injective
        have h2 : Function.Injective (Algebra.linearMap k₀ k₂) :=
          (algebraMap k₀ k₂).injective
        obtain ⟨f₁, hf₁⟩ := (Algebra.linearMap k₀ k₁).exists_leftInverse_of_injective
          (LinearMap.ker_eq_bot.mpr h1)
        obtain ⟨f₂, hf₂⟩ := (Algebra.linearMap k₀ k₂).exists_leftInverse_of_injective
          (LinearMap.ker_eq_bot.mpr h2)
        let bil : k₁ →ₗ[k₀] k₂ →ₗ[k₀] k₀ := LinearMap.compl₂ (LinearMap.mul k₀ k₀) f₂ ∘ₗ f₁
        let φ : k₁ ⊗[k₀] k₂ →ₗ[k₀] k₀ := TensorProduct.lift bil
        have hφ : φ ((1 : k₁) ⊗ₜ[k₀] (1 : k₂)) = 1 := by
          have h1' : f₁ (1 : k₁) = 1 := by
            have := LinearMap.congr_fun hf₁ (1 : k₀)
            simpa using this
          have h2' : f₂ (1 : k₂) = 1 := by
            have := LinearMap.congr_fun hf₂ (1 : k₀)
            simpa using this
          simp [φ, bil, h1', h2']
        refine ⟨⟨(1 : k₁) ⊗ₜ[k₀] (1 : k₂), 0, fun h => ?_⟩⟩
        have := congrArg φ h
        rw [hφ, map_zero] at this
        exact one_ne_zero this
      obtain ⟨m, hm⟩ := Ideal.exists_maximal (k₁ ⊗[k₀] k₂)
      let K₀ : Type u := (k₁ ⊗[k₀] k₂) ⧸ m
      let : Field K₀ := Ideal.Quotient.field m
      let K : Scheme.{u} := Spec (CommRingCat.of K₀)
      have hK : IsSpecOfField K := ⟨CommRingCat.of K₀, Field.toIsField K₀, ⟨Iso.refl K⟩⟩
      let ψ₁ : k₁ →+* K₀ := (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom
      let ψ₂ : k₂ →+* K₀ :=
        (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom
      have hψ_comp : ψ₁.comp φ₁ = ψ₂.comp φ₂ := by
        ext r
        simp only [RingHom.comp_apply, ψ₁, ψ₂, Algebra.TensorProduct.includeLeftRingHom_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
        congr 1
        change (algebraMap k₀ k₁ r) ⊗ₜ[k₀] (1 : k₂) = (1 : k₁) ⊗ₜ[k₀] (algebraMap k₀ k₂ r)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul]
      let p₁ : K ⟶ L1 := Spec.map (CommRingCat.ofHom ψ₁) ≫ eL.inv
      let p₂ : K ⟶ L2 := Spec.map (CommRingCat.ofHom ψ₂) ≫ eM.inv
      have hp_sq : p₁ ≫ i1 = p₂ ≫ i2 := by
        rw [← cancel_mono eb.hom]
        have h1 : (p₁ ≫ i1) ≫ eb.hom = Spec.map (CommRingCat.ofHom (ψ₁.comp φ₁)) := by
          simp only [p₁, Category.assoc, ← hφ₁, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        have h2 : (p₂ ≫ i2) ≫ eb.hom = Spec.map (CommRingCat.ofHom (ψ₂.comp φ₂)) := by
          simp only [p₂, Category.assoc, ← hφ₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        rw [h1, h2, hψ_comp]
      exact ⟨K, hK, p₁, p₂, p₁ ≫ i1, rfl, hp_sq⟩
    have hffW := closedSubstack_inclusionOver_fullyFaithful X W.W (op L)
    have hffT := closedSubstack_inclusionOver_fullyFaithful Y' T.W (op L)
    have isoW : (W.W.toStack.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj wzW ≅
        (W.W.toStack.toSchPseudofunctor.map (p1 ≫ j1).op.toLoc).toFunctor.obj xaw := by
      have a1 : ((W.W.inclusionOver X).left.app ⟨op L⟩).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj wzW) ≅
          (X.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj
            ((g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj) :=
        (Cat.Hom.toNatIso ((W.W.inclusionOver X).left.naturality πS.op.toLoc)).symm.app wzW
      have a2 : (X.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj
            ((g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj) ≅
          (X.X.toSchPseudofunctor.map (p1 ≫ i1).op.toLoc).toFunctor.obj
            ((g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj) :=
        eqToIso (congrArg (fun f : L ⟶ azS =>
          (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj)) hπS1)
      have a3 : (X.X.toSchPseudofunctor.map (p1 ≫ i1).op.toLoc).toFunctor.obj
            ((g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj) ≅
          (X.X.toSchPseudofunctor.map p1.op.toLoc).toFunctor.obj
            ((X.X.toSchPseudofunctor.map i1.op.toLoc).toFunctor.obj
              ((g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj)) :=
        (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp i1.op.toLoc p1.op.toLoc)).app _
      have a4 : (X.X.toSchPseudofunctor.map p1.op.toLoc).toFunctor.obj
            ((X.X.toSchPseudofunctor.map i1.op.toLoc).toFunctor.obj
              ((g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj)) ≅
          (X.X.toSchPseudofunctor.map p1.op.toLoc).toFunctor.obj
            ((X.X.toSchPseudofunctor.map j1.op.toLoc).toFunctor.obj xaw.obj) :=
        (X.X.toSchPseudofunctor.map p1.op.toLoc).toFunctor.mapIso eX1
      have a5 : (X.X.toSchPseudofunctor.map p1.op.toLoc).toFunctor.obj
            ((X.X.toSchPseudofunctor.map j1.op.toLoc).toFunctor.obj xaw.obj) ≅
          (X.X.toSchPseudofunctor.map (p1 ≫ j1).op.toLoc).toFunctor.obj xaw.obj :=
        (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp j1.op.toLoc p1.op.toLoc)).symm.app _
      have a6 : (X.X.toSchPseudofunctor.map (p1 ≫ j1).op.toLoc).toFunctor.obj xaw.obj ≅
          ((W.W.inclusionOver X).left.app ⟨op L⟩).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map (p1 ≫ j1).op.toLoc).toFunctor.obj xaw) :=
        (Cat.Hom.toNatIso
          ((W.W.inclusionOver X).left.naturality (p1 ≫ j1).op.toLoc)).app xaw
      exact hffW.preimageIso (a1 ≪≫ a2 ≪≫ a3 ≪≫ a4 ≪≫ a5 ≪≫ a6)
    let xwL := (W.W.toStack.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj wzW
    have eY2' : (Y'.X.toSchPseudofunctor.map i2.op.toLoc).toFunctor.obj
          (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
            xaz.obj) ≅
        ((T.W.inclusionOver Y').left.app ⟨op L2⟩).toFunctor.obj
          ((T.W.toStack.toSchPseudofunctor.map j2.op.toLoc).toFunctor.obj xatp) :=
      eY2 ≪≫ (Cat.Hom.toNatIso
        ((T.W.inclusionOver Y').left.naturality j2.op.toLoc)).symm.app xatp
    haveI := T.W.isClosedUnderIsomorphisms
    have hxt2prop : T.W.objects.prop ⟨op L2⟩
        ((Y'.X.toSchPseudofunctor.map i2.op.toLoc).toFunctor.obj
          (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
            xaz.obj)) :=
      (T.W.objects.prop ⟨op L2⟩).prop_of_iso eY2'.symm
        ((T.W.toStack.toSchPseudofunctor.map j2.op.toLoc).toFunctor.obj xatp).property
    let xt2 : T.W.toStack.toSchPseudofunctor.obj ⟨op L2⟩ :=
      ⟨(Y'.X.toSchPseudofunctor.map i2.op.toLoc).toFunctor.obj
        (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
          xaz.obj), hxt2prop⟩
    have isoT : (T.W.toStack.toSchPseudofunctor.map p2.op.toLoc).toFunctor.obj xt2 ≅
        (T.W.toStack.toSchPseudofunctor.map (p2 ≫ j2).op.toLoc).toFunctor.obj xatp := by
      have b1 : ((T.W.inclusionOver Y').left.app ⟨op L⟩).toFunctor.obj
            ((T.W.toStack.toSchPseudofunctor.map p2.op.toLoc).toFunctor.obj xt2) ≅
          (Y'.X.toSchPseudofunctor.map p2.op.toLoc).toFunctor.obj
            ((Y'.X.toSchPseudofunctor.map i2.op.toLoc).toFunctor.obj
              (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
                xaz.obj)) :=
        (Cat.Hom.toNatIso ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).symm.app xt2
      have b2 : (Y'.X.toSchPseudofunctor.map p2.op.toLoc).toFunctor.obj
            ((Y'.X.toSchPseudofunctor.map i2.op.toLoc).toFunctor.obj
              (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
                xaz.obj)) ≅
          (Y'.X.toSchPseudofunctor.map p2.op.toLoc).toFunctor.obj
            ((Y'.X.toSchPseudofunctor.map j2.op.toLoc).toFunctor.obj xatp.obj) :=
        (Y'.X.toSchPseudofunctor.map p2.op.toLoc).toFunctor.mapIso eY2
      have b3 : (Y'.X.toSchPseudofunctor.map p2.op.toLoc).toFunctor.obj
            ((Y'.X.toSchPseudofunctor.map j2.op.toLoc).toFunctor.obj xatp.obj) ≅
          (Y'.X.toSchPseudofunctor.map (p2 ≫ j2).op.toLoc).toFunctor.obj xatp.obj :=
        (Cat.Hom.toNatIso (Y'.X.toSchPseudofunctor.mapComp j2.op.toLoc p2.op.toLoc)).symm.app _
      have b4 : (Y'.X.toSchPseudofunctor.map (p2 ≫ j2).op.toLoc).toFunctor.obj xatp.obj ≅
          ((T.W.inclusionOver Y').left.app ⟨op L⟩).toFunctor.obj
            ((T.W.toStack.toSchPseudofunctor.map (p2 ≫ j2).op.toLoc).toFunctor.obj xatp) :=
        (Cat.Hom.toNatIso
          ((T.W.inclusionOver Y').left.naturality (p2 ≫ j2).op.toLoc)).app xatp
      exact hffT.preimageIso (b1 ≪≫ b2 ≪≫ b3 ≪≫ b4)
    let xtL := (T.W.toStack.toSchPseudofunctor.map p2.op.toLoc).toFunctor.obj xt2
    have hg'fst : (g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj = xaz.obj.fst := by
      rw [hg'proj]
      rfl
    let c1 : (p.left.app ⟨op L⟩).toFunctor.obj
          (((W.W.inclusionOver X).left.app ⟨op L⟩).toFunctor.obj xwL) ≅
        (p.left.app ⟨op L⟩).toFunctor.obj
          ((X.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj
            ((g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj)) :=
      (p.left.app ⟨op L⟩).toFunctor.mapIso
        ((Cat.Hom.toNatIso ((W.W.inclusionOver X).left.naturality πS.op.toLoc)).symm.app wzW)
    let c2 : (p.left.app ⟨op L⟩).toFunctor.obj
          ((X.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj
            ((g'.left.app ⟨op azS⟩).toFunctor.obj xaz.obj)) ≅
        (p.left.app ⟨op L⟩).toFunctor.obj
          ((X.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj xaz.obj.fst) :=
      (p.left.app ⟨op L⟩).toFunctor.mapIso
        ((X.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.mapIso (eqToIso hg'fst))
    let c3 : (p.left.app ⟨op L⟩).toFunctor.obj
          ((X.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj xaz.obj.fst) ≅
        (Y.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj
          ((p.left.app ⟨op azS⟩).toFunctor.obj xaz.obj.fst) :=
      (Cat.Hom.toNatIso (p.left.naturality πS.op.toLoc)).app _
    let c4 : (Y.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj
          ((p.left.app ⟨op azS⟩).toFunctor.obj xaz.obj.fst) ≅
        (Y.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj
          ((g.left.app ⟨op azS⟩).toFunctor.obj xaz.obj.snd) :=
      (Y.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.mapIso xaz.obj.iso
    let c5 : (Y.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj
          ((g.left.app ⟨op azS⟩).toFunctor.obj xaz.obj.snd) ≅
        (g.left.app ⟨op L⟩).toFunctor.obj
          ((Y'.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj xaz.obj.snd) :=
      (Cat.Hom.toNatIso (g.left.naturality πS.op.toLoc)).symm.app _
    let c6a : (g.left.app ⟨op L⟩).toFunctor.obj
          ((Y'.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj xaz.obj.snd) ≅
        (g.left.app ⟨op L⟩).toFunctor.obj
          ((Y'.X.toSchPseudofunctor.map (p2 ≫ i2).op.toLoc).toFunctor.obj xaz.obj.snd) :=
      (g.left.app ⟨op L⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun f : L ⟶ azS =>
          (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd) hπS2))
    let c6b : (g.left.app ⟨op L⟩).toFunctor.obj
          ((Y'.X.toSchPseudofunctor.map (p2 ≫ i2).op.toLoc).toFunctor.obj xaz.obj.snd) ≅
        (g.left.app ⟨op L⟩).toFunctor.obj
          ((Y'.X.toSchPseudofunctor.map p2.op.toLoc).toFunctor.obj
            ((Y'.X.toSchPseudofunctor.map i2.op.toLoc).toFunctor.obj xaz.obj.snd)) :=
      (g.left.app ⟨op L⟩).toFunctor.mapIso
        ((Cat.Hom.toNatIso
          (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).app _)
    let c7 : (g.left.app ⟨op L⟩).toFunctor.obj
          ((Y'.X.toSchPseudofunctor.map p2.op.toLoc).toFunctor.obj
            ((Y'.X.toSchPseudofunctor.map i2.op.toLoc).toFunctor.obj xaz.obj.snd)) ≅
        (g.left.app ⟨op L⟩).toFunctor.obj
          (((T.W.inclusionOver Y').left.app ⟨op L⟩).toFunctor.obj xtL) :=
      (g.left.app ⟨op L⟩).toFunctor.mapIso
        ((Cat.Hom.toNatIso ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).app xt2)
    let eY : (((W.W.inclusionOver X).left.vcomp p.left).app ⟨op L⟩).toFunctor.obj xwL ≅
        (((T.W.inclusionOver Y').left.vcomp g.left).app ⟨op L⟩).toFunctor.obj xtL :=
      c1 ≪≫ c2 ≪≫ c3 ≪≫ c4 ≪≫ c5 ≪≫ c6a ≪≫ c6b ≪≫ c7
    let xL : (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)).toSchPseudofunctor.obj ⟨op L⟩ :=
      ⟨xwL, xtL, eY⟩
    refine ⟨Quot.mk _ ⟨L, hL, xL⟩, ?_, ?_, ?_⟩
    · have stepF : stackPointsMap (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left))
            (Quot.mk _ ⟨L, hL, xL⟩ :
              StackPoints
                (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
                  ((T.W.inclusionOver Y').left.vcomp g.left))) =
          (Quot.mk _ ⟨L, hL,
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              ((W.W.inclusionOver X).left.vcomp p.left)
              ((T.W.inclusionOver Y').left.vcomp g.left)).app ⟨op L⟩).toFunctor.obj
              xL⟩ : StackPoints W.W.toStack) :=
        stackPointsMap_mk _ _ _ _
      rw [stepF]
      exact (StackPoints.mk_eq_of_pullback_iso hL hawS hL (𝟙 L) (p1 ≫ j1)
        ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId ⟨op L⟩)).app xwL ≪≫
          isoW)).trans (show StackPoints.mk ⟨awS, hawS, xaw⟩ = ηW from haw)
    · have stepS : stackPointsMap (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left))
            (Quot.mk _ ⟨L, hL, xL⟩ :
              StackPoints
                (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
                  ((T.W.inclusionOver Y').left.vcomp g.left))) =
          (Quot.mk _ ⟨L, hL,
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              ((W.W.inclusionOver X).left.vcomp p.left)
              ((T.W.inclusionOver Y').left.vcomp g.left)).app ⟨op L⟩).toFunctor.obj
              xL⟩ : StackPoints T.W.toStack) :=
        stackPointsMap_mk _ _ _ _
      rw [stepS]
      exact (StackPoints.mk_eq_of_pullback_iso hL hatpS hL (𝟙 L) (p2 ≫ j2)
        ((Cat.Hom.toNatIso (T.W.toStack.toSchPseudofunctor.mapId ⟨op L⟩)).app xtL ≪≫
          isoT)).trans (show StackPoints.mk ⟨atpS, hatpS, xatp⟩ = φ pt from hat)
    · have stepL : stackPointsMap (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)).vcomp
          (W.W.inclusionOver X).left)
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)).vcomp
          (T.W.inclusionOver Y').left)
      ((α_
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left))
          (W.W.inclusionOver X).left
          p.left) ≪≫
        TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left) ≪≫
        (α_
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left))
          (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
            (T.W.inclusionOver Y').left)
          g.left).symm))
          (Quot.mk _ ⟨L, hL, xL⟩ :
            StackPoints
              (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
                ((T.W.inclusionOver Y').left.vcomp g.left))) =
        (Quot.mk _ ⟨L, hL,
          ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)).vcomp
          (W.W.inclusionOver X).left)
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left)).vcomp
          (T.W.inclusionOver Y').left)
      ((α_
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left))
          (W.W.inclusionOver X).left
          p.left) ≪≫
        TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left) ≪≫
        (α_
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left))
          (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
            (T.W.inclusionOver Y').left)
          g.left).symm)).app ⟨op L⟩).toFunctor.obj xL⟩ :
            StackPoints (StackOver.twoFibreProduct p g).X) :=
      stackPointsMap_mk _ _ _ _
      rw [hLmap, stepL, ← haz, eZ]
      refine StackPoints.mk_eq_of_pullback_iso hL hazS hL (𝟙 L) πS ?_
      refine (Cat.Hom.toNatIso
        ((StackOver.twoFibreProduct p g).X.toSchPseudofunctor.mapId ⟨op L⟩)).app _ ≪≫ ?_
      refine Limits.CategoricalPullback.mkIso ?_ ?_ ?_
      · simp only [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
        show ((W.W.inclusionOver X).left.app ⟨op L⟩).toFunctor.obj xwL ≅
          (X.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj xaz.obj.fst
        exact (Cat.Hom.toNatIso
          ((W.W.inclusionOver X).left.naturality πS.op.toLoc)).symm.app wzW ≪≫
          (X.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.mapIso (eqToIso hg'fst)
      · simp only [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
        show ((T.W.inclusionOver Y').left.app ⟨op L⟩).toFunctor.obj xtL ≅
          (Y'.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj xaz.obj.snd
        exact (Cat.Hom.toNatIso
          ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).symm.app xt2 ≪≫
          (Cat.Hom.toNatIso
            (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).symm.app _ ≪≫
          eqToIso (congrArg (fun f : L ⟶ azS =>
            (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd) hπS2.symm)
      · have hy : (((StackOver.twoFibreProduct p g).X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.obj xaz.obj).iso.hom =
            (p.left.naturality πS.op.toLoc).hom.toNatTrans.app xaz.obj.fst ≫
              (Y.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.map xaz.obj.iso.hom ≫
              (g.left.naturality πS.op.toLoc).inv.toNatTrans.app xaz.obj.snd := by
          show (((TauCeti.Stack.twoFiberProduct p.left g.left).map
              πS.op.toLoc).toFunctor.obj xaz.obj).iso.hom =
            (p.left.naturality πS.op.toLoc).hom.toNatTrans.app xaz.obj.fst ≫
              (Y.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.map xaz.obj.iso.hom ≫
              (g.left.naturality πS.op.toLoc).inv.toNatTrans.app xaz.obj.snd
          rfl
        have heY : eY = c1 ≪≫ c2 ≪≫ c3 ≪≫ c4 ≪≫ c5 ≪≫ c6a ≪≫ c6b ≪≫ c7 := rfl
        have hc1 : c1.hom = (p.left.app ⟨op L⟩).toFunctor.map
            ((Cat.Hom.toNatIso ((W.W.inclusionOver X).left.naturality πS.op.toLoc)).symm.app wzW).hom := rfl
        have hc2 : c2.hom = (p.left.app ⟨op L⟩).toFunctor.map
            ((X.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.map (eqToIso hg'fst).hom) := rfl
        have hc3 : c3.hom =
            ((Cat.Hom.toNatIso (p.left.naturality πS.op.toLoc)).app xaz.obj.fst).hom := rfl
        have hc4 : c4.hom = (Y.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.map xaz.obj.iso.hom := rfl
        have hc5 : c5.hom =
            ((Cat.Hom.toNatIso (g.left.naturality πS.op.toLoc)).symm.app xaz.obj.snd).hom := rfl
        have hc6a : c6a.hom = (g.left.app ⟨op L⟩).toFunctor.map
            (eqToIso (congrArg (fun f : L ⟶ azS =>
              (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd) hπS2)).hom := rfl
        have hc6b : c6b.hom = (g.left.app ⟨op L⟩).toFunctor.map
            ((Cat.Hom.toNatIso
              (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).app
                xaz.obj.snd).hom := rfl
        have hc7 : c7.hom = (g.left.app ⟨op L⟩).toFunctor.map
            ((Cat.Hom.toNatIso ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).app xt2).hom := rfl
        have heq : (eqToIso (congrArg (fun f : L ⟶ azS =>
              (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd)
              hπS2)).hom ≫
            (eqToIso (congrArg (fun f : L ⟶ azS =>
              (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd)
              hπS2.symm)).hom = 𝟙 _ := by
          rw [← Iso.trans_hom, eqToIso_trans]
          simp
        have hB : ((Cat.Hom.toNatIso
              (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).app
                xaz.obj.snd).hom ≫
            ((Cat.Hom.toNatIso
              (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).symm.app
                (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
                  xaz.obj)).hom = 𝟙 _ :=
          Iso.hom_inv_id _
        have hC : ((Cat.Hom.toNatIso
              ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).app xt2).hom ≫
            ((Cat.Hom.toNatIso
              ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).symm.app xt2).hom =
            𝟙 _ :=
          Iso.hom_inv_id _
        have hB2 : ((Cat.Hom.toNatIso
              (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).app
                xaz.obj.snd).hom ≫
            ((Cat.Hom.toNatIso
              (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).symm.app
                (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
                  xaz.obj)).hom ≫
            (eqToIso (congrArg (fun f : L ⟶ azS =>
              (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd)
                hπS2.symm)).hom =
            (eqToIso (congrArg (fun f : L ⟶ azS =>
              (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd)
                hπS2.symm)).hom := by
          erw [← Category.assoc, hB, Category.id_comp]
        have hC2 : ((Cat.Hom.toNatIso
              ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).app xt2).hom ≫
            ((Cat.Hom.toNatIso
              ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).symm.app xt2).hom ≫
            ((Cat.Hom.toNatIso
              (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).symm.app
                (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
                  xaz.obj)).hom ≫
            (eqToIso (congrArg (fun f : L ⟶ azS =>
              (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd)
                hπS2.symm)).hom =
            ((Cat.Hom.toNatIso
              (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).symm.app
                (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
                  xaz.obj)).hom ≫
            (eqToIso (congrArg (fun f : L ⟶ azS =>
              (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd)
                hπS2.symm)).hom := by
          erw [← Category.assoc, hC, Category.id_comp]
          rfl
        have hhom : ((Cat.Hom.toNatIso
              (p.left.naturality πS.op.toLoc)).app xaz.obj.fst).hom =
            (p.left.naturality πS.op.toLoc).hom.toNatTrans.app xaz.obj.fst := rfl
        have hinv : ((Cat.Hom.toNatIso
              (g.left.naturality πS.op.toLoc)).symm.app xaz.obj.snd).hom =
            (g.left.naturality πS.op.toLoc).inv.toNatTrans.app xaz.obj.snd := rfl
        have htail : (g.left.app ⟨op L⟩).toFunctor.map
              (eqToIso (congrArg (fun f : L ⟶ azS =>
                (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd)
                  hπS2)).hom ≫
            (g.left.app ⟨op L⟩).toFunctor.map
              ((Cat.Hom.toNatIso
                (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).app
                  xaz.obj.snd).hom ≫
            (g.left.app ⟨op L⟩).toFunctor.map
              ((Cat.Hom.toNatIso
                ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).app xt2).hom ≫
            (g.left.app ⟨op L⟩).toFunctor.map
              (((Cat.Hom.toNatIso
                ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).symm.app xt2).hom) ≫
            (g.left.app ⟨op L⟩).toFunctor.map
              (((Cat.Hom.toNatIso
                (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).symm.app
                  (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
                    xaz.obj)).hom) ≫
            (g.left.app ⟨op L⟩).toFunctor.map
              ((eqToIso (congrArg (fun f : L ⟶ azS =>
                (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd)
                  hπS2.symm)).hom) = 𝟙 _ := by
          erw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
            ← Functor.map_comp, ← Functor.map_comp]
          have hinner : (eqToIso (congrArg (fun f : L ⟶ azS =>
                (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd)
                  hπS2)).hom ≫
              ((Cat.Hom.toNatIso
                (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).app
                  xaz.obj.snd).hom ≫
              ((Cat.Hom.toNatIso
                ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).app xt2).hom ≫
              ((Cat.Hom.toNatIso
                ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).symm.app xt2).hom ≫
              ((Cat.Hom.toNatIso
                (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).symm.app
                  (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
                    xaz.obj)).hom ≫
              (eqToIso (congrArg (fun f : L ⟶ azS =>
                (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd)
                  hπS2.symm)).hom = 𝟙 _ := by
            erw [hC2, hB2, heq]
          erw [hinner]
          exact CategoryTheory.Functor.map_id _ _
        rw [hy]
        change (p.left.app ⟨op L⟩).toFunctor.map
              (((Cat.Hom.toNatIso ((W.W.inclusionOver X).left.naturality πS.op.toLoc)).symm.app wzW).hom ≫
                (X.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.map (eqToIso hg'fst).hom) ≫
            (p.left.naturality πS.op.toLoc).hom.toNatTrans.app xaz.obj.fst ≫
              (Y.X.toSchPseudofunctor.map πS.op.toLoc).toFunctor.map xaz.obj.iso.hom ≫
              (g.left.naturality πS.op.toLoc).inv.toNatTrans.app xaz.obj.snd =
          (𝟙 _ ≫ eY.hom ≫ 𝟙 _) ≫ (g.left.app ⟨op L⟩).toFunctor.map
            (((Cat.Hom.toNatIso
                ((T.W.inclusionOver Y').left.naturality p2.op.toLoc)).symm.app xt2 ≪≫
              (Cat.Hom.toNatIso
                (Y'.X.toSchPseudofunctor.mapComp i2.op.toLoc p2.op.toLoc)).symm.app
                  (((StackOver.twoFibreProductSnd p g).left.app ⟨op azS⟩).toFunctor.obj
                    xaz.obj) ≪≫
              eqToIso (congrArg (fun f : L ⟶ azS =>
                (Y'.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xaz.obj.snd)
                  hπS2.symm))).hom
        simp only [Category.id_comp, Category.comp_id]
        simp only [heY, Iso.trans_hom, hc1, hc2,
          Iso.symm_hom, hhom, hinv, Category.assoc]
        erw [Functor.map_comp, Functor.map_comp]
        erw [show (c3 ≪≫ c4 ≪≫ c5 ≪≫ c6a ≪≫ c6b ≪≫ c7).hom =
          c3.hom ≫ c4.hom ≫ c5.hom ≫ c6a.hom ≫ c6b.hom ≫ c7.hom from rfl]
        simp only [hc3, hc4, hc5, hc6a, hc6b, hc7,
          Iso.symm_hom, hhom, hinv, Category.assoc]
        erw [Iso.trans_hom]
        erw [Category.assoc]
        erw [Category.assoc]
        erw [Category.assoc]
        erw [Category.assoc]
        erw [Category.assoc]
        erw [Category.assoc]
        erw [Category.assoc]
        refine Eq.trans ((congrArg₂ CategoryTheory.CategoryStruct.comp (Eq.refl _)
          (congrArg₂ CategoryTheory.CategoryStruct.comp (Eq.refl _)
          (congrArg₂ CategoryTheory.CategoryStruct.comp (Eq.refl _)
          (congrArg₂ CategoryTheory.CategoryStruct.comp (Eq.refl _)
          ((congrArg₂ CategoryTheory.CategoryStruct.comp (Eq.refl _) htail).trans
            (CategoryTheory.Category.comp_id _))))))).symm ?_
        congr
        erw [Functor.map_comp]
        congr
  obtain ⟨wz, h1, h2, h3⟩ := key z hz
  obtain ⟨wz', h4, h5, h6⟩ := key z' hz'
  exact ⟨wz, wz', h1, h4, h2, h5, h3, h6⟩

end HodgeAtoms.Stack
