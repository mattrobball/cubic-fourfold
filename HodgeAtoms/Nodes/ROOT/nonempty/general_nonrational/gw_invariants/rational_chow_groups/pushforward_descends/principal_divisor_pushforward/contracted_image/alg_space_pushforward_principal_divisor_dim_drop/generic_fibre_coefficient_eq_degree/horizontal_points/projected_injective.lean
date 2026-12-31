module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import TauCeti.AlgebraicGeometry.Morphisms.ResidueFieldFactorization
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The projection of F to the normalization is injective on points: a point of the
represented 2-fibre product is determined by its first projection, since the second
projection lies over the single point of Spec K(B) and the target is an algebraic space. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.horizontal_points.projected_injective"]
theorem genericFibre_projectedInjective {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase))) :
    ∀ x y : {x : F // Order.coheight x = 1},
      (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1) =
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst y.1) → x = y := by
  intro x y hxy
  classical
  let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
  let ttr : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
  let fcomp := Pseudofunctor.StrongTrans.vcomp iν.left gStack.left
  let ξ : R.space.obj (op F) := e.hom.app (op F) (𝟙 F)
  let O := R.objOf ξ
  have h1 := StackPoints.ofObj_eq_quot_mk O.fst x.1
  have h2 := StackPoints.ofObj_eq_quot_mk O.fst y.1
  have hxy' := h1.symm.trans (hxy.trans h2)
  obtain ⟨L, hL, i, j, ⟨efst⟩⟩ := stackPoints_exact.mp hxy'
  let φx : L ⟶ F := i ≫ F.fromSpecResidueField x.1
  let φy : L ⟶ F := j ≫ F.fromSpecResidueField y.1
  have efst' : ((νM₁.source.X.toSchPseudofunctor.map φx.op.toLoc).toFunctor.obj O.fst) ≅
      ((νM₁.source.X.toSchPseudofunctor.map φy.op.toLoc).toFunctor.obj O.fst) :=
    (Cat.Hom.toNatIso (νM₁.source.X.toSchPseudofunctor.mapComp
        (F.fromSpecResidueField x.1).op.toLoc i.op.toLoc)).app O.fst ≪≫ efst ≪≫
      ((Cat.Hom.toNatIso (νM₁.source.X.toSchPseudofunctor.mapComp
        (F.fromSpecResidueField y.1).op.toLoc j.op.toLoc)).app O.fst).symm
  let Cx := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ φx.op).obj O
  let Cy := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ φy.op).obj O
  let sndmap : F ⟶ Spec (B.residueField (genericPoint B)) := R.toBase.app (op F) ξ
  let α : L ⟶ Spec (B.residueField (genericPoint B)) := φx ≫ sndmap
  let β : L ⟶ Spec (B.residueField (genericPoint B)) := φy ≫ sndmap
  let φ0 : Spec (B.residueField (genericPoint B)) ⟶ B :=
    B.fromSpecResidueField (genericPoint B)
  have hptO : pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) O.snd = sndmap :=
    (R.toBase_app (op F) ξ).symm
  have hptCx : pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) Cx.snd = α := rfl
  have hptCy : pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) Cy.snd = β := rfl
  have hptM2 := hom_eq M₂.left.obj
    (Cx.iso.inv ≫ (fcomp.app ⟨op L⟩).toFunctor.map efst'.hom ≫ Cy.iso.hom)
  have hptB : ∀ s : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.obj
        ⟨op L⟩,
      pt M₂.left.obj ((ttr.app ⟨op L⟩).toFunctor.obj s) =
        (yoneda.map φ0 ≫ jB).app (op L)
          (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) s) :=
    fun s => rfl
  have hjBpt : jB.app (op L) (α ≫ φ0) = jB.app (op L) (β ≫ φ0) := by
    have e1 := hptB Cx.snd
    have e2 := hptB Cy.snd
    rw [hptCx] at e1
    rw [hptCy] at e2
    exact e1.symm.trans (hptM2.trans e2)
  have hmor : yoneda.map (α ≫ φ0) ≫ jB = yoneda.map (β ≫ φ0) ≫ jB := by
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_apply, NatTrans.comp_app]
    simpa using hjBpt
  have cancel_jB : ∀ {f₁ f₂ : L ⟶ B}, yoneda.map f₁ ≫ jB = yoneda.map f₂ ≫ jB → f₁ = f₂ := by
    intro f₁ f₂ h
    let g : yoneda.obj L ⟶ M₂.left.obj := yoneda.map f₁ ≫ jB
    have hpb : IsPullback (yoneda.map (hjB_open.rep.fst' g)) (yoneda.map (hjB_open.rep.snd g)) jB g :=
      hjB_open.rep.isPullback' g
    have _ : IsOpenImmersion (hjB_open.rep.snd g) := hjB_open.property_snd g
    let s₁ : L ⟶ hjB_open.rep.pullback g :=
      yoneda.preimage (hpb.lift (yoneda.map f₁) (𝟙 _) (by simp [g]))
    let s₂ : L ⟶ hjB_open.rep.pullback g :=
      yoneda.preimage (hpb.lift (yoneda.map f₂) (𝟙 _) (by simp [g, h]))
    have hs₁₂ : s₁ = s₂ := by
      apply (cancel_mono (hjB_open.rep.snd g)).1
      apply yoneda.map_injective
      rw [Functor.map_comp, Functor.map_comp]
      have hs₁ : yoneda.map s₁ ≫ yoneda.map (hjB_open.rep.snd g) = 𝟙 _ := by
        change yoneda.map (yoneda.preimage _) ≫ _ = _
        rw [yoneda.map_preimage, hpb.lift_snd]
      have hs₂ : yoneda.map s₂ ≫ yoneda.map (hjB_open.rep.snd g) = 𝟙 _ := by
        change yoneda.map (yoneda.preimage _) ≫ _ = _
        rw [yoneda.map_preimage, hpb.lift_snd]
      exact hs₁.trans hs₂.symm
    apply yoneda.map_injective
    calc yoneda.map f₁ = yoneda.map s₁ ≫ yoneda.map (hjB_open.rep.fst' g) := by
          rw [yoneda.map_preimage, hpb.lift_fst]
      _ = yoneda.map s₂ ≫ yoneda.map (hjB_open.rep.fst' g) := by rw [hs₁₂]
      _ = yoneda.map f₂ := by rw [yoneda.map_preimage, hpb.lift_fst]
  have hαφ : α ≫ φ0 = β ≫ φ0 := cancel_jB hmor
  haveI : IsReduced L := by
    obtain ⟨Kc, hKc, ⟨eL⟩⟩ := hL
    letI : Field Kc := hKc.toField
    exact isReduced_of_isOpenImmersion eL.hom
  have hfα : ∀ t : L, (α ≫ φ0) t = genericPoint B := by
    intro t
    show (α ≫ B.fromSpecResidueField (genericPoint B)) t = genericPoint B
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hαβ : α = β :=
    (Scheme.Hom.eq_toSpecResidueField (α ≫ φ0) hfα rfl).trans
      (Scheme.Hom.eq_toSpecResidueField (α ≫ φ0) hfα hαφ.symm).symm
  have hsnd_eq : Cx.snd = Cy.snd := by
    apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op L)).injective
    exact hptCx.trans (hαβ.trans hptCy.symm)
  have hesnd : Cx.snd ≅ Cy.snd := eqToIso hsnd_eq
  haveI : CategoryTheory.IsDiscrete
      ↑((StackOver.ofAlgSpace M₂).toOver.left.toSchPseudofunctor.obj ⟨op L⟩) :=
    TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
  have hCP : Cx ≅ Cy :=
    Limits.CategoricalPullback.mkIso efst' hesnd (by
      exact @Subsingleton.elim _ (CategoryTheory.IsDiscrete.subsingleton _ _) _ _)
  have hpt : R.pointOf Cx = R.pointOf Cy := (R.pointOf_eq_iff).2 ⟨hCP⟩
  have hrx : R.pointOf Cx = R.space.map φx.op ξ :=
    (R.pointOf_restrict φx.op O).trans (congrArg (R.space.map φx.op) (R.pointOf_objOf ξ))
  have hry : R.pointOf Cy = R.space.map φy.op ξ :=
    (R.pointOf_restrict φy.op O).trans (congrArg (R.space.map φy.op) (R.pointOf_objOf ξ))
  have hptL : R.space.map φx.op ξ = R.space.map φy.op ξ := hrx.symm.trans (hpt.trans hry)
  have hnat : ∀ ψ : L ⟶ F, R.space.map ψ.op ξ = e.hom.app (op L) ψ := by
    intro ψ
    show R.space.map ψ.op (e.hom.app (op F) (𝟙 F)) = e.hom.app (op L) ψ
    have h := e.hom.naturality_apply ψ.op (𝟙 F)
    simpa using h.symm
  have happeq : e.hom.app (op L) φx = e.hom.app (op L) φy := by
    rw [← hnat φx, ← hnat φy]
    exact hptL
  have hφ : φx = φy := by
    have h2 := congrArg (e.inv.app (op L)) happeq
    simpa using h2
  obtain ⟨ptL⟩ := (isSpecOfField_subsingleton hL).2
  have hptx : φx ptL = x.1 := by
    show (i ≫ F.fromSpecResidueField x.1) ptL = x.1
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hpty : φy ptL = y.1 := by
    show (j ≫ F.fromSpecResidueField y.1) ptL = y.1
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  exact Subtype.ext (by rw [← hptx, ← hpty, hφ])

end HodgeAtoms.Stack
