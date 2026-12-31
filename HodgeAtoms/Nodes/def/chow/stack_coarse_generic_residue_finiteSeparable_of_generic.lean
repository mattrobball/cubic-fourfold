module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import HodgeAtoms.Nodes.«def».chow.etaleAt_pullback_snd_residue_finiteSeparable
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_pullback_etaleAt_of_generic
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.MorphismProperty.Limits
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.CompositionAt
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.CancellationAt

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The residue field at a point over the generic point of the coarse open
`V`, for a chart map factoring the coarse image of the atlas restriction, is
a finite separable extension of the residue field at the generic point: over
`Spec K` the generic gerbe is étale (Stacks Project Tags 06QK, 0DUT, 06QI,
06QJ, 0CJ1), so the base-changed atlas is étale over `K` and its residue
field at a point over `u` is finite separable over `K`. This is a step of
`coarseGenericChartEtaleAt_of_generic`. -/
@[blueprint "stack_coarse_generic_residue_finiteSeparable_of_generic"]
theorem coarseGenericResidueFiniteSeparable_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (hclosure : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (u : U)
    (hu : StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) u = ξ) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let w := (t.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    ∀ (U' : Scheme.{u}) (j : U' ⟶ U) (u' : U') (φ : U' ⟶ V),
      j u' = u → φ u' = genericPoint V → IsOpenImmersion j →
      c.2.2.2.1.app (op U') φ = pt c.1.left.obj
        ((c.2.1.left.app (.mk (op U'))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj w)) →
      letI : Algebra ↥(V.residueField (φ u')) ↥(U'.residueField u') :=
        (φ.residueFieldMap u').hom.toAlgebra
      Module.Finite ↥(V.residueField (φ u')) ↥(U'.residueField u') ∧
        Algebra.IsSeparable ↥(V.residueField (φ u')) ↥(U'.residueField u') := by
  classical
  dsimp only
  intro U' j u' φ hju hφu' hj hchart
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let w := (t.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  haveI : IsOpenImmersion j := hj
  let e : yoneda.obj V ⟶ c.1.left.obj := c.2.2.2.1
  let α : yoneda.obj U ⟶ c.1.left.obj := homOfStrongTrans (t.vcomp c.2.1.left)
  let β : yoneda.obj (Spec (V.residueField (genericPoint V))) ⟶ c.1.left.obj :=
    yoneda.map (V.fromSpecResidueField (genericPoint V)) ≫ e
  have he : (@IsOpenImmersion).presheaf e := c.2.2.2.2.2.2.2.2.2.1
  obtain ⟨P, a, b, hbEt, hconeP, huniv⟩ :=
    coarseGenericPullbackEtale_of_generic X W U t hEtale
  change yoneda.map a ≫ α = yoneda.map b ≫ β at hconeP
  change ∀ (S : Scheme.{u}) (f : S ⟶ U)
      (g : S ⟶ Spec (V.residueField (genericPoint V))),
      yoneda.map f ≫ α = yoneda.map g ≫ β →
      ∃! h : S ⟶ P, h ≫ a = f ∧ h ≫ b = g at huniv
  -- The coarse presheaf map at a morphism `f : S → U` is the coarse point of
  -- the pulled-back atlas object.
  have hkey : ∀ {S : Scheme.{u}} (f : S ⟶ U),
      α.app (op S) f = pt c.1.left.obj
        ((c.2.1.left.app (.mk (op S))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w)) := by
    intro S f
    have hz : ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩) =
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) _).injective
      exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
        (P := yoneda.obj U) f.op.toLoc _).trans (Category.comp_id f)
    have hiso : ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) ≅
        ((t.app (.mk (op S))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩)) :=
      ((Cat.Hom.toNatIso (t.naturality f.op.toLoc)).app ⟨⟨𝟙 U⟩⟩).symm ≪≫
        (t.app (.mk (op S))).toFunctor.mapIso (eqToIso hz)
    have hpt1 : pt c.1.left.obj
          ((c.2.1.left.app (.mk (op S))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w)) =
        pt c.1.left.obj
          ((c.2.1.left.app (.mk (op S))).toFunctor.obj
            ((t.app (.mk (op S))).toFunctor.obj
              (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩))) :=
      hom_eq c.1.left.obj ((c.2.1.left.app (.mk (op S))).toFunctor.mapIso hiso).hom
    have hpt2 : pt c.1.left.obj
          ((c.2.1.left.app (.mk (op S))).toFunctor.obj
            ((t.app (.mk (op S))).toFunctor.obj
              (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩))) =
        α.app (op S) f :=
      (homOfStrongTrans_app (t.vcomp c.2.1.left) (op S) f).symm
    exact (hpt1.trans hpt2).symm
  -- The chart factorisation, as presheaf morphisms.
  have hNat : yoneda.map j ≫ α = yoneda.map φ ≫ e := by
    ext S x
    have hαx : α.app S (x ≫ j) = c.1.left.obj.map x.op (α.app (op U') j) := by
      have h := α.naturality_apply x.op j
      simpa using h
    have hex : e.app S (x ≫ φ) = c.1.left.obj.map x.op (e.app (op U') φ) := by
      have h := e.naturality_apply x.op φ
      simpa using h
    change (ConcreteCategory.hom (α.app S)) (x ≫ j) =
      (ConcreteCategory.hom (e.app S)) (x ≫ φ)
    rw [hαx, hex, hkey j]
    change c.1.left.obj.map x.op (pt c.1.left.obj _) =
      c.1.left.obj.map x.op (c.2.2.2.1.app (op U') φ)
    rw [hchart]
  -- Cancellation for the open immersion `e : V → M` of presheaves.
  have hcancel : ∀ {T : Scheme.{u}} {f₁ f₂ : T ⟶ V},
      yoneda.map f₁ ≫ e = yoneda.map f₂ ≫ e → f₁ = f₂ := by
    intro T f₁ f₂ h
    let g : yoneda.obj T ⟶ c.1.left.obj := yoneda.map f₁ ≫ e
    have hpb' : IsPullback (yoneda.map (he.rep.fst' g)) (yoneda.map (he.rep.snd g)) e g :=
      he.rep.isPullback' g
    have _ : IsOpenImmersion (he.rep.snd g) := he.property_snd g
    let s₁ : T ⟶ he.rep.pullback g :=
      yoneda.preimage (hpb'.lift (yoneda.map f₁) (𝟙 _) (by simp [g]))
    let s₂ : T ⟶ he.rep.pullback g :=
      yoneda.preimage (hpb'.lift (yoneda.map f₂) (𝟙 _) (by simp [g, h]))
    have hs₁₂ : s₁ = s₂ := by
      apply (cancel_mono (he.rep.snd g)).1
      apply yoneda.map_injective
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      have hs₁ : yoneda.map s₁ ≫ yoneda.map (he.rep.snd g) = 𝟙 _ := by
        change yoneda.map (yoneda.preimage _) ≫ _ = _
        rw [yoneda.map_preimage, hpb'.lift_snd]
      have hs₂ : yoneda.map s₂ ≫ yoneda.map (he.rep.snd g) = 𝟙 _ := by
        change yoneda.map (yoneda.preimage _) ≫ _ = _
        rw [yoneda.map_preimage, hpb'.lift_snd]
      exact hs₁.trans hs₂.symm
    apply yoneda.map_injective
    calc yoneda.map f₁ = yoneda.map s₁ ≫ yoneda.map (he.rep.fst' g) := by
          rw [yoneda.map_preimage, hpb'.lift_fst]
      _ = yoneda.map s₂ ≫ yoneda.map (he.rep.fst' g) := by rw [hs₁₂]
      _ = yoneda.map f₂ := by rw [yoneda.map_preimage, hpb'.lift_fst]
  -- Transport between `Spec κ(φ u')` and `Spec κ(η)`.
  let ιφ : Spec (V.residueField (φ u')) ⟶ V := V.fromSpecResidueField (φ u')
  let ιgen : Spec (V.residueField (genericPoint V)) ⟶ V :=
    V.fromSpecResidueField (genericPoint V)
  let κiso : Spec (V.residueField (φ u')) ⟶ Spec (V.residueField (genericPoint V)) :=
    Spec.map (V.residueFieldCongr hφu').inv
  let κinv : Spec (V.residueField (genericPoint V)) ⟶ Spec (V.residueField (φ u')) :=
    Spec.map (V.residueFieldCongr hφu').hom
  have hι : κiso ≫ ιgen = ιφ := by
    have key : Spec.map (V.residueFieldCongr hφu').hom ≫ ιφ = ιgen :=
      AlgebraicGeometry.Scheme.residueFieldCongr_fromSpecResidueField hφu'
    calc κiso ≫ ιgen
        = κiso ≫ (Spec.map (V.residueFieldCongr hφu').hom ≫ ιφ) := by rw [key]
      _ = ιφ := by
          simp only [κiso, ← Category.assoc, ← AlgebraicGeometry.Spec.map_comp,
            CategoryTheory.Iso.hom_inv_id, AlgebraicGeometry.Spec.map_id,
            CategoryTheory.Category.id_comp]
  have hι' : κinv ≫ ιφ = ιgen :=
    AlgebraicGeometry.Scheme.residueFieldCongr_fromSpecResidueField hφu'
  have hκ : κinv ≫ κiso = 𝟙 (Spec (V.residueField (genericPoint V))) := by
    simp only [κinv, κiso, ← AlgebraicGeometry.Spec.map_comp,
      CategoryTheory.Iso.inv_hom_id, AlgebraicGeometry.Spec.map_id]
  have hκ' : κiso ≫ κinv = 𝟙 (Spec (V.residueField (φ u'))) := by
    simp only [κinv, κiso, ← AlgebraicGeometry.Spec.map_comp,
      CategoryTheory.Iso.hom_inv_id, AlgebraicGeometry.Spec.map_id]
  haveI : IsIso κiso := by
    change IsIso (Spec.map (V.residueFieldCongr hφu').inv)
    infer_instance
  haveI : IsIso κinv := by
    change IsIso (Spec.map (V.residueFieldCongr hφu').hom)
    infer_instance
  -- The cone from `Q = U' ×_V Spec κ(η)` to `P`.
  have hconeQ : yoneda.map (Limits.pullback.fst φ ιφ ≫ j) ≫ α =
      yoneda.map (Limits.pullback.snd φ ιφ ≫ κiso) ≫ β := by
    calc yoneda.map (Limits.pullback.fst φ ιφ ≫ j) ≫ α
        = yoneda.map (Limits.pullback.fst φ ιφ) ≫ (yoneda.map j ≫ α) := by
          simp [yoneda.map_comp, Category.assoc]
      _ = yoneda.map (Limits.pullback.fst φ ιφ) ≫ (yoneda.map φ ≫ e) := by
          rw [hNat]
      _ = yoneda.map (Limits.pullback.snd φ ιφ ≫ ιφ) ≫ e := by
          have hw : Limits.pullback.fst φ ιφ ≫ φ =
              Limits.pullback.snd φ ιφ ≫ ιφ :=
            Limits.PullbackCone.condition _
          simp only [← Category.assoc, ← yoneda.map_comp, hw]
      _ = yoneda.map (Limits.pullback.snd φ ιφ ≫ κiso) ≫ β := by
          show yoneda.map (Limits.pullback.snd φ ιφ ≫ ιφ) ≫ e =
            yoneda.map (Limits.pullback.snd φ ιφ ≫ κiso) ≫
              (yoneda.map ιgen ≫ e)
          rw [← hι]
          simp [yoneda.map_comp, Category.assoc]
  obtain ⟨ℓ, ⟨hℓa, hℓb⟩, -⟩ := huniv (Limits.pullback φ ιφ)
    (Limits.pullback.fst φ ιφ ≫ j) (Limits.pullback.snd φ ιφ ≫ κiso) hconeQ
  -- `ℓ : Q → P` is the pullback of the open immersion `j` along `a`.
  have hpb : IsPullback (Limits.pullback.fst φ ιφ) ℓ j a := by
    have hconeS : ∀ {S : Scheme.{u}} (s₁ : S ⟶ U') (s₂ : S ⟶ P),
        s₁ ≫ j = s₂ ≫ a → yoneda.map (s₂ ≫ a) ≫ α = yoneda.map (s₂ ≫ b) ≫ β := by
      intro S s₁ s₂ hs
      calc yoneda.map (s₂ ≫ a) ≫ α = yoneda.map s₂ ≫ (yoneda.map a ≫ α) := by
            simp [yoneda.map_comp, Category.assoc]
        _ = yoneda.map s₂ ≫ (yoneda.map b ≫ β) := by rw [hconeP]
        _ = yoneda.map (s₂ ≫ b) ≫ β := by simp [yoneda.map_comp, Category.assoc]
    have hcompat : ∀ s : Limits.PullbackCone j a,
        s.fst ≫ φ = ((s.snd ≫ b) ≫ κinv) ≫ ιφ := by
      intro s
      apply hcancel
      calc yoneda.map (s.fst ≫ φ) ≫ e
          = yoneda.map s.fst ≫ (yoneda.map φ ≫ e) := by
            simp [yoneda.map_comp, Category.assoc]
        _ = yoneda.map s.fst ≫ (yoneda.map j ≫ α) := by rw [← hNat]
        _ = yoneda.map (s.snd ≫ a) ≫ α := by
            rw [← Category.assoc, ← yoneda.map_comp, s.condition]
        _ = yoneda.map ((s.snd ≫ b) ≫ κinv ≫ ιφ) ≫ e := by
            rw [hconeS s.fst s.snd s.condition]
            show yoneda.map (s.snd ≫ b) ≫ (yoneda.map ιgen ≫ e) =
              yoneda.map ((s.snd ≫ b) ≫ κinv ≫ ιφ) ≫ e
            have h2 : yoneda.map κinv ≫ yoneda.map ιφ = yoneda.map ιgen := by
              rw [← yoneda.map_comp, hι']
            calc yoneda.map (s.snd ≫ b) ≫ (yoneda.map ιgen ≫ e)
                = yoneda.map (s.snd ≫ b) ≫
                    ((yoneda.map κinv ≫ yoneda.map ιφ) ≫ e) := by rw [h2]
              _ = yoneda.map ((s.snd ≫ b) ≫ κinv ≫ ιφ) ≫ e := by
                  simp [yoneda.map_comp, Category.assoc]
    refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hℓa.symm
      (fun s => Limits.pullback.lift s.fst ((s.snd ≫ b) ≫ κinv) (hcompat s))
      ?_ ?_ ?_)
    · intro s
      exact Limits.pullback.lift_fst _ _ _
    · intro s
      apply (huniv s.pt (s.snd ≫ a) (s.snd ≫ b) (hconeS s.fst s.snd s.condition)).unique
      · refine ⟨?_, ?_⟩
        · simp [Category.assoc, hℓa, Limits.pullback.lift_fst, s.condition]
        · calc (Limits.pullback.lift s.fst ((s.snd ≫ b) ≫ κinv) (hcompat s) ≫ ℓ) ≫ b
              = (Limits.pullback.lift s.fst ((s.snd ≫ b) ≫ κinv) (hcompat s) ≫
                  Limits.pullback.snd φ ιφ) ≫ κiso := by
                simp [Category.assoc, hℓb]
            _ = ((s.snd ≫ b) ≫ κinv) ≫ κiso := by
                rw [Limits.pullback.lift_snd]
            _ = s.snd ≫ b := by rw [Category.assoc, hκ, Category.comp_id]
      · exact ⟨rfl, rfl⟩
    · intro s h hfst hsnd
      apply Limits.pullback.hom_ext
      · exact hfst.trans (Limits.pullback.lift_fst _ _ _).symm
      · apply (cancel_mono κiso).1
        calc (h ≫ Limits.pullback.snd φ ιφ) ≫ κiso
            = (h ≫ ℓ) ≫ b := by rw [Category.assoc, Category.assoc, ← hℓb]
          _ = s.snd ≫ b := congrArg (· ≫ b) hsnd
          _ = ((s.snd ≫ b) ≫ κinv) ≫ κiso := by
              rw [Category.assoc, hκ, Category.comp_id]
          _ = (Limits.pullback.lift s.fst ((s.snd ≫ b) ≫ κinv) (hcompat s) ≫
                Limits.pullback.snd φ ιφ) ≫ κiso := by
              rw [Limits.pullback.lift_snd]
  haveI hℓopen : IsOpenImmersion ℓ :=
    CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hj
  -- The point of `Q` over `u'`.
  have hcompat0 : U'.fromSpecResidueField u' ≫ φ =
      Spec.map (φ.residueFieldMap u') ≫ ιφ := by
    show U'.fromSpecResidueField u' ≫ φ =
      Spec.map (φ.residueFieldMap u') ≫ V.fromSpecResidueField (φ u')
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ u').symm
  let p : ↥(Limits.pullback φ ιφ) :=
    (Limits.pullback.lift (U'.fromSpecResidueField u')
      (Spec.map (φ.residueFieldMap u')) hcompat0) (IsLocalRing.closedPoint _)
  have hp : Limits.pullback.fst φ ιφ p = u' := by
    have h := congrArg
      (fun m : Spec (U'.residueField u') ⟶ U' => m (IsLocalRing.closedPoint _))
      (Limits.pullback.lift_fst (U'.fromSpecResidueField u')
        (Spec.map (φ.residueFieldMap u')) hcompat0)
    exact h.trans (Scheme.fromSpecResidueField_apply u' (IsLocalRing.closedPoint _))
  have hEtℓb : Stacks.AlgebraicGeometry.EtaleAt (ℓ ≫ b) p := by
    haveI : Etale ℓ := inferInstance
    exact Stacks.AlgebraicGeometry.etaleAt_comp ℓ b
      ((Stacks.AlgebraicGeometry.etale_iff_forall_etaleAt ℓ).mp inferInstance p)
      ((Stacks.AlgebraicGeometry.etale_iff_forall_etaleAt b).mp hbEt _)
  have hEt : Stacks.AlgebraicGeometry.EtaleAt (Limits.pullback.snd φ ιφ) p := by
    refine Stacks.AlgebraicGeometry.etaleAt_of_comp_right (Limits.pullback.snd φ ιφ) κiso ?_ ?_
    · rw [← hℓb]; exact hEtℓb
    · exact (Stacks.AlgebraicGeometry.etale_iff_forall_etaleAt κiso).mp (by infer_instance) _
  exact etaleAtPullbackSnd_finiteSeparable_residueField φ u' p hp hEt

end HodgeAtoms.Stack
