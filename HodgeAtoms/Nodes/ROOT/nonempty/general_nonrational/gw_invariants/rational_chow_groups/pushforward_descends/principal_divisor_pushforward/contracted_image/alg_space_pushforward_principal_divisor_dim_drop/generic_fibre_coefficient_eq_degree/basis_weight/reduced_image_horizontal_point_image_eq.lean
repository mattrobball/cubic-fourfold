module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks

public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The projection of a horizontal point of `F` to the normalization maps under the
composite to the target as the point of the generic point of `B`. Step of
`reduced_image_horizontal`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_image_eq"]
theorem genericFibre_basisWeight_reducedImage_horizontal_pointImageEq {K : Type u} [Field K]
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
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (hq : IsProperMorphismDMStacks
      ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
        νM₁.sourceWhole.isFiniteType⟩ hM₂
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack))
    (D : {D : IntegralClosedSubstack νM₁.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (V : {V : IntegralClosedSubstack (StackOver.ofAlgSpace M₂) //
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (V₀ : IntegralClosedSubstack (StackOver.ofAlgSpace M₂))
    (r : StackOver.Hom (D.1.W.toStackOver νM₁.source)
      (V₀.W.toStackOver (StackOver.ofAlgSpace M₂)))
    (hr : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM₁.source D.1)
      (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M₂) V₀) r)
    (hfactor : Nonempty (((show D.1.W.toStack.toSchPseudofunctor ⟶
          V₀.W.toStack.toSchPseudofunctor from r.left) ≫
          (show V₀.W.toStack.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
            (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left)) ≅
        (show D.1.W.toStack.toSchPseudofunctor ⟶ νM₁.source.X.toSchPseudofunctor from
          (D.1.W.inclusionOver νM₁.source).left) ≫
          (show νM₁.source.X.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
            ((show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack)).left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V₀.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
        {y | ∃ a : StackFieldPoint D.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V₀.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (x : {x : F // Order.coheight x = 1})
    (hx : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
      (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1) (Set.range D.1.W.pointsMap)) :
    stackPointsMap (show StackInGroupoids.Hom νM₁.source.X (StackOver.ofAlgSpace M₂).X from
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack).left) (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1) = (@StackPoints.ofScheme (Spec (B.residueField (genericPoint B)))
      (StackOver.ofAlgSpace M₂).X
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) (genericPoint _)) := by
  have hmap : ∀ {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y) {T : Scheme.{u}}
      (y : X.toSchPseudofunctor.obj (.mk (op T))) (t : T),
      stackPointsMap φ (StackPoints.ofObj y t) =
        StackPoints.ofObj ((φ.app ⟨op T⟩).toFunctor.obj y) t := by
    intro X Y φ T y t
    have e2 : stackPointsMap φ (StackPoints.ofObj y t) =
        (Quot.mk _ (⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (φ.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj
            ((X.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj y)⟩ :
          StackFieldPoint Y.toSchPseudofunctor) : StackPoints Y) := by
      rw [StackPoints.ofObj_eq_quot_mk]
      exact stackPointsMap_mk φ _ _ _
    refine e2.trans ?_
    rw [StackPoints.ofObj_eq_quot_mk]
    apply Quot.sound
    exact ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, 𝟙 _, ⟨(Y.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (φ.naturality (T.fromSpecResidueField t).op.toLoc)).app y)⟩⟩
  refine Eq.trans (hmap _ _ _) ?_
  refine Eq.trans (coarseGenericPoint_eq_of_iso _ _
    (R.objOf (e.hom.app (op F) (𝟙 F))).iso x.1) ?_
  refine Eq.trans (StackPoints.ofObj_app_schemeMap _ _ _) ?_
  congr 1
  exact Subsingleton.elim _ _

end HodgeAtoms.Stack
