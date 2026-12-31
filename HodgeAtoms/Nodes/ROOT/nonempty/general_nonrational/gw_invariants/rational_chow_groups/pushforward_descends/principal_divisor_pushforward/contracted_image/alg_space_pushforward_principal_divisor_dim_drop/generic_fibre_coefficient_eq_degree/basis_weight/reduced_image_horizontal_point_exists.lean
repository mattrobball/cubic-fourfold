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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.integral_closed_carrier_eq_of_point_range
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.source_dimension_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_whole_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme
import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ReducedFibreCurveSolution
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Restricting an object of a stack along a scheme morphism and then taking the point at
`s` gives the point of the original object at the image point. -/
private theorem ofObj_map {X : StackInGroupoids.{u}} {T S : Scheme.{u}} (π : S ⟶ T)
    (y : X.toSchPseudofunctor.obj (.mk (op T))) (s : S) :
    StackPoints.ofObj ((X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj y) s =
      StackPoints.ofObj y (π s) :=
  stackPoints_ofObj_pointTrans y (ULift.up (Discrete.mk π)) s

/-- At a point of a field spectrum, the point of an object is the class of that object as a
field point. -/
private theorem ofObj_fieldPoint {X : StackInGroupoids.{u}} {L : Scheme.{u}}
    (hL : IsSpecOfField L) (y : X.toSchPseudofunctor.obj (.mk (op L))) (t : L) :
    StackPoints.ofObj y t =
      (Quot.mk _ (⟨L, hL, y⟩ : StackFieldPoint X.toSchPseudofunctor) : StackPoints X) := by
  rw [StackPoints.ofObj_eq_quot_mk]
  refine stackPoints_exact.2 ⟨Spec (L.residueField t),
    ⟨L.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, L.fromSpecResidueField t, ⟨?_⟩⟩
  exact X.toSchPseudofunctor.idIso _


/-- Generic point lift: if `R` represents the 2-fibre product of `f : X ⟶ Y` with
`t : h_U ⟶ Y` by the presheaf of a scheme `F`, every point of `X` whose image in `Y` is the
point of `t` at `u₀` is the projection of a point of `F`. -/
private theorem spaceRep_pointLift {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y) {U : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack U) Y)
    (R : SpaceRep f t) (F : Scheme.{u}) (e : yoneda.obj F ≅ R.space)
    (η : StackPoints X) (u₀ : U)
    (hη : stackPointsMap f η = StackPoints.ofScheme t u₀) :
    ∃ x : F, StackPoints.ofObj (R.objOf (e.hom.app (op F) (𝟙 F))).fst x = η := by
  obtain ⟨⟨S, hS, x⟩, rfl⟩ := StackPoints.exists_rep η
  rw [StackPoints.mk_eq_quot_mk] at hη ⊢
  rw [stackPointsMap_mk, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk] at hη
  obtain ⟨L, hL, i, j, ⟨he⟩⟩ := stackPoints_exact.1 hη
  let c₀ : Y.toSchPseudofunctor.obj (.mk (op U)) :=
    (t.app ⟨op U⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  let jj : L ⟶ U := j ≫ U.fromSpecResidueField u₀
  have step1 : (f.app ⟨op L⟩).toFunctor.obj
        ((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x) ≅
      (Y.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj ((f.app ⟨op S⟩).toFunctor.obj x) :=
    (Cat.Hom.toNatIso (f.naturality i.op.toLoc)).app x
  have step2 : (Y.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
        ((Y.toSchPseudofunctor.map (U.fromSpecResidueField u₀).op.toLoc).toFunctor.obj c₀) ≅
      (Y.toSchPseudofunctor.map jj.op.toLoc).toFunctor.obj c₀ :=
    (Y.toSchPseudofunctor.compIso (U.fromSpecResidueField u₀).op j.op jj.op rfl c₀).symm
  have step3 : (Y.toSchPseudofunctor.map jj.op.toLoc).toFunctor.obj c₀ ≅
      (t.app ⟨op L⟩).toFunctor.obj
        (((schemeStack U).toSchPseudofunctor.map jj.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) :=
    ((Cat.Hom.toNatIso (t.naturality jj.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)).symm
  let c : CategoryTheory.Limits.CategoricalPullback (f.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
    ⟨(X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x,
      ((schemeStack U).toSchPseudofunctor.map jj.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩),
      step1 ≪≫ he ≪≫ step2 ≪≫ step3⟩
  let π : L ⟶ F := e.inv.app (op L) (R.pointOf c)
  have hyL : R.space.map π.op (e.hom.app (op F) (𝟙 F)) = R.pointOf c := by
    rw [← e.hom.naturality_apply π.op (𝟙 F)]
    have h2 : (yoneda.obj F).map π.op (𝟙 F) = π := by simp
    rw [h2]
    have h := congrArg (fun m => (ConcreteCategory.hom (m.app (op L))) (R.pointOf c)) e.inv_hom_id
    simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply,
      ConcreteCategory.id_apply] at h
    exact h
  have eiso : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t π.op).obj
      (R.objOf (e.hom.app (op F) (𝟙 F))) ≅ c :=
    Classical.choice ((R.pointOf_eq_iff).1 (by
      rw [R.pointOf_restrict, R.pointOf_objOf, hyL]))
  have hfst : (X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj
        (R.objOf (e.hom.app (op F) (𝟙 F))).fst ≅ c.fst :=
    ⟨eiso.hom.fst, eiso.inv.fst,
        congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst eiso.hom_inv_id,
        congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst eiso.inv_hom_id⟩
  obtain ⟨ptL⟩ : Nonempty L := (isSpecOfField_subsingleton hL).2
  refine ⟨π ptL, ?_⟩
  exact (ofObj_map π _ ptL).symm.trans
    ((coarseGenericPoint_eq_of_iso _ _ hfst ptL).trans
      ((ofObj_fieldPoint hL _ ptL).trans
        ((stackPoints_exact (A := X)).2 ⟨L, hL, 𝟙 _, i,
          ⟨X.toSchPseudofunctor.idIso _⟩⟩)))

/-- The point map `T → |X|` of an object of `X` over a scheme `T` is continuous. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists.0.HodgeAtoms.Stack.ofObj_continuous"]
theorem ofObj_continuous {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (y : X.toSchPseudofunctor.obj (.mk (op T))) :
    @Continuous T (dmFiniteTypeProperStacks.points X) _
      (dmFiniteTypeProperStacks.pointsTopology X) (StackPoints.ofObj y) := by
  let p : StackInGroupoids.Hom (schemeStack T) X :=
    (StackInGroupoids.yonedaEquiv T X).inverse.obj y
  have hp : StackPoints.ofObj y = StackPoints.ofScheme p := by
    funext s
    rw [StackPoints.ofScheme_eq_ofObj, yonedaEquiv_inverse_obj, ofObj_map]
    rfl
  rw [hp]
  exact @continuous_def _ _ _ (StackPoints.instTopologicalSpace X) _ |>.2
    fun s hs => (StackPoints.isOpen_iff_ofScheme.1 hs) T p

/-- If a generic point of `D` maps under the composite from the normalization to the
target to the point of the generic point of `B`, then there is a codimension-one point
of `F` projecting to that generic point of `D`. Step of `reduced_image_horizontal`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists"]
theorem genericFibre_basisWeight_reducedImage_horizontal_pointExists {K : Type u} [Field K]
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
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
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
    (F : Scheme.{u}) [AlgebraicGeometry.IsIntegral F] (e : yoneda.obj F ≅ R.space)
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
    (ξ : dmFiniteTypeProperStacks.points νM₁.source.X)
    (hξgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X) ξ
      (Set.range D.1.W.pointsMap))
    (hξB : stackPointsMap (show StackInGroupoids.Hom νM₁.source.X (StackOver.ofAlgSpace M₂).X from
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack).left) ξ = (@StackPoints.ofScheme (Spec (B.residueField (genericPoint B)))
      (StackOver.ofAlgSpace M₂).X
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) (genericPoint _))) :
    ∃ x : {x : F // Order.coheight x = 1},
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1) (Set.range D.1.W.pointsMap) := by
  -- The composite from the normalization to the target, as a morphism of stacks.
  let qT : StackInGroupoids.Hom νM₁.source.X (StackOver.ofAlgSpace M₂).X :=
    (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
        νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
        gStack).left
  let tB : StackInGroupoids.Hom (schemeStack (Spec (B.residueField (genericPoint B))))
      (StackOver.ofAlgSpace M₂).X :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
  let y := (R.objOf (e.hom.app (op F) (𝟙 F))).fst
  -- Every point of the normalization over the generic point of `B` lifts to `F`.
  have hLift : ∀ η : StackPoints νM₁.source.X,
      stackPointsMap qT η = StackPoints.ofScheme tB (genericPoint _) →
      ∃ x : F, StackPoints.ofObj y x = η :=
    fun η hη => spaceRep_pointLift _ tB R F e η (genericPoint _) hη
  obtain ⟨x0, hx0⟩ := hLift ξ hξB
  have hdimF : topologicalKrullDim F = 1 := by
    obtain ⟨R', F', e', -, hdim', -⟩ := normalization_genericFibre_scheme k hk M₁ M₂ hM₁ hM₂
      hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq
      hg_proper hg_dense
    obtain ⟨φ, -⟩ := spaceRep_space_iso R R'
    let iF : F ≅ F' := Yoneda.fullyFaithful.preimageIso (e ≪≫ φ ≪≫ e'.symm)
    rw [← hdim']
    exact IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso iF).isHomeomorph
  have hxne : x0 ≠ genericPoint F := by
    intro hx0g
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points νM₁.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology νM₁.source.X
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X) :=
      dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X
    obtain ⟨W₂, -, -, hgBgen, -, huniq⟩ :=
      genericFibre_basisWeight_reducedImage_horizontal_wholeTarget k hk M₁ M₂ hM₂ hM₂_int
        B jB hB_ne hjB_open hjB_dense hB_dim
    -- the point space of the normalization is irreducible, with a generic point `η₀`
    have hrangeW : Set.range νM₁.sourceWhole.W.pointsMap = Set.univ :=
      Set.range_eq_univ.mpr (ClosedSubstack.pointsMap_surjective_of_objects_top
        νM₁.sourceWhole.W νM₁.source_is_whole)
    have hirr : IsIrreducible (Set.univ : Set (dmFiniteTypeProperStacks.points νM₁.source.X)) := by
      let _ : TopologicalSpace (dmFiniteTypeProperStacks.points νM₁.sourceWhole.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology νM₁.sourceWhole.W.toStack
      have : IrreducibleSpace (dmFiniteTypeProperStacks.points νM₁.sourceWhole.W.toStack) :=
        νM₁.sourceWhole.irreducible
      rw [← hrangeW, ← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _
        (ClosedSubstack.pointsMap_embedding νM₁.sourceWhole.W).continuous.continuousOn
    have : QuasiSober (dmFiniteTypeProperStacks.points νM₁.source.X) :=
      stackPoints_quasiSober νM₁.source ⟨νM₁.sourceWhole.isDeligneMumford,
        νM₁.sourceWhole.isSeparated, νM₁.sourceWhole.isFiniteType⟩
    obtain ⟨η₀, hη₀⟩ := QuasiSober.sober hirr isClosed_univ
    -- `η₀` maps to the generic point of the target
    obtain ⟨φq, hφcont, hφmk⟩ := stackPoints_map_continuous qT
    have hφ : stackPointsMap qT = φq := by
      funext z
      obtain ⟨⟨S, hS, x⟩, rfl⟩ := StackPoints.exists_rep z
      rw [StackPoints.mk_eq_quot_mk, stackPointsMap_mk]
      exact (hφmk ⟨S, hS, x⟩).symm
    have hspec : stackPointsMap qT η₀ ⤳ stackPointsMap qT ξ := by
      rw [hφ]
      exact (hη₀.specializes (Set.mem_univ ξ)).map hφcont
    rw [hξB] at hspec
    have hgen2 : IsGenericPoint (stackPointsMap qT η₀) Set.univ := by
      have hb : closure {StackPoints.ofScheme tB (genericPoint _)} = Set.univ := hgBgen
      show closure {stackPointsMap qT η₀} = Set.univ
      exact Set.eq_univ_of_univ_subset (hb ▸ hspec.closure_subset)
    obtain ⟨x1, hx1⟩ := hLift η₀ (huniq hgen2 hgBgen)
    -- if `x0` were generic, `η₀` would lie in the closed image of `D`
    have hspec2 : ξ ⤳ η₀ := by
      rw [← hx0, ← hx1, hx0g]
      exact (genericPoint_specializes x1).map (ofObj_continuous y)
    have hZclosed : IsClosed (Set.range D.1.W.pointsMap) :=
      ClosedSubstack.pointsMap_isClosed_range D.1.W
    have hη₀Z : η₀ ∈ Set.range D.1.W.pointsMap := hspec2.mem_closed hZclosed hξgen.mem
    have hZuniv : Set.range D.1.W.pointsMap = Set.univ := by
      have hη₀' : closure {η₀} = Set.univ := hη₀
      exact Set.eq_univ_of_univ_subset
        (hη₀' ▸ closure_minimal (Set.singleton_subset_iff.2 hη₀Z) hZclosed)
    have hDW : D.1 = νM₁.sourceWhole := integralClosedSubstack_eq_of_W_eq
      (integralClosedCarrier_eq_of_pointRange _ _ (hZuniv.trans hrangeW.symm))
    have h1 := D.2.1
    have hk1 : 0 ≤ k + 1 := by omega
    rw [hDW, source_dimension_eq _ _ νM₁, hMW₁_dim] at h1
    simp only [hk1, ↓reduceIte] at h1
    have h2 : (k + 1).toNat = k.toNat := by exact_mod_cast h1
    omega
  exact ⟨⟨x0, Stacks.AlgebraicGeometry.coheight_eq_one_of_ne_genericPoint F hdimF hxne⟩,
    hx0.symm ▸ hξgen⟩

end HodgeAtoms.Stack
