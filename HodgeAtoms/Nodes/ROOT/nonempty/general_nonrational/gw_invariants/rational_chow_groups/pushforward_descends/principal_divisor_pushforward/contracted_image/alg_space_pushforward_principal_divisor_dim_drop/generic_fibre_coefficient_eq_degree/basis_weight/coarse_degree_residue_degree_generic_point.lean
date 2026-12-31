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
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_whole_target
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import TauCeti.AlgebraicGeometry.Scheme.ClosedPoint
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointCodimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For the reduced-image factorisation `r : D ⟶ V₀`, a codimension-one point
`x` of the generic fibre projecting to the generic point of `D` lifts the
generic point of `B` to a generic field point of `V₀` over the residue field
of the generic point of `B`, forces `D` and `V₀` to have the same dimension,
and has nonzero residue degree over that residue field. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.basis_weight.coarse_degree_residue_degree_generic_point"]
theorem genericFibre_basisWeight_coarseDegreeResidueDegree_genericPoint {K : Type u} [Field K]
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
      (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)
      (Set.range D.1.W.pointsMap)) :
    ∃ rV : StackInGroupoids.Hom
        (schemeStack (Spec (CommRingCat.of ↥(B.residueField (genericPoint B)))))
        V₀.W.toStack,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
          (StackPoints.ofScheme rV
            (IsLocalRing.closedPoint ↥(B.residueField (genericPoint B)))) Set.univ ∧
        Nonempty (((show (schemeStack
              (Spec (CommRingCat.of ↥(B.residueField (genericPoint B))))).toSchPseudofunctor ⟶
            V₀.W.toStack.toSchPseudofunctor from rV) ≫
          (show V₀.W.toStack.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
            (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left)) ≅
          (show (schemeStack
              (Spec (CommRingCat.of ↥(B.residueField (genericPoint B))))).toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
            HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB))) ∧
        D.1.dimension = V₀.dimension ∧
        (yoneda.preimage (e.hom ≫ R.toBase)).residueDegree x.1 ≠ 0 := by
  obtain ⟨W₂, hW₂top, hW₂dim, hgBgen, -, -⟩ :=
    genericFibre_basisWeight_reducedImage_horizontal_wholeTarget k hk M₁ M₂ hM₂
      hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim
  have hHoriz := genericFibre_basisWeight_reducedImage_iff_horizontal k hk M₁ M₂ hM₁ hM₂
    hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack
    hg_eq hg_proper hg_dense R F e hF_proper hq D ⟨W₂, hW₂dim, hk⟩ V₀ r hr hfactor hdense
  obtain ⟨hV₀dim, -, hV₀eq⟩ := hHoriz.mpr ⟨x, hx⟩
  have hV₀top : V₀.W.objects.prop = ⊤ := by rw [hV₀eq]; exact hW₂top
  let φ : StackInGroupoids.Hom
      (schemeStack (Spec (B.residueField (genericPoint B)))) (StackOver.ofAlgSpace M₂).X :=
    HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
  have htop : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.obj T),
      V₀.W.objects.prop T ((φ.app T).toFunctor.obj w) := by
    intro T w
    rw [hV₀top]; trivial
  let rV : StackInGroupoids.Hom
      (schemeStack (Spec (B.residueField (genericPoint B)))) V₀.W.toStack :=
    V₀.W.lift φ htop
  have hcomp : Pseudofunctor.StrongTrans.vcomp rV
      (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left = φ := by
    exact ClosedSubstack.lift_comp_inclusion V₀.W φ htop
  have hptEq : (IsLocalRing.closedPoint ↥(B.residueField (genericPoint B)) : ↥(Spec (B.residueField (genericPoint B)))) =
      genericPoint (Spec (B.residueField (genericPoint B))) := by
    haveI := (isSpecOfField_subsingleton (S := Spec (B.residueField (genericPoint B)))
      ⟨B.residueField (genericPoint B), Field.toIsField _, ⟨Iso.refl _⟩⟩).1
    exact Subsingleton.elim _ _
  have hmap : V₀.W.pointsMap (StackPoints.ofScheme rV
        (IsLocalRing.closedPoint ↥(B.residueField (genericPoint B)))) =
      StackPoints.ofScheme φ (genericPoint (Spec (B.residueField (genericPoint B)))) := by
    have step := stackPointsMap_ofScheme_comp rV
      (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left
      (IsLocalRing.closedPoint ↥(B.residueField (genericPoint B)))
    rw [hcomp] at step
    nth_rewrite 2 [hptEq] at step
    rw [← ClosedSubstack.stackPointsMap_inclusionOver (StackOver.ofAlgSpace M₂) V₀.W]
    exact step
  have hgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
      (StackPoints.ofScheme rV (IsLocalRing.closedPoint ↥(B.residueField (genericPoint B))))
      Set.univ := by
    have hem := ClosedSubstack.pointsMap_embedding V₀.W
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X) :=
      dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X
    have hclosure : closure ({StackPoints.ofScheme rV (IsLocalRing.closedPoint ↥(B.residueField (genericPoint B)))} : Set (dmFiniteTypeProperStacks.points V₀.W.toStack)) = Set.univ := by
      have himg : V₀.W.pointsMap '' ({StackPoints.ofScheme rV (IsLocalRing.closedPoint ↥(B.residueField (genericPoint B)))} : Set (dmFiniteTypeProperStacks.points V₀.W.toStack)) = {V₀.W.pointsMap (StackPoints.ofScheme rV (IsLocalRing.closedPoint ↥(B.residueField (genericPoint B))))} :=
        Set.image_singleton
      rw [hem.closure_eq_preimage_closure_image, himg, hmap, hgBgen.def]
      exact Set.preimage_univ
    exact hclosure
  have hres : (yoneda.preimage (e.hom ≫ R.toBase)).residueDegree x.1 ≠ 0 := by
    obtain ⟨R', F', e', -, hF'dim, -⟩ :=
      normalization_genericFibre_scheme k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open
        hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper hg_dense
    obtain ⟨φRR, -⟩ := space_representation_iso_over_base R R'
    have eFF : yoneda.obj F ≅ yoneda.obj F' := e ≪≫ φRR ≪≫ e'.symm
    have hFF : F ≅ F' := yoneda.preimageIso eFF
    have hFdim : topologicalKrullDim F = 1 := by
      rw [IsHomeomorph.topologicalKrullDim_eq _
        (AlgebraicGeometry.Scheme.homeoOfIso hFF).isHomeomorph, hF'dim]
    have hxclosed : IsClosed ({x.1} : Set F) := by
      rw [← closure_subset_iff_isClosed]
      intro z hz
      by_contra hzx
      have hsp : x.1 ⤳ z := specializes_iff_mem_closure.mpr hz
      have hlt : z < x.1 := by
        refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hsp, fun hge => ?_⟩
        exact hzx (Set.mem_singleton_iff.mpr
          (hsp.antisymm (Scheme.le_iff_specializes.mp hge)).eq.symm)
      have h2 : (2 : ℕ∞) ≤ Order.coheight z := by
        have h := Order.coheight_add_one_le hlt
        rwa [x.2, one_add_one_eq_two] at h
      have hle : (Order.coheight z : WithBot ℕ∞) ≤ 1 :=
        (Stacks.AlgebraicGeometry.coheight_le_topologicalKrullDim z).trans_eq hFdim
      have hle' : Order.coheight z ≤ (1 : ℕ∞) := by exact_mod_cast hle
      exact absurd (le_trans h2 hle') (by decide)
    haveI : IsProper (yoneda.preimage (e.hom ≫ R.toBase)) := hF_proper
    exact Scheme.Hom.residueDegree_ne_zero_of_isClosed _ hxclosed
  refine ⟨rV, hgen, ⟨eqToIso hcomp⟩, D.2.1.trans hV₀dim.symm, hres⟩

end HodgeAtoms.Stack
