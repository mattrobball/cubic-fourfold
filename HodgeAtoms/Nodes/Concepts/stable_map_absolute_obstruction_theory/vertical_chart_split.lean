module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
/-- An étale trivialization of the associated bundle over the scheme base
splits the cotangent comparison after pullback to the target chart. -/
theorem verticalTargetChartSplit
    {Y B S X V : Scheme.{u}} (p : Y ⟶ B) (b : B ⟶ S) (f : Y ⟶ S) (hf : p ≫ b = f)
    (g : X ⟶ S) (v : V ⟶ B) [Etale v] [Flat b]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsAlgebraicStack (schemeStack B))
    (hS : IsAlgebraicStack (schemeStack S))
    (A : RelativeDmCotangentPresentation (schemeStackMap f))
    (P : RelativeDmCotangentPresentation (schemeStackMap p))
    (e : 𝟙 (schemeStack Y).toSchPseudofunctor ≫ schemeStackMap f ≅
      schemeStackMap p ≫ schemeStackMap b)
    (z : pullback g (v ≫ b) ≅ pullback p v)
    (hz : z.hom ≫ pullback.snd p v = pullback.snd g (v ≫ b)) :
    let q := (dmDerivedPullbackIdentityIso (schemeStack Y) hY).inv.app
        (A.cotangentObject hY hS) ≫
      (RelativeDmCotangentDescent hY hY hS hB (schemeStackMap f) (schemeStackMap p)
        (𝟙 _) (schemeStackMap b) e A P).val
    IsSplitEpi ((dmStackDerivedPullback (schemeStackMap (pullback.fst p v)) hY
      (schemeStack_isDeligneMumford _)).map q) := by
  intro q
  let t := pullback.fst p v
  let r := z.inv ≫ pullback.fst g (v ≫ b)
  let s := pullback.snd p v
  have hp : IsPullback r s g (v ≫ b) :=
    (IsPullback.of_hasPullback g (v ≫ b)).of_iso z (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [r]) (by simpa only [Iso.refl_hom, Category.comp_id] using hz.symm)
      (by simp) (by simp)
  obtain ⟨sq, hs⟩ := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback p v)
  obtain ⟨prod, hprod⟩ := schemePullbackIsTwoCartesian hp
  let hT := schemeStack_isDeligneMumford (pullback p v)
  let hX := schemeStack_isDeligneMumford X
  let hV := (schemeStack_isDeligneMumford V).isAlgebraicStack
  have eq : s ≫ v ≫ b = t ≫ f := by
    rw [← hf, ← Category.assoc, ← Category.assoc, show s ≫ v = t ≫ p from
      (pullback.condition (f := p) (g := v)).symm]
  have hspl := relativeDmCotangentDescent_split_etale hY hT hX hB hV hS
    (schemeStackMap p) (schemeStackMap f) (schemeStackMap b)
    (schemeStackMap s) (schemeStackMap (t ≫ f)) (schemeStackMap (v ≫ b))
    (schemeStackMap t) (schemeStackMap v) (schemeStackMap g) (schemeStackMap r)
    (schemeStackMap_representableEtale t) (schemeStackMap_representableFlat v)
    (schemeStackMap_representableFlat (v ≫ b))
    (TwoCartesianSquareAt.mk sq hs.1 hs.2.1 hs.2.2)
    (TwoCartesianSquareAt.mk prod hprod.1 hprod.2.1 hprod.2.2) e
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap (t ≫ f)) ≪≫ (schemeStackMapCompIso s (v ≫ b) _ eq).symm)
    (schemeStackMapCompIso t f _ rfl ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap (t ≫ f))).symm)
    (schemeStackMapCompIso v b _ rfl ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap (v ≫ b))).symm)
    (RelativeDmCotangentPresentation.ofSmoothAtlas hX hS (schemeStackSmoothAtlas S)) A P
    (RelativeDmCotangentPresentation.ofSmoothAtlas hT hS (schemeStackSmoothAtlas S))
    (RelativeDmCotangentPresentation.ofSmoothAtlas hT hV (schemeStackSmoothAtlas V))
  unfold q
  rw [CategoryTheory.Functor.map_comp]
  infer_instance

end HodgeAtoms.Stack
