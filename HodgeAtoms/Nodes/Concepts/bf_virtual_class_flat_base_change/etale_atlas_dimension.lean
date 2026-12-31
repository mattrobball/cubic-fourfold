module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.Topology.Dimension.Krull
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleFibreSupportDimension
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
import StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Composite
import StacksFrontier.AlgebraicGeometry.Variety.FibreDimensionTotal
import StacksFrontier.RingTheory.RelativeDimension.QuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.KrullDimension.FiniteType

public section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false in
/-- A commutative square from a scheme `Z` to `U` and a field spectrum, over `F`, sends the
scheme point of `Z` at any point to the point of `F` given by the field-spectrum section. -/
@[blueprint "etale_atlas_dimension_points_map"]
theorem points_map_schemePoint_of_square
    {F : SchemePresheaf.{u}} {U Z : Scheme.{u}} {K : Type u} [Field K]
    (a : yoneda.obj U ⟶ F) (ξ : F.obj (op (Spec (CommRingCat.of K))))
    (fU : Z ⟶ U) (fK : Z ⟶ Spec (CommRingCat.of K))
    (hsq : yoneda.map fU ≫ a = yoneda.map fK ≫ yonedaEquiv.symm ξ)
    (z₀ : Z) :
    Points.map a (schemePoint U (fU z₀)) =
      Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ⟩ := by
  rw [schemePoint_eq, Points.map_mk]
  apply Points.sound
  refine ⟨Spec (Z.residueField z₀),
    IsSpecOfField.ofSpec (Z.residueField z₀) (Field.toIsField _),
    Spec.map (fU.residueFieldMap z₀),
    Z.fromSpecResidueField z₀ ≫ fK, ?_⟩
  have h1 : Spec.map (fU.residueFieldMap z₀) ≫ U.fromSpecResidueField (fU z₀) =
      Z.fromSpecResidueField z₀ ≫ fU :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField fU z₀
  have h2 := congrArg (fun f : yoneda.obj (Spec (Z.residueField z₀)) ⟶ F =>
    f.app (op (Spec (Z.residueField z₀))) (𝟙 _))
    (show yoneda.map (Z.fromSpecResidueField z₀ ≫ fU) ≫ a =
        yoneda.map (Z.fromSpecResidueField z₀ ≫ fK) ≫ yonedaEquiv.symm ξ by
      rw [Functor.map_comp, Category.assoc, hsq, ← Category.assoc, ← Functor.map_comp])
  have hL : F.map (Spec.map (fU.residueFieldMap z₀)).op
      (a.app (op (Spec (U.residueField (fU z₀)))) (U.fromSpecResidueField (fU z₀))) =
      (yoneda.map (Z.fromSpecResidueField z₀ ≫ fU) ≫ a).app
        (op (Spec (Z.residueField z₀))) (𝟙 _) := by
    rw [NatTrans.comp_app, types_comp_apply, ← h1]
    have hn := NatTrans.naturality_apply a (Spec.map (fU.residueFieldMap z₀)).op
      (U.fromSpecResidueField (fU z₀))
    simpa [Category.id_comp] using hn.symm
  have hR : F.map (Z.fromSpecResidueField z₀ ≫ fK).op ξ =
      (yoneda.map (Z.fromSpecResidueField z₀ ≫ fK) ≫ yonedaEquiv.symm ξ).app
        (op (Spec (Z.residueField z₀))) (𝟙 _) := by
    rw [NatTrans.comp_app, types_comp_apply]
    simp [yonedaEquiv, Category.id_comp]
  exact hL.trans (h2.trans hR.symm)

/-- The dimension of a stack over a field at a geometric point, measured on an étale atlas:
given an étale surjective atlas `p : U → X₀` locally of finite type over the field, a geometric
point `x` of `X₀`, a lift `ι : Spec x.K ⟶ U` of `x` with comparison isomorphism `φ`, and a
natural number `n` equal to the local topological Krull dimension of `U` at the image of the
closed point under `ι`, the stack `X₀` has dimension `n` at `x` (the fibre term vanishes
because the atlas is étale). -/
@[blueprint "etale_atlas_has_dimension"]
theorem hasDimensionAt_of_etale_atlas_lift
    {K : Type u} [Field K]
    (X₀ : StackOver (Spec (CommRingCat.of K)))
    (U : Over (Spec (CommRingCat.of K)))
    (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ X₀)
    (hU_lft : LocallyOfFiniteType U.hom)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p.left)
    (hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p.left)
    (x : GeometricPoint X₀.X)
    (ι : Spec (CommRingCat.of x.K) ⟶ U.left)
    (φ : (p.left.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.left)
          (op (Spec (CommRingCat.of x.K)))).symm ι) ≅
      (x.point.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of x.K)))
          (op (Spec (CommRingCat.of x.K)))).symm (𝟙 _)))
    (n : ℕ)
    (hn : Stacks.topologicalKrullDimAt U.left (ι.base (IsLocalRing.closedPoint x.K)) =
      ((n : ℕ∞) : WithBot ℕ∞)) :
    HasDimensionAt X₀ x (n : ℤ) := by
  classical
  rw [hasDimensionAt_def]
  have hp_sm : IsRepresentableWith (HoldsViaSome @Smooth) p.left := by
    refine ⟨hp_et.1, hp_et.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hp_et.2.2 T t
    exact ⟨R, π, inferInstance⟩
  let A_U : SmoothAtlas X₀.X.toSchPseudofunctor := ⟨U.left, p.left, hp_sm, hp_surj⟩
  have hstr : X₀.atlasStr A_U = U.hom := by
    have h := p.str_app U.left ⟨⟨𝟙 U.left⟩⟩
    change X₀.atlasStr A_U = 𝟙 U.left ≫ U.hom at h
    simpa using h
  have hA_lft : LocallyOfFiniteType (X₀.atlasStr A_U) := by rw [hstr]; exact hU_lft
  obtain ⟨R, π, hEt_R⟩ := hp_et.2.2 (Spec (CommRingCat.of x.K)) x.point
  have _ := R.isEquivalence (op (Spec (CommRingCat.of x.K)))
  let c₀ : Limits.CategoricalPullback (A_U.map.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor
      (x.point.app ⟨op (Spec (CommRingCat.of x.K))⟩).toFunctor :=
    ⟨⟨⟨ι⟩⟩, ⟨⟨𝟙 _⟩⟩, φ⟩
  let ξ₀ := (R.equiv (op (Spec (CommRingCat.of x.K)))).asEquivalence.inverse.obj c₀
  let ξ : R.space.obj (op (Spec (CommRingCat.of x.K))) :=
    Pseudofunctor.ofPresheaf.objEquiv _ ξ₀
  have hξ_iso : Nonempty ((R.equiv (op (Spec (CommRingCat.of x.K)))).obj ⟨⟨ξ⟩⟩ ≅ c₀) :=
    ⟨(R.equiv (op (Spec (CommRingCat.of x.K)))).asEquivalence.counitIso.app c₀⟩
  let q_R : π.U ⟶ Spec (CommRingCat.of x.K) := yoneda.preimage (π.a ≫ R.toBase)
  have hEt_qR : Etale q_R := hEt_R
  let ξ_hom : yoneda.obj (Spec (CommRingCat.of x.K)) ⟶ R.space := yonedaEquiv.symm ξ
  let Z_ξ := π.isEtaleAtlas.relativelyRepresentable.pullback ξ_hom
  let fZ_π : Z_ξ ⟶ π.U := yoneda.preimage (π.isEtaleAtlas.relativelyRepresentable.fst ξ_hom)
  let fZ_L : Z_ξ ⟶ Spec (CommRingCat.of x.K) :=
    π.isEtaleAtlas.relativelyRepresentable.snd ξ_hom
  have hSurj_Z : Surjective fZ_L := π.isEtaleAtlas.surjective_snd ξ_hom
  have hsq_Z : yoneda.map fZ_π ≫ π.a = yoneda.map fZ_L ≫ ξ_hom := by
    rw [yoneda.map_preimage]
    exact (π.isEtaleAtlas.relativelyRepresentable.isPullback ξ_hom).w
  obtain ⟨z₀, _⟩ := hSurj_Z.surj (IsLocalRing.closedPoint x.K)
  let v : π.U := fZ_π z₀
  have hv_pt : Points.map π.a (schemePoint π.U v) =
      Points.mk ⟨Spec (CommRingCat.of x.K),
        IsSpecOfField.ofSpec (CommRingCat.of x.K) (Field.toIsField x.K), ξ⟩ :=
    points_map_schemePoint_of_square π.a ξ fZ_π fZ_L hsq_Z z₀
  have hv_dim : TauCeti.topologicalKrullDimAt π.U v = ((0 : ℕ∞) : WithBot ℕ∞) := by
    rw [TauCeti.topologicalKrullDimAt_eq_iInf]
    have hgoal : Stacks.krullDimAt v = ((0 : ℕ∞) : WithBot ℕ∞) := by
      rw [Stacks.krullDimAt_eq_topologicalKrullDimAt,
        Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale q_R v]
      have h0 : topologicalKrullDim (Spec (CommRingCat.of x.K)) =
          ((0 : ℕ∞) : WithBot ℕ∞) := by
        rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec]
        exact ringKrullDim_eq_zero_of_isField (Field.toIsField x.K)
      apply le_antisymm
      · calc Stacks.topologicalKrullDimAt (Spec (CommRingCat.of x.K)) (q_R v)
            ≤ topologicalKrullDim (Spec (CommRingCat.of x.K)) := by
              rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_iSup_dimAt]
              exact le_iSup _ (q_R v)
          _ = 0 := h0
      · exact Stacks.topologicalKrullDimAt_nonneg (q_R v)
    exact hgoal
  refine ⟨A_U, hA_lft, ι, φ, R, ξ, hξ_iso, n, 0, ?_, ⟨π, v, hv_pt, hv_dim⟩, by omega⟩
  rw [TauCeti.topologicalKrullDimAt_eq_iInf]
  rw [← Stacks.krullDimAt_eq_topologicalKrullDimAt _] at hn
  exact hn

/-- Converse measurement on an étale atlas: for an algebraic stack `X₀` over a field, if `X₀`
has dimension `d` at a geometric point `x` and `ι` is a lift of `x` to an étale surjective
atlas `U` locally of finite type over the field, then the local topological Krull dimension of
`U` at the image of the closed point under `ι` is a natural number `n` with `d = n`. This is
`hasDimensionAt_of_etale_atlas_lift` plus uniqueness of the dimension at `x`. -/
@[blueprint "etale_atlas_dimension_of_hasDimensionAt"]
theorem topologicalKrullDimAt_eq_of_hasDimensionAt_etale_atlas
    {K : Type u} [Field K]
    (X₀ : StackOver (Spec (CommRingCat.of K)))
    (hX₀ : IsAlgebraicStack X₀.X)
    (U : Over (Spec (CommRingCat.of K)))
    (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ X₀)
    (hU_lft : LocallyOfFiniteType U.hom)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p.left)
    (hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p.left)
    (x : GeometricPoint X₀.X) {d : ℤ} (h : HasDimensionAt X₀ x d)
    (ι : Spec (CommRingCat.of x.K) ⟶ U.left)
    (φ : (p.left.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U.left)
          (op (Spec (CommRingCat.of x.K)))).symm ι) ≅
      (x.point.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of x.K)))
          (op (Spec (CommRingCat.of x.K)))).symm (𝟙 _))) :
    ∃ n : ℕ, Stacks.topologicalKrullDimAt U.left (ι.base (IsLocalRing.closedPoint x.K)) =
        ((n : ℕ∞) : WithBot ℕ∞) ∧ d = (n : ℤ) := by
  classical
  set u₀ := ι.base (IsLocalRing.closedPoint x.K) with hu₀
  have hdimAt_ne_top : Stacks.topologicalKrullDimAt U.left u₀ ≠ ⊤ := by
    obtain ⟨R, f, hf, y, hy⟩ := U.left.exists_Spec_apply_eq u₀
    have hle1 : Stacks.topologicalKrullDimAt U.left u₀
        ≤ topologicalKrullDim (Set.range f.base) :=
      (Stacks.topologicalKrullDimAt_isLeast U.left u₀).2
        ⟨Set.range f.base, ⟨y, hy⟩, IsOpenImmersion.isOpen_range f, rfl⟩
    have hle2 : topologicalKrullDim (Set.range f.base)
        ≤ topologicalKrullDim (Spec R) := by
      have hemb := f.isOpenEmbedding.toIsEmbedding.toHomeomorph
      exact hemb.symm.isInducing.topologicalKrullDim_le
    have hne : topologicalKrullDim (Spec R) ≠ ⊤ := by
      have hft : LocallyOfFiniteType (f ≫ U.hom) := inferInstance
      obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = f ≫ U.hom := ⟨_, Spec.map_preimage _⟩
      let := φ.hom.toAlgebra
      have hfin : Algebra.FiniteType K R :=
        (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp (hφ ▸ hft)
      rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec]
      cases subsingleton_or_nontrivial R with
      | inl h =>
        rw [ringKrullDim_eq_bot_of_subsingleton]
        exact bot_ne_top
      | inr h =>
        have := TauCeti.finiteRingKrullDim_of_finiteType K R
        exact ringKrullDim_ne_top
    exact ne_top_of_le_ne_top hne (hle1.trans hle2)
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp (Stacks.topologicalKrullDimAt_ne_bot u₀)
  have he_ne_top : e ≠ ⊤ := by
    intro htop
    apply hdimAt_ne_top
    rw [← he, htop]
    rfl
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp he_ne_top
  have hn : Stacks.topologicalKrullDimAt U.left u₀ = ((n : ℕ∞) : WithBot ℕ∞) := he.symm
  refine ⟨n, hn, ?_⟩
  have hback := hasDimensionAt_of_etale_atlas_lift X₀ U p hU_lft hp_et hp_surj x ι φ n hn
  exact hasDimensionAt_unique hX₀ h hback

end HodgeAtoms.Stack
