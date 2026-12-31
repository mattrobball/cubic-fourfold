module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_glue_strong_trans
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_smooth_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_surj_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_space_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_space_rep_is_coproduct_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_summand_incl_exists
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_summand_incl_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.atlas_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_dimension_etale_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.etale_map_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.space_rep_iso_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import StacksFrontier.AlgebraicGeometry.Morphisms.ProperCoproduct
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_summand_rep.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf_is_sheaf
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf_representable_diagonal
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_fibre_iso_presheaf_exists_etale_atlas
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeAssassin.ClosureRelativeDimension

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
  CategoryTheory.Pseudofunctor.StrongTrans.homCategory

/-- The dimension of a stack at a geometric point, read on one chart of a family of smooth
representable charts which together hit every geometric point: it is the local dimension of the
chart minus the dimension of the fibre of the chart. Universe-`u` restatement of
`HodgeAtoms.Stack.hasDimensionAt_of_smooth_charts`. -/
theorem hasDimensionAt_of_smooth_charts_u
    {k : Type u} [Field k] (Y : StackOver (Spec (CommRingCat.of k)))
    {I : Type} (U : I → Scheme.{u})
    (q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor)
    (hqSmooth : ∀ i, IsRepresentableWith (HoldsViaSome @Smooth) (q i))
    (hqSurj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (x' : Y.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      ∃ (i : I) (a : Spec (CommRingCat.of K) ⟶ U i),
        Nonempty (((q i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ U i)) from ⟨⟨a⟩⟩) ≅ x'))
    (hLFT : (∀ i, LocallyOfFiniteType (Y.str (((q i).app ⟨op (U i)⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U i ⟶ U i)) from ⟨⟨𝟙 (U i)⟩⟩)))) ∨
      ∀ A : SmoothAtlas Y.X.toSchPseudofunctor, LocallyOfFiniteType (Y.atlasStr A))
    (x : GeometricPoint Y.X) (i0 : I) (u : Spec (CommRingCat.of x.K) ⟶ U i0)
    (φ : ((q i0).app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (U i0))
          (op (Spec (CommRingCat.of x.K)))).symm u) ≅
        (x.point.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of x.K)))
            (op (Spec (CommRingCat.of x.K)))).symm (𝟙 _)))
    (R : SpaceRep (q i0) x.point)
    (ξ : R.space.obj (op (Spec (CommRingCat.of x.K))))
    (hξ : Nonempty ((R.equiv (op (Spec (CommRingCat.of x.K)))).obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := R.space)
          (op (Spec (CommRingCat.of x.K)))).symm ξ) ≅
      { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (U i0))
          (op (Spec (CommRingCat.of x.K)))).symm u,
        snd := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of x.K)))
          (op (Spec (CommRingCat.of x.K)))).symm (𝟙 _), iso := φ }))
    (e : ℕ)
    (he : HasSpaceDimensionAt R.space (Points.mk ⟨Spec (CommRingCat.of x.K),
      IsSpecOfField.ofSpec (CommRingCat.of x.K) (Field.toIsField x.K), ξ⟩) e) :
    ∃ a : ℕ, TauCeti.topologicalKrullDimAt (U i0) (u.base (IsLocalRing.closedPoint x.K)) =
      ((a : ℕ∞) : WithBot ℕ∞) ∧ HasDimensionAt Y x ((a : ℤ) - (e : ℤ)) := by
  classical
  -- The coproduct atlas `A2` of the charts.
  obtain ⟨qσ, hcompat⟩ := coproduct_glueStrongTrans_of_summands Y.X U q
  have hqTriv : ∀ i, IsRepresentableWith
      (HoldsViaSome (fun {S T : Scheme.{u}} (_ : S ⟶ T) => True)) (q i) := by
    intro i
    refine ⟨(hqSmooth i).1, (hqSmooth i).2.1, ?_⟩
    intro T' t
    obtain ⟨R', π, _⟩ := (hqSmooth i).2.2 T' t
    exact ⟨R', π, trivial⟩
  have hA2sm : IsRepresentableWith (HoldsViaSome @Smooth) qσ :=
    coproduct_smoothRep_of_summands Y.X U q qσ hcompat hqSmooth
  have hA2surj : IsRepresentableWith (HoldsViaSome @Surjective) qσ :=
    coproduct_surjRep_of_summands Y.X U q qσ hcompat hqTriv hqSurj
  let A2 : SmoothAtlas Y.X.toSchPseudofunctor := ⟨∐ U, qσ, hA2sm, hA2surj⟩
  have hA2LFT : LocallyOfFiniteType (Y.atlasStr A2) := by
    rcases hLFT with hLFT | hLFT
    swap
    · exact hLFT A2
    have heq : Y.atlasStr A2 =
        Limits.Sigma.desc (fun i => Limits.Sigma.ι U i ≫ Y.atlasStr A2) := by
      refine Limits.Sigma.hom_ext _ _ (fun i => ?_)
      rw [Limits.Sigma.ι_desc]
    have hi : ∀ i, LocallyOfFiniteType (Limits.Sigma.ι U i ≫ Y.atlasStr A2) := by
      intro i
      have h1 : Y.str ((qσ.app ⟨op (U i)⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U i ⟶ ∐ U)) from ⟨⟨Limits.Sigma.ι U i⟩⟩)) =
          Limits.Sigma.ι U i ≫ Y.atlasStr A2 :=
        StacksBridge.str_atlasMap Y A2 (U i) (Limits.Sigma.ι U i)
      rw [← h1]
      have h2 : (qσ.app ⟨op (U i)⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U i ⟶ ∐ U)) from ⟨⟨𝟙 (U i) ≫ Limits.Sigma.ι U i⟩⟩) ≅
          ((q i).app ⟨op (U i)⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U i ⟶ U i)) from ⟨⟨𝟙 (U i)⟩⟩) :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (hcompat i).some ⟨op (U i)⟩)).app
          (show ULift.{u + 1} (Discrete (U i ⟶ U i)) from ⟨⟨𝟙 (U i)⟩⟩)
      rw [Category.id_comp] at h2
      rw [StacksBridge.str_eq_of_hom Y h2.hom]
      exact hLFT i
    have := Stacks.AlgebraicGeometry.locallyOfFiniteType_sigmaDesc
      (fun i => Limits.Sigma.ι U i ≫ Y.atlasStr A2)
    rwa [← heq] at this
  -- hence the local dimension of the chart at the image of the closed point is a natural number
  have hgLFT : LocallyOfFiniteType (Limits.Sigma.ι U i0 ≫ Y.atlasStr A2) := by
    have h1 : LocallyOfFiniteType (Limits.Sigma.ι U i0) := inferInstance
    have h2 : LocallyOfFiniteType (Y.atlasStr A2) := hA2LFT
    exact inferInstance
  obtain ⟨a, ha⟩ :=
    Stacks.RelativeAssassin.exists_nat_eq_topologicalKrullDimAt (U i0) k
      (Limits.Sigma.ι U i0 ≫ Y.atlasStr A2) (u.base (IsLocalRing.closedPoint x.K))
  have ha_tc : TauCeti.topologicalKrullDimAt (U i0) (u.base (IsLocalRing.closedPoint x.K)) =
      ((a : ℕ∞) : WithBot ℕ∞) := by
    rw [tauCeti_topologicalKrullDimAt_eq_stacks]
    exact ha
  -- The lift of `x` through `A2` via the summand `i0`.
  let T' : Scheme.{u} := Spec (CommRingCat.of x.K)
  let κ : Scheme.{u}ᵒᵖ := op T'
  let ι : U i0 ⟶ ∐ U := Limits.Sigma.ι U i0
  let u' : T' ⟶ A2.U := u ≫ ι
  have hRi : ∀ i, SpaceRep (q i) x.point := fun i => ((hqSmooth i).2.2 _ x.point).choose
  -- representatives in the fibre of the chart `i0` and of `qσ` over `κ`
  let r₀ : coproductFibreRep (q i0) x.point κ :=
    ⟨u, 𝟙 T', φ⟩
  let η : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap ι) qσ) (q i0) := (hcompat i0).some
  let r' : coproductFibreRep qσ x.point κ :=
    coproductFibreSummandRep (i := i0) U (q i0) qσ η x.point r₀
  let c' : CategoricalPullback (qσ.app ⟨κ⟩).toFunctor (x.point.app ⟨κ⟩).toFunctor :=
    coproductFibreRepObj r'
  have hfst : c'.fst =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A2.U) κ).symm u' := by
    dsimp only [c', u', u', r']
    rw [coproductFibreRepObj_def, coproductFibreSummandRep_def]
  have hsnd : c'.snd =
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') κ).symm (𝟙 T') := by
    dsimp only [c', r', r₀]
    rw [coproductFibreRepObj_def, coproductFibreSummandRep_def]
  let φ' : (A2.map.app ⟨κ⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A2.U) κ).symm u') ≅
      (x.point.app ⟨κ⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') κ).symm (𝟙 T')) :=
    eqToIso (congrArg ((qσ.app ⟨κ⟩).toFunctor.obj) hfst.symm) ≪≫ c'.iso ≪≫
      eqToIso (congrArg ((x.point.app ⟨κ⟩).toFunctor.obj) hsnd)
  let d : CategoricalPullback (A2.map.app ⟨κ⟩).toFunctor (x.point.app ⟨κ⟩).toFunctor :=
    { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A2.U) κ).symm u'
      snd := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') κ).symm (𝟙 T')
      iso := φ' }
  -- A representation of the fibre of `A2` over `x`.
  let R2 : SpaceRep A2.map x.point :=
    (coproductSpaceRep_of_summands Y.X U q qσ hcompat x.point hRi).some
  let ξ2 : R2.space.obj κ := R2.pointOf d
  have hξ2 : Nonempty ((R2.equiv κ).obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := R2.space) κ).symm ξ2) ≅
      { fst := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A2.U) κ).symm u',
        snd := (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') κ).symm (𝟙 T'),
        iso := φ' }) :=
    R2.objOf_pointOf_iso d
  -- the dimension of the fibre of `A2` at `ξ2` is `e`
  have hASc : IsAlgebraicSpace (coproductFibreIsoPresheaf qσ x.point) :=
    ⟨coproductFibreIsoPresheaf_isSheaf qσ x.point,
      coproductFibreIsoPresheaf_representableDiagonal Y.X U q qσ hcompat x.point hRi,
      coproductFibreIsoPresheaf_exists_etaleAtlas Y.X U q qσ hcompat x.point hRi⟩
  obtain ⟨eR, heR⟩ := spaceRep_space_iso_coproductFibreIsoPresheaf_formula (q i0) x.point R
  have hASf : IsAlgebraicSpace (coproductFibreIsoPresheaf (q i0) x.point) :=
    IsAlgebraicSpace.of_iso eR R.isAlgebraicSpace
  let classF {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback ((q i0).app ⟨b⟩).toFunctor (x.point.app ⟨b⟩).toFunctor) :
      (coproductFibreIsoPresheaf (q i0) x.point).obj b :=
    isoClass (fun {_ _} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (q i0) x.point v)
      (fun b => twoFibreProductMapId (q i0) x.point b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso (q i0) x.point v w (v ≫ w) rfl) c
  let classσ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (qσ.app ⟨b⟩).toFunctor (x.point.app ⟨b⟩).toFunctor) :
      (coproductFibreIsoPresheaf qσ x.point).obj b :=
    isoClass (fun {_ _} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} qσ x.point v)
      (fun b => twoFibreProductMapId qσ x.point b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso qσ x.point v w (v ≫ w) rfl) c
  -- the summand inclusion of the fibre presheaves
  obtain ⟨m, hm⟩ := coproductFibreSummandIncl_exists (i := i0) U (q i0) qσ η x.point
  have hmEt : MorphismProperty.presheaf @Etale m :=
    coproductFibreSummandIncl_etale (i := i0) U (q i0) qσ η x.point m hm
  -- dimension of the `i0`-summand fibre presheaf at the class of `R.objOf ξ`
  have hA0 : HasSpaceDimensionAt (coproductFibreIsoPresheaf (q i0) x.point)
      (Points.mk ⟨T', IsSpecOfField.ofSpec (CommRingCat.of x.K) (Field.toIsField x.K),
        classF (R.objOf ξ)⟩) e := by
    have h0 := hasSpaceDimensionAt_of_presheaf_iso eR ξ he
    rw [heR κ ξ] at h0
    exact h0
  -- class of `R.objOf ξ` equals class of `coproductFibreRepObj r₀`
  have hclass0 : classF (R.objOf ξ) = classF (coproductFibreRepObj r₀) := by
    refine (isoClass_eq_iff _ _ _).mpr ?_
    obtain ⟨iso⟩ := hξ
    rw [coproductFibreRepObj_def r₀]
    exact ⟨iso⟩
  -- image under the summand inclusion
  have hm0 : m.app κ (classF (R.objOf ξ)) = classσ (coproductFibreRepObj r') := by
    rw [hclass0]
    exact hm r₀
  have hB0 : HasSpaceDimensionAt (coproductFibreIsoPresheaf qσ x.point)
      (Points.mk ⟨T', IsSpecOfField.ofSpec (CommRingCat.of x.K) (Field.toIsField x.K),
        m.app κ (classF (R.objOf ξ))⟩) e :=
    hasSpaceDimensionAt_of_etale_map_forward hASf hASc hmEt (classF (R.objOf ξ)) hA0
  -- `d` and `c'` are isomorphic
  have hdc : Nonempty (d ≅ c') := by
    refine ⟨CategoricalPullback.mkIso (eqToIso hfst.symm) (eqToIso hsnd.symm) ?_⟩
    have hL : (A2.map.app ⟨κ⟩).toFunctor.map (eqToIso hfst.symm).hom =
        eqToHom (congrArg ((A2.map.app ⟨κ⟩).toFunctor.obj) hfst.symm) :=
      eqToHom_map ((A2.map.app ⟨κ⟩).toFunctor) hfst.symm
    have hR : (x.point.app ⟨κ⟩).toFunctor.map (eqToIso hsnd.symm).hom =
        eqToHom (congrArg ((x.point.app ⟨κ⟩).toFunctor.obj) hsnd.symm) :=
      eqToHom_map ((x.point.app ⟨κ⟩).toFunctor) hsnd.symm
    dsimp only [d, φ']
    rw [hL, hR]
    simp only [Iso.trans_hom, eqToIso.hom]
    have hbb : eqToHom (congrArg ((x.point.app ⟨κ⟩).toFunctor.obj) hsnd) ≫
        eqToHom (congrArg ((x.point.app ⟨κ⟩).toFunctor.obj) hsnd.symm) = 𝟙 _ := by
      rw [eqToHom_trans]
      exact eqToHom_refl _ _
    simp only [Category.assoc]
    rw [hbb, Category.comp_id]
  -- transfer back to the representing space `R2.space` of the coproduct atlas fibre
  obtain ⟨e2, he2⟩ := spaceRep_space_iso_coproductFibreIsoPresheaf_formula qσ x.point R2
  have hpt : classσ (R2.objOf ξ2) = m.app κ (classF (R.objOf ξ)) := by
    rw [hm0]
    refine (isoClass_eq_iff _ _ _).mpr ?_
    obtain ⟨iso⟩ := R2.objOf_pointOf_iso d
    obtain ⟨iso'⟩ := hdc
    exact ⟨iso ≪≫ iso'⟩
  have hdimR2 : HasSpaceDimensionAt R2.space
      (Points.mk ⟨T', IsSpecOfField.ofSpec (CommRingCat.of x.K) (Field.toIsField x.K),
        ξ2⟩) e := by
    have h1 := hasSpaceDimensionAt_of_presheaf_iso e2.symm (classσ (R2.objOf ξ2)) (hpt ▸ hB0)
    have h2 : (ConcreteCategory.hom (e2.symm.hom.app κ)) (classσ (R2.objOf ξ2)) = ξ2 := by
      dsimp only [classσ]
      rw [← he2 κ ξ2]
      change (ConcreteCategory.hom ((e2.hom ≫ e2.inv).app κ)) ξ2 = ξ2
      rw [e2.hom_inv_id]
      rfl
    rw [h2] at h1
    exact h1
  -- the dimension value `a - e`
  refine ⟨a, ha_tc, ?_⟩
  rw [hasDimensionAt_def]
  refine ⟨A2, hA2LFT, u', φ', R2, ξ2, hξ2, a, e, ?_, hdimR2, rfl⟩
  -- dimension of `A2.U` at `u'` is `a`
  have hopen : TauCeti.topologicalKrullDimAt A2.U (u' (IsLocalRing.closedPoint x.K)) =
      TauCeti.topologicalKrullDimAt (U i0) (u.base (IsLocalRing.closedPoint x.K)) := by
    have he := Scheme.Hom.isOpenEmbedding ι
    have h' : ι (u (IsLocalRing.closedPoint x.K)) = u' (IsLocalRing.closedPoint x.K) := rfl
    have h := Topology.IsOpenEmbedding.topologicalKrullDimAt_eq he
      (u (IsLocalRing.closedPoint x.K))
    rw [← h']
    exact h.symm
  rw [hopen]
  exact ha_tc

end HodgeAtoms.Stack
