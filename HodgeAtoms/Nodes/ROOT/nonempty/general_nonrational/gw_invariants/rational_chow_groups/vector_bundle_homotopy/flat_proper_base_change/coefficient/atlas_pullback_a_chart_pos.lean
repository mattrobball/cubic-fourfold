module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_point_fiber_degree_ne_zero_of_nonempty_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.dm_stack_fibre_scheme_rep
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The finite point fibre degree of the chart map at the residue-field
point of its unique generic lift is nonzero: the chart is étale over the
inverse image, the scheme is Noetherian, and the generic point is the only
point over the generic point of `T`, so the fibre over that point is a
nonempty finite scheme. Step of `flatProperAtlasPullbackAChart`. -/
@[blueprint "stack_flat_proper_atlas_pullback_a_chart_pos"]
theorem flatProperAtlasPullbackAChartPos {K : Type u} [Field K]
    {Y Y' : StackOver (Spec (CommRingCat.of K))}
    (_hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (_hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (g : StackOver.Hom Y' Y) (_hg : IsFlatMorphismDMStacks g.left)
    (V : IntegralClosedSubstack Y) (T : IntegralClosedSubstack Y')
    (_hT : IsInverseImageComponent g V T)
    (A : Scheme.{u}) (hA : AlgebraicGeometry.IsNoetherian A) (a : A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (_hpA : IsRepresentableWith (HoldsViaSome @Etale) pA)
    (_hrAiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left))))
    (haT : IsSubstackGenericPointImage Y'.X T.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (huniq : ∀ a' : A, IsSubstackGenericPointImage Y'.X T.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a') → a' = a) :
    finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) ≠ 0 := by
  classical
  obtain ⟨iA⟩ := _hrAiso
  set tA := HodgeAtoms.schemeStackMap (A.fromSpecResidueField a) with htA
  set tP := tA.vcomp pA with htP
  set tgoal := tA.vcomp rA with htgoal
  -- A scheme representation of the fibre of `rA` over the residue point.
  obtain ⟨R, T, e, gT, _hTmap, hgT, _hhT, hTcompact⟩ :=
    dmStackFibreSchemeRep _hY'.1 _hY'.2.1 A hA rA (A.residueField a) tgoal
  -- The representing scheme is étale over the residue field: the chart is
  -- representably étale, its fibre representation transports across `fst`
  -- (fibrewise fully faithful, since the inclusion of `V` is), and the
  -- property transports across the iso of representations over the base.
  obtain ⟨-, -, hrepA⟩ := _hpA
  obtain ⟨R2, hEt2⟩ := hrepA (Spec (CommRingCat.of (A.residueField a))) tP
  have hk : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left).app ⟨b⟩).toFunctor.FullyFaithful := by
    intro b
    have hff := closedSubstack_inclusionOver_fullyFaithful Y V.W b
    obtain ⟨hfull, hfaith⟩ := twoFiberProduct_pi1_fullyFaithful
      (g.left.app ⟨b⟩).toFunctor ((V.W.inclusionOver Y).left.app ⟨b⟩).toFunctor hff
    haveI : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left).app ⟨b⟩).toFunctor.Full := hfull
    haveI : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left).app ⟨b⟩).toFunctor.Faithful := hfaith
    exact Functor.FullyFaithful.ofFullyFaithful _
  have hρ : pA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left ≅ rA := iA.symm
  have hσ := (Pseudofunctor.StrongTrans.associator tA pA
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left)) ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) tA iA.symm
  let R2' := spaceRep_transport hρ hσ hk R2
  have hR2'base : R2'.toBase = R2.toBase := spaceRep_transport_toBase hρ hσ hk R2
  obtain ⟨eps, heps⟩ := space_representation_iso_over_base R R2'
  have hE : (e ≪≫ eps).hom ≫ R2'.toBase = yoneda.map gT :=
    calc (e ≪≫ eps).hom ≫ R2'.toBase = e.hom ≫ eps.hom ≫ R2'.toBase := by
          rw [Iso.trans_hom]
          exact Category.assoc _ _ _
      _ = e.hom ≫ R.toBase := congrArg (fun q => e.hom ≫ q) heps
      _ = yoneda.map gT := hgT.symm
  have hEtg : Etale gT := by
    rw [← holdsViaSome_etale_iff_scheme_etale_component gT]
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R2.toBase).mp hEt2
    let π' : EtalePresentation (yoneda.obj T) :=
      { U := π.U
        a := π.a ≫ (e ≪≫ eps).inv
        isEtaleAtlas := π.isEtaleAtlas.comp_iso (e ≪≫ eps).symm }
    have heq : (π.a ≫ (e ≪≫ eps).inv) ≫ yoneda.map gT = π.a ≫ R2.toBase := by
      calc (π.a ≫ (e ≪≫ eps).inv) ≫ yoneda.map gT
          = π.a ≫ ((e ≪≫ eps).inv ≫ yoneda.map gT) := Category.assoc _ _ _
        _ = π.a ≫ ((e ≪≫ eps).inv ≫ (e ≪≫ eps).hom ≫ R2'.toBase) := by rw [hE]
        _ = π.a ≫ R2'.toBase := by
            have hih : (e ≪≫ eps).inv ≫ (e ≪≫ eps).hom ≫ R2'.toBase =
                R2'.toBase := by
              rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
            exact congrArg (fun q => π.a ≫ q) hih
        _ = π.a ≫ R2.toBase := by rw [hR2'base]
    have hπ' : Etale (yoneda.preimage (π'.a ≫ yoneda.map gT)) := by
      show Etale (yoneda.preimage ((π.a ≫ (e ≪≫ eps).inv) ≫ yoneda.map gT))
      rw [heq]
      exact hπ
    exact (holdsViaSome_iff_exists _).mpr ⟨π', hπ'⟩
  -- A quasi-compact étale scheme over a field is finite over the field.
  haveI : Etale gT := hEtg
  haveI : CompactSpace T := hTcompact
  haveI : QuasiCompact gT := AlgebraicGeometry.quasiCompact_of_compactSpace gT
  haveI : LocallyQuasiFinite gT := Stacks.AlgebraicGeometry.LocallyQuasiFinite.of_etale gT
  have hfinT : IsFinite gT := IsFinite.of_locallyQuasiFinite gT
  -- The representing scheme has a point, from the point `a` itself: equality
  -- in the point space is witnessed over a common field, and that witness is
  -- a point of the 2-fibre product over the common field (the argument of
  -- `flat_proper_atlas_fibre_nonempty`, specialised to this chart).
  have hneT : Nonempty T := by
    have halign : StackPoints.ofScheme rA a =
        StackPoints.ofScheme tgoal (IsLocalRing.closedPoint (A.residueField a)) := by
      have h := StackPoints.ofScheme_precomp rA (A.fromSpecResidueField a)
        (IsLocalRing.closedPoint (A.residueField a))
      have hpt : A.fromSpecResidueField a
          (IsLocalRing.closedPoint (A.residueField a)) = a :=
        A.fromSpecResidueField_apply a _
      rw [hpt] at h
      rw [htgoal, htA, HodgeAtoms.schemeStackMap_def]
      exact h.symm
    have hpull : ∀ {S₁ S₂ W : Scheme.{u}} (i : S₁ ⟶ S₂) (t : S₂ ⟶ W),
        ((schemeStack W).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S₂ ⟶ W)) from ⟨⟨t⟩⟩) =
          (show ULift.{u + 1} (Discrete (S₁ ⟶ W)) from ⟨⟨i ≫ t⟩⟩) := by
      intro S₁ S₂ W i t
      rfl
    have hpull_id : ∀ {W S' : Scheme.{u}} (t : S' ⟶ W),
        ((schemeStack W).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) =
          (show ULift.{u + 1} (Discrete (S' ⟶ W)) from ⟨⟨t⟩⟩) := by
      intro W S' t
      rw [hpull t (𝟙 W), Category.comp_id]
    have isoA : ∀ {W : Scheme.{u}}
        (p : StackInGroupoids.Hom (schemeStack W) Y'.X) (s : W)
        {L : Scheme.{u}} (k : L ⟶ Spec (W.residueField s)),
        Nonempty ((p.app (.mk (op L))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (L ⟶ W)) from
              ⟨⟨k ≫ W.fromSpecResidueField s⟩⟩) ≅
          (Y'.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
            ((Y'.X.toSchPseudofunctor.map
                (W.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((p.app (.mk (op W))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)))) := by
      intro W p s L k
      exact ⟨(p.app (.mk (op L))).toFunctor.mapIso
          (eqToIso (hpull k (W.fromSpecResidueField s))).symm ≪≫
        (Cat.Hom.toNatIso (p.naturality k.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (Spec (W.residueField s) ⟶ W)) from
            ⟨⟨W.fromSpecResidueField s⟩⟩) ≪≫
        (Y'.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.mapIso
          ((p.app (.mk (op (Spec (W.residueField s))))).toFunctor.mapIso
              (eqToIso (hpull_id (W.fromSpecResidueField s))).symm ≪≫
            (Cat.Hom.toNatIso (p.naturality (W.fromSpecResidueField s).op.toLoc)).app
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))⟩
    rw [StackPoints.ofScheme_eq_ofObj rA a,
      StackPoints.ofScheme_eq_ofObj tgoal (IsLocalRing.closedPoint (A.residueField a))] at halign
    simp only [StackPoints.ofObj_eq_quot_mk] at halign
    obtain ⟨L, hL, i, j, ⟨eV⟩⟩ := stackPoints_exact.mp halign
    obtain ⟨eα⟩ := isoA rA a i
    obtain ⟨eβ⟩ := isoA tgoal (IsLocalRing.closedPoint (A.residueField a)) j
    let eL : (rA.app (.mk (op L))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (L ⟶ A)) from
            ⟨⟨i ≫ A.fromSpecResidueField a⟩⟩) ≅
        (tgoal.app (.mk (op L))).toFunctor.obj
          (show ULift.{u + 1}
              (Discrete (L ⟶ Spec (CommRingCat.of (A.residueField a)))) from
            ⟨⟨j ≫ (Spec (CommRingCat.of (A.residueField a))).fromSpecResidueField
                (IsLocalRing.closedPoint (A.residueField a))⟩⟩) :=
      eα ≪≫ eV ≪≫ eβ.symm
    let c : CategoryTheory.Limits.CategoricalPullback (rA.app ⟨op L⟩).toFunctor
        (tgoal.app ⟨op L⟩).toFunctor :=
      ⟨(show ULift.{u + 1} (Discrete (L ⟶ A)) from
          ⟨⟨i ≫ A.fromSpecResidueField a⟩⟩),
       (show ULift.{u + 1}
            (Discrete (L ⟶ Spec (CommRingCat.of (A.residueField a)))) from
          ⟨⟨j ≫ (Spec (CommRingCat.of (A.residueField a))).fromSpecResidueField
              (IsLocalRing.closedPoint (A.residueField a))⟩⟩), eL⟩
    have y : R.space.obj (op L) := R.pointOf c
    have hneL : Nonempty L := by
      obtain ⟨K, hK, ⟨eS⟩⟩ := hL
      obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
      exact ⟨eS.inv.base ⟨I, hI.isPrime⟩⟩
    obtain ⟨l⟩ := hneL
    let φ : L ⟶ T := e.inv.app (op L) y
    exact ⟨φ l⟩
  have hpre : yoneda.preimage (e.hom ≫ R.toBase) = gT :=
    yoneda.map_injective ((yoneda.map_preimage _).trans hgT.symm)
  refine finitePointFiberDegree_ne_zero_of_nonempty_rep rA tgoal R T e ?_ hneT
  exact hpre.symm ▸ hfinT

end HodgeAtoms.Stack
