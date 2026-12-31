module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.curve_gluing.section_gluing_over
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_base_change.pushout_of_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_nodal
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Gluing two pointed prestable families over `S` along their last markings gives a prestable
family over `S`: proper, with geometrically connected fibres, at worst nodal of relative
dimension one. The three components are the pushout properness, the pushout of the geometric
fibres along the glued points, and nodality inherited from the pieces with an ordinary node at
the glued section. -/
@[blueprint "section_gluing_prestable"]
theorem sectionGluing_prestable {S : Scheme.{u}} {m n : ℕ}
    (P : PointedPrestableFamily S (m + 1)) (Q : PointedPrestableFamily S (n + 1)) :
    PrestableFamily (sectionGluingOver P Q).hom := by
  let i : S ⟶ P.total := P.marking (Fin.last m)
  let j : S ⟶ Q.total := Q.marking (Fin.last n)
  have : HasPushout i j := HodgeAtoms.hasPushout_of_isClosedImmersion i j
  let a : P.total ⟶ (sectionGluingOver P Q).left := pushout.inl i j
  let b : Q.total ⟶ (sectionGluingOver P Q).left := pushout.inr i j
  let π : (sectionGluingOver P Q).left ⟶ S := (sectionGluingOver P Q).hom
  have hpush : IsPushout i j a b := CategoryTheory.IsPushout.of_hasPushout i j
  have ha : a ≫ π = P.toBase := pushout.inl_desc P.toBase Q.toBase _
  have hb : b ≫ π = Q.toBase := pushout.inr_desc P.toBase Q.toBase _
  have hiπ : i ≫ a ≫ π = 𝟙 S := by
    rw [ha]
    exact P.marking_comp_toBase (Fin.last m)
  have : Etale (i ≫ a ≫ π) := by
    rw [hiπ]
    infer_instance
  have hX : AtWorstNodalOfRelativeDimensionOne (a ≫ π) := by
    rw [ha]
    exact P.prestableFamily.atWorstNodalOfRelativeDimensionOne
  have hY : AtWorstNodalOfRelativeDimensionOne (b ≫ π) := by
    rw [hb]
    exact Q.prestableFamily.atWorstNodalOfRelativeDimensionOne
  have hsX : SmoothOfRelativeDimension 1 (P.toBase.smoothLocus.ι ≫ a ≫ π) := by
    rw [ha]
    have hsyn : SyntomicOfRelativeDimension 1 P.toBase :=
      TauCeti.AlgebraicGeometry.PrestableFamily.syntomic P.toBase
    have : LocallyOfFinitePresentation P.toBase :=
      TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 P.toBase
    have : PureRelativeDimension 1 P.toBase :=
      TauCeti.AlgebraicGeometry.PureRelativeDimension.of_syntomicOfRelativeDimension
        (n := 1) P.toBase
    exact AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_smoothLocus_ι_comp P.toBase
  have hsY : SmoothOfRelativeDimension 1 (Q.toBase.smoothLocus.ι ≫ b ≫ π) := by
    rw [hb]
    have hsyn : SyntomicOfRelativeDimension 1 Q.toBase :=
      TauCeti.AlgebraicGeometry.PrestableFamily.syntomic Q.toBase
    have : LocallyOfFinitePresentation Q.toBase :=
      TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 Q.toBase
    have : PureRelativeDimension 1 Q.toBase :=
      TauCeti.AlgebraicGeometry.PureRelativeDimension.of_syntomicOfRelativeDimension
        (n := 1) Q.toBase
    exact AlgebraicGeometry.Scheme.Hom.smoothOfRelativeDimension_smoothLocus_ι_comp Q.toBase
  have hnodal : AtWorstNodalOfRelativeDimensionOne π :=
    HodgeAtoms.Stack.pushoutNodal_A5 hpush π hX hY
      P.toBase.smoothLocus (P.range_marking_subset_smoothLocus (Fin.last m)) hsX
      Q.toBase.smoothLocus (Q.range_marking_subset_smoothLocus (Fin.last n)) hsY
  have hproper : IsProper π := by
    have hsyn : SyntomicOfRelativeDimension 1 π := hnodal.syntomic
    have hlfp : LocallyOfFinitePresentation π :=
      TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 π
    have hlft : LocallyOfFiniteType π :=
      AlgebraicGeometry.instLocallyOfFiniteTypeOfLocallyOfFinitePresentation π
    have : IsProper (a ≫ π) := by
      rw [ha]
      exact P.prestableFamily.toIsProper
    have : IsProper (b ≫ π) := by
      rw [hb]
      exact Q.prestableFamily.toIsProper
    exact HodgeAtoms.Stack.A6 hpush π
  have hconn : GeometricallyConnected π := by
    refine ⟨AlgebraicGeometry.geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
    intro K _ g
    have : IsClosedImmersion a :=
      Stacks.AlgebraicGeometry.pushout_inl_isClosedImmersion i j
    have : IsClosedImmersion b :=
      Stacks.AlgebraicGeometry.pushout_inr_isClosedImmersion i j
    let aK : (P.pullback g).total ⟶ pullback π g :=
      pullback.lift (pullback.fst P.toBase g ≫ a) (pullback.snd P.toBase g)
        ((Category.assoc _ _ _).trans
          ((congrArg (fun q => pullback.fst P.toBase g ≫ q) ha).trans pullback.condition))
    let bK : (Q.pullback g).total ⟶ pullback π g :=
      pullback.lift (pullback.fst Q.toBase g ≫ b) (pullback.snd Q.toBase g)
        ((Category.assoc _ _ _).trans
          ((congrArg (fun q => pullback.fst Q.toBase g ≫ q) hb).trans pullback.condition))
    have hK : IsPushout ((P.pullback g).marking (Fin.last m))
        ((Q.pullback g).marking (Fin.last n)) aK bK := by
      refine isPushout_sections_baseChange hpush π g ?_ (xf := pullback.fst P.toBase g)
        (xs := pullback.snd P.toBase g) ?_ (yf := pullback.fst Q.toBase g)
        (ys := pullback.snd Q.toBase g) ?_ (IsPullback.of_hasPullback π g)
        (P.pullback_marking_fst g _) (P.pullback_marking_snd g _)
        (Q.pullback_marking_fst g _) (Q.pullback_marking_snd g _)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
        (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      · rw [ha]; exact P.marking_comp_toBase _
      · rw [ha]; exact IsPullback.of_hasPullback _ _
      · rw [hb]; exact IsPullback.of_hasPullback _ _
    have hcov : ∀ p : ↥(pullback π g), p ∈ Set.range aK ∨ p ∈ Set.range bK :=
      (HodgeAtoms.Stack.pushoutBasic_A4 (S := Spec (.of K)) hK).2.2.2
    have hunion : Set.range aK ∪ Set.range bK = Set.univ :=
      Set.eq_univ_iff_forall.mpr hcov
    have : ConnectedSpace (P.pullback g).total :=
      AlgebraicGeometry.pullback_of_geometrically
        P.prestableFamily.toGeometricallyConnected.geometrically_connectedSpace K g
    have : ConnectedSpace (Q.pullback g).total :=
      AlgebraicGeometry.pullback_of_geometrically
        Q.prestableFamily.toGeometricallyConnected.geometrically_connectedSpace K g
    have hconnA : _root_.IsConnected (Set.range aK) := isConnected_range aK.continuous
    have hconnB : _root_.IsConnected (Set.range bK) := isConnected_range bK.continuous
    have hpt : aK ((P.pullback g).marking (Fin.last m) default) =
        bK ((Q.pullback g).marking (Fin.last n) default) := by
      have h0 := congrArg (fun φ : Spec (.of K) ⟶ pullback π g => φ default) hK.w
      simpa [Scheme.Hom.comp_apply] using h0
    have hne : (Set.range aK ∩ Set.range bK).Nonempty :=
      ⟨aK ((P.pullback g).marking (Fin.last m) default),
        ⟨⟨_, rfl⟩, ⟨_, hpt.symm⟩⟩⟩
    have hconnUnion : _root_.IsConnected (Set.range aK ∪ Set.range bK) :=
      _root_.IsConnected.union hne hconnA hconnB
    rw [hunion] at hconnUnion
    exact connectedSpace_iff_univ.mpr hconnUnion
  exact {
    toIsProper := hproper
    toGeometricallyConnected := hconn
    atWorstNodalOfRelativeDimensionOne := hnodal }
end HodgeAtoms
