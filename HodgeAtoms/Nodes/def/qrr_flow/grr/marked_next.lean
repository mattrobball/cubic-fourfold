module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.forgetting_left_leg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.promote_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.slice_extension_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.cone_extension_fibrewise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.over_of_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison

public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
/-- The curve of a presentation, over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver B₀)

/-- A map of stacks that is an equivalence, given together with its composite to a stack over the base, is an
equivalence over the base. -/
theorem exists_equiv_over_of_cell {S : Scheme.{0}} {N M : StackOver S} {V : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom V M.X) (g : StackOver.Hom N M)
    (k : N.X.toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (hk : ∀ T : Scheme.{0}, (k.app ⟨op T⟩).toFunctor.IsEquivalence)
    (l : k ≫ (show V.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from π) ≅ g.left) :
    ∃ k' : StackOver.Hom N (⟨V, π.vcomp M.toBase⟩ : StackOver S), k'.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := N.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor)) (k'.left.vcomp π) g.left) := by
  obtain ⟨k', hk'⟩ := forgettingRightLeg_over (M := N) (C := (⟨V, π.vcomp M.toBase⟩ : StackOver S)) (B := M)
    g (Over.homMk π rfl) k l.symm
  refine ⟨k', ?_, ?_⟩
  · rw [hk']
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff (show StackInGroupoids.Hom N.X V from k)).mpr hk
  · rw [hk']
    exact ⟨l⟩

/-- A presentation of a curve over the slice extension of `G` and an equivalence from `F` to this curve give an
equivalence from the slice extension of `F` to the presented curve, over the slice extension of `G`. -/
theorem exists_equiv_of_presented_curve {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}} (hV : ∀ T : Scheme.{0}ᵒᵖ, IsGroupoid (V.obj ⟨T⟩))
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    (hiG : IsSliceInclusion.{1, 0, 0, 1} G iG)
    {iU : U ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U)}
    (hiU : IsSliceInclusion.{1, 0, 1, 1} U iU)
    (jG : G.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension G).comp catULift.{1}))
    (eG : ∀ T, jG.app T ≅ (liftStrongTrans.{1} iG).app T)
    (hjG : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (G.comp catULift.{1}).map f ◁ (eG b).hom ≫ ((liftStrongTrans.{1} iG).naturality f).hom =
        (jG.naturality f).hom ≫ (eG a).hom ▷
          (((Over.forget S).op.toPseudofunctor.comp (sliceExtension G)).comp catULift.{1}).map f)
    (E : sliceExtension U ⟶ V.comp catULift.{1})
    (hE : ∀ T : Scheme.{0}, (E.app ⟨op T⟩).toFunctor.IsEquivalence)
    (fst : V ⟶ sliceExtension G) (π : U ⟶ G.comp catULift.{1})
    (P : (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft E) ≫
      (Over.forget S).op.toPseudofunctor.whiskerLeft (liftStrongTrans.{1} fst) ≅ π ≫ jG)
    (g : sliceExtension F ⟶ sliceExtension G) (q : F ⟶ G) (hc : IsCoherentSliceComparison rfl rfl q g)
    (e : F.comp catULift.{1} ⟶ U) (θ : e ≫ π ≅ liftStrongTrans.{1} q)
    (he : ∀ T : LocallyDiscrete (Over S)ᵒᵖ, (e.app T).toFunctor.IsEquivalence) :
    ∃ k : sliceExtension F ⟶ V, (∀ T : Scheme.{0}, (k.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (k ≫ fst ≅ g) := by
  obtain ⟨iF, hiF⟩ := exists_isSliceInclusion (S := S) F
  obtain ⟨J⟩ := promote_concrete (Over.forget S).op.toPseudofunctor (M := sliceExtension G) jG
    (liftStrongTrans.{1} iG) eG hjG
  obtain ⟨k, hL, hk⟩ := exists_sliceExtension_cone_comparison hV hiF
    (e ≫ iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft E)
  exact ⟨k, cone_extension_fibrewise_equiv iF hiF iU hiU e he E hE k hL,
    forgettingCone_leftLeg hiF hiG k fst g q hc e π θ (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft E) hk
      ⟨P ≪≫ whiskerLeftIso π J ≪≫ (α_ _ _ _).symm⟩⟩

attribute [local irreducible] IsCoherentSliceComparison sliceExtension in
set_option cleanup.letToHave false in
/-- **The universal curve is the stack of stable maps with one more mark.** If the class is not zero or there
are at least three marks, then the stack of stable maps with one more mark is equivalent to the universal curve,
over the complex numbers and over the map that forgets the first mark. -/
theorem exists_equiv_markedCurve (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (hStable : β ≠ 0 ∨ 3 ≤ n) {hM : IsDeligneMumford M(Y,n,β).X}
    (W : StableMapMarkedCotangentPresentation Y n β hM) :
    ∃ k : StackOver.Hom M(Y,(n + 1),β) U(W,M(Y,n,β)), k.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M(Y,(n + 1),β).X.toSchPseudofunctor) (G := M(Y,n,β).X.toSchPseudofunctor))
        (k.left.vcomp W.π) (actualStabilizationStableRange Y n β hStable).2.val.2.1.left) := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n + 1) β
  obtain ⟨θ, hc⟩ := actualStabilizationStableRange_theta_and_coherent Y n β hStable _ _ _ rfl rfl rfl
  obtain ⟨fst, hfst, ⟨P⟩⟩ := W.exists_projection_iso
  obtain ⟨eM, hjM⟩ := W.exists_jM_iso_liftStrongTrans
  have h := @exists_equiv_of_presented_curve (Spec (.of ℂ))
    (degreeStableMapProperty Y (n + 1) β).fullsubcategory (degreeStableMapProperty Y n β).fullsubcategory
    (tautologicalCurve Y n β).1 W.U.toSchPseudofunctor (fun T => W.U.isGroupoid T.unop)
    W.iM W.isSliceInclusion_iM W.iU W.isSliceInclusion_iU W.jM eM hjM W.eU
    W.eU_isEquivalence fst (tautologicalCurve Y n β).2 P
    (actualStabilizationStableRange Y n β hStable).2.val.2.1.left
    (actualStabilizationStableRange Y n β hStable).2.val.1 hc
    (actualStabilizationStableRange Y n β hStable).2.val.2.2.1 θ
    (fun T => actualStabilizationStableRange_eFirst_isEquivalence Y n β hStable T.as.unop)
  have hf : fst = W.π := eq_of_heq hfst
  subst hf
  obtain ⟨k, hk, ⟨l⟩⟩ := h
  exact exists_equiv_over_of_cell W.π _ k hk l

end HodgeAtoms
