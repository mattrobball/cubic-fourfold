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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.cone_extension_fibrewise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.over_of_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison

public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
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

/-- On a slice object the absolute curve comparison sends the lifted family to the specified section of the tautological curve. -/
theorem qrrConeFibre 
    {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F))
    (hiF : IsSliceInclusion.{1, 0, 0, 1} F iF)
    (iU : U ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension U))
    (hiU : IsSliceInclusion.{1, 0, 1, 1} U iU)
    (eFirst : F.comp catULift.{1} ⟶ U)
    (eAbs : sliceExtension U ⟶ V.comp catULift.{1})
    (k : sliceExtension F ⟶ V)
    (hL : Nonempty (iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft k ≅
      unliftStrongTrans.{1}
        (((eFirst ≫ iU ≫
            (Over.forget S).op.toPseudofunctor.whiskerLeft eAbs) ≫
          eqToHom (pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V
            catULift.{1}).symm)))) :
    ∀ (W : Scheme.{0}) (g : W ⟶ S) (x : F.obj ⟨op (Over.mk g)⟩),
      Nonempty (@Iso ((V.comp catULift.{1}).obj ⟨op W⟩) _
        (ULiftHom.objUp.{1,1} ((k.app ⟨op W⟩).toFunctor.obj ((inclFibre (F := F) W g).obj x)))
        ((eAbs.app ⟨op W⟩).toFunctor.obj ((inclFibre (F := U) W g).obj
          ((eFirst.app ⟨op (Over.mk g)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} x))))) := by
  classical
  let abs := (Over.forget S).op.toPseudofunctor
  let assocV := pseudofunctor_comp_assoc abs V catULift.{1}
  let rightA : F.comp catULift.{1} ⟶ (abs.comp V).comp catULift.{1} :=
    (eFirst ≫ iU ≫ abs.whiskerLeft eAbs) ≫ eqToHom assocV.symm
  let t := unliftStrongTrans.{1} rightA
  have hLt : Nonempty (iF ≫ abs.whiskerLeft k ≅ t) := by
    simpa [abs, assocV, rightA, t] using hL
  have hcast (T : LocallyDiscrete (Over S)ᵒᵖ) :
      ((eqToHom (pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V
          catULift.{1}).symm).app T).toFunctor =
        (𝟭 ((((Over.forget S).op.toPseudofunctor.comp V).comp catULift.{1}).obj T :
          Cat.{1, 1})) := by
    obtain ⟨h', hh'⟩ := HodgeAtoms.Stack.eqToHom_app
      (pseudofunctor_comp_assoc (Over.forget S).op.toPseudofunctor V catULift.{1}).symm T
    rw [hh']
    have hdef : ((Over.forget S).op.toPseudofunctor.comp (V.comp catULift.{1})).obj T =
        (((Over.forget S).op.toPseudofunctor.comp V).comp catULift.{1}).obj T := rfl
    rw [Subsingleton.elim h' hdef]
    cases hdef
    rfl
  obtain ⟨eL⟩ := hLt
  intro W
  let T0 : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op W⟩
  let K : (sliceExtension F).obj T0 ⥤ V.obj T0 := (k.app T0).toFunctor
  let eAbsW : (sliceExtension U).obj T0 ⥤ (V.comp catULift.{1}).obj T0 :=
    (eAbs.app T0).toFunctor
  let downW : ULiftHom.{1} (V.obj T0) ⥤ V.obj T0 :=
    (ULiftHom.down : ULiftHom.{1} (V.obj T0) ⥤ V.obj T0)
  let Tail : (sliceExtension U).obj T0 ⥤ V.obj T0 := eAbsW ⋙ downW
  have hsummand_iso (g : W ⟶ S) :
      let T : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
      Nonempty ((inclFibre (F := F) W g ⋙ K) ≅
        ((ULiftHom.up : (F.obj T) ⥤ ULiftHom.{1} (F.obj T)) ⋙
          (eFirst.app T).toFunctor ⋙
          inclFibre (F := U) W g ⋙ Tail)) := by
    let T : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk g)⟩
    refine ⟨?_⟩
    let eApp := Pseudofunctor.StrongTrans.isoApp eL T
    have hη : ((iF ≫ abs.whiskerLeft k).app T).toFunctor ≅
        (t.app T).toFunctor :=
      Cat.Hom.toNatIso eApp
    have hLHS : ((iF ≫ abs.whiskerLeft k).app T).toFunctor =
        inclFibre (F := F) W g ⋙ K := by
      dsimp only [T, K]
      rw [Pseudofunctor.StrongTrans.comp_app, Pseudofunctor.whiskerLeft_app]
      rw [Cat.Hom.comp_toFunctor]
      rw [hiF.choose (Over.mk g)]
      rfl
    have ht : (t.app T).toFunctor =
        ((ULiftHom.up : (F.obj T) ⥤ ULiftHom.{1} (F.obj T)) ⋙
          (eFirst.app T).toFunctor ⋙
          inclFibre (F := U) W g ⋙ Tail) := by
      have hraw := congrArg CategoryTheory.Cat.Hom.toFunctor
        (unlift_cone_app_functor eFirst iU eAbs g)
      have hraw' : (t.app T).toFunctor =
          ((ULiftHom.up : (F.obj T) ⥤ ULiftHom.{1} (F.obj T)) ⋙
            (eFirst.app T).toFunctor ⋙
            (iU.app T).toFunctor ⋙
            (eAbs.app (abs.obj T)).toFunctor ⋙
            ((eqToHom (pseudofunctor_comp_assoc abs V catULift.{1}).symm).app T).toFunctor ⋙
            (ULiftHom.down : ULiftHom.{1} (V.obj (abs.obj T)) ⥤
              V.obj (abs.obj T))) := by
        simpa [t, rightA, abs, assocV, T] using hraw
      rw [hraw']
      rw [hiU.choose (Over.mk g)]
      rw [hcast T]
      rfl
    rw [hLHS, ht] at hη
    exact hη
  intro g x
  obtain ⟨a⟩ := hsummand_iso g
  exact ⟨(ULiftHom.up : V.obj T0 ⥤ ULiftHom.{1} (V.obj T0)).mapIso (a.app x)⟩

/-- A slice equivalence to a presented curve induces an equivalence on absolute stacks with the given projection and the same values on slice objects. -/
theorem qrrPresentedEquiv {S : Scheme.{0}}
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
      Nonempty (k ≫ fst ≅ g) ∧
      ∀ (W : Scheme.{0}) (t : W ⟶ S) (x : F.obj ⟨op (Over.mk t)⟩),
        Nonempty (@Iso ((V.comp catULift.{1}).obj ⟨op W⟩) _
          (ULiftHom.objUp.{1,1} ((k.app ⟨op W⟩).toFunctor.obj ((inclFibre (F := F) W t).obj x)))
          ((E.app ⟨op W⟩).toFunctor.obj ((inclFibre (F := U) W t).obj
            ((e.app ⟨op (Over.mk t)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} x))))) := by
  obtain ⟨iF, hiF⟩ := exists_isSliceInclusion (S := S) F
  obtain ⟨J⟩ := promote_concrete (Over.forget S).op.toPseudofunctor (M := sliceExtension G) jG
    (liftStrongTrans.{1} iG) eG hjG
  obtain ⟨k, hL, hk⟩ := exists_sliceExtension_cone_comparison hV hiF
    (e ≫ iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft E)
  exact ⟨k, cone_extension_fibrewise_equiv iF hiF iU hiU e he E hE k hL,
    forgettingCone_leftLeg hiF hiG k fst g q hc e π θ (iU ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft E) hk
      ⟨P ≪≫ whiskerLeftIso π J ≪≫ (α_ _ _ _).symm⟩, qrrConeFibre iF hiF iU hiU e E k hL⟩

/-- An equivalence over a projection retains any given property of its underlying stack morphism on passage to stacks over the base. -/
theorem qrrPresentedOver {S : Scheme.{0}} {N M : StackOver S} {V : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom V M.X) (g : StackOver.Hom N M)
    (P : (N.X.toSchPseudofunctor ⟶ V.toSchPseudofunctor) → Prop)
    (k : N.X.toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (pt : P k) (hk : ∀ T : Scheme.{0}, (k.app ⟨op T⟩).toFunctor.IsEquivalence)
    (l : k ≫ (show V.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from π) ≅ g.left) :
    ∃ k' : StackOver.Hom N (⟨V, π.vcomp M.toBase⟩ : StackOver S), k'.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := N.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor)) (k'.left.vcomp π) g.left) ∧ P k'.left := by
  obtain ⟨k', hk'⟩ := forgettingRightLeg_over (M := N) (C := (⟨V, π.vcomp M.toBase⟩ : StackOver S)) (B := M)
    g (Over.homMk π rfl) k l.symm
  refine ⟨k', ?_, ?_, ?_⟩
  · rw [hk']
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff (show StackInGroupoids.Hom N.X V from k)).mpr hk
  · rw [hk']
    exact ⟨l⟩
  · rw [hk']
    exact pt

/-- On each slice object the comparison map carries the extra mark to its image under the first-mark contraction. -/
abbrev QrrMarkedPointLaw (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (hStable : β ≠ 0 ∨ 3 ≤ n) {hM : IsDeligneMumford M(Y,n,β).X}
    (W : StableMapMarkedCotangentPresentation Y n β hM) 
    (k : M(Y,n+1,β).X.toSchPseudofunctor ⟶ W.U.toSchPseudofunctor) : Prop :=
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let d := (actualStabilizationStableRange Y n β hStable).2.val
      ∀ (T : Scheme.{0}) (t : T ⟶ B₀)
        (x : (degreeStableMapProperty Y (n+1) β).fullsubcategory.obj ⟨op (Over.mk t)⟩),
        Nonempty (@Iso ((W.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T⟩) _
          (ULiftHom.objUp.{1,1} ((k.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk (F := (degreeStableMapProperty Y (n+1) β).fullsubcategory) t x)))
          ((W.eU.app ⟨op T⟩).toFunctor.obj (SliceExtension.mk (F := (tautologicalCurve Y n β).1) t
            ((d.2.2.1.app ⟨op (Over.mk t)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} x)))))

attribute [local irreducible] IsCoherentSliceComparison sliceExtension in
set_option cleanup.letToHave false in
/-- The universal curve comparison identifies each extra-mark family with the tautological point specified by first-mark stabilization. -/
theorem qrrMarkedPointEquiv (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (hStable : β ≠ 0 ∨ 3 ≤ n) {hM : IsDeligneMumford M(Y,n,β).X}
    (W : StableMapMarkedCotangentPresentation Y n β hM) :
    ∃ k : StackOver.Hom M(Y,(n + 1),β) U(W,M(Y,n,β)), k.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M(Y,(n + 1),β).X.toSchPseudofunctor) (G := M(Y,n,β).X.toSchPseudofunctor))
        (k.left.vcomp W.π) (actualStabilizationStableRange Y n β hStable).2.val.2.1.left) ∧
      QrrMarkedPointLaw Y n β hStable W k.left := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n + 1) β
  obtain ⟨θ, hc⟩ := actualStabilizationStableRange_theta_and_coherent Y n β hStable _ _ _ rfl rfl rfl
  obtain ⟨fst, hfst, ⟨P⟩⟩ := W.exists_projection_iso
  have hf : fst = W.π := eq_of_heq hfst
  subst hf
  obtain ⟨eM, hjM⟩ := W.exists_jM_iso_liftStrongTrans
  have h := @qrrPresentedEquiv (Spec (.of ℂ))
    (degreeStableMapProperty Y (n + 1) β).fullsubcategory (degreeStableMapProperty Y n β).fullsubcategory
    (tautologicalCurve Y n β).1 W.U.toSchPseudofunctor (fun T => W.U.isGroupoid T.unop)
    W.iM W.isSliceInclusion_iM W.iU W.isSliceInclusion_iU W.jM eM hjM W.eU
    W.eU_isEquivalence W.π (tautologicalCurve Y n β).2 P
    (actualStabilizationStableRange Y n β hStable).2.val.2.1.left
    (actualStabilizationStableRange Y n β hStable).2.val.1 hc
    (actualStabilizationStableRange Y n β hStable).2.val.2.2.1 θ
    (fun T => actualStabilizationStableRange_eFirst_isEquivalence Y n β hStable T.as.unop)
  obtain ⟨k, hk, ⟨l⟩, point⟩ := h
  exact qrrPresentedOver W.π (actualStabilizationStableRange Y n β hStable).2.val.2.1
    (QrrMarkedPointLaw Y n β hStable W) k point hk l

end HodgeAtoms
