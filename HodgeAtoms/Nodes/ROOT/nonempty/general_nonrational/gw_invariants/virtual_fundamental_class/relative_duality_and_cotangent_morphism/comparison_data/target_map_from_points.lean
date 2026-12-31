module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.extra.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The underlying point of an object of the universal target codomain. -/
noncomputable def universalTargetCodomainPoint
    (Y : SmoothProjectiveComplexVariety)
    {T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
    (y : (universalTargetCodomain Y).obj T) : T.as.unop.left ⟶ Y.scheme :=
  (ULiftHom.objDown.{1, 1} (C := ULift.{1} (Discrete (T.as.unop.left ⟶ Y.scheme))) y).down.as

private lemma universalTargetCodomainPoint_eq_of_hom
    (Y : SmoothProjectiveComplexVariety)
    {T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
    {M N : (universalTargetCodomain Y).obj T} (φ : M ⟶ N) :
    universalTargetCodomainPoint Y M = universalTargetCodomainPoint Y N := by
  unfold universalTargetCodomainPoint
  exact Discrete.eq_of_hom φ.down

private lemma universalTargetCodomain_hom_subsingleton
    (Y : SmoothProjectiveComplexVariety) (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
    (A B : (universalTargetCodomain Y).obj T) :
    Subsingleton (A ⟶ B) := by
  refine ⟨fun f g => ?_⟩
  unfold universalTargetCodomain
  dsimp only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp, Prefunctor.comp]
  apply ULift.ext
  exact Discrete.hom_eq

private lemma universalTargetCodomainPoint_injective
    (Y : SmoothProjectiveComplexVariety)
    {T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
    {M N : (universalTargetCodomain Y).obj T}
    (h : universalTargetCodomainPoint Y M = universalTargetCodomainPoint Y N) :
    M = N := by
  unfold universalTargetCodomainPoint at h
  apply ULift.ext
  apply Discrete.ext
  exact h

private lemma universalTargetCodomainPoint_target_obj
    (Y : SmoothProjectiveComplexVariety)
    {T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
    (M : (schemeStack Y.scheme).toSchPseudofunctor.obj ⟨op T.as.unop.left⟩) :
    universalTargetCodomainPoint Y
      (show (universalTargetCodomain Y).obj T from M) = M.down.as := by
  unfold universalTargetCodomainPoint universalTargetCodomain
  dsimp only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
    Prefunctor.comp, catULift]
  rfl

/-- The point of `Y` attached to an object of the slice extension of the tautological curve. -/
noncomputable def sliceExtensionTargetPoint
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (z : (sliceExtension (tautologicalCurve Y n β).1).obj V) :
    V.as.unop ⟶ Y.scheme :=
  let g : V.as.unop ⟶ Spec (.of ℂ) := SliceExtension.g z
  let x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩ :=
    (SliceExtension.base_eq z).symm ▸ z.1.fiber
  universalTargetCodomainPoint Y
    (((universalTargetMorphism Y n β).app ⟨op (Over.mk g)⟩).toFunctor.obj x)

/-- On a slice-extension object presented by `mk`, the point is the universal target point. -/
lemma sliceExtensionTargetPoint_mk
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {T : Scheme.{0}} (g : T ⟶ Spec (.of ℂ))
    (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩) :
    sliceExtensionTargetPoint Y n β ⟨op T⟩ (SliceExtension.mk g x) =
      universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app ⟨op (Over.mk g)⟩).toFunctor.obj x) := by
  unfold sliceExtensionTargetPoint
  rfl

/-- The point map on the universal target codomain preserves pullbacks by composition in the
base. -/
lemma universalTargetCodomain_map_point
    (Y : SmoothProjectiveComplexVariety)
    {V W : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (s : V ⟶ W)
    (y : (universalTargetCodomain Y).obj V) :
    universalTargetCodomainPoint Y
        (((universalTargetCodomain Y).map s).toFunctor.obj y) =
      s.as.unop.left ≫ universalTargetCodomainPoint Y y := by
  unfold universalTargetCodomainPoint universalTargetCodomain
  dsimp only [Pseudofunctor.comp, PrelaxFunctor.comp, PrelaxFunctorStruct.comp,
    Prefunctor.comp]
  rfl

private lemma universalTargetMorphism_point_naturality
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {T T' : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : T ⟶ T')
    (x : (tautologicalCurve Y n β).1.obj T) :
    universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app T').toFunctor.obj
          (((tautologicalCurve Y n β).1.map f).toFunctor.obj x)) =
      f.as.unop.left ≫
        universalTargetCodomainPoint Y
          (((universalTargetMorphism Y n β).app T).toFunctor.obj x) := by
  let η := universalTargetMorphism Y n β
  have h1 := universalTargetCodomainPoint_eq_of_hom Y (η.naturalityObjIso f x).hom
  exact h1.trans (universalTargetCodomain_map_point Y f (η.app T |>.toFunctor.obj x))

/-- Two slice-extension objects connected by a morphism have the same target point. -/
lemma sliceExtensionTargetPoint_eq_of_hom
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {z z' : (sliceExtension (tautologicalCurve Y n β).1).obj V} (φ : z ⟶ z') :
    sliceExtensionTargetPoint Y n β V z = sliceExtensionTargetPoint Y n β V z' := by
  let F0 := (tautologicalCurve Y n β).1
  obtain ⟨g, x, rfl⟩ : ∃ (g : V.as.unop ⟶ Spec (.of ℂ))
      (x : F0.obj ⟨op (Over.mk g)⟩), z = SliceExtension.mk (F := F0) g x :=
    ⟨SliceExtension.g z, (SliceExtension.base_eq z).symm ▸ z.1.fiber,
      (SliceExtension.mk_eta z).symm⟩
  obtain ⟨g', x', rfl⟩ : ∃ (g' : V.as.unop ⟶ Spec (.of ℂ))
      (x' : F0.obj ⟨op (Over.mk g')⟩), z' = SliceExtension.mk (F := F0) g' x' :=
    ⟨SliceExtension.g z', (SliceExtension.base_eq z').symm ▸ z'.1.fiber,
      (SliceExtension.mk_eta z').symm⟩
  rw [sliceExtensionTargetPoint_mk, sliceExtensionTargetPoint_mk]
  have hgg : g = g' := SliceExtension.g_eq_of_hom φ
  subst g'
  have hleft : φ.1.base.left = 𝟙 V.as.unop := by
    letI : (totalProj F0).IsHomLift (𝟙 V.as.unop) φ.1 := φ.2
    have h := IsHomLift.fac' (totalProj F0) (𝟙 V.as.unop) φ.1
    simpa [SliceExtension.mk, totalProj, Pseudofunctor.CoGrothendieck.forget,
      Over.mk_left] using h
  let T0 : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ := ⟨op (Over.mk g)⟩
  let r : T0 ⟶ T0 := φ.1.base.op.toLoc
  let η := universalTargetMorphism Y n β
  have hstep1 : universalTargetCodomainPoint Y
      ((η.app T0).toFunctor.obj x) =
      universalTargetCodomainPoint Y
        ((η.app T0).toFunctor.obj ((F0.map r).toFunctor.obj x')) :=
    universalTargetCodomainPoint_eq_of_hom Y
      ((η.app T0).toFunctor.map (φ.1.fiber : x ⟶ (F0.map r).toFunctor.obj x'))
  have hstep2 : universalTargetCodomainPoint Y
      ((η.app T0).toFunctor.obj ((F0.map r).toFunctor.obj x')) =
      universalTargetCodomainPoint Y
        (((universalTargetCodomain Y).map r).toFunctor.obj ((η.app T0).toFunctor.obj x')) :=
    universalTargetCodomainPoint_eq_of_hom Y (η.naturalityObjIso r x').hom
  have hstep3 : universalTargetCodomainPoint Y
      (((universalTargetCodomain Y).map r).toFunctor.obj ((η.app T0).toFunctor.obj x')) =
      r.as.unop.left ≫ universalTargetCodomainPoint Y ((η.app T0).toFunctor.obj x') :=
    universalTargetCodomain_map_point Y r ((η.app T0).toFunctor.obj x')
  have hr : r.as.unop.left = 𝟙 V.as.unop := hleft
  calc universalTargetCodomainPoint Y ((η.app T0).toFunctor.obj x)
      = universalTargetCodomainPoint Y
          ((η.app T0).toFunctor.obj ((F0.map r).toFunctor.obj x')) := hstep1
    _ = universalTargetCodomainPoint Y
          (((universalTargetCodomain Y).map r).toFunctor.obj ((η.app T0).toFunctor.obj x')) :=
        hstep2
    _ = r.as.unop.left ≫ universalTargetCodomainPoint Y ((η.app T0).toFunctor.obj x') := hstep3
    _ = universalTargetCodomainPoint Y ((η.app T0).toFunctor.obj x') := by
        rw [hr]
        exact Category.id_comp _

/-- The target point of a pulled-back slice-extension object is the composite with the pullback. -/
lemma sliceExtensionTargetPoint_pull
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {V W : LocallyDiscrete Scheme.{0}ᵒᵖ} (v : V ⟶ W)
    (z : (sliceExtension (tautologicalCurve Y n β).1).obj V) :
    sliceExtensionTargetPoint Y n β W
        (((sliceExtension (tautologicalCurve Y n β).1).map v).toFunctor.obj z) =
      v.as.unop ≫ sliceExtensionTargetPoint Y n β V z := by
  let F0 := (tautologicalCurve Y n β).1
  obtain ⟨g, x, rfl⟩ : ∃ (g : V.as.unop ⟶ Spec (.of ℂ))
      (x : F0.obj ⟨op (Over.mk g)⟩), z = SliceExtension.mk (F := F0) g x :=
    ⟨SliceExtension.g z, (SliceExtension.base_eq z).symm ▸ z.1.fiber,
      (SliceExtension.mk_eta z).symm⟩
  let f₁ : Over.mk (v.as.unop ≫ g) ⟶ Over.mk g := Over.homMk v.as.unop rfl
  have hf₁ : f₁.left = v.as.unop := rfl
  have hpull := pullObj_mk (F := F0) f₁ x
  have hpull' : SliceExtension.mk (F := F0) (v.as.unop ≫ g)
      ((F0.map f₁.op.toLoc).toFunctor.obj x) =
        (SliceExtension.pull v.as.unop).obj (SliceExtension.mk (F := F0) g x) := by
    apply Subtype.ext
    exact congrArg Subtype.val hpull
  have hσ : ((sliceExtension F0).map v).toFunctor.obj (SliceExtension.mk (F := F0) g x) =
      (SliceExtension.pull v.as.unop).obj (SliceExtension.mk (F := F0) g x) := rfl
  rw [hσ, ← hpull', sliceExtensionTargetPoint_mk, sliceExtensionTargetPoint_mk]
  let r : (⟨op (Over.mk g)⟩ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) ⟶
      (⟨op (Over.mk (v.as.unop ≫ g))⟩ : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) :=
    f₁.op.toLoc
  have hnat := universalTargetMorphism_point_naturality Y n β r x
  have hr : r.as.unop.left = v.as.unop := rfl
  calc universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app ⟨op (Over.mk (v.as.unop ≫ g))⟩).toFunctor.obj
          ((F0.map r).toFunctor.obj x))
      = r.as.unop.left ≫ universalTargetCodomainPoint Y
          (((universalTargetMorphism Y n β).app ⟨op (Over.mk g)⟩).toFunctor.obj x) := hnat
    _ = v.as.unop ≫ universalTargetCodomainPoint Y
          (((universalTargetMorphism Y n β).app ⟨op (Over.mk g)⟩).toFunctor.obj x) := by
        rw [hr]

/-- A slice inclusion is essentially surjective onto its slice extension. -/
lemma exists_sliceLift_of_isSliceInclusion
    {S : Scheme.{0}}
    {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀)}
    (hM : IsSliceInclusion.{1, 0, 1, 1} M₀ iM) {W : Scheme.{0}}
    (y : (sliceExtension M₀).obj ⟨op W⟩) :
    ∃ (k : W ⟶ S) (u : M₀.obj ⟨op (Over.mk k)⟩),
      Nonempty ((iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ y) :=
  ⟨SliceExtension.g y, (SliceExtension.base_eq y).symm ▸ y.1.fiber,
    ⟨eqToIso ((Functor.congr_obj (hM.1 (Over.mk (SliceExtension.g y)))
      ((SliceExtension.base_eq y).symm ▸ y.1.fiber)).trans (SliceExtension.mk_eta y))⟩⟩

/-- The target point attached to a lifted slice object at a base inclusion. -/
lemma sliceExtensionTargetPoint_iU
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (hiU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (T : Over (Spec (.of ℂ)))
    (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) :
    sliceExtensionTargetPoint Y n β ⟨op T.left⟩
        ((iU.app ⟨op T⟩).toFunctor.obj x) =
      universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app ⟨op T⟩).toFunctor.obj x) := by
  let F0 := (tautologicalCurve Y n β).1
  let z : (sliceExtension F0).obj ⟨op T.left⟩ := (iU.app ⟨op T⟩).toFunctor.obj x
  have hfun : (iU.app ⟨op T⟩).toFunctor = inclFibre (F := F0) T.left T.hom := hiU.1 T
  have hz : z = SliceExtension.mk (F := F0) T.hom x :=
    (congrArg (fun G => G.obj x) hfun).trans rfl
  change sliceExtensionTargetPoint Y n β ⟨op T.left⟩ z =
    universalTargetCodomainPoint Y
      (((universalTargetMorphism Y n β).app ⟨op T⟩).toFunctor.obj x)
  rw [hz, sliceExtensionTargetPoint_mk]
  rfl

/-- A chosen preimage in the slice extension under the fibrewise equivalence `eAbs`. -/
noncomputable def sliceExtensionPreimage
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (u : (TauCeti.Stack.twoFiberProduct p q).obj V) :
    { z : (sliceExtension (tautologicalCurve Y n β).1).obj V //
      Nonempty ((eAbs.app V).toFunctor.obj z ≅ u) } := by
  classical
  have hEq : (eAbs.app ⟨op V.as.unop⟩).toFunctor.IsEquivalence := heAbs V.as.unop
  have hEq' : (eAbs.app V).toFunctor.IsEquivalence := hEq
  letI : (eAbs.app V).toFunctor.IsEquivalence := hEq'
  exact ⟨Functor.objPreimage (eAbs.app V).toFunctor u,
    ⟨Functor.objObjPreimageIso (eAbs.app V).toFunctor u⟩⟩

/-- The target point attached to an object of the comparison stack. -/
noncomputable def targetMapPoint
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (u : (TauCeti.Stack.twoFiberProduct p q).obj V) :
    V.as.unop ⟶ Y.scheme :=
  sliceExtensionTargetPoint Y n β V (sliceExtensionPreimage Y n β p q eAbs heAbs V u).1

/-- The point of an object of the universal target codomain given by a lifted morphism `v`. -/
lemma universalTargetCodomainPoint_of_ulift
    (Y : SmoothProjectiveComplexVariety)
    {T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
    (v : T.as.unop.left ⟶ Y.scheme) :
    universalTargetCodomainPoint Y
      (ULift.up (Discrete.mk v) : (universalTargetCodomain Y).obj T) = v := by
  unfold universalTargetCodomainPoint
  rfl

/-- The target point of an object depends only on a chosen preimage under `eAbs`. -/
lemma targetMapPoint_eq_of_preimage
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (u : (TauCeti.Stack.twoFiberProduct p q).obj V)
    (z : (sliceExtension (tautologicalCurve Y n β).1).obj V)
    (e : (eAbs.app V).toFunctor.obj z ≅ u) :
    targetMapPoint Y n β p q eAbs heAbs V u =
      sliceExtensionTargetPoint Y n β V z := by
  classical
  let z0 := (sliceExtensionPreimage Y n β p q eAbs heAbs V u).1
  obtain ⟨e0⟩ := (sliceExtensionPreimage Y n β p q eAbs heAbs V u).2
  have hV : (eAbs.app V).toFunctor.IsEquivalence := by
    have h := heAbs V.as.unop
    exact h
  haveI : (eAbs.app V).toFunctor.Full := hV.full
  haveI : (eAbs.app V).toFunctor.Faithful := hV.faithful
  let isoPre := Functor.preimageIso (eAbs.app V).toFunctor (e0 ≪≫ e.symm)
  change sliceExtensionTargetPoint Y n β V z0 = sliceExtensionTargetPoint Y n β V z
  exact sliceExtensionTargetPoint_eq_of_hom Y n β (V := V) isoPre.hom

/-- The target point of the exact image under `eAbs` of a slice object is its slice target point. -/
lemma targetMapPoint_eq_of_preimage_obj
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (z : (sliceExtension (tautologicalCurve Y n β).1).obj V) :
    targetMapPoint Y n β p q eAbs heAbs V
        ((eAbs.app V).toFunctor.obj z) =
      sliceExtensionTargetPoint Y n β V z := by
  classical
  let z0 := (sliceExtensionPreimage Y n β p q eAbs heAbs V
    ((eAbs.app V).toFunctor.obj z)).1
  obtain ⟨e0⟩ := (sliceExtensionPreimage Y n β p q eAbs heAbs V
    ((eAbs.app V).toFunctor.obj z)).2
  have hV : (eAbs.app V).toFunctor.IsEquivalence := by
    have h := heAbs V.as.unop
    exact h
  haveI : (eAbs.app V).toFunctor.Full := hV.full
  haveI : (eAbs.app V).toFunctor.Faithful := hV.faithful
  let isoPre := Functor.preimageIso (eAbs.app V).toFunctor e0
  change sliceExtensionTargetPoint Y n β V z0 = sliceExtensionTargetPoint Y n β V z
  exact sliceExtensionTargetPoint_eq_of_hom Y n β (V := V) isoPre.hom

/-- The target point is constant along morphisms in a fibre of the comparison stack. -/
lemma targetMapPoint_eq_of_hom
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    {x y : (TauCeti.Stack.twoFiberProduct p q).obj V} (k : x ⟶ y) :
    targetMapPoint Y n β p q eAbs heAbs V x =
      targetMapPoint Y n β p q eAbs heAbs V y := by
  classical
  let zx := (sliceExtensionPreimage Y n β p q eAbs heAbs V x).1
  let zy := (sliceExtensionPreimage Y n β p q eAbs heAbs V y).1
  obtain ⟨ex⟩ := (sliceExtensionPreimage Y n β p q eAbs heAbs V x).2
  obtain ⟨ey⟩ := (sliceExtensionPreimage Y n β p q eAbs heAbs V y).2
  have hV : (eAbs.app V).toFunctor.IsEquivalence := by
    have h := heAbs V.as.unop
    exact h
  haveI : (eAbs.app V).toFunctor.Full := hV.full
  let φ : (eAbs.app V).toFunctor.obj zx ⟶ (eAbs.app V).toFunctor.obj zy :=
    ex.hom ≫ ULift.up k ≫ ey.inv
  let hpre : zx ⟶ zy := (eAbs.app V).toFunctor.preimage φ
  change sliceExtensionTargetPoint Y n β V zx = sliceExtensionTargetPoint Y n β V zy
  exact sliceExtensionTargetPoint_eq_of_hom Y n β (V := V) hpre

/-- The target point is natural under pullback in the comparison stack. -/
lemma targetMapPoint_pull
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    {V W : LocallyDiscrete Scheme.{0}ᵒᵖ} (v : V ⟶ W)
    (x : (TauCeti.Stack.twoFiberProduct p q).obj V) :
    targetMapPoint Y n β p q eAbs heAbs W
        (((TauCeti.Stack.twoFiberProduct p q).map v).toFunctor.obj x) =
      v.as.unop ≫ targetMapPoint Y n β p q eAbs heAbs V x := by
  classical
  let z0 := (sliceExtensionPreimage Y n β p q eAbs heAbs V x).1
  obtain ⟨ex⟩ := (sliceExtensionPreimage Y n β p q eAbs heAbs V x).2
  let z' := ((sliceExtension (tautologicalCurve Y n β).1).map v).toFunctor.obj z0
  let ez : (eAbs.app W).toFunctor.obj z' ≅
      ((TauCeti.Stack.twoFiberProduct p q).map v).toFunctor.obj x :=
    (eAbs.naturalityObjIso v z0) ≪≫
      ((((TauCeti.Stack.twoFiberProduct p q).comp catULift.{1}).map v).toFunctor.mapIso ex)
  have hL := targetMapPoint_eq_of_preimage Y n β p q eAbs heAbs W
    (((TauCeti.Stack.twoFiberProduct p q).map v).toFunctor.obj x) z' ez
  rw [hL, sliceExtensionTargetPoint_pull Y n β (V := V) (W := W) v z0]
  rfl

/-- The target map `U ⟶ h_Y` built from the target points. -/
noncomputable def targetMapFromPoints
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) :
    StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme) :=
  HodgeAtoms.schemeStackHomOfPoints
    (K := twoFibreProductStack p q) (S := Y.scheme)
    (point := fun V u => targetMapPoint Y n β p q eAbs heAbs V u)
    (map_eq := fun V {x y} k =>
      targetMapPoint_eq_of_hom Y n β p q eAbs heAbs V k)
    (pull_eq := fun {V W} v x =>
      targetMapPoint_pull Y n β p q eAbs heAbs v x)

/-- On objects, the target map evaluates to the target point it was built from. -/
lemma targetMapFromPoints_app_obj
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (u : (twoFibreProductStack p q).toSchPseudofunctor.obj V) :
    ((targetMapFromPoints Y n β p q eAbs heAbs).app V).toFunctor.obj u =
      ULift.up (Discrete.mk (targetMapPoint Y n β p q eAbs heAbs V u)) := by
  rfl

private theorem nonempty_iso_of_cast_left
    (Y : SmoothProjectiveComplexVariety)
    {X P : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (h : P = universalTargetCodomain Y) {x : X ⟶ P}
    {y : X ⟶ universalTargetCodomain Y}
    (hpt : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (z : X.obj T),
      universalTargetCodomainPoint Y
        (cast (congrArg (fun R => (R.obj T : Type _)) h) ((x.app T).toFunctor.obj z)) =
      universalTargetCodomainPoint Y ((y.app T).toFunctor.obj z)) :
    Nonempty (cast (congrArg (fun R => X ⟶ R) h) x ≅ y) := by
  cases h
  change Nonempty (x ≅ y)
  have hpt' : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (z : X.obj T),
      universalTargetCodomainPoint Y ((x.app T).toFunctor.obj z) =
        universalTargetCodomainPoint Y ((y.app T).toFunctor.obj z) := by
    intro T z
    simpa using hpt T z
  have hobj : ∀ (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (z : X.obj T),
      (x.app T).toFunctor.obj z = (y.app T).toFunctor.obj z :=
    fun T z => universalTargetCodomainPoint_injective Y (hpt' T z)
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun T => Cat.Hom.isoMk (NatIso.ofComponents
      (fun z => eqToIso (hobj T z))
      (fun {a b} φ => (universalTargetCodomain_hom_subsingleton Y T _ _).elim _ _)))
    (fun {T T'} f => ?_)⟩
  apply Cat.Hom₂.ext
  ext z
  exact (universalTargetCodomain_hom_subsingleton Y T' _ _).elim _ _

private lemma left_app_point
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (F' : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
    (x : (tautologicalCurve Y n β).1.obj T) :
    universalTargetCodomainPoint Y
      (((iU ≫ ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (eAbs ≫ liftStrongTrans.{1} F'))).app T).toFunctor.obj x) =
      ((F'.app ⟨op T.as.unop.left⟩).toFunctor.obj
        ((eAbs.app ⟨op T.as.unop.left⟩).toFunctor.obj
          ((iU.app T).toFunctor.obj x))).down.as := by
  have hobj : (((iU ≫ ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft
          (eAbs ≫ liftStrongTrans.{1} F'))).app T).toFunctor.obj x) =
      ((F'.app ⟨op T.as.unop.left⟩).toFunctor.obj
        ((eAbs.app ⟨op T.as.unop.left⟩).toFunctor.obj
          ((iU.app T).toFunctor.obj x)) :
        (schemeStack Y.scheme).toSchPseudofunctor.obj ⟨op T.as.unop.left⟩) := by
    rfl
  rw [hobj]
  exact universalTargetCodomainPoint_target_obj Y _

lemma schemeStack_point_eq_of_iso
    {X : StackInGroupoids.{0}} {S : Scheme.{0}}
    (F : StackInGroupoids.Hom X (schemeStack S))
    {T : Scheme.{0}} {x y : X.toSchPseudofunctor.obj ⟨op T⟩} (e : x ≅ y) :
    ((F.app ⟨op T⟩).toFunctor.obj x).down.as =
      ((F.app ⟨op T⟩).toFunctor.obj y).down.as := by
  exact Pseudofunctor.ofPresheaf.eq_of_hom
    (P := yoneda.obj S)
    ((F.app ⟨op T⟩).toFunctor.map e.hom)

/-- The target map from points satisfies the absolute target comparison condition. -/
theorem targetMapFromPoints_onComparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (hiU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) :
    IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs
      (targetMapFromPoints Y n β p q eAbs heAbs) := by
  classical
  rw [IsUniversalStableMapTargetAbsoluteLift.onComparison_iff]
  let S : Scheme.{0} := Spec (.of ℂ)
  let U₀ := (tautologicalCurve Y n β).1
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  let target := (schemeStack Y.scheme).toSchPseudofunctor
  let F := targetMapFromPoints Y n β p q eAbs heAbs
  let η := universalTargetMorphism Y n β
  let leftF := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} F)
  have hTarget : abs.comp (target.comp catULift.{1}) = universalTargetCodomain Y :=
    comp_catULift_eq_universalTargetCodomain Y
  refine ⟨?_, ?_⟩
  · apply nonempty_iso_of_cast_left Y hTarget
    intro T z
    have hcast : ∀ M : (abs.comp (target.comp catULift.{1})).obj T,
        cast (congrArg (fun R => (R.obj T : Type _)) hTarget) M = M :=
      fun M => eq_of_heq (cast_heq _ _)
    rw [hcast]
    let b : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op T.as.unop.left⟩
    let u0 : (TauCeti.Stack.twoFiberProduct p q).obj b :=
      (eAbs.app b).toFunctor.obj ((iU.app T).toFunctor.obj z)
    have hleft := left_app_point Y n β p q iU eAbs F T z
    have hFpoint : ((F.app b).toFunctor.obj u0).down.as =
        targetMapPoint Y n β p q eAbs heAbs b u0 := by
      rw [targetMapFromPoints_app_obj Y n β p q eAbs heAbs b u0]
    have hpre := targetMapPoint_eq_of_preimage_obj Y n β p q eAbs heAbs b
      ((iU.app T).toFunctor.obj z)
    have hiUpt := sliceExtensionTargetPoint_iU Y n β iU hiU T.as.unop z
    calc universalTargetCodomainPoint Y ((leftF.app T).toFunctor.obj z)
        = ((F.app b).toFunctor.obj u0).down.as := hleft
      _ = targetMapPoint Y n β p q eAbs heAbs b u0 := hFpoint
      _ = sliceExtensionTargetPoint Y n β b ((iU.app T).toFunctor.obj z) := hpre
      _ = universalTargetCodomainPoint Y ((η.app T).toFunctor.obj z) := hiUpt
  · intro F'
    dsimp only
    intro hF'
    let leftF' := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} F')
    have heq : F = F' := by
      apply strongTrans_eq_of_pt (C := Scheme.{0}) (P := yoneda.obj Y.scheme)
      intro T u
      change ((F.app ⟨op T⟩).toFunctor.obj u).down.as =
        ((F'.app ⟨op T⟩).toFunctor.obj u).down.as
      have hEqT : (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence := heAbs T
      letI : (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence := hEqT
      let z : (sliceExtension U₀).obj ⟨op T⟩ :=
        Functor.objPreimage (eAbs.app ⟨op T⟩).toFunctor u
      let ez : (eAbs.app ⟨op T⟩).toFunctor.obj z ≅ u :=
        Functor.objObjPreimageIso (eAbs.app ⟨op T⟩).toFunctor u
      obtain ⟨k, x0, ⟨ix⟩⟩ := exists_sliceLift_of_isSliceInclusion hiU z
      let T' : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk k)⟩
      obtain ⟨α⟩ := hF' T'
      have hαpoint : universalTargetCodomainPoint Y
          ((leftF'.app T').toFunctor.obj x0) =
          universalTargetCodomainPoint Y ((η.app T').toFunctor.obj x0) :=
        universalTargetCodomainPoint_eq_of_hom Y ((Cat.Hom.toNatIso α).app x0).hom
      let u0 : (TauCeti.Stack.twoFiberProduct p q).obj ⟨op T⟩ :=
        (eAbs.app ⟨op T⟩).toFunctor.obj ((iU.app T').toFunctor.obj x0)
      let eiso : (eAbs.app ⟨op T⟩).toFunctor.obj ((iU.app T').toFunctor.obj x0) ≅ u :=
        (eAbs.app ⟨op T⟩).toFunctor.mapIso ix ≪≫ ez
      let eDown : (show (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩ from u0) ≅
          (show (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩ from u) :=
        (ULiftHom.down (C := (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op T⟩)).mapIso
          eiso
      have hleft' := left_app_point Y n β p q iU eAbs F' T' x0
      have hF'iso : ((F'.app ⟨op T⟩).toFunctor.obj u0).down.as =
          ((F'.app ⟨op T⟩).toFunctor.obj u).down.as :=
        schemeStack_point_eq_of_iso F' eDown
      have hpre := targetMapPoint_eq_of_preimage Y n β p q eAbs heAbs ⟨op T⟩ u z ez
      have hix : sliceExtensionTargetPoint Y n β ⟨op T⟩ ((iU.app T').toFunctor.obj x0) =
          sliceExtensionTargetPoint Y n β ⟨op T⟩ z :=
        sliceExtensionTargetPoint_eq_of_hom Y n β (V := ⟨op T⟩) ix.hom
      have hiUpt := sliceExtensionTargetPoint_iU Y n β iU hiU (Over.mk k) x0
      have hF0 : ((F.app ⟨op T⟩).toFunctor.obj u).down.as =
          targetMapPoint Y n β p q eAbs heAbs ⟨op T⟩ u := by
        rw [targetMapFromPoints_app_obj Y n β p q eAbs heAbs ⟨op T⟩ u]
      calc ((F.app ⟨op T⟩).toFunctor.obj u).down.as
          = targetMapPoint Y n β p q eAbs heAbs ⟨op T⟩ u := hF0
        _ = sliceExtensionTargetPoint Y n β ⟨op T⟩ z := hpre
        _ = sliceExtensionTargetPoint Y n β ⟨op T⟩ ((iU.app T').toFunctor.obj x0) := hix.symm
        _ = universalTargetCodomainPoint Y ((η.app T').toFunctor.obj x0) := hiUpt
        _ = universalTargetCodomainPoint Y ((leftF'.app T').toFunctor.obj x0) := hαpoint.symm
        _ = ((F'.app ⟨op T⟩).toFunctor.obj u0).down.as := hleft'
        _ = ((F'.app ⟨op T⟩).toFunctor.obj u).down.as := hF'iso
    exact ⟨eqToIso heq⟩

/-- There exists a target map satisfying the absolute target comparison condition. -/
theorem exists_targetMap_onComparison
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (hiU : IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 iU)
    (heAbs : ∀ T : Scheme.{0}, (eAbs.app ⟨op T⟩).toFunctor.IsEquivalence) :
    ∃ F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme),
      IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F :=
  ⟨targetMapFromPoints Y n β p q eAbs heAbs,
    targetMapFromPoints_onComparison Y n β p q iU eAbs hiU heAbs⟩

/-- A target map satisfying the absolute-target comparison condition evaluates at the image
under `eAbs` and `iU` of a tautological-curve object to the universal target point. -/
theorem onComparison_point_eq
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β p q iU eAbs F)
    (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
    (x : (tautologicalCurve Y n β).1.obj T) :
    ((F.app ⟨op T.as.unop.left⟩).toFunctor.obj
        ((eAbs.app ⟨op T.as.unop.left⟩).toFunctor.obj
          ((iU.app T).toFunctor.obj x))).down.as =
      universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app T).toFunctor.obj x) := by
  classical
  rw [IsUniversalStableMapTargetAbsoluteLift.onComparison_iff] at hF
  obtain ⟨hIso, -⟩ := hF
  obtain ⟨α⟩ := hIso
  let S : Scheme.{0} := Spec (.of ℂ)
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  let U₀ := (tautologicalCurve Y n β).1
  let target := (schemeStack Y.scheme).toSchPseudofunctor
  let leftF := iU ≫ abs.whiskerLeft (eAbs ≫ liftStrongTrans.{1} F)
  have hTarget : abs.comp (target.comp catULift.{1}) = universalTargetCodomain Y :=
    comp_catULift_eq_universalTargetCodomain Y
  have hcastIsoPoint : ∀ {P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
      (h : P = universalTargetCodomain Y)
      (F₀ : U₀ ⟶ P) (G₀ : U₀ ⟶ universalTargetCodomain Y),
      (cast (congrArg (fun R => U₀ ⟶ R) h) F₀ ≅ G₀) →
      universalTargetCodomainPoint Y
          (((cast (congrArg (fun R => U₀ ⟶ R) h) F₀).app T).toFunctor.obj x) =
        universalTargetCodomainPoint Y ((G₀.app T).toFunctor.obj x) := by
    intro P h F₀ G₀ e
    cases h
    exact universalTargetCodomainPoint_eq_of_hom Y ((e.hom.as.app T).toNatTrans.app x)
  have h1 : universalTargetCodomainPoint Y
      (((cast (congrArg (fun R => U₀ ⟶ R) hTarget) leftF).app T).toFunctor.obj x) =
      universalTargetCodomainPoint Y
        (((universalTargetMorphism Y n β).app T).toFunctor.obj x) :=
    hcastIsoPoint hTarget leftF (universalTargetMorphism Y n β) α
  have hcastPoint : ∀ {P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
      (h : P = universalTargetCodomain Y) (F₀ : U₀ ⟶ P),
      universalTargetCodomainPoint Y
          (((cast (congrArg (fun R => U₀ ⟶ R) h) F₀).app T).toFunctor.obj x) =
        universalTargetCodomainPoint Y
          (cast (congrArg (fun R => (R.obj T : Type _)) h)
            ((F₀.app T).toFunctor.obj x)) := by
    intro P h F₀
    cases h
    rfl
  have hcast : ∀ M : (abs.comp (target.comp catULift.{1})).obj T,
      cast (congrArg (fun R => (R.obj T : Type _)) hTarget) M = M :=
    fun M => eq_of_heq (cast_heq _ _)
  have hleft : universalTargetCodomainPoint Y
      (((cast (congrArg (fun R => U₀ ⟶ R) hTarget) leftF).app T).toFunctor.obj x) =
      ((F.app ⟨op T.as.unop.left⟩).toFunctor.obj
        ((eAbs.app ⟨op T.as.unop.left⟩).toFunctor.obj
          ((iU.app T).toFunctor.obj x))).down.as := by
    rw [hcastPoint hTarget leftF]
    rw [hcast]
    exact left_app_point Y n β p q iU eAbs F T x
  exact hleft.symm.trans h1


end HodgeAtoms.Stack
