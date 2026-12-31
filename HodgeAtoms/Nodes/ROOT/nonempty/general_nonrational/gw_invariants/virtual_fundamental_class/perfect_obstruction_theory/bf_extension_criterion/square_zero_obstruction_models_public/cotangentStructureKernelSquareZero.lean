module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalTruncation_existsUnique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInQuotientRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.module_pullback_unit_iso
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor





namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)




end RelativeDmCotangentPresentationMap










section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]


set_option maxHeartbeats 1500000 in
/-- The canonical identification of the lower cotangent truncation with the
kernel placed in cohomological degree minus one. -/
def cotangentConormalTruncationIso
    (J : SheafOfModules.{w} (ringCatSheaf B))
    (m : (SheafOfModules.restrictScalars
      ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ)).obj J ⟶
        SheafOfModules.unit (ringCatSheaf A))
    (surj : Sheaf.IsLocallySurjective φ)
    (inj : ∀ V : C, Function.Injective (m.val.app (op V)))
    (ker : ∀ (V : C) (a : A.obj.obj (op V)),
      φ.hom.app (op V) a = 0 ↔ a ∈ Set.range (m.val.app (op V)))
    (sq : ∀ (V : C) (s t : J.val.obj (op V)),
      @Mul.mul (A.obj.obj (op V)) inferInstance
        (m.val.app (op V) s) (m.val.app (op V) t) = 0) :
    (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf B)) 0).obj J)⟦(1 : ℤ)⟧ :=
  (cotangentConormalTruncation_existsUnique φ J m surj inj ker sq).exists.choose ≪≫
    ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).symm.app J


attribute [local instance] _root_.HodgeAtoms.Stack.instIsRightAdjointSheafOfModulesObjSheafCommRingCatRingCatSheafComposeForget₂RingHomCarrierCarrierRingCatSheafPushforwardCompMapAppInvFunctorSheafPushforwardContinuousId_hodgeAtoms


/-- A structure map has square-zero kernel when products of any two sections of its kernel,
viewed in the source ring, vanish. -/
def cotangentStructureKernelSquareZero : Prop :=
  let k := kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C)
    ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app (ringCatSheaf B)))
  ∀ (V : C) (s t : (cotangentKernelInSourceRing φ).val.obj (op V)),
    @Mul.mul (A.obj.obj (op V)) inferInstance (k.val.app (op V) s) (k.val.app (op V) t) = 0

set_option maxHeartbeats 1600000 in
/-- If a locally surjective structure map has square-zero kernel, extension and
restriction of scalars preserve that kernel. The inclusion after restriction
is the kernel inclusion transported by the adjunction unit. -/
theorem cotangentSquareZeroKernel_existsUnique
    (surj : CategoryTheory.Sheaf.IsLocallySurjective φ)
    (sq : cotangentStructureKernelSquareZero φ) :
    let J := cotangentKernelInQuotientRing φ
    let K := cotangentKernelInSourceRing φ
    let ψ := (sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app (ringCatSheaf B)
    let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C) ψ).unit.app K
    ∃! m : (SheafOfModules.restrictScalars
      ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ)).obj J ⟶
        SheafOfModules.unit (ringCatSheaf A),
      (∀ (V : C) (s : K.val.obj (op V)),
        m.val.app (op V) (η.val.app (op V) s) =
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ)).val.app (op V) s) ∧
      (∀ V : C, Function.Injective (m.val.app (op V))) ∧
      (∀ (V : C) (a : A.obj.obj (op V)),
        φ.hom.app (op V) a = 0 ↔ a ∈ Set.range (m.val.app (op V))) ∧
      (∀ (V : C) (s t : J.val.obj (op V)),
        @Mul.mul (A.obj.obj (op V)) inferInstance
          (m.val.app (op V) s) (m.val.app (op V) t) = 0) := by
  intro J K ψ η
  set u := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ with hu
  have hψapp : ∀ (V : C) (a : A.obj.obj (op V)),
      u.val.app (op V) a =
        (φ.hom.app (op V) a : B.obj.obj (op V)) := fun V a => rfl
  have hker_inj : ∀ V : C, Function.Injective ((kernel.ι u).val.app (op V)) := by
    intro V
    let G := SheafOfModules.evaluation (ringCatSheaf A) (op V)
    have hmono : Mono (G.map (kernel.ι u)) := G.map_mono _
    exact (ModuleCat.mono_iff_injective _).mp hmono
  have hker_range : ∀ (V : C) (a : (SheafOfModules.unit (ringCatSheaf A)).val.obj (op V)),
      u.val.app (op V) a = 0 →
        ∃ s : K.val.obj (op V), (kernel.ι u).val.app (op V) s = a := by
    intro V a ha
    let G := SheafOfModules.evaluation (ringCatSheaf A) (op V)
    have hl : IsLimit ((KernelFork.ofι (kernel.ι u) (kernel.condition u)).map G) :=
      KernelFork.mapIsLimit _ (kernelIsKernel u) G
    have hE : (ShortComplex.mk (G.map (kernel.ι u)) (G.map u)
        (by rw [← G.map_comp, kernel.condition, G.map_zero])).Exact :=
      ShortComplex.exact_of_f_is_kernel _ hl
    have hr := hE.moduleCat_range_eq_ker
    have ha' : a ∈ LinearMap.ker (G.map u).hom := ha
    rw [← hr] at ha'
    obtain ⟨s, hs⟩ := ha'
    exact ⟨s, hs⟩
  have hsmul : ∀ (V : C) (a : A.obj.obj (op V)), φ.hom.app (op V) a = 0 →
      ∀ x : K.val.obj (op V), (a : (ringCatSheaf A).obj.obj (op V)) • x = 0 := by
    intro V a ha x
    have hau : u.val.app (op V) a = 0 := by
      rw [hψapp V a]
      exact ha
    obtain ⟨s, hs⟩ := hker_range V a hau
    apply hker_inj V
    have h1 : (kernel.ι u).val.app (op V) ((a : (ringCatSheaf A).obj.obj (op V)) • x) =
        (a : (ringCatSheaf A).obj.obj (op V)) •
          (kernel.ι u).val.app (op V) x := map_smul _ _ _
    rw [h1, ← hs]
    have hz : (kernel.ι u).val.app (op V) (0 : K.val.obj (op V)) = 0 := map_zero _
    rw [hz]
    exact sq V s x
  haveI : (PresheafOfModules.pushforward.{w} (F := 𝟭 C)
      (((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app
          (ringCatSheaf B)).hom)).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  have hηiso : IsIso η :=
    modulePullbackUnit_isIso_of_kernel_smul_eq_zero φ surj K hsmul
  haveI := hηiso
  have hm0 : ∀ (V : C) (t : J.val.obj (op V)),
      (inv η ≫ kernel.ι u).val.app (op V) t =
        (kernel.ι u).val.app (op V) ((inv η).val.app (op V) t) :=
    fun V t => ModuleCat.comp_apply _ _ _
  have hm1 : ∀ (V : C) (s : K.val.obj (op V)),
      (inv η ≫ kernel.ι u).val.app (op V) (η.val.app (op V) s) =
        (kernel.ι u).val.app (op V) s := by
    intro V s
    rw [hm0 V (η.val.app (op V) s)]
    congr 1
    have h : ((η ≫ inv η).val.app (op V)) s = s := by simp
    exact h
  refine ⟨@CategoryTheory.inv _ _ _ _ η hηiso ≫ kernel.ι u, ⟨hm1, ?_, ?_, ?_⟩, ?_⟩
  · intro V
    have hinv : Function.Injective ((inv η).val.app (op V)) :=
      Function.LeftInverse.injective (g := η.val.app (op V)) (fun x => by
        have h : ((inv η ≫ η).val.app (op V)) x = x := by simp
        exact h)
    have hcomp : Function.Injective
        ((kernel.ι u).val.app (op V) ∘ (inv η).val.app (op V)) :=
      (hker_inj V).comp hinv
    exact hcomp
  · intro V a
    constructor
    · intro ha
      have hau : u.val.app (op V) a = 0 := by
        rw [hψapp V a]
        exact ha
      obtain ⟨s, hs⟩ := hker_range V a hau
      exact ⟨η.val.app (op V) s, (hm1 V s).trans hs⟩
    · rintro ⟨t, rfl⟩
      have hc := congrArg (fun f : K ⟶ (SheafOfModules.pushforward ψ).obj
            (SheafOfModules.unit (ringCatSheaf B)) =>
        f.val.app (op V) ((inv η).val.app (op V) t)) (kernel.condition u)
      have h0 : u.val.app (op V)
          ((kernel.ι u).val.app (op V) ((inv η).val.app (op V) t)) = 0 := by
        exact hc
      have h1 : φ.hom.app (op V)
          ((kernel.ι u).val.app (op V) ((inv η).val.app (op V) t)) = 0 := by
        rw [← hψapp V ((kernel.ι u).val.app (op V) ((inv η).val.app (op V) t))]
        exact h0
      exact h1
  · intro V s t
    exact sq V ((inv η).val.app (op V) s) ((inv η).val.app (op V) t)
  · intro m' hm'
    have h1 : η ≫ m' = kernel.ι u := by
      ext V s
      exact hm'.1 V.unop s
    have h2 : η ≫ (@CategoryTheory.inv _ _ _ _ η hηiso ≫ kernel.ι u) = kernel.ι u := by
      ext V s
      exact hm1 V.unop s
    exact (CategoryTheory.cancel_epi η).mp (h1.trans h2.symm)

set_option maxHeartbeats 1600000 in
/-- The conormal truncation of the full cotangent complex for a square-zero
quotient of ring sheaves. -/
def cotangentSquareZeroQuotientTruncation
    (surj : Sheaf.IsLocallySurjective φ)
    (sq : cotangentStructureKernelSquareZero φ) :
    (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf B)) 0).obj
        (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧ :=
  let H := (cotangentSquareZeroKernel_existsUnique φ surj sq).exists
  cotangentConormalTruncationIso φ (cotangentKernelInQuotientRing φ) H.choose
    surj H.choose_spec.2.1 H.choose_spec.2.2.1 H.choose_spec.2.2.2

end





section RingedIsoHelpers

universe w




end RingedIsoHelpers









section

universe w




end

section




end




section DerivedDifference




end DerivedDifference

section TopDegreePullback

universe w






end TopDegreePullback





section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
