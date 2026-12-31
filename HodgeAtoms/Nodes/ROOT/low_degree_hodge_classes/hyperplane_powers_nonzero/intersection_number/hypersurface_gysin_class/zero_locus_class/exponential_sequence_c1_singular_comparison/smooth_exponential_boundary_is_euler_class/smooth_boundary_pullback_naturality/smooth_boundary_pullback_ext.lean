module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import TauCeti.Topology.VectorBundle.Pullback
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import Oka.Topology.Sheaves.Cohomology.CechDegreeOne
import TauCeti.Geometry.Manifold.VectorBundle.MaximalAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechCochainOfPairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild1_public.cechPair_cechCochainOfPairs
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.smooth_line_bundle_transition_class.transition_cocycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.transition_class_tensor_lawsChild3_public.cechD_neg_eq_zero_of_pairs
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child4
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child2.api.smoothExponential_apply
import HodgeAtoms.Nodes.def.concept.smooth_exponential_sequence_and_transition_class.child1.api.smoothIntegerInclusion_apply

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Bundle Opposite
open scoped ContDiff Manifold

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- Precomposition with a smooth map `f : N → M`, as a morphism from the sheaf of smooth
complex-valued functions on `M` to its pushforward along the underlying continuous map. -/
private noncomputable def smoothRingDirectImage
    {dM dN : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dM → ℝ) M] [IsManifold 𝓘(ℝ, Fin dM → ℝ) ∞ M]
    [ChartedSpace (Fin dN → ℝ) N] [IsManifold 𝓘(ℝ, Fin dN → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, Fin dM → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))] :
    smoothSheafCommRing 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ ⟶
      ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPushforwardContinuous
        CommRingCat (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, ℂ) N ℂ) :=
  ContMDiff.smoothSheafCommRingHom (IM := 𝓘(ℝ, Fin dN → ℝ)) (IP := 𝓘(ℝ, Fin dM → ℝ))
    (I := 𝓘(ℝ, ℂ)) (R := ℂ) (f := f) (hf := hf)

/-- Sections of `smoothRingDirectImage` are precomposition with `f`, pointwise. -/
private lemma smoothRingDirectImage_apply
    {dM dN : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dM → ℝ) M] [IsManifold 𝓘(ℝ, Fin dM → ℝ) ∞ M]
    [ChartedSpace (Fin dN → ℝ) N] [IsManifold 𝓘(ℝ, Fin dN → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, Fin dM → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))]
    (U : Opens M)
    (g : (smoothSheafCommRing 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ).obj.obj (op U))
    (x : ↥((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)) :
    (((smoothRingDirectImage hf).hom.app (op U) g).1 x : ℂ) = g ⟨f x.1, x.2⟩ :=
  rfl

/-- Precomposition with a smooth map `f : N → M`, as a morphism from the additive sheaf of
smooth complex-valued functions on `M` to its pushforward along the underlying continuous map. -/
private noncomputable def smoothAddDirectImage
    {dM dN : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dM → ℝ) M] [IsManifold 𝓘(ℝ, Fin dM → ℝ) ∞ M]
    [ChartedSpace (Fin dN → ℝ) N] [IsManifold 𝓘(ℝ, Fin dN → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, Fin dM → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))] :
    smoothSheafAddCommGroup 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ ⟶
      ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPushforwardContinuous
        AddCommGrpCat (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafAddCommGroup 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, ℂ) N ℂ) where
  hom.app U := AddCommGrpCat.ofHom
    { toFun := fun g => Additive.ofMul ⟨fun x => (Additive.toMul g).1 ⟨f x.1, x.2⟩, by
        apply ContMDiff.comp (I' := 𝓘(ℝ, Fin dM → ℝ)) (Additive.toMul g).2
        rw [← ContMDiff.subtypeVal_comp_iff]
        exact hf.comp contMDiff_subtypeVal⟩
      map_zero' := by
        apply Additive.toMul.injective
        exact ContMDiffMap.ext fun x => rfl
      map_add' := fun g₁ g₂ => by
        apply Additive.toMul.injective
        exact ContMDiffMap.ext fun x => rfl }
  hom.naturality := fun U V i => by
    ext g
    apply Additive.toMul.injective
    exact ContMDiffMap.ext fun x => rfl

/-- Sections of `smoothAddDirectImage` are precomposition with `f`, pointwise. -/
private lemma smoothAddDirectImage_apply
    {dM dN : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dM → ℝ) M] [IsManifold 𝓘(ℝ, Fin dM → ℝ) ∞ M]
    [ChartedSpace (Fin dN → ℝ) N] [IsManifold 𝓘(ℝ, Fin dN → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, Fin dM → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))]
    (U : Opens M)
    (g : (smoothSheafAddCommGroup 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ).obj.obj (op U))
    (x : ↥((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)) :
    ((Additive.toMul ((smoothAddDirectImage hf).hom.app (op U) g)).1 x : ℂ) =
      ((Additive.toMul g).1 ⟨f x.1, x.2⟩ : ℂ) :=
  rfl

/-- The pullback of the additive sheaf of smooth complex-valued functions along `f`, transposed
from `smoothAddDirectImage` under the sheaf pullback-pushforward adjunction. -/
private noncomputable def smoothFunctionSheafPullback
    {dM dN : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dM → ℝ) M] [IsManifold 𝓘(ℝ, Fin dM → ℝ) ∞ M]
    [ChartedSpace (Fin dN → ℝ) N] [IsManifold 𝓘(ℝ, Fin dN → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, Fin dM → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))] :
    ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback AddCommGrpCat
      (Opens.grothendieckTopology (TopCat.of M))
      (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafAddCommGroup 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ) ⟶
      smoothSheafAddCommGroup 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, ℂ) N ℂ :=
  (((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafAdjunctionContinuous AddCommGrpCat
    (Opens.grothendieckTopology (TopCat.of M))
    (Opens.grothendieckTopology (TopCat.of N))).homEquiv _ _).symm
    (smoothAddDirectImage hf)

/-- Precomposition with a smooth map `f : N → M` on nowhere-zero smooth complex-valued
functions, as a morphism from the additive units sheaf on `M` to its pushforward along the
underlying continuous map, induced by `smoothRingDirectImage` on units. -/
private noncomputable def smoothUnitsDirectImage
    {dM dN : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dM → ℝ) M] [IsManifold 𝓘(ℝ, Fin dM → ℝ) ∞ M]
    [ChartedSpace (Fin dN → ℝ) N] [IsManifold 𝓘(ℝ, Fin dN → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, Fin dM → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))] :
    (CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ) ⟶
      ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPushforwardContinuous
        AddCommGrpCat (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N))).obj
        ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of N))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, ℂ) N ℂ)) where
  hom.app U := AddCommGrpCat.ofHom
    (MonoidHom.toAdditive (Units.map ((smoothRingDirectImage hf).hom.app U).hom.toMonoidHom))
  hom.naturality := fun U V i => by
    ext u
    apply Additive.toMul.injective
    apply Units.ext
    exact ContMDiffMap.ext fun x => rfl

/-- Sections of `smoothUnitsDirectImage` are precomposition with `f` on the underlying unit,
pointwise. -/
private lemma smoothUnitsDirectImage_apply
    {dM dN : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dM → ℝ) M] [IsManifold 𝓘(ℝ, Fin dM → ℝ) ∞ M]
    [ChartedSpace (Fin dN → ℝ) N] [IsManifold 𝓘(ℝ, Fin dN → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, Fin dM → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))]
    (U : Opens M)
    (u : ((CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj.obj (op U))
    (x : ↥((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj U)) :
    (((Additive.toMul ((smoothUnitsDirectImage hf).hom.app (op U) u)).val).1 x : ℂ) =
      (((Additive.toMul u).val).1 ⟨f x.1, x.2⟩ : ℂ) :=
  rfl

/-- The pullback of the additive units sheaf of smooth complex-valued functions along `f`,
transposed from `smoothUnitsDirectImage` under the sheaf pullback-pushforward adjunction. -/
private noncomputable def smoothUnitsSheafPullback
    {dM dN : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dM → ℝ) M] [IsManifold 𝓘(ℝ, Fin dM → ℝ) ∞ M]
    [ChartedSpace (Fin dN → ℝ) N] [IsManifold 𝓘(ℝ, Fin dN → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, Fin dM → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))] :
    ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback AddCommGrpCat
      (Opens.grothendieckTopology (TopCat.of M))
      (Opens.grothendieckTopology (TopCat.of N))).obj
        ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ)) ⟶
      (CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, ℂ) N ℂ) :=
  (((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafAdjunctionContinuous AddCommGrpCat
    (Opens.grothendieckTopology (TopCat.of M))
    (Opens.grothendieckTopology (TopCat.of N))).homEquiv _ _).symm
    (smoothUnitsDirectImage hf)

/-- The inverse image of the Čech class of a cocycle, computed through a Čech lift in the
injective resolution: it is the connecting image of the unit image of the lift section. -/
private theorem cechToH_pullback_h2
    {X Y : TopCat.{0}} (g : X ⟶ Y)
    [((Opens.map g).IsContinuous (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X))]
    [((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).IsRightAdjoint]
    [(Opens.map g).Final]
    [PreservesFiniteLimits ((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))]
    [PreservesFiniteColimits ((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))]
    [((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).Additive]
    {F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    {ι : Type} (U : ι → Opens Y) (hU : ⨆ i, U i = ⊤)
    {z : TopCat.Presheaf.CechCochain U F.obj 1} (hz : TopCat.Presheaf.cechD U F.obj 1 z = 0)
    {t : TopCat.Presheaf.CechCochain U (TopCat.Sheaf.injSES F).X₂.obj 0}
    {s : (TopCat.Sheaf.injSES F).X₃.obj.obj (op ⊤)}
    (hlift : TopCat.Sheaf.IsCechLift U (TopCat.Sheaf.injSES F) z t s) :
    Sheaf.H.pullback ((Opens.map g).sheafPullback AddCommGrpCat.{0} _ _)
        ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0} _ _
          (AddCommGrpCat.of (ULift ℤ))).inv F 1
        (TopCat.Sheaf.cechToH hU F z hz) =
      TopCat.Sheaf.H.δSections ((TopCat.Sheaf.injSES_shortExact F).map_of_exact
        ((Opens.map g).sheafPullback AddCommGrpCat.{0} _ _))
        ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0} _ _).unit.app
          (TopCat.Sheaf.injSES F).X₃).hom.app (op ⊤) s) := by
  let pb := (Opens.map g).sheafPullback AddCommGrpCat.{0}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
  let s' : (pb.obj (TopCat.Sheaf.injSES F).X₃).obj.obj (op ⊤) :=
    (((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).unit.app _).hom.app
      (op ⊤) s
  show Sheaf.H.pullback pb ((Opens.map g).sheafPullbackConstantSheafIso
          AddCommGrpCat.{0} _ _ (AddCommGrpCat.of (ULift ℤ))).inv F 1
        (TopCat.Sheaf.cechToH hU F z hz) =
      TopCat.Sheaf.H.δSections ((TopCat.Sheaf.injSES_shortExact F).map_of_exact pb) s'
  have hX3 : Sheaf.H.pullback pb ((Opens.map g).sheafPullbackConstantSheafIso
          AddCommGrpCat.{0} _ _ (AddCommGrpCat.of (ULift ℤ))).inv
        (TopCat.Sheaf.injSES F).X₃ 0 ((TopCat.Sheaf.H.equiv₀ (TopCat.Sheaf.injSES F).X₃).symm s) =
      (TopCat.Sheaf.H.equiv₀ ((TopCat.Sheaf.injSES F).map pb).X₃).symm s' := by
    apply (TopCat.Sheaf.H.equiv₀ ((TopCat.Sheaf.injSES F).map pb).X₃).injective
    rw [AddEquiv.apply_symm_apply (TopCat.Sheaf.H.equiv₀ ((TopCat.Sheaf.injSES F).map pb).X₃) s']
    show CategoryTheory.Sheaf.H.equiv₀ _ Limits.isTerminalTop
        (Sheaf.H.pullback pb ((Opens.map g).sheafPullbackConstantSheafIso
          AddCommGrpCat.{0} _ _ (AddCommGrpCat.of (ULift ℤ))).inv
          (TopCat.Sheaf.injSES F).X₃ 0
          ((CategoryTheory.Sheaf.H.equiv₀ _ Limits.isTerminalTop).symm s)) = s'
    have key := CategoryTheory.Sheaf.H.equiv₀_pullback_sheafPullback (u := Opens.map g)
      (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X)
      Limits.isTerminalTop Limits.isTerminalTop (TopCat.Sheaf.injSES F).X₃
      ((CategoryTheory.Sheaf.H.equiv₀ _ Limits.isTerminalTop).symm s)
    rw [AddEquiv.apply_symm_apply] at key
    exact key
  rw [TopCat.Sheaf.cechToH_eq_of_injSES hU F hz hlift,
    TopCat.Sheaf.H.δSections_apply]
  show Sheaf.H.pullback pb ((Opens.map g).sheafPullbackConstantSheafIso
        AddCommGrpCat.{0} _ _ (AddCommGrpCat.of (ULift ℤ))).inv
      (TopCat.Sheaf.injSES F).X₁ 1
      (Sheaf.H.δ (TopCat.Sheaf.injSES_shortExact F) 0 1 rfl
        ((TopCat.Sheaf.H.equiv₀ (TopCat.Sheaf.injSES F).X₃).symm s)) =
    TopCat.Sheaf.H.δSections ((TopCat.Sheaf.injSES_shortExact F).map_of_exact pb) s'
  rw [CategoryTheory.Sheaf.H.pullback_δ, TopCat.Sheaf.H.δSections_apply, hX3]
  rfl

/-- The Čech class of the pulled-back cocycle, computed through the pulled-back Čech lift:
it is the connecting image of the transported lift section. -/
private theorem cechToH_pullback_h4
    {X Y : TopCat.{0}} (g : X ⟶ Y)
    [((Opens.map g).IsContinuous (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X))]
    [PreservesFiniteLimits ((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))]
    {F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (α : ((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj F ⟶ G)
    {ι κ : Type} (U : ι → Opens Y) (τ : κ → ι)
    (hVtop : ⨆ k, (Opens.map g).obj (U (τ k)) = ⊤)
    (hle : ∀ {n : ℕ} (σ : Fin (n + 1) → κ),
      TopCat.Presheaf.cechOpen (fun k => (Opens.map g).obj (U (τ k))) σ ≤
        (Opens.map g).obj (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
    {z : TopCat.Presheaf.CechCochain U F.obj 1}
    {t : TopCat.Presheaf.CechCochain U (TopCat.Sheaf.injSES F).X₂.obj 0}
    {s : (TopCat.Sheaf.injSES F).X₃.obj.obj (op ⊤)}
    (hlift' : TopCat.Sheaf.IsCechLift (fun k => (Opens.map g).obj (U (τ k)))
      ((TopCat.Sheaf.injSES F).map ((Opens.map g).sheafPullback AddCommGrpCat.{0} _ _))
      (fun σ => (((Opens.map g).sheafPullback AddCommGrpCat.{0} _ _).obj F).obj.map
        (homOfLE (hle σ)).op
        ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0} _ _).unit.app F).hom.app
          (op (TopCat.Presheaf.cechOpen U (τ ∘ σ))) (z (τ ∘ σ))))
      (fun σ => (((Opens.map g).sheafPullback AddCommGrpCat.{0} _ _).obj
          (TopCat.Sheaf.injSES F).X₂).obj.map (homOfLE (hle σ)).op
        ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0} _ _).unit.app _).hom.app
          (op (TopCat.Presheaf.cechOpen U (τ ∘ σ))) (t (τ ∘ σ))))
      ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0} _ _).unit.app
        (TopCat.Sheaf.injSES F).X₃).hom.app (op ⊤) s))
    (hz'' : TopCat.Presheaf.cechD (fun k => (Opens.map g).obj (U (τ k))) G.obj 1
      (TopCat.Presheaf.cechCochainMap (fun k => (Opens.map g).obj (U (τ k))) α.hom 1
        (fun σ => (((Opens.map g).sheafPullback AddCommGrpCat.{0} _ _).obj F).obj.map
          (homOfLE (hle σ)).op
          ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0} _ _).unit.app F).hom.app
            (op (TopCat.Presheaf.cechOpen U (τ ∘ σ))) (z (τ ∘ σ))))) = 0) :
    TopCat.Sheaf.cechToH hVtop G
        (TopCat.Presheaf.cechCochainMap (fun k => (Opens.map g).obj (U (τ k))) α.hom 1
          (fun σ => (((Opens.map g).sheafPullback AddCommGrpCat.{0} _ _).obj F).obj.map
            (homOfLE (hle σ)).op
            ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0} _ _).unit.app F).hom.app
              (op (TopCat.Presheaf.cechOpen U (τ ∘ σ))) (z (τ ∘ σ))))) hz'' =
      TopCat.Sheaf.H.δSections (TopCat.Sheaf.injSES_shortExact G)
        ((TopCat.Sheaf.homToInjSES ((TopCat.Sheaf.injSES_shortExact F).map_of_exact
          ((Opens.map g).sheafPullback AddCommGrpCat.{0} _ _)) α).τ₃.hom.app (op ⊤)
          ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0} _ _).unit.app
            (TopCat.Sheaf.injSES F).X₃).hom.app (op ⊤) s)) := by
  apply TopCat.Sheaf.cechToH_eq_of_injSES
  exact hlift'.map (TopCat.Sheaf.homToInjSES ((TopCat.Sheaf.injSES_shortExact F).map_of_exact
    ((Opens.map g).sheafPullback AddCommGrpCat.{0} _ _)) α)

/-- Pullback of a degree-one Čech class along a continuous map: the inverse-image map on sheaf
cohomology (followed by a coefficient morphism) sends the Čech class of `z` to the Čech class of
the pulled-back cocycle over the inverse-image cover. -/
private theorem cechToH_pullback_map
    {X Y : TopCat.{0}} (g : X ⟶ Y)
    [((Opens.map g).IsContinuous (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X))]
    [((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).IsRightAdjoint]
    [(Opens.map g).Final]
    [PreservesFiniteLimits ((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))]
    [PreservesFiniteColimits ((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))]
    [((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).Additive]
    {F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (α : ((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj F ⟶ G)
    {ι κ : Type} (U : ι → Opens Y) (hU : ⨆ i, U i = ⊤) (τ : κ → ι)
    (hV : ∀ x : X, ∃ k, x ∈ (Opens.map g).obj (U (τ k)))
    {z : TopCat.Presheaf.CechCochain U F.obj 1}
    (hz : TopCat.Presheaf.cechD U F.obj 1 z = 0) :
    ∃ z' : TopCat.Presheaf.CechCochain (fun k => (Opens.map g).obj (U (τ k))) G.obj 1,
      ∃ hz' : TopCat.Presheaf.cechD _ G.obj 1 z' = 0,
        Sheaf.H.map α 1
          (Sheaf.H.pullback ((Opens.map g).sheafPullback AddCommGrpCat.{0} _ _)
            ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0} _ _
              (AddCommGrpCat.of (ULift ℤ))).inv F 1
            (TopCat.Sheaf.cechToH hU F z hz)) =
          TopCat.Sheaf.cechToH (top_unique fun x _ => Opens.mem_iSup.mpr (hV x)) G z' hz' ∧
        ∀ σ : Fin 2 → κ, z' σ =
          α.hom.app (op (TopCat.Presheaf.cechOpen (fun k => (Opens.map g).obj (U (τ k))) σ))
            ((((Opens.map g).sheafPullback AddCommGrpCat.{0}
                  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj F).obj.map
              (homOfLE (show TopCat.Presheaf.cechOpen
                    (fun k => (Opens.map g).obj (U (τ k))) σ ≤
                  (Opens.map g).obj (TopCat.Presheaf.cechOpen U (τ ∘ σ)) from by
                intro x hx
                have hx' : ∀ a, (g x) ∈ U (τ (σ a)) := by
                  have h2 : x ∈ ((TopCat.Presheaf.cechOpen
                      (fun k => (Opens.map g).obj (U (τ k))) σ : Opens X) : Set X) := hx
                  rw [TopCat.Presheaf.cechOpen, TopologicalSpace.Opens.coe_iInf] at h2
                  exact fun a => Set.mem_iInter.mp h2 a
                show x ∈ (((Opens.map g).obj (TopCat.Presheaf.cechOpen U (τ ∘ σ)) :
                  Opens X) : Set X)
                rw [TopologicalSpace.Opens.map_coe, TopCat.Presheaf.cechOpen,
                  TopologicalSpace.Opens.coe_iInf]
                exact Set.mem_iInter.mpr hx')).op
              ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0}
                    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).unit.app
                F).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ))) (z (τ ∘ σ)))) := by
  let JM := Opens.grothendieckTopology Y
  let JX := Opens.grothendieckTopology X
  let pb := (Opens.map g).sheafPullback AddCommGrpCat.{0} JM JX
  let push := (Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{0} JM JX
  let adj := (Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0} JM JX
  let V : κ → Opens X := fun k => (Opens.map g).obj (U (τ k))
  have hVtop : ⨆ k, V k = ⊤ := top_unique fun x _ => Opens.mem_iSup.mpr (hV x)
  have hrestr : ∀ {A : Sheaf JM AddCommGrpCat.{0}} {W₁ W₂ : Opens Y} (h : W₁ ≤ W₂)
      (a : A.obj.obj (op W₂)),
      (pb.obj A).obj.map (homOfLE (show (Opens.map g).obj W₁ ≤ (Opens.map g).obj W₂ from
          fun _ hx => h hx)).op
          ((adj.unit.app A).hom.app (op W₂) a) =
        (adj.unit.app A).hom.app (op W₁) (A.obj.map (homOfLE h).op a) := by
    intro A W₁ W₂ h a
    have hnat := ConcreteCategory.congr_hom ((adj.unit.app A).hom.naturality (homOfLE h).op) a
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    exact hnat.symm
  have hunit_nat : ∀ {A B : Sheaf JM AddCommGrpCat.{0}} (φ : A ⟶ B) (W : Opens Y)
      (a : A.obj.obj (op W)),
      (adj.unit.app B).hom.app (op W) (φ.hom.app (op W) a) =
        ((pb ⋙ push).map φ).hom.app (op W)
          ((adj.unit.app A).hom.app (op W) a) := by
    intro A B φ W a
    have hcomp : ∀ {P Q R : Sheaf JM AddCommGrpCat.{0}} (f : P ⟶ Q) (g : Q ⟶ R)
        (W : Opens Y), (f ≫ g).hom.app (op W) = f.hom.app (op W) ≫ g.hom.app (op W) := by
      intro P Q R f g W
      ext x
      rfl
    have hnat := ConcreteCategory.congr_hom
      (congrArg (fun ψ => ψ.hom.app (op W)) (adj.unit.naturality φ)) a
    rw [hcomp, hcomp, CategoryTheory.Functor.id_map,
      CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply] at hnat
    exact hnat
  have hle : ∀ {n : ℕ} (σ : Fin (n + 1) → κ),
      TopCat.Presheaf.cechOpen V σ ≤
        (Opens.map g).obj (TopCat.Presheaf.cechOpen U (τ ∘ σ)) := by
    intro n σ x hx
    have hx' : ∀ a, (g x) ∈ U (τ (σ a)) := by
      have h2 : x ∈ ((TopCat.Presheaf.cechOpen V σ : Opens X) : Set X) := hx
      rw [TopCat.Presheaf.cechOpen, TopologicalSpace.Opens.coe_iInf] at h2
      exact fun a => Set.mem_iInter.mp h2 a
    show x ∈ (((Opens.map g).obj (TopCat.Presheaf.cechOpen U (τ ∘ σ)) :
      Opens X) : Set X)
    rw [TopologicalSpace.Opens.map_coe, TopCat.Presheaf.cechOpen,
      TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.mpr hx'
  have hcechD_unit : ∀ {A : Sheaf JM AddCommGrpCat.{0}} {n : ℕ}
      (c : TopCat.Presheaf.CechCochain U A.obj n) (σ : Fin (n + 2) → κ),
      TopCat.Presheaf.cechD V (pb.obj A).obj n
          (fun ρ => (pb.obj A).obj.map (homOfLE (hle ρ)).op
            ((adj.unit.app A).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ ρ)))
              (c (τ ∘ ρ)))) σ =
        (pb.obj A).obj.map (homOfLE (hle σ)).op
          ((adj.unit.app A).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
            (TopCat.Presheaf.cechD U A.obj n c (τ ∘ σ))) := by
    intro A n c σ
    rw [TopCat.Presheaf.cechD_apply, TopCat.Presheaf.cechD_apply]
    conv_rhs => rw [map_sum]
    have hsum : ∀ t : Fin (n + 2) → (pb.obj A).obj.obj
        (op ((Opens.map g).obj (TopCat.Presheaf.cechOpen U (τ ∘ σ)))),
        (ConcreteCategory.hom ((pb.obj A).obj.map (homOfLE (hle σ)).op)) (∑ j, t j) =
          ∑ j, (ConcreteCategory.hom ((pb.obj A).obj.map (homOfLE (hle σ)).op)) (t j) :=
      fun t => map_sum _ _ _
    refine Eq.trans ?_ (hsum (fun x => (adj.unit.app A).hom.app
      (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
      ((-1) ^ x.val • (A.obj.map
        (homOfLE (TopCat.Presheaf.cechOpen_le_comp U (τ ∘ σ) x.succAbove)).op)
        (c ((τ ∘ σ) ∘ x.succAbove))))).symm
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_zsmul]
    rw [← hrestr (TopCat.Presheaf.cechOpen_le_comp U (τ ∘ σ) j.succAbove)
      (c ((τ ∘ σ) ∘ j.succAbove))]
    refine Eq.trans ?_ (map_zsmul (ConcreteCategory.hom
      ((pb.obj A).obj.map (homOfLE (hle σ)).op)) ((-1) ^ j.val) _).symm
    refine congrArg (fun y => (-1) ^ j.val • y) (Eq.trans
      (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
      (Eq.trans (congrArg (fun m : (pb.obj A).obj.obj
            (op ((Opens.map g).obj (TopCat.Presheaf.cechOpen U (τ ∘ σ ∘ j.succAbove)))) ⟶
          (pb.obj A).obj.obj (op (TopCat.Presheaf.cechOpen V σ)) =>
        (ConcreteCategory.hom m)
          ((adj.unit.app A).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ ∘ j.succAbove)))
            (c (τ ∘ σ ∘ j.succAbove))))
        (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]; rfl))
        (CategoryTheory.ConcreteCategory.comp_apply _ _ _)))
  obtain ⟨t, s, hlift⟩ := TopCat.Sheaf.exists_isCechLift_injSES hU F hz
  let s' : (pb.obj (TopCat.Sheaf.injSES F).X₃).obj.obj (op ⊤) :=
    (adj.unit.app _).hom.app (op ⊤) s
  let zpb : TopCat.Presheaf.CechCochain (fun k => (Opens.map g).obj (U (τ k)))
      (((Opens.map g).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj F).obj 1 := fun σ =>
    (((Opens.map g).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj F).obj.map
      (homOfLE (hle σ)).op
      ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).unit.app F).hom.app
        (op (TopCat.Presheaf.cechOpen U (τ ∘ σ))) (z (τ ∘ σ)))
  let t' : TopCat.Presheaf.CechCochain (fun k => (Opens.map g).obj (U (τ k)))
      (((Opens.map g).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (TopCat.Sheaf.injSES F).X₂).obj 0 := fun σ =>
    (((Opens.map g).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj
        (TopCat.Sheaf.injSES F).X₂).obj.map (homOfLE (hle σ)).op
      ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).unit.app _).hom.app
        (op (TopCat.Presheaf.cechOpen U (τ ∘ σ))) (t (τ ∘ σ)))
  have hlift' : TopCat.Sheaf.IsCechLift (fun k => (Opens.map g).obj (U (τ k)))
      ((TopCat.Sheaf.injSES F).map ((Opens.map g).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))) zpb t' s' := by
    refine ⟨?_, ?_⟩
    · funext σ
      show TopCat.Presheaf.cechD V (pb.obj (TopCat.Sheaf.injSES F).X₂).obj 0
          (fun σ => (pb.obj (TopCat.Sheaf.injSES F).X₂).obj.map (homOfLE (hle σ)).op
            ((adj.unit.app _).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
              (t (τ ∘ σ)))) σ =
        (pb.map (TopCat.Sheaf.injSES F).f).hom.app (op (TopCat.Presheaf.cechOpen V σ))
          ((pb.obj F).obj.map (homOfLE (hle σ)).op
            ((adj.unit.app F).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
              (z (τ ∘ σ))))
      rw [hcechD_unit t σ, congrFun hlift.1 (τ ∘ σ)]
      show (pb.obj (TopCat.Sheaf.injSES F).X₂).obj.map (homOfLE (hle σ)).op
          ((adj.unit.app _).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
            ((TopCat.Sheaf.injSES F).f.hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
              (z (τ ∘ σ)))) =
        (pb.map (TopCat.Sheaf.injSES F).f).hom.app (op (TopCat.Presheaf.cechOpen V σ))
          ((pb.obj F).obj.map (homOfLE (hle σ)).op
            ((adj.unit.app F).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ))) (z (τ ∘ σ))))
      rw [hunit_nat (TopCat.Sheaf.injSES F).f (TopCat.Presheaf.cechOpen U (τ ∘ σ))
        (z (τ ∘ σ))]
      exact (ConcreteCategory.congr_hom ((pb.map (TopCat.Sheaf.injSES F).f).hom.naturality
        (homOfLE (hle σ)).op)
        ((adj.unit.app F).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
          (z (τ ∘ σ)))).symm
    · funext σ
      show (pb.map (TopCat.Sheaf.injSES F).g).hom.app (op (TopCat.Presheaf.cechOpen V σ))
          ((pb.obj (TopCat.Sheaf.injSES F).X₂).obj.map (homOfLE (hle σ)).op
            ((adj.unit.app _).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
              (t (τ ∘ σ)))) =
        (pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map
          (homOfLE (show TopCat.Presheaf.cechOpen V σ ≤ ⊤ from le_top)).op s'
      have h2 : (TopCat.Sheaf.injSES F).g.hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
          (t (τ ∘ σ)) =
        (TopCat.Sheaf.injSES F).X₃.obj.map
          (homOfLE (show TopCat.Presheaf.cechOpen U (τ ∘ σ) ≤ ⊤ from le_top)).op s :=
        congrFun hlift.2 (τ ∘ σ)
      calc (pb.map (TopCat.Sheaf.injSES F).g).hom.app (op (TopCat.Presheaf.cechOpen V σ))
            ((pb.obj (TopCat.Sheaf.injSES F).X₂).obj.map (homOfLE (hle σ)).op
              ((adj.unit.app _).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
                (t (τ ∘ σ))))
          = (pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map (homOfLE (hle σ)).op
              (((pb ⋙ push).map (TopCat.Sheaf.injSES F).g).hom.app
                (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
                ((adj.unit.app _).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
                  (t (τ ∘ σ)))) :=
            ConcreteCategory.congr_hom
              ((pb.map (TopCat.Sheaf.injSES F).g).hom.naturality (homOfLE (hle σ)).op)
              ((adj.unit.app _).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
                (t (τ ∘ σ)))
        _ = (pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map (homOfLE (hle σ)).op
              ((adj.unit.app _).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
                ((TopCat.Sheaf.injSES F).g.hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
                  (t (τ ∘ σ)))) :=
            congrArg _ (hunit_nat (TopCat.Sheaf.injSES F).g _ _).symm
        _ = (pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map (homOfLE (hle σ)).op
              ((adj.unit.app _).hom.app (op (TopCat.Presheaf.cechOpen U (τ ∘ σ)))
                ((TopCat.Sheaf.injSES F).X₃.obj.map
                  (homOfLE (show TopCat.Presheaf.cechOpen U (τ ∘ σ) ≤ ⊤ from le_top)).op s)) :=
            congrArg _ (congrArg _ h2)
        _ = (pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map
              (homOfLE (show TopCat.Presheaf.cechOpen V σ ≤ ⊤ from le_top)).op s' := by
            rw [← hrestr]
            show (pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map (homOfLE (hle σ)).op
                ((pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map
                  (homOfLE (show (Opens.map g).obj (TopCat.Presheaf.cechOpen U (τ ∘ σ)) ≤
                    (Opens.map g).obj ⊤ from fun _ _ => trivial)).op
                  ((adj.unit.app _).hom.app (op ⊤) s)) =
              (pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map
                (homOfLE (show TopCat.Presheaf.cechOpen V σ ≤ ⊤ from le_top)).op
                ((adj.unit.app _).hom.app (op ⊤) s)
            calc (ConcreteCategory.hom ((pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map
                    (homOfLE (hle σ)).op))
                  ((ConcreteCategory.hom ((pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map
                    (homOfLE (show (Opens.map g).obj (TopCat.Presheaf.cechOpen U (τ ∘ σ)) ≤
                      (Opens.map g).obj ⊤ from fun _ _ => trivial)).op))
                    ((adj.unit.app _).hom.app (op ⊤) s))
                = (ConcreteCategory.hom
                    (((pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map
                        (homOfLE (show (Opens.map g).obj (TopCat.Presheaf.cechOpen U (τ ∘ σ)) ≤
                          (Opens.map g).obj ⊤ from fun _ _ => trivial)).op) ≫
                      (pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map (homOfLE (hle σ)).op)
                    ((adj.unit.app _).hom.app (op ⊤) s)) :=
                  (CategoryTheory.ConcreteCategory.comp_apply _ _ _).symm
              _ = (ConcreteCategory.hom ((pb.obj (TopCat.Sheaf.injSES F).X₃).obj.map
                    (homOfLE (show TopCat.Presheaf.cechOpen V σ ≤ ⊤ from le_top)).op))
                    ((adj.unit.app _).hom.app (op ⊤) s) := by
                  congr 1
                  rw [← CategoryTheory.Functor.map_comp]
                  congr 1
  have hzpb : TopCat.Presheaf.cechD (fun k => (Opens.map g).obj (U (τ k)))
      (((Opens.map g).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj F).obj 1 zpb = 0 := by
    funext σ
    show TopCat.Presheaf.cechD (fun k => (Opens.map g).obj (U (τ k)))
        (((Opens.map g).sheafPullback AddCommGrpCat.{0}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj F).obj 1
        (fun σ => (((Opens.map g).sheafPullback AddCommGrpCat.{0}
            (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj F).obj.map
          (homOfLE (hle σ)).op
          ((((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0}
              (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).unit.app F).hom.app
            (op (TopCat.Presheaf.cechOpen U (τ ∘ σ))) (z (τ ∘ σ)))) σ =
      (0 : TopCat.Presheaf.CechCochain (fun k => (Opens.map g).obj (U (τ k)))
        (((Opens.map g).sheafPullback AddCommGrpCat.{0}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj F).obj 2) σ
    rw [hcechD_unit z σ, congrFun hz (τ ∘ σ), Pi.zero_apply, map_zero]
    exact map_zero _
  have hz'' : TopCat.Presheaf.cechD (fun k => (Opens.map g).obj (U (τ k))) G.obj 1
      (TopCat.Presheaf.cechCochainMap (fun k => (Opens.map g).obj (U (τ k))) α.hom 1 zpb) = 0 := by
    rw [TopCat.Presheaf.cechD_cechCochainMap, hzpb, map_zero]
  have h2 : Sheaf.H.pullback pb ((Opens.map g).sheafPullbackConstantSheafIso
          AddCommGrpCat.{0} _ _ (AddCommGrpCat.of (ULift ℤ))).inv F 1
        (TopCat.Sheaf.cechToH hU F z hz) =
      TopCat.Sheaf.H.δSections ((TopCat.Sheaf.injSES_shortExact F).map_of_exact pb) s' :=
    cechToH_pullback_h2 g U hU hz hlift
  have h3 : Sheaf.H.map α 1
        (TopCat.Sheaf.H.δSections ((TopCat.Sheaf.injSES_shortExact F).map_of_exact pb) s') =
      TopCat.Sheaf.H.δSections (TopCat.Sheaf.injSES_shortExact G)
        ((TopCat.Sheaf.homToInjSES ((TopCat.Sheaf.injSES_shortExact F).map_of_exact pb)
          α).τ₃.hom.app (op ⊤) s') :=
    (TopCat.Sheaf.H.δSections_naturality _ _
      (TopCat.Sheaf.homToInjSES ((TopCat.Sheaf.injSES_shortExact F).map_of_exact pb) α) s').symm
  have h4 : TopCat.Sheaf.cechToH hVtop G (TopCat.Presheaf.cechCochainMap V α.hom 1 zpb) hz'' =
      TopCat.Sheaf.H.δSections (TopCat.Sheaf.injSES_shortExact G)
        ((TopCat.Sheaf.homToInjSES ((TopCat.Sheaf.injSES_shortExact F).map_of_exact pb)
          α).τ₃.hom.app (op ⊤) s') :=
    cechToH_pullback_h4 g α U τ hVtop hle hlift' hz''
  refine ⟨TopCat.Presheaf.cechCochainMap (fun k => (Opens.map g).obj (U (τ k))) α.hom 1 zpb, hz'', ?_, ?_⟩
  · rw [h2, h3, ← h4]
  · intro σ
    rfl

/-- The smooth transition class of a line bundle is the Čech class of the inverse of the
transition cocycle of the canonical trivializations, over the cover by their base sets. -/
private theorem transitionClass_eq_cechNeg_trivializationAt
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M] [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin d → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (coc : TopCat.Presheaf.CechCochain (X := TopCat.of M)
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1)
    (hval : ∀ (i j : M)
      (x : ↥((⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ :
          Opens M) ⊓
        ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩)),
      (((Additive.toMul (cechPair coc i j)).val).1 x : ℂ) =
        (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1)
    (hcoc : ∀ i j k : M,
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩
            from inf_le_left)).op (cechPair coc i j) +
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩
            from le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair coc j k) =
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩
            from le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op
            (cechPair coc i k)) :
    (smoothExponentialSequenceAndTransitionClass d M E hline).1.2.2 =
      TopCat.Sheaf.cechToH
        (top_unique fun (x : M) _ => Opens.mem_iSup.mpr
          (⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩ :
            ∃ i : M, x ∈ (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M)))
        ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ)) (-coc)
        (cechD_neg_eq_zero_of_pairs (Y := TopCat.of M)
          (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
          (((CategoryTheory.Sheaf.additiveUnitsFunctor
            (Opens.grothendieckTopology (TopCat.of M))).obj
            (smoothSheafCommRing 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) coc hcoc) := by
  obtain ⟨-, -, -, -, -, -, -, hindep⟩ :=
    (smoothExponentialSequenceAndTransitionClass d M E hline).2
  have hUM : ∀ x : M, ∃ i, x ∈ (⟨(trivializationAt ℂ E i).baseSet,
      (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) :=
    fun x => ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩
  have hatlas : ∀ i : M, (trivializationAt ℂ E i).toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear M ℂ 𝓘(ℝ, Fin d → ℝ) ∞).maximalAtlas
        (TotalSpace ℂ E) := fun i =>
    Bundle.Trivialization.mem_maximalAtlas_of_memTrivializationAtlas
      𝓘(ℝ, Fin d → ℝ) ∞ (trivializationAt ℂ E i)
  have hbase : ∀ i : M, (trivializationAt ℂ E i).baseSet =
      ((⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ :
        Opens M) : Set M) :=
    fun i => rfl
  exact (hindep M M
    (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩) hUM
    (fun i => trivializationAt ℂ E i) hatlas hbase coc hval hcoc
    (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩) hUM
    (fun i => trivializationAt ℂ E i) hatlas hbase coc hval hcoc).2.symm

/-- The pullback of the integer inclusion along a smooth map agrees, under the canonical
constant-sheaf identification and the pullback identification for smooth functions, with
the integer inclusion on the source. -/
private theorem smoothPullback_integer_sq
    {dMR dNR : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))]
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).Final)] :
    ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N))).map (smoothIntegerInclusion dMR M) ≫
        smoothFunctionSheafPullback hf =
      ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullbackConstantSheafIso
        AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
        (AddCommGrpCat.of ℤ)).hom ≫ smoothIntegerInclusion dNR N := by
  let g : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨f, hf.continuous⟩
  let pb := (Opens.map g).sheafPullback AddCommGrpCat.{0}
    (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
  let τ1 : pb.obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of M))
      AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)) ⟶
      (constantSheaf (Opens.grothendieckTopology (TopCat.of N))
        AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ) :=
    ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0} _ _
      (AddCommGrpCat.of ℤ)).hom
  let τ2 : pb.obj (smoothSheafAddCommGroup 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ) ⟶
      smoothSheafAddCommGroup 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ :=
    smoothFunctionSheafPullback hf
  show pb.map (smoothIntegerInclusion dMR M) ≫ τ2 =
    τ1 ≫ smoothIntegerInclusion dNR N
  letI : (Opens.map g).Final := TopCat.Hom.final_opensMap g
  let adjPull := (Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0}
    (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
  let adjM := constantSheafAdj (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}
    Limits.isTerminalTop
  let adjN := constantSheafAdj (Opens.grothendieckTopology (TopCat.of N)) AddCommGrpCat.{0}
    Limits.isTerminalTop
  let A := AddCommGrpCat.of ℤ
  have hiso : (Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N)) A =
      (Adjunction.leftAdjointUniq (adjM.comp adjPull) adjN).app A := by
    have hunit : ((adjM.comp adjPull).ofNatIsoRight (Iso.refl _)).unit.app A =
        (adjM.comp adjPull).unit.app A := by
      simp only [Adjunction.ofNatIsoRight]
      exact Category.comp_id _
    refine Iso.ext ((Iso.inv_eq_inv _ _).mp ?_)
    apply (adjN.homEquiv _ _).injective
    have h := (Opens.map g).constantSheafAdj_homEquiv_sheafPullbackConstantSheafIso_inv_comp_map
      (A := AddCommGrpCat.{0}) (J := Opens.grothendieckTopology (TopCat.of M))
      (Opens.grothendieckTopology (TopCat.of N))
      (T := (⊤ : Opens (TopCat.of M))) Limits.isTerminalTop Limits.isTerminalTop
      (X := A) (𝟙 _)
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    refine h.trans ?_
    refine Eq.trans ?_ (adjN.homEquiv_leftAdjointUniq_hom_app
      ((adjM.comp adjPull).ofNatIsoRight (Iso.refl _)) A).symm
    refine Eq.trans ?_ hunit.symm
    rw [Adjunction.homEquiv_id]
    rfl
  have hα : ((adjM.comp adjPull).homEquiv A
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of N)) AddCommGrpCat.{0}).obj A))
      τ1 = adjN.unit.app A := by
    have h1 := Adjunction.homEquiv_leftAdjointUniq_hom_app (adjM.comp adjPull) adjN A
    have hτ1 : τ1 = (((adjM.comp adjPull).leftAdjointUniq adjN).hom.app A) :=
      congrArg Iso.hom hiso
    rw [hτ1]
    exact h1
  apply ((adjM.comp adjPull).homEquiv A _).injective
  have hlhs : ((adjM.comp adjPull).homEquiv A _)
        (τ1 ≫ smoothIntegerInclusion dNR N) =
      adjN.unit.app A ≫
        ((sheafSections (Opens.grothendieckTopology (TopCat.of N)) AddCommGrpCat.{0}).obj
          (op (⊤ : Opens (TopCat.of N)))).map (smoothIntegerInclusion dNR N) := by
    rw [(adjM.comp adjPull).homEquiv_naturality_right, hα]
    rfl
  have hrhs : ((adjM.comp adjPull).homEquiv A _)
        (pb.map (smoothIntegerInclusion dMR M) ≫ τ2) =
      adjM.unit.app A ≫
        ((sheafSections (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).obj
          (op (⊤ : Opens (TopCat.of M)))).map (smoothIntegerInclusion dMR M) ≫
        ((sheafSections (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0}).obj
          (op (⊤ : Opens (TopCat.of M)))).map (smoothAddDirectImage hf) := by
    have hτ2 : adjPull.homEquiv _ _ τ2 = smoothAddDirectImage hf :=
      Equiv.apply_symm_apply _ _
    change adjM.homEquiv A _
      (adjPull.homEquiv _ _ (pb.map (smoothIntegerInclusion dMR M) ≫ τ2)) = _
    rw [adjPull.homEquiv_naturality_left, hτ2, adjM.homEquiv_naturality_right]
    erw [Adjunction.homEquiv_unit]
    simp only [Category.assoc]
  rw [hlhs, hrhs]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro n
  have hunitN : adjN.unit.app A = (toSheafify (Opens.grothendieckTopology (TopCat.of N))
      ((Functor.const (Opens (TopCat.of N))ᵒᵖ).obj A)).app
      (op (⊤ : Opens (TopCat.of N))) :=
    constantSheafAdj_unit_app _ _ _
  have hunitM : adjM.unit.app A = (toSheafify (Opens.grothendieckTopology (TopCat.of M))
      ((Functor.const (Opens (TopCat.of M))ᵒᵖ).obj A)).app
      (op (⊤ : Opens (TopCat.of M))) :=
    constantSheafAdj_unit_app _ _ _
  simp only [CategoryTheory.ConcreteCategory.comp_apply]
  change (smoothAddDirectImage hf).hom.app (op (⊤ : Opens M))
      ((smoothIntegerInclusion dMR M).hom.app (op (⊤ : Opens M)) ((adjM.unit.app A) n)) =
    (smoothIntegerInclusion dNR N).hom.app (op (⊤ : Opens N)) ((adjN.unit.app A) n)
  rw [hunitN, hunitM]
  apply Additive.toMul.injective
  exact ContMDiffMap.ext fun x =>
    (smoothAddDirectImage_apply hf ⊤ _ x).trans
      ((smoothIntegerInclusion_apply dMR M ⊤ n ⟨f x.1, trivial⟩).trans
        (smoothIntegerInclusion_apply dNR N ⊤ n x).symm)

/-- The pullback of the smooth exponential morphism along a smooth map agrees, under the
pullback identifications for smooth functions and for their units, with the smooth
exponential morphism on the source. -/
private theorem smoothPullback_exp_sq
    {dMR dNR : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))] :
    ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N))).map
        (smoothExponential dMR M) ≫ smoothUnitsSheafPullback hf =
      smoothFunctionSheafPullback hf ≫ smoothExponential dNR N := by
  let g : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨f, hf.continuous⟩
  let pb := (Opens.map g).sheafPullback AddCommGrpCat.{0}
    (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
  let τ2 : pb.obj (smoothSheafAddCommGroup 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ) ⟶
      smoothSheafAddCommGroup 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ :=
    smoothFunctionSheafPullback hf
  let τ3 : pb.obj ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)) ⟶
      (CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ) :=
    smoothUnitsSheafPullback hf
  show pb.map (smoothExponential dMR M) ≫ τ3 = τ2 ≫ smoothExponential dNR N
  let adjPull := (Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0}
    (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
  apply (adjPull.homEquiv _ _).injective
  have hτ2 : adjPull.homEquiv _ _ τ2 = smoothAddDirectImage hf :=
    Equiv.apply_symm_apply _ _
  have hτ3 : adjPull.homEquiv _ _ τ3 = smoothUnitsDirectImage hf :=
    Equiv.apply_symm_apply _ _
  rw [adjPull.homEquiv_naturality_left, adjPull.homEquiv_naturality_right, hτ2, hτ3]
  apply Sheaf.hom_ext
  ext U h
  apply Additive.toMul.injective
  apply Units.ext
  exact ContMDiffMap.ext fun x =>
    (smoothUnitsDirectImage_apply hf U.unop _ x).trans
      ((smoothExponential_apply dMR M U.unop h ⟨f x.1, x.2⟩).trans
        ((smoothExponential_apply dNR N _ _ x).trans
          (congrArg (fun z => Complex.exp (2 * Real.pi * Complex.I * z))
            (smoothAddDirectImage_apply hf U.unop h x))).symm)

/-- The Čech open of an inverse-image cover is contained in the inverse image of the
Čech open of the original cover. -/
private theorem cechOpen_pullback_le
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {f : N → M} (hf : Continuous f) (U : M → Opens M) {n : ℕ} (σ : Fin (n + 1) → N) :
    TopCat.Presheaf.cechOpen
        (fun y => (Opens.map (TopCat.ofHom ⟨f, hf⟩)).obj (U (f y))) σ ≤
      (Opens.map (TopCat.ofHom ⟨f, hf⟩)).obj (TopCat.Presheaf.cechOpen U (f ∘ σ)) := by
  intro x hx
  have hx' : ∀ a, (f x) ∈ U (f (σ a)) := by
    have h2 : x ∈ ((TopCat.Presheaf.cechOpen
        (fun y => (Opens.map (TopCat.ofHom ⟨f, hf⟩)).obj (U (f y))) σ :
        Opens (TopCat.of N)) : Set (TopCat.of N)) := hx
    rw [TopCat.Presheaf.cechOpen, TopologicalSpace.Opens.coe_iInf] at h2
    exact fun a => Set.mem_iInter.mp h2 a
  show x ∈ (((Opens.map (TopCat.ofHom ⟨f, hf⟩)).obj (TopCat.Presheaf.cechOpen U (f ∘ σ)) :
    Opens N) : Set N)
  rw [TopologicalSpace.Opens.map_coe, TopCat.Presheaf.cechOpen,
    TopologicalSpace.Opens.coe_iInf]
  exact Set.mem_iInter.mpr hx'

/-- The canonical trivialization of a pulled-back bundle at a point is the pullback of the
canonical trivialization at the image point. -/
private theorem trivializationAt_pullback_eq
    {dMR dNR : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    (fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞)
    [∀ y, Nonempty ((fSmooth *ᵖ E) y)] (i : N) :
    trivializationAt ℂ (fSmooth *ᵖ E) i =
      (trivializationAt ℂ E (fSmooth i)).pullback fSmooth :=
  FiberBundle.pullback_trivializationAt' fSmooth i

/-- The coordinate change of the canonical trivializations of a pulled-back bundle is the
coordinate change of the original bundle at the image point. -/
private theorem coordChangeL_pullback_trivializationAt
    {dMR dNR : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M}
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    (fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞)
    (hfSmooth : ∀ y, fSmooth y = f y)
    [∀ y, Nonempty ((fSmooth *ᵖ E) y)] (i j : N) (x : N) :
    (trivializationAt ℂ (fSmooth *ᵖ E) i).coordChangeL ℂ
        (trivializationAt ℂ (fSmooth *ᵖ E) j) x 1 =
      (trivializationAt ℂ E (f i)).coordChangeL ℂ
        (trivializationAt ℂ E (f j)) (f x) 1 := by
  simp only [trivializationAt_pullback_eq, Bundle.Trivialization.coordChangeL_pullback,
    hfSmooth]

/-- The pullback morphism for nowhere-zero smooth functions composed with the adjunction
unit is precomposition with the smooth map, on sections over any open. -/
private theorem smoothUnitsSheafPullback_unit_apply
    {dMR dNR : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))]
    (W : Opens M)
    (u : (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).obj (op W)) :
    (smoothUnitsSheafPullback hf).hom.app
        (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj W))
        ((((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafAdjunctionContinuous
            AddCommGrpCat (Opens.grothendieckTopology (TopCat.of M))
            (Opens.grothendieckTopology (TopCat.of N))).unit.app
          ((CategoryTheory.Sheaf.additiveUnitsFunctor
            (Opens.grothendieckTopology (TopCat.of M))).obj
            (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ))).hom.app (op W) u) =
      (smoothUnitsDirectImage hf).hom.app (op W) u := by
  let adjPull := (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafAdjunctionContinuous
    AddCommGrpCat (Opens.grothendieckTopology (TopCat.of M))
    (Opens.grothendieckTopology (TopCat.of N))
  let FM := (CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of M))).obj
    (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)
  let FN := (CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of N))).obj
    (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)
  have hτ3 : adjPull.homEquiv _ _ (smoothUnitsSheafPullback hf) =
      smoothUnitsDirectImage hf :=
    Equiv.apply_symm_apply _ _
  have h := ConcreteCategory.congr_hom (congrArg
    (fun ψ => ψ.hom.app (op W))
    ((adjPull.homEquiv_apply FM FN (smoothUnitsSheafPullback hf)).symm.trans hτ3)) u
  simp only [ConcreteCategory.comp_apply,
    CategoryTheory.Functor.sheafPushforwardContinuous_map_hom_app] at h
  exact h

/-- For a family of opens `U` indexed by `ι` and indices `a b : ι`, the Čech open of the
pair `![a, b]` is the intersection `U a ⊓ U b`. -/
private theorem cechOpen_pair_eq {Y : Type} [TopologicalSpace Y] {ι : Type}
    (U : ι → Opens Y) (a b : ι) :
    (TopCat.Presheaf.cechOpen (X := TopCat.of Y) U ![a, b]) = U a ⊓ U b := by
  apply le_antisymm
  · exact le_inf (iInf_le (fun j => U (![a, b] j)) 0) (iInf_le (fun j => U (![a, b] j)) 1)
  · refine le_iInf (fun j => ?_)
    fin_cases j
    · exact inf_le_left
    · exact inf_le_right

private theorem cechOpen_pair_le {Y : Type} [TopologicalSpace Y] (U : Y → Opens Y) (a b : Y) :
    TopCat.Presheaf.cechOpen (X := TopCat.of Y) U ![a, b] ≤ U a ⊓ U b :=
  (cechOpen_pair_eq U a b).le

private theorem cechOpen_pair_ge {Y : Type} [TopologicalSpace Y] (U : Y → Opens Y) (a b : Y) :
    U a ⊓ U b ≤ TopCat.Presheaf.cechOpen (X := TopCat.of Y) U ![a, b] :=
  (cechOpen_pair_eq U a b).ge

/-- The cocycle on the inverse-image cover obtained by pulling back a Čech cocycle of
a line bundle along a smooth map, packaged with the proof that it is killed by the
Čech differential. -/
private noncomputable def pullbackCocycle
    {dMR dNR : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    (cocM : TopCat.Presheaf.CechCochain (X := TopCat.of M)
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1)
    (hcocM : TopCat.Presheaf.cechD
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1 cocM = 0) :
    {c : TopCat.Presheaf.CechCochain (X := TopCat.of N)
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj) 1 //
      TopCat.Presheaf.cechD
        (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
          ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩)
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of N))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj) 1 c = 0} :=
  ⟨fun σ =>
    (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj).map
      (homOfLE (cechOpen_pullback_le hf.continuous
        (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩) σ)).op
      ((smoothUnitsDirectImage hf).hom.app
        (op (TopCat.Presheaf.cechOpen
          (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
          (f ∘ σ)))
        (cocM (f ∘ σ))), by
    let g : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨f, hf.continuous⟩
    let pb := (Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
    let adjPull := (Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
    let FM := ((CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of M))).obj
      (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ))
    let FN := ((CategoryTheory.Sheaf.additiveUnitsFunctor
      (Opens.grothendieckTopology (TopCat.of N))).obj
      (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ))
    let UM : M → Opens M := fun x =>
      ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩
    haveI : (Opens.map g).IsContinuous
        (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)) :=
      (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
        (inferInstance : (Opens.map k).IsContinuous
          (Opens.grothendieckTopology B) (Opens.grothendieckTopology A))) g
    haveI : RepresentablyFlat (Opens.map g) :=
      (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
        (inferInstance : RepresentablyFlat (Opens.map k))) g
    haveI : ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N))).IsRightAdjoint :=
      adjPull.isRightAdjoint
    haveI : (Opens.map g).Final := TopCat.Hom.final_opensMap g
    haveI : PreservesFiniteLimits pb :=
      TopCat.Hom.preservesFiniteLimits_sheafPullback g
    letI : PreservesColimits pb := adjPull.leftAdjoint_preservesColimits
    haveI : PreservesFiniteColimits pb := inferInstance
    haveI : pb.Additive := Functor.additive_of_preserves_binary_products pb
    obtain ⟨z', hz', -, hz'apply⟩ := cechToH_pullback_map g (smoothUnitsSheafPullback hf)
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (top_unique fun x _ => Opens.mem_iSup.mpr
        (⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩ :
          ∃ i : M, x ∈ (⟨(trivializationAt ℂ E i).baseSet,
            (trivializationAt ℂ E i).open_baseSet⟩ : Opens M)))
      f (fun y => ⟨y, FiberBundle.mem_baseSet_trivializationAt ℂ E (f y)⟩) hcocM
    have hzz' : z' = fun σ =>
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
            (Opens.grothendieckTopology (TopCat.of N))).obj
            (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj).map
          (homOfLE (cechOpen_pullback_le hf.continuous
            (fun x => ⟨(trivializationAt ℂ E x).baseSet,
              (trivializationAt ℂ E x).open_baseSet⟩) σ)).op
          ((smoothUnitsDirectImage hf).hom.app
            (op (TopCat.Presheaf.cechOpen
              (fun x => ⟨(trivializationAt ℂ E x).baseSet,
                (trivializationAt ℂ E x).open_baseSet⟩)
              (f ∘ σ)))
            (cocM (f ∘ σ))) := by
      funext σ
      rw [hz'apply σ]
      have hnat : (smoothUnitsSheafPullback hf).hom.app
            (op (TopCat.Presheaf.cechOpen (fun k => (Opens.map g).obj (UM (f k))) σ))
            ((pb.obj FM).obj.map (homOfLE (cechOpen_pullback_le hf.continuous UM σ)).op
              ((adjPull.unit.app FM).hom.app
                (op (TopCat.Presheaf.cechOpen UM (f ∘ σ))) (cocM (f ∘ σ)))) =
          FN.obj.map (homOfLE (cechOpen_pullback_le hf.continuous UM σ)).op
            ((smoothUnitsSheafPullback hf).hom.app
              (op ((Opens.map g).obj (TopCat.Presheaf.cechOpen UM (f ∘ σ))))
              ((adjPull.unit.app FM).hom.app
                (op (TopCat.Presheaf.cechOpen UM (f ∘ σ))) (cocM (f ∘ σ)))) :=
        ConcreteCategory.congr_hom ((smoothUnitsSheafPullback hf).hom.naturality
          (homOfLE (cechOpen_pullback_le hf.continuous UM σ)).op) _
      exact hnat.trans (congrArg
        (fun s => FN.obj.map (homOfLE (cechOpen_pullback_le hf.continuous UM σ)).op s)
        (smoothUnitsSheafPullback_unit_apply hf _ _))
    have hz0 := hz'
    rw [hzz'] at hz0
    exact hz0⟩

/-- The pulled-back cocycle takes the coordinate-change values of the canonical
trivializations of the pulled-back bundle. -/
private theorem pullbackCocycle_pair_value
    {dMR dNR : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞)
    (hfSmooth : ∀ y, fSmooth y = f y)
    [∀ y, Nonempty ((fSmooth *ᵖ E) y)]
    (cocM : TopCat.Presheaf.CechCochain (X := TopCat.of M)
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1)
    (hcocM : TopCat.Presheaf.cechD
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1 cocM = 0)
    (hvalM : ∀ (i j : M)
      (x : ↥((⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ :
          Opens M) ⊓
        ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩)),
      (((Additive.toMul (cechPair cocM i j)).val).1 x : ℂ) =
        (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1)
    (i j : N)
    (x : ↥((fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j)) :
    (((Additive.toMul (cechPair (pullbackCocycle hf E cocM hcocM).1 i j)).val).1 x : ℂ) =
      (trivializationAt ℂ (fSmooth *ᵖ E) i).coordChangeL ℂ
        (trivializationAt ℂ (fSmooth *ᵖ E) j) x.1 1 := by
  let UM : M → Opens M := fun x =>
    ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩
  let UN : N → Opens N := fun y =>
    (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (UM (f y))
  have hx1 : f x.1 ∈ UM (f i) := x.2.1
  have hx2 : f x.1 ∈ UM (f j) := x.2.2
  have hxU : f x.1 ∈ TopCat.Presheaf.cechOpen (X := TopCat.of M) UM (f ∘ ![i, j]) := by
    have hmem : (UM (f i) ⊓ UM (f j) : Opens (TopCat.of M)) ≤
        TopCat.Presheaf.cechOpen (X := TopCat.of M) UM (f ∘ ![i, j]) := by
      refine le_iInf (fun a => ?_)
      fin_cases a
      · exact inf_le_left
      · exact inf_le_right
    exact hmem ⟨hx1, hx2⟩
  have hxN : x.1 ∈ (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
      (TopCat.Presheaf.cechOpen (X := TopCat.of M) UM (f ∘ ![i, j])) :=
    cechOpen_pullback_le hf.continuous UM ![i, j] (cechOpen_pair_ge UN i j x.2)
  have hgen : ∀ (g : Fin 2 → M) (hg : g = ![f i, f j])
      (h : f x.1 ∈ TopCat.Presheaf.cechOpen (X := TopCat.of M) UM g),
      (((Additive.toMul (cocM g)).val).1 ⟨f x.1, h⟩ : ℂ) =
      (((Additive.toMul (cocM ![f i, f j])).val).1
        ⟨f x.1, cechOpen_pair_ge UM (f i) (f j) ⟨hx1, hx2⟩⟩ : ℂ) := by
    intro g hg h
    subst hg
    exact congrArg (fun z : ↥(TopCat.Presheaf.cechOpen (X := TopCat.of M) UM ![f i, f j]) =>
      (((Additive.toMul (cocM ![f i, f j])).val).1 z : ℂ)) (Subtype.ext rfl)
  calc (((Additive.toMul (cechPair (pullbackCocycle hf E cocM hcocM).1 i j)).val).1 x : ℂ)
      = (((Additive.toMul ((pullbackCocycle hf E cocM hcocM).1 ![i, j])).val).1
          ⟨x.1, cechOpen_pair_ge UN i j x.2⟩ : ℂ) := rfl
    _ = (((Additive.toMul ((smoothUnitsDirectImage hf).hom.app
          (op (TopCat.Presheaf.cechOpen (X := TopCat.of M) UM (f ∘ ![i, j])))
          (cocM (f ∘ ![i, j])))).val).1 ⟨x.1, hxN⟩ : ℂ) := rfl
    _ = ((Additive.toMul (cocM (f ∘ ![i, j]))).val).1 ⟨f x.1, hxU⟩ :=
        smoothUnitsDirectImage_apply hf _ _ _
    _ = ((Additive.toMul (cocM ![f i, f j])).val).1
          ⟨f x.1, cechOpen_pair_ge UM (f i) (f j) ⟨hx1, hx2⟩⟩ :=
        hgen (f ∘ ![i, j]) (by funext a; fin_cases a <;> rfl) hxU
    _ = ((Additive.toMul (cechPair cocM (f i) (f j))).val).1 ⟨f x.1, hx1, hx2⟩ := rfl
    _ = (trivializationAt ℂ E (f i)).coordChangeL ℂ
          (trivializationAt ℂ E (f j)) (f x.1) 1 :=
        hvalM (f i) (f j) ⟨f x.1, hx1, hx2⟩
    _ = (trivializationAt ℂ (fSmooth *ᵖ E) i).coordChangeL ℂ
          (trivializationAt ℂ (fSmooth *ᵖ E) j) x.1 1 :=
        (coordChangeL_pullback_trivializationAt E fSmooth hfSmooth i j x.1).symm

/-- There is a cocycle for a pulled-back bundle over the inverse-image cover whose values
are the coordinate changes of its canonical trivializations. -/
private theorem pullbackCocycle_exists_hval
    {dMR dNR : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞)
    (hfSmooth : ∀ y, fSmooth y = f y)
    [∀ y, Nonempty ((fSmooth *ᵖ E) y)]
    (cocM : TopCat.Presheaf.CechCochain (X := TopCat.of M)
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1)
    (hcocM : TopCat.Presheaf.cechD
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1 cocM = 0)
    (hvalM : ∀ (i j : M)
      (x : ↥((⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ :
          Opens M) ⊓
        ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩)),
      (((Additive.toMul (cechPair cocM i j)).val).1 x : ℂ) =
        (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1) :
    ∃ cocN : TopCat.Presheaf.CechCochain (X := TopCat.of N)
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj) 1,
      ∀ (i j : N)
        (x : ↥((fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
            ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
          (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
            ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j)),
        (((Additive.toMul (cechPair cocN i j)).val).1 x : ℂ) =
          (trivializationAt ℂ (fSmooth *ᵖ E) i).coordChangeL ℂ
            (trivializationAt ℂ (fSmooth *ᵖ E) j) x.1 1 :=
  ⟨(pullbackCocycle hf E cocM hcocM).1, fun i j x =>
    pullbackCocycle_pair_value hf E fSmooth hfSmooth cocM hcocM hvalM i j x⟩

/-- Pointwise form of the cocycle identity on a triple overlap, for the transition
cocycle of a line bundle over the cover by the base sets of its canonical
trivializations. -/
private theorem cechPair_mul_apply_of_hcoc
    {dM : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin dM → ℝ) M] [IsManifold 𝓘(ℝ, Fin dM → ℝ) ∞ M]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    (cocM : TopCat.Presheaf.CechCochain (X := TopCat.of M)
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1)
    (hcocM : ∀ i j k : M,
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩
            from inf_le_left)).op (cechPair cocM i j) +
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩
            from le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocM j k) =
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩
            from le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cocM i k))
    (a b c : M) (p : M)
    (ha : p ∈ (⟨(trivializationAt ℂ E a).baseSet,
      (trivializationAt ℂ E a).open_baseSet⟩ : Opens M))
    (hb : p ∈ (⟨(trivializationAt ℂ E b).baseSet,
      (trivializationAt ℂ E b).open_baseSet⟩ : Opens M))
    (hc : p ∈ (⟨(trivializationAt ℂ E c).baseSet,
      (trivializationAt ℂ E c).open_baseSet⟩ : Opens M)) :
    (((Additive.toMul (cechPair cocM a b)).val).1 ⟨p, ha, hb⟩ *
      ((Additive.toMul (cechPair cocM b c)).val).1 ⟨p, hb, hc⟩ : ℂ) =
      ((Additive.toMul (cechPair cocM a c)).val).1 ⟨p, ha, hc⟩ := by
  have hM := congrArg (fun s => ((Additive.toMul s).val).1 ⟨p, ⟨ha, hb⟩, hc⟩) (hcocM a b c)
  change (((Additive.toMul (cechPair cocM a b)).val).1 ⟨p, ha, hb⟩ *
      ((Additive.toMul (cechPair cocM b c)).val).1 ⟨p, hb, hc⟩ : ℂ) =
    ((Additive.toMul (cechPair cocM a c)).val).1 ⟨p, ha, hc⟩ at hM
  exact hM

/-- Pointwise value of a sum of restrictions of Čech pair components on a triple
overlap, for the additive units sheaf of smooth functions into a smooth commutative
ring, over an arbitrary open cover. -/
private theorem cechPair_triple_apply
    {dN : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin dN → ℝ) N] [IsManifold 𝓘(ℝ, Fin dN → ℝ) ∞ N]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Type} [TopologicalSpace R] [ChartedSpace E R] [CommRing R]
    [ContMDiffRing 𝓘(ℝ, E) ∞ R]
    {ι : Type} (U : ι → Opens N)
    (cocN : TopCat.Presheaf.CechCochain (X := TopCat.of N) U
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, E) N R)).obj) 1)
    (i j k : ι) (x : ↥(U i ⊓ U j ⊓ U k)) :
    (((Additive.toMul ((((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, E) N R)).obj).map
          (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)).op
          (cechPair cocN i j) +
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, E) N R)).obj).map
          (homOfLE (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op
          (cechPair cocN j k))).val).1 x : R) =
      (((Additive.toMul (cechPair cocN i j)).val).1 ⟨x.1, x.2.1⟩ *
        ((Additive.toMul (cechPair cocN j k)).val).1 ⟨x.1, x.2.1.2, x.2.2⟩ : R) :=
  rfl

/-- Pointwise value of a restriction of a Čech pair component on a triple overlap,
for the additive units sheaf of smooth functions into a smooth commutative ring,
over an arbitrary open cover. -/
private theorem cechPair_single_apply
    {dN : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (Fin dN → ℝ) N] [IsManifold 𝓘(ℝ, Fin dN → ℝ) ∞ N]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Type} [TopologicalSpace R] [ChartedSpace E R] [CommRing R]
    [ContMDiffRing 𝓘(ℝ, E) ∞ R]
    {ι : Type} (U : ι → Opens N)
    (cocN : TopCat.Presheaf.CechCochain (X := TopCat.of N) U
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, E) N R)).obj) 1)
    (i j k : ι) (x : ↥(U i ⊓ U j ⊓ U k)) :
    (((Additive.toMul ((((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dN → ℝ) 𝓘(ℝ, E) N R)).obj).map
          (homOfLE (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op
          (cechPair cocN i k))).val).1 x : R) =
      ((Additive.toMul (cechPair cocN i k)).val).1 ⟨x.1, x.2.1.1, x.2.2⟩ :=
  rfl

/-- A pulled-back cocycle with the coordinate-change values satisfies the cocycle identity
on triple overlaps. -/
private theorem pullbackCocycle_hcoc
    {dMR dNR : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞)
    (hfSmooth : ∀ y, fSmooth y = f y)
    [∀ y, Nonempty ((fSmooth *ᵖ E) y)]
    (cocM : TopCat.Presheaf.CechCochain (X := TopCat.of M)
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1)
    (hvalM : ∀ (i j : M)
      (x : ↥((⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ :
          Opens M) ⊓
        ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩)),
      (((Additive.toMul (cechPair cocM i j)).val).1 x : ℂ) =
        (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1)
    (hcocM : ∀ i j k : M,
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩
            from inf_le_left)).op (cechPair cocM i j) +
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩
            from le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocM j k) =
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩
            from le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cocM i k))
    (cocN : TopCat.Presheaf.CechCochain (X := TopCat.of N)
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj) 1)
    (hvalN : ∀ (i j : N)
      (x : ↥((fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
            ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
          (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
            ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j)),
        (((Additive.toMul (cechPair cocN i j)).val).1 x : ℂ) =
          (trivializationAt ℂ (fSmooth *ᵖ E) i).coordChangeL ℂ
            (trivializationAt ℂ (fSmooth *ᵖ E) j) x.1 1) :
    ∀ i j k : N,
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of N))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj).map
          (homOfLE (show (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) k ≤
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j
            from inf_le_left)).op (cechPair cocN i j) +
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of N))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj).map
          (homOfLE (show (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) k ≤
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) k
            from le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocN j k) =
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of N))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj).map
          (homOfLE (show (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) k ≤
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) k
            from le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cocN i k) := by
  intro i j k
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  funext x
  have hx1 : f x.1 ∈ (⟨(trivializationAt ℂ E (f i)).baseSet,
      (trivializationAt ℂ E (f i)).open_baseSet⟩ : Opens M) := x.2.1.1
  have hx2 : f x.1 ∈ (⟨(trivializationAt ℂ E (f j)).baseSet,
      (trivializationAt ℂ E (f j)).open_baseSet⟩ : Opens M) := x.2.1.2
  have hx3 : f x.1 ∈ (⟨(trivializationAt ℂ E (f k)).baseSet,
      (trivializationAt ℂ E (f k)).open_baseSet⟩ : Opens M) := x.2.2
  rw [cechPair_triple_apply (E := ℂ) (R := ℂ) _ cocN i j k x,
    cechPair_single_apply (E := ℂ) (R := ℂ) _ cocN i j k x,
    hvalN i j ⟨x.1, x.2.1⟩, hvalN j k ⟨x.1, x.2.1.2, x.2.2⟩,
    hvalN i k ⟨x.1, x.2.1.1, x.2.2⟩,
    coordChangeL_pullback_trivializationAt E fSmooth hfSmooth i j x.1,
    coordChangeL_pullback_trivializationAt E fSmooth hfSmooth j k x.1,
    coordChangeL_pullback_trivializationAt E fSmooth hfSmooth i k x.1,
    ← hvalM (f i) (f j) ⟨f x.1, hx1, hx2⟩, ← hvalM (f j) (f k) ⟨f x.1, hx2, hx3⟩,
    ← hvalM (f i) (f k) ⟨f x.1, hx1, hx3⟩]
  exact cechPair_mul_apply_of_hcoc E cocM hcocM (f i) (f j) (f k) (f x.1) hx1 hx2 hx3

/-- The transition class of a pulled-back bundle is the Čech class of the inverse of a
cocycle over the inverse-image cover with the coordinate-change values. -/
private theorem transitionClass_pullback_eq_cech
    {dMR dNR : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞)
    (hfSmooth : ∀ y, fSmooth y = f y)
    [∀ y, Nonempty ((fSmooth *ᵖ E) y)]
    (cocN : TopCat.Presheaf.CechCochain (X := TopCat.of N)
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj) 1)
    (hvalN : ∀ (i j : N)
      (x : ↥((fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
            ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
          (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
            ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j)),
        (((Additive.toMul (cechPair cocN i j)).val).1 x : ℂ) =
          (trivializationAt ℂ (fSmooth *ᵖ E) i).coordChangeL ℂ
            (trivializationAt ℂ (fSmooth *ᵖ E) j) x.1 1)
    (hcocN : ∀ i j k : N,
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of N))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj).map
          (homOfLE (show (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) k ≤
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j
            from inf_le_left)).op (cechPair cocN i j) +
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of N))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj).map
          (homOfLE (show (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) k ≤
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) k
            from le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocN j k) =
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of N))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj).map
          (homOfLE (show (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) k ≤
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
            (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) k
            from le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cocN i k))
    (hUN : ∀ y : N, ∃ i, y ∈ (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i)
    (hzNneg : TopCat.Presheaf.cechD
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj) 1 (-cocN) = 0) :
    (letI : ∀ y, Module ℝ ((fSmooth *ᵖ E) y) := fun y => Module.complexToReal ((fSmooth *ᵖ E) y)
     letI : VectorBundle ℝ ℂ (fSmooth *ᵖ E) := VectorBundle.pullback ℝ fSmooth
     letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ E) 𝓘(ℝ, Fin dNR → ℝ) :=
       ContMDiffVectorBundle.pullback ℂ E 𝓘(ℝ, Fin dNR → ℝ) fSmooth
     (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
        (fun y => hline (fSmooth y))).1.2.2) =
      TopCat.Sheaf.cechToH (top_unique fun (y : N) _ => Opens.mem_iSup.mpr (hUN y))
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of N))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ))) (-cocN) hzNneg := by
  letI : ∀ y, Module ℝ ((fSmooth *ᵖ E) y) := fun y => Module.complexToReal ((fSmooth *ᵖ E) y)
  letI : VectorBundle ℝ ℂ (fSmooth *ᵖ E) := VectorBundle.pullback ℝ fSmooth
  letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ E) 𝓘(ℝ, Fin dNR → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ E 𝓘(ℝ, Fin dNR → ℝ) fSmooth
  have hline' : ∀ y, Module.finrank ℂ ((fSmooth *ᵖ E) y) = 1 := fun y => hline (fSmooth y)
  obtain ⟨_, _, _, _, _, _, htrN, _⟩ :=
    (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E) hline').2
  have hatlasN : ∀ i : N, (trivializationAt ℂ (fSmooth *ᵖ E) i).toOpenPartialHomeomorph ∈
      (contMDiffFiberwiseLinear N ℂ 𝓘(ℝ, Fin dNR → ℝ) ∞).maximalAtlas
        (TotalSpace ℂ (fSmooth *ᵖ E)) := fun i =>
    Bundle.Trivialization.mem_maximalAtlas_of_memTrivializationAtlas
      𝓘(ℝ, Fin dNR → ℝ) ∞ (trivializationAt ℂ (fSmooth *ᵖ E) i)
  have hbaseN : ∀ i : N, (trivializationAt ℂ (fSmooth *ᵖ E) i).baseSet =
      ((fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i :
        Set N) := by
    intro i
    have hff : ⇑fSmooth = f := funext hfSmooth
    rw [trivializationAt_pullback_eq E fSmooth i, hfSmooth i]
    show ⇑fSmooth ⁻¹' (trivializationAt ℂ E (f i)).baseSet =
      f ⁻¹' (trivializationAt ℂ E (f i)).baseSet
    rw [hff]
  exact htrN.trans
    (smoothLineBundleTransitionClass_independent_of_trivializations
      dNR N (fSmooth *ᵖ E) hline' N N
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) hUN
      (fun i => trivializationAt ℂ (fSmooth *ᵖ E) i) hatlasN hbaseN
      cocN hvalN hcocN
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) hUN
      (fun i => trivializationAt ℂ (fSmooth *ᵖ E) i) hatlasN hbaseN
      cocN hvalN hcocN).2.symm

/-- The value of the inverse unit of a nowhere-zero smooth function is the inverse of its
value, pointwise. -/
private theorem units_inv_val_apply_smooth
    {dM : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin dM → ℝ) M] [IsManifold 𝓘(ℝ, Fin dM → ℝ) ∞ M]
    (U : Opens M)
    (u : ((smoothSheafCommRing 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ).obj.obj (op U))ˣ)
    (x : ↥U) :
    (((u⁻¹).val).1 x : ℂ) = (((u.val).1 x : ℂ))⁻¹ := by
  have h : (u⁻¹).val * u.val = 1 := u.inv_val
  have h2 := congrArg (fun s : (smoothSheafCommRing 𝓘(ℝ, Fin dM → ℝ) 𝓘(ℝ, ℂ) M ℂ).obj.obj
      (op U) => ((s.1 x : ℂ))) h
  exact eq_inv_of_mul_eq_one_left h2

/-- The cocycle obtained by precomposition with a smooth map equals any pulled-back
cocycle with the coordinate-change values. -/
private theorem pullbackCocycle_eq_neg
    {dMR dNR : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞)
    (hfSmooth : ∀ y, fSmooth y = f y)
    [∀ y, Nonempty ((fSmooth *ᵖ E) y)]
    (cocM : TopCat.Presheaf.CechCochain (X := TopCat.of M)
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1)
    (hvalM : ∀ (i j : M)
      (x : ↥((⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ :
          Opens M) ⊓
        ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩)),
      (((Additive.toMul (cechPair cocM i j)).val).1 x : ℂ) =
        (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1)
    (cocN : TopCat.Presheaf.CechCochain (X := TopCat.of N)
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj) 1)
    (hvalN : ∀ (i j : N)
      (x : ↥((fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
            ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
          (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
            ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j)),
        (((Additive.toMul (cechPair cocN i j)).val).1 x : ℂ) =
          (trivializationAt ℂ (fSmooth *ᵖ E) i).coordChangeL ℂ
            (trivializationAt ℂ (fSmooth *ᵖ E) j) x.1 1)
    :
    ∀ σ : Fin 2 → N,
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of N))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj).map
          (homOfLE (cechOpen_pullback_le hf.continuous
            (fun x => ⟨(trivializationAt ℂ E x).baseSet,
              (trivializationAt ℂ E x).open_baseSet⟩) σ)).op
          ((smoothUnitsDirectImage hf).hom.app
            (op (TopCat.Presheaf.cechOpen
              (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
              (f ∘ σ))) (cocM (f ∘ σ))) = cocN σ := by
  intro σ
  obtain ⟨i, j, hσ⟩ : ∃ i j, σ = ![i, j] :=
    ⟨σ 0, σ 1, by funext a; fin_cases a <;> rfl⟩
  subst hσ
  let FM := (CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of M))).obj
    (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)
  let FN := (CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of N))).obj
    (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)
  let UM : M → Opens M := fun x =>
    ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩
  let UN : N → Opens N := fun y =>
    (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (UM (f y))
  show FN.obj.map (homOfLE (cechOpen_pullback_le hf.continuous UM ![i, j])).op
      ((smoothUnitsDirectImage hf).hom.app (op (TopCat.Presheaf.cechOpen UM (f ∘ ![i, j])))
        (cocM (f ∘ ![i, j]))) = cocN ![i, j]
  apply Additive.toMul.injective
  apply Units.ext
  apply Subtype.ext
  funext x
  have hxmem : ∀ a, x.1 ∈ UN (![i, j] a) := by
    intro a
    have hx2 : x.1 ∈ TopCat.Presheaf.cechOpen (X := TopCat.of N) UN ![i, j] := x.2
    exact iInf_le (fun b => UN (![i, j] b)) a hx2
  have hx1 : f x.1 ∈ UM (f i) := hxmem 0
  have hx2 : f x.1 ∈ UM (f j) := hxmem 1
  have hArgs : (f ∘ ![i, j]) = ![f i, f j] := by
    funext a
    fin_cases a <;> rfl
  have hxU : f x.1 ∈ TopCat.Presheaf.cechOpen (X := TopCat.of M) UM (f ∘ ![i, j]) := by
    have hmem : (UM (f i) ⊓ UM (f j) : Opens (TopCat.of M)) ≤
        TopCat.Presheaf.cechOpen (X := TopCat.of M) UM (f ∘ ![i, j]) := by
      refine le_iInf (fun a => ?_)
      fin_cases a
      · exact inf_le_left
      · exact inf_le_right
    exact hmem ⟨hx1, hx2⟩
  have hxN : x.1 ∈ (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
      (TopCat.Presheaf.cechOpen UM (f ∘ ![i, j])) :=
    cechOpen_pullback_le hf.continuous UM ![i, j] x.2
  have hmul : ∀ (a b : M) (p : M) (h : p ∈ UM a ⊓ UM b),
      (((Additive.toMul (cechPair cocM a b)).val).1 ⟨p, h⟩ : ℂ) =
        (((Additive.toMul (cocM ![a, b])).val).1
          (⟨p, cechOpen_pair_ge UM a b h⟩ :
            ↥(TopCat.Presheaf.cechOpen (X := TopCat.of M) UM ![a, b])) : ℂ) := by
    intro a b p h
    rfl
  have h1 : (((Additive.toMul (FN.obj.map (homOfLE (cechOpen_pullback_le hf.continuous UM ![i, j])).op
        ((smoothUnitsDirectImage hf).hom.app (op (TopCat.Presheaf.cechOpen UM (f ∘ ![i, j])))
          (cocM (f ∘ ![i, j]))))).val).1 x : ℂ) =
      (((Additive.toMul ((smoothUnitsDirectImage hf).hom.app
          (op (TopCat.Presheaf.cechOpen UM (f ∘ ![i, j]))) (cocM (f ∘ ![i, j])))).val).1
          ⟨x.1, hxN⟩ : ℂ) := rfl
  have h2 : (((Additive.toMul ((smoothUnitsDirectImage hf).hom.app
          (op (TopCat.Presheaf.cechOpen UM (f ∘ ![i, j]))) (cocM (f ∘ ![i, j])))).val).1
          ⟨x.1, hxN⟩ : ℂ) =
      ((Additive.toMul (cocM (f ∘ ![i, j]))).val).1 ⟨f x.1, hxU⟩ :=
    smoothUnitsDirectImage_apply hf _ _ _
  have h4 : ((Additive.toMul (cocM (f ∘ ![i, j]))).val).1 ⟨f x.1, hxU⟩ =
      (((Additive.toMul (cocM ![f i, f j])).val).1
        ⟨f x.1, cechOpen_pair_ge UM (f i) (f j) ⟨hx1, hx2⟩⟩ : ℂ) := by
    have hgen : ∀ (g : Fin 2 → M) (hg : g = ![f i, f j])
        (h : f x.1 ∈ TopCat.Presheaf.cechOpen (X := TopCat.of M) UM g),
        (((Additive.toMul (cocM g)).val).1 ⟨f x.1, h⟩ : ℂ) =
        (((Additive.toMul (cocM ![f i, f j])).val).1
          ⟨f x.1, cechOpen_pair_ge UM (f i) (f j) ⟨hx1, hx2⟩⟩ : ℂ) := by
      intro g hg h
      subst hg
      exact congrArg (fun z : ↥(TopCat.Presheaf.cechOpen (X := TopCat.of M) UM ![f i, f j]) =>
        (((Additive.toMul (cocM ![f i, f j])).val).1 z : ℂ)) (Subtype.ext rfl)
    exact hgen (f ∘ ![i, j]) hArgs hxU
  have h5 : (((Additive.toMul (cocM ![f i, f j])).val).1
        ⟨f x.1, cechOpen_pair_ge UM (f i) (f j) ⟨hx1, hx2⟩⟩ : ℂ) =
      (((Additive.toMul (cechPair cocM (f i) (f j))).val).1 ⟨f x.1, hx1, hx2⟩ : ℂ) := by
    rw [← hmul (f i) (f j) (f x.1) ⟨hx1, hx2⟩]
  have h6 : (((Additive.toMul (cechPair cocM (f i) (f j))).val).1 ⟨f x.1, hx1, hx2⟩ : ℂ) =
      ((trivializationAt ℂ E (f i)).coordChangeL ℂ (trivializationAt ℂ E (f j)) (f x.1) 1) := by
    rw [hvalM (f i) (f j) ⟨f x.1, hx1, hx2⟩]
  have h7 : ((trivializationAt ℂ E (f i)).coordChangeL ℂ
        (trivializationAt ℂ E (f j)) (f x.1) 1) =
      ((trivializationAt ℂ (fSmooth *ᵖ E) i).coordChangeL ℂ
        (trivializationAt ℂ (fSmooth *ᵖ E) j) x.1 1) :=
    (coordChangeL_pullback_trivializationAt E fSmooth hfSmooth i j x.1).symm
  have h8 : ((trivializationAt ℂ (fSmooth *ᵖ E) i).coordChangeL ℂ
        (trivializationAt ℂ (fSmooth *ᵖ E) j) x.1 1) =
      (((Additive.toMul (cocN ![i, j])).val).1 x : ℂ) :=
    (hvalN i j ⟨x.1, hxmem 0, hxmem 1⟩).symm
  exact h1.trans (h2.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))


/-- The pulled-back component cocycle of the inverse transition cocycle agrees with the inverse
of the pullback cocycle. -/
private theorem pullbackCocycle_z'_eq_neg
    {dMR dNR : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))]
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).Final)]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞)
    (hfSmooth : ∀ y, fSmooth y = f y)
    [∀ y, Nonempty ((fSmooth *ᵖ E) y)]
    [PreservesFiniteLimits ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback
        AddCommGrpCat.{0} (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N)))]
    [PreservesFiniteColimits ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback
        AddCommGrpCat.{0} (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N)))]
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N))).Additive]
    (cocM : TopCat.Presheaf.CechCochain (X := TopCat.of M)
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1)
    (hvalM : ∀ (i j : M)
      (x : ↥((⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ :
          Opens M) ⊓
        ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩)),
      (((Additive.toMul (cechPair cocM i j)).val).1 x : ℂ) =
        (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1)
    (cocN : TopCat.Presheaf.CechCochain (X := TopCat.of N)
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj) 1)
    (hvalN : ∀ (i j : N)
      (x : ↥((fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
          ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
        (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
          ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j)),
      (((Additive.toMul (cechPair cocN i j)).val).1 x : ℂ) =
        (trivializationAt ℂ (fSmooth *ᵖ E) i).coordChangeL ℂ
          (trivializationAt ℂ (fSmooth *ᵖ E) j) x.1 1)
    (z' : TopCat.Presheaf.CechCochain (X := TopCat.of N)
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj) 1)
    (hz'apply : ∀ σ : Fin 2 → N, z' σ =
      (smoothUnitsSheafPullback hf).hom.app
        (op (TopCat.Presheaf.cechOpen
          (fun k => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
            ⟨(trivializationAt ℂ E (f k)).baseSet, (trivializationAt ℂ E (f k)).open_baseSet⟩) σ))
        ((((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback AddCommGrpCat.{0}
            (Opens.grothendieckTopology (TopCat.of M))
            (Opens.grothendieckTopology (TopCat.of N))).obj
          ((CategoryTheory.Sheaf.additiveUnitsFunctor
            (Opens.grothendieckTopology (TopCat.of M))).obj
            (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ))).obj.map
          (homOfLE (show TopCat.Presheaf.cechOpen
                (fun k => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
                  ⟨(trivializationAt ℂ E (f k)).baseSet, (trivializationAt ℂ E (f k)).open_baseSet⟩) σ ≤
              (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
                (TopCat.Presheaf.cechOpen
                  (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
                  (f ∘ σ)) from
            cechOpen_pullback_le hf.continuous
              (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩) σ)).op
          ((((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafAdjunctionContinuous
                AddCommGrpCat.{0} (Opens.grothendieckTopology (TopCat.of M))
                (Opens.grothendieckTopology (TopCat.of N))).unit.app
              ((CategoryTheory.Sheaf.additiveUnitsFunctor
                (Opens.grothendieckTopology (TopCat.of M))).obj
                (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ))).hom.app
            (op (TopCat.Presheaf.cechOpen
              (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
              (f ∘ σ))) ((-cocM) (f ∘ σ))))) :
    z' = -cocN := by
  funext σ
  set τ : Fin 2 → N := ![σ 0, σ 1] with hτdef
  have hσeq : σ = τ := by
    funext a
    fin_cases a <;> rfl
  rw [hσeq]
  have hτ3unit : (smoothUnitsSheafPullback hf).hom.app
      (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        (TopCat.Presheaf.cechOpen
          (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
          (f ∘ τ))))
      ((((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafAdjunctionContinuous
          AddCommGrpCat.{0} (Opens.grothendieckTopology (TopCat.of M))
          (Opens.grothendieckTopology (TopCat.of N))).unit.app
        ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ))).hom.app
        (op (TopCat.Presheaf.cechOpen
          (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
          (f ∘ τ)))
        (-cocM (f ∘ τ))) =
    (smoothUnitsDirectImage hf).hom.app
      (op (TopCat.Presheaf.cechOpen
        (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
        (f ∘ τ)))
      (-cocM (f ∘ τ)) :=
    smoothUnitsSheafPullback_unit_apply hf _ _
  rw [hz'apply τ]
  have hleUNgen : ∀ σ : Fin 2 → N, TopCat.Presheaf.cechOpen
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) σ ≤
      (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj (TopCat.Presheaf.cechOpen
        (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
        (f ∘ σ)) :=
    fun σ => cechOpen_pullback_le hf.continuous
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩) σ
  have hleUN := hleUNgen τ
  have hnat : (smoothUnitsSheafPullback hf).hom.app
      (op (TopCat.Presheaf.cechOpen
        (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
          ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) τ))
      ((((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback AddCommGrpCat.{0}
          (Opens.grothendieckTopology (TopCat.of M))
          (Opens.grothendieckTopology (TopCat.of N))).obj
        ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ))).obj.map
        (homOfLE (show TopCat.Presheaf.cechOpen
              (fun k => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
                ⟨(trivializationAt ℂ E (f k)).baseSet, (trivializationAt ℂ E (f k)).open_baseSet⟩) τ ≤
            (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
              (TopCat.Presheaf.cechOpen
                (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
                (f ∘ τ)) from
          cechOpen_pullback_le hf.continuous
            (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩) τ)).op
        ((((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafAdjunctionContinuous
              AddCommGrpCat.{0} (Opens.grothendieckTopology (TopCat.of M))
              (Opens.grothendieckTopology (TopCat.of N))).unit.app
            ((CategoryTheory.Sheaf.additiveUnitsFunctor
              (Opens.grothendieckTopology (TopCat.of M))).obj
              (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ))).hom.app
          (op (TopCat.Presheaf.cechOpen
            (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
            (f ∘ τ)))
          ((-cocM) (f ∘ τ)))) =
    (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj).map (homOfLE hleUN).op
      ((smoothUnitsSheafPullback hf).hom.app
        (op ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
          (TopCat.Presheaf.cechOpen
            (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
            (f ∘ τ))))
        ((((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafAdjunctionContinuous
            AddCommGrpCat.{0} (Opens.grothendieckTopology (TopCat.of M))
            (Opens.grothendieckTopology (TopCat.of N))).unit.app
          ((CategoryTheory.Sheaf.additiveUnitsFunctor
            (Opens.grothendieckTopology (TopCat.of M))).obj
            (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ))).hom.app
          (op (TopCat.Presheaf.cechOpen
            (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
            (f ∘ τ)))
          (-cocM (f ∘ τ)))) :=
    ConcreteCategory.congr_hom
      ((smoothUnitsSheafPullback hf).hom.naturality (homOfLE hleUN).op) _
  exact hnat.trans (by
    rw [hτ3unit]
    have hneg := pullbackCocycle_eq_neg hf E hline fSmooth hfSmooth cocM hvalM cocN hvalN τ
    simp only [Pi.neg_apply, map_neg]
    exact congrArg Neg.neg hneg)

/-- Pullback of the Čech class of the inverse transition cocycle along a smooth map is the
Čech class of the inverse transition cocycle of the pulled-back bundle over the inverse-image
cover. The inverse-image map on sheaf cohomology is `CategoryTheory.Sheaf.H.pullback` for the
exact inverse-image functor and the canonical comparison of constant integer sheaves. -/
private theorem pullback_cechClass_eq
    {dMR dNR : ℕ} {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))]
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).Final)]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞)
    (hfSmooth : ∀ y, fSmooth y = f y)
    [∀ y, Nonempty ((fSmooth *ᵖ E) y)]
    [PreservesFiniteLimits ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback
        AddCommGrpCat.{0} (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N)))]
    [PreservesFiniteColimits ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback
        AddCommGrpCat.{0} (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N)))]
    [((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of M))
        (Opens.grothendieckTopology (TopCat.of N))).Additive]
    (cocM : TopCat.Presheaf.CechCochain (X := TopCat.of M)
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1)
    (hvalM : ∀ (i j : M)
      (x : ↥((⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ :
          Opens M) ⊓
        ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩)),
      (((Additive.toMul (cechPair cocM i j)).val).1 x : ℂ) =
        (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1)
    (hzMneg : TopCat.Presheaf.cechD
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1 (-cocM) = 0)
    (cocN : TopCat.Presheaf.CechCochain (X := TopCat.of N)
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj) 1)
    (hvalN : ∀ (i j : N)
      (x : ↥((fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
          ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i ⊓
        (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
          ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) j)),
      (((Additive.toMul (cechPair cocN i j)).val).1 x : ℂ) =
        (trivializationAt ℂ (fSmooth *ᵖ E) i).coordChangeL ℂ
          (trivializationAt ℂ (fSmooth *ᵖ E) j) x.1 1)
    (hzNneg : TopCat.Presheaf.cechD
      (fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)).obj) 1 (-cocN) = 0)
    (hUM : ∀ x : M, ∃ i, x ∈ (⟨(trivializationAt ℂ E i).baseSet,
      (trivializationAt ℂ E i).open_baseSet⟩ : Opens M))
    (hUN : ∀ y : N, ∃ i, y ∈ ((fun y => (Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).obj
        ⟨(trivializationAt ℂ E (f y)).baseSet, (trivializationAt ℂ E (f y)).open_baseSet⟩) i)) :
    Sheaf.H.map (smoothUnitsSheafPullback hf) 1
        (CategoryTheory.Sheaf.H.pullback ((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullback
            AddCommGrpCat.{0} (Opens.grothendieckTopology (TopCat.of M))
            (Opens.grothendieckTopology (TopCat.of N)))
          (((Opens.map (TopCat.ofHom ⟨f, hf.continuous⟩)).sheafPullbackConstantSheafIso
            AddCommGrpCat.{0} (Opens.grothendieckTopology (TopCat.of M))
            (Opens.grothendieckTopology (TopCat.of N))
            (AddCommGrpCat.of (ULift ℤ))).inv) _ 1
          (TopCat.Sheaf.cechToH (top_unique fun (x : M) _ => Opens.mem_iSup.mpr (hUM x))
            ((CategoryTheory.Sheaf.additiveUnitsFunctor
              (Opens.grothendieckTopology (TopCat.of M))).obj
              (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)) (-cocM) hzMneg)) =
      TopCat.Sheaf.cechToH (top_unique fun (y : N) _ => Opens.mem_iSup.mpr (hUN y))
        ((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of N))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)) (-cocN) hzNneg := by
  let g : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨f, hf.continuous⟩
  let pb := (Opens.map g).sheafPullback AddCommGrpCat.{0}
    (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
  let FM : Sheaf (Opens.grothendieckTopology (TopCat.of M)) AddCommGrpCat.{0} :=
    (CategoryTheory.Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of M))).obj
      (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)
  let FN : Sheaf (Opens.grothendieckTopology (TopCat.of N)) AddCommGrpCat.{0} :=
    (CategoryTheory.Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of N))).obj
      (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)
  let UM : M → Opens M := fun x =>
    ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩
  let UN : N → Opens N := fun y => (Opens.map g).obj (UM (f y))
  let τ3 : pb.obj FM ⟶ FN := smoothUnitsSheafPullback hf
  have hcoord := coordChangeL_pullback_trivializationAt E fSmooth hfSmooth
  let adjPull := (Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0}
    (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
  have hτ3 : adjPull.homEquiv _ _ τ3 = smoothUnitsDirectImage hf :=
    Equiv.apply_symm_apply _ _
  haveI : ((Opens.map g).sheafPushforwardContinuous AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of M))
      (Opens.grothendieckTopology (TopCat.of N))).IsRightAdjoint :=
    adjPull.isRightAdjoint
  obtain ⟨z', hz', hclass, hz'apply⟩ := cechToH_pullback_map g τ3 UM
    (top_unique fun x _ => Opens.mem_iSup.mpr (hUM x)) f hUN hzMneg
  have hz'eq : z' = -cocN :=
    pullbackCocycle_z'_eq_neg hf E hline fSmooth hfSmooth cocM hvalM cocN hvalN z' hz'apply
  show Sheaf.H.map τ3 1
      (CategoryTheory.Sheaf.H.pullback pb ((Opens.map g).sheafPullbackConstantSheafIso
          AddCommGrpCat.{0} _ _ (AddCommGrpCat.of (ULift ℤ))).inv FM 1
        (TopCat.Sheaf.cechToH (top_unique fun (x : M) _ => Opens.mem_iSup.mpr (hUM x))
          FM (-cocM) hzMneg)) =
    TopCat.Sheaf.cechToH (top_unique fun (y : N) _ => Opens.mem_iSup.mpr (hUN y))
      FN (-cocN) hzNneg
  rw [hclass]
  exact TopCat.Sheaf.cechToH_congr _ _ hz'eq _ _

/-- Pullback on sheaf cohomology commutes with the connecting homomorphism of a short
exact sequence, given that the pulled-back class is the target class. -/
private theorem pullback_map_δ_of_map_pullback_eq
    {C D : Type} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat] [HasSheafify K AddCommGrpCat]
    [HasExt (Sheaf J AddCommGrpCat)] [HasExt (Sheaf K AddCommGrpCat)]
    (pb : Sheaf J AddCommGrpCat ⥤ Sheaf K AddCommGrpCat) [pb.Additive]
    [PreservesFiniteLimits pb] [PreservesFiniteColimits pb]
    (c : (constantSheaf K AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ)) ⟶
      pb.obj ((constantSheaf J AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ))))
    {S : ShortComplex (Sheaf J AddCommGrpCat)} (hS : S.ShortExact)
    {T : ShortComplex (Sheaf K AddCommGrpCat)} (hT : T.ShortExact)
    (φ : S.map pb ⟶ T)
    (x : Sheaf.H S.X₃ 1) (y : Sheaf.H T.X₃ 1)
    (hxy : Sheaf.H.map φ.τ₃ 1 (Sheaf.H.pullback pb c S.X₃ 1 x) = y) :
    Sheaf.H.map φ.τ₁ 2 (Sheaf.H.pullback pb c S.X₁ 2 (Sheaf.H.δ hS 1 2 rfl x)) =
      Sheaf.H.δ hT 1 2 rfl y := by
  calc Sheaf.H.map φ.τ₁ 2 (Sheaf.H.pullback pb c S.X₁ 2 (Sheaf.H.δ hS 1 2 rfl x))
      = Sheaf.H.δ hT 1 2 rfl (Sheaf.H.map φ.τ₃ 1 (Sheaf.H.pullback pb c S.X₃ 1 x)) :=
        Sheaf.H.map_pullback_δ pb c hS hT φ 1 2 rfl x
    _ = Sheaf.H.δ hT 1 2 rfl y := congrArg _ hxy

/-- Tail of the proof that pulling back the smooth exponential boundary class gives
the boundary class of the pulled-back line bundle, starting from the transition
cocycle of the original bundle and its Čech class identification. -/
private theorem smoothBoundaryPullbackExt_tail
    {dMR dNR : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    {f : N → M} (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1)
    (cocM : TopCat.Presheaf.CechCochain (X := TopCat.of M)
      (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩)
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj) 1)
    (hvalM : ∀ (i j : M)
      (x : ↥((⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ :
          Opens M) ⊓
        ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩)),
      (((Additive.toMul (cechPair cocM i j)).val).1 x : ℂ) =
        (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1)
    (hcocM : ∀ i j k : M,
      (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩
            from inf_le_left)).op (cechPair cocM i j) +
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩
            from le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocM j k) =
        (((CategoryTheory.Sheaf.additiveUnitsFunctor
          (Opens.grothendieckTopology (TopCat.of M))).obj
          (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj).map
          (homOfLE (show (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M) ⊓
            ⟨(trivializationAt ℂ E j).baseSet, (trivializationAt ℂ E j).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩ ≤
            ⟨(trivializationAt ℂ E i).baseSet, (trivializationAt ℂ E i).open_baseSet⟩ ⊓
            ⟨(trivializationAt ℂ E k).baseSet, (trivializationAt ℂ E k).open_baseSet⟩
            from le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op
            (cechPair cocM i k))
    (hzMneg : TopCat.Presheaf.cechD (fun x => ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩) ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)).obj 1 (-cocM) = 0)
    (htM : (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2 =
      TopCat.Sheaf.cechToH
        (top_unique fun (x : M) _ => Opens.mem_iSup.mpr
          (⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩ :
            ∃ i : M, x ∈ (⟨(trivializationAt ℂ E i).baseSet,
              (trivializationAt ℂ E i).open_baseSet⟩ : Opens M))) ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)) (-cocM) hzMneg) :
    let fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞ := ⟨f, hf⟩
    letI : ∀ y, Module ℝ ((fSmooth *ᵖ E) y) := fun y => Module.complexToReal ((fSmooth *ᵖ E) y)
    letI : VectorBundle ℝ ℂ (fSmooth *ᵖ E) := VectorBundle.pullback ℝ fSmooth
    letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ E) 𝓘(ℝ, Fin dNR → ℝ) :=
      ContMDiffVectorBundle.pullback ℂ E 𝓘(ℝ, Fin dNR → ℝ) fSmooth
    let g : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨f, hf.continuous⟩
    letI : (Opens.map g).IsContinuous
        (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)) :=
      (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
        (inferInstance : (Opens.map k).IsContinuous
          (Opens.grothendieckTopology B) (Opens.grothendieckTopology A))) g
    letI : RepresentablyFlat (Opens.map g) :=
      (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
        (inferInstance : RepresentablyFlat (Opens.map k))) g
    letI : (Opens.map g).Final := TopCat.Hom.final_opensMap g
    letI : PreservesFiniteLimits ((Opens.map g).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))) :=
      TopCat.Hom.preservesFiniteLimits_sheafPullback g
    let c := ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
      (AddCommGrpCat.of (ULift ℤ)))
    Sheaf.H.map ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
        (AddCommGrpCat.of ℤ)).hom 2
        (Sheaf.H.pullback ((Opens.map g).sheafPullback AddCommGrpCat.{0}
          (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))
          c.inv _ 2
          ((smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.1
            (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2)) =
      (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
        (fun y => hline (fSmooth y))).1.2.1
        ((smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
          (fun y => hline (fSmooth y))).1.2.2) := by
  let fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞ := ⟨f, hf⟩
  letI : ∀ y, Module ℝ ((fSmooth *ᵖ E) y) := fun y => Module.complexToReal ((fSmooth *ᵖ E) y)
  letI : VectorBundle ℝ ℂ (fSmooth *ᵖ E) := VectorBundle.pullback ℝ fSmooth
  letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ E) 𝓘(ℝ, Fin dNR → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ E 𝓘(ℝ, Fin dNR → ℝ) fSmooth
  let g : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨f, hf.continuous⟩
  letI : (Opens.map g).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)) :=
    (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
      (inferInstance : (Opens.map k).IsContinuous
        (Opens.grothendieckTopology B) (Opens.grothendieckTopology A))) g
  letI : RepresentablyFlat (Opens.map g) :=
    (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
      (inferInstance : RepresentablyFlat (Opens.map k))) g
  letI : (Opens.map g).Final := TopCat.Hom.final_opensMap g
  letI : PreservesFiniteLimits ((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))) :=
    TopCat.Hom.preservesFiniteLimits_sheafPullback g
  let pb := (Opens.map g).sheafPullback AddCommGrpCat.{0}
    (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
  letI : pb.Additive := Functor.additive_of_preserves_binary_products pb
  letI : pb.IsLeftAdjoint := TopCat.Sheaf.instIsLeftAdjointPullback g AddCommGrpCat.{0}
  letI : PreservesColimits pb :=
    ((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0} _ _).leftAdjoint_preservesColimits
  letI : PreservesFiniteColimits pb := inferInstance
  let cU := ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
    (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
    (AddCommGrpCat.of (ULift ℤ))).inv
  obtain ⟨hzM, hSEM, -, -, -, hδM, htrM, -⟩ :=
    (smoothExponentialSequenceAndTransitionClass dMR M E hline).2
  obtain ⟨hzN, hSEN, -, -, -, hδN, htrN, -⟩ :=
    (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
      (fun y => hline (fSmooth y))).2
  let τ1 : pb.obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of M))
      AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)) ⟶
      (constantSheaf (Opens.grothendieckTopology (TopCat.of N))
        AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ) :=
    ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0} _ _
      (AddCommGrpCat.of ℤ)).hom
  let τ2 : pb.obj (smoothSheafAddCommGroup 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ) ⟶
      smoothSheafAddCommGroup 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ :=
    smoothFunctionSheafPullback hf
  let τ3 : pb.obj ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)) ⟶
      (CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ) :=
    smoothUnitsSheafPullback hf
  have sq1 : pb.map (smoothIntegerInclusion dMR M) ≫ τ2 =
      τ1 ≫ smoothIntegerInclusion dNR N :=
    smoothPullback_integer_sq hf
  have sq2 : pb.map (smoothExponential dMR M) ≫ τ3 =
      τ2 ≫ smoothExponential dNR N :=
    smoothPullback_exp_sq hf
  let SM := ShortComplex.mk (smoothIntegerInclusion dMR M) (smoothExponential dMR M) hzM
  let SN := ShortComplex.mk (smoothIntegerInclusion dNR N) (smoothExponential dNR N) hzN
  let φ : SM.map pb ⟶ SN :=
    { τ₁ := τ1
      τ₂ := τ2
      τ₃ := τ3
      comm₁₂ := sq1.symm
      comm₂₃ := sq2.symm }
  let FM := (CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of M))).obj
    (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)
  let UM : M → Opens M := fun x =>
    ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩
  have hUM : ∀ x : M, ∃ i, x ∈ UM i := fun x =>
    ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩
  let FN := (CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of N))).obj
    (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ)
  let UN : N → Opens N := fun y => (Opens.map g).obj (UM (f y))
  have hUN : ∀ y : N, ∃ i, y ∈ UN i := fun y =>
    ⟨y, FiberBundle.mem_baseSet_trivializationAt ℂ E (f y)⟩
  have hzM : TopCat.Presheaf.cechD UM FM.obj 1 cocM = 0 := by
    have h := hzMneg
    rw [map_neg] at h
    exact neg_eq_zero.mp h
  obtain ⟨cocN, hvalN⟩ := pullbackCocycle_exists_hval hf E hline fSmooth (fun y => rfl)
    cocM hzM hvalM
  have hcocN : ∀ i j k : N,
      FN.obj.map (homOfLE (show UN i ⊓ UN j ⊓ UN k ≤ UN i ⊓ UN j from inf_le_left)).op
          (cechPair cocN i j) +
        FN.obj.map (homOfLE (show UN i ⊓ UN j ⊓ UN k ≤ UN j ⊓ UN k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocN j k) =
        FN.obj.map (homOfLE (show UN i ⊓ UN j ⊓ UN k ≤ UN i ⊓ UN k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cocN i k) :=
    pullbackCocycle_hcoc hf E hline fSmooth (fun y => rfl) cocM hvalM hcocM cocN hvalN
  have hzNneg : TopCat.Presheaf.cechD UN FN.obj 1 (-cocN) = 0 :=
    cechD_neg_eq_zero_of_pairs (Y := TopCat.of N) UN FN.obj cocN hcocN
  have htN : (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
        (fun y => hline (fSmooth y))).1.2.2 =
      TopCat.Sheaf.cechToH (top_unique fun x _ => Opens.mem_iSup.mpr (hUN x)) FN (-cocN)
        hzNneg :=
    transitionClass_pullback_eq_cech hf E hline fSmooth (fun y => rfl) cocN hvalN hcocN hUN
      hzNneg
  have hclassN : Sheaf.H.map τ3 1
        (Sheaf.H.pullback pb cU FM 1
          (TopCat.Sheaf.cechToH (top_unique fun x _ => Opens.mem_iSup.mpr (hUM x)) FM
            (-cocM) hzMneg)) =
      TopCat.Sheaf.cechToH (top_unique fun x _ => Opens.mem_iSup.mpr (hUN x)) FN (-cocN)
        hzNneg :=
    pullback_cechClass_eq hf E hline fSmooth (fun y => rfl) cocM hvalM hzMneg cocN hvalN
      hzNneg hUM hUN
  have hclassEq : Sheaf.H.map τ3 1
        (Sheaf.H.pullback pb cU _ 1
          ((smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2)) =
      (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
        (fun y => hline (fSmooth y))).1.2.2 := by
    rw [htM, htN, hclassN]
  have key : Sheaf.H.map τ1 2
        (Sheaf.H.pullback pb cU _ 2
          (Sheaf.H.δ hSEM 1 2 rfl
            ((smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2))) =
      Sheaf.H.δ hSEN 1 2 rfl
        ((smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
          (fun y => hline (fSmooth y))).1.2.2) :=
    pullback_map_δ_of_map_pullback_eq pb cU hSEM hSEN φ _ _ hclassEq
  show Sheaf.H.map τ1 2
      (Sheaf.H.pullback pb cU _ 2
        ((smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.1
          ((smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2))) =
    (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
        (fun y => hline (fSmooth y))).1.2.1
      ((smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
        (fun y => hline (fSmooth y))).1.2.2)
  rw [hδM, hδN]
  exact key

/-- Pulling back the smooth exponential boundary class gives the boundary class of the pulled-back
line bundle, after identifying the inverse image of the constant integer sheaf with the constant
integer sheaf. -/
@[blueprint "smooth_boundary_pullback_ext"]
theorem smoothBoundaryPullbackExt
    (dMC dNC dMR dNR : ℕ) (M N : Type)
    [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace (Fin dMC → ℂ) M] [IsManifold 𝓘(ℂ, Fin dMC → ℂ) ω M]
    [ChartedSpace (Fin dNC → ℂ) N] [IsManifold 𝓘(ℂ, Fin dNC → ℂ) ω N]
    [ChartedSpace (Fin dMR → ℝ) M] [IsManifold 𝓘(ℝ, Fin dMR → ℝ) ∞ M]
    [ChartedSpace (Fin dNR → ℝ) N] [IsManifold 𝓘(ℝ, Fin dNR → ℝ) ∞ N]
    [CompactSpace M] [CompactSpace N]
    (f : N → M) (hf : ContMDiff 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) ∞ f)
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    [ContMDiffVectorBundle ∞ ℂ E 𝓘(ℝ, Fin dMR → ℝ)]
    (hline : ∀ x, Module.finrank ℂ (E x) = 1) :
    let fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞ := ⟨f, hf⟩
    letI : ∀ y, Module ℝ ((fSmooth *ᵖ E) y) := fun y => Module.complexToReal ((fSmooth *ᵖ E) y)
    letI : VectorBundle ℝ ℂ (fSmooth *ᵖ E) := VectorBundle.pullback ℝ fSmooth
    letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ E) 𝓘(ℝ, Fin dNR → ℝ) :=
      ContMDiffVectorBundle.pullback ℂ E 𝓘(ℝ, Fin dNR → ℝ) fSmooth
    let g : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨f, hf.continuous⟩
    letI : (Opens.map g).IsContinuous
        (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)) :=
      (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
        (inferInstance : (Opens.map k).IsContinuous
          (Opens.grothendieckTopology B) (Opens.grothendieckTopology A))) g
    letI : RepresentablyFlat (Opens.map g) :=
      (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
        (inferInstance : RepresentablyFlat (Opens.map k))) g
    letI : (Opens.map g).Final := TopCat.Hom.final_opensMap g
    letI : PreservesFiniteLimits ((Opens.map g).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))) :=
      TopCat.Hom.preservesFiniteLimits_sheafPullback g
    let c := ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
      (AddCommGrpCat.of (ULift ℤ)))
    Sheaf.H.map ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
        (AddCommGrpCat.of ℤ)).hom 2
        (Sheaf.H.pullback ((Opens.map g).sheafPullback AddCommGrpCat.{0}
          (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)))
          c.inv _ 2
          ((smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.1
            (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2)) =
      (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
        (fun y => hline (fSmooth y))).1.2.1
        ((smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
          (fun y => hline (fSmooth y))).1.2.2) := by
  let fSmooth : ContMDiffMap 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, Fin dMR → ℝ) N M ∞ := ⟨f, hf⟩
  letI : ∀ y, Module ℝ ((fSmooth *ᵖ E) y) := fun y => Module.complexToReal ((fSmooth *ᵖ E) y)
  letI : VectorBundle ℝ ℂ (fSmooth *ᵖ E) := VectorBundle.pullback ℝ fSmooth
  letI : ContMDiffVectorBundle ∞ ℂ (fSmooth *ᵖ E) 𝓘(ℝ, Fin dNR → ℝ) :=
    ContMDiffVectorBundle.pullback ℂ E 𝓘(ℝ, Fin dNR → ℝ) fSmooth
  let g : TopCat.of N ⟶ TopCat.of M := TopCat.ofHom ⟨f, hf.continuous⟩
  letI : (Opens.map g).IsContinuous
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N)) :=
    (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
      (inferInstance : (Opens.map k).IsContinuous
        (Opens.grothendieckTopology B) (Opens.grothendieckTopology A))) g
  letI : RepresentablyFlat (Opens.map g) :=
    (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
      (inferInstance : RepresentablyFlat (Opens.map k))) g
  letI : (Opens.map g).Final := TopCat.Hom.final_opensMap g
  letI : PreservesFiniteLimits ((Opens.map g).sheafPullback AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))) :=
    TopCat.Hom.preservesFiniteLimits_sheafPullback g
  let pb := (Opens.map g).sheafPullback AddCommGrpCat.{0}
    (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
  letI : pb.Additive := Functor.additive_of_preserves_binary_products pb
  letI : pb.IsLeftAdjoint := TopCat.Sheaf.instIsLeftAdjointPullback g AddCommGrpCat.{0}
  letI : PreservesColimits pb :=
    ((Opens.map g).sheafAdjunctionContinuous AddCommGrpCat.{0} _ _).leftAdjoint_preservesColimits
  letI : PreservesFiniteColimits pb := inferInstance
  let cU := ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
    (Opens.grothendieckTopology (TopCat.of M)) (Opens.grothendieckTopology (TopCat.of N))
    (AddCommGrpCat.of (ULift ℤ))).inv
  obtain ⟨hzM, hSEM, -, -, -, hδM, htrM, -⟩ :=
    (smoothExponentialSequenceAndTransitionClass dMR M E hline).2
  obtain ⟨hzN, hSEN, -, -, -, hδN, htrN, -⟩ :=
    (smoothExponentialSequenceAndTransitionClass dNR N (fSmooth *ᵖ E)
      (fun y => hline (fSmooth y))).2
  let τ1 : pb.obj ((constantSheaf (Opens.grothendieckTopology (TopCat.of M))
      AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)) ⟶
      (constantSheaf (Opens.grothendieckTopology (TopCat.of N))
        AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ) :=
    ((Opens.map g).sheafPullbackConstantSheafIso AddCommGrpCat.{0} _ _
      (AddCommGrpCat.of ℤ)).hom
  let τ2 : pb.obj (smoothSheafAddCommGroup 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ) ⟶
      smoothSheafAddCommGroup 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ :=
    smoothFunctionSheafPullback hf
  let τ3 : pb.obj ((CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of M))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)) ⟶
      (CategoryTheory.Sheaf.additiveUnitsFunctor
        (Opens.grothendieckTopology (TopCat.of N))).obj
        (smoothSheafCommRing 𝓘(ℝ, Fin dNR → ℝ) 𝓘(ℝ, ℂ) N ℂ) :=
    smoothUnitsSheafPullback hf
  have sq1 : pb.map (smoothIntegerInclusion dMR M) ≫ τ2 =
      τ1 ≫ smoothIntegerInclusion dNR N :=
    smoothPullback_integer_sq hf
  have sq2 : pb.map (smoothExponential dMR M) ≫ τ3 =
      τ2 ≫ smoothExponential dNR N :=
    smoothPullback_exp_sq hf
  let SM := ShortComplex.mk (smoothIntegerInclusion dMR M) (smoothExponential dMR M) hzM
  let SN := ShortComplex.mk (smoothIntegerInclusion dNR N) (smoothExponential dNR N) hzN
  let φ : SM.map pb ⟶ SN :=
    { τ₁ := τ1
      τ₂ := τ2
      τ₃ := τ3
      comm₁₂ := sq1.symm
      comm₂₃ := sq2.symm }
  let FM := (CategoryTheory.Sheaf.additiveUnitsFunctor
    (Opens.grothendieckTopology (TopCat.of M))).obj
    (smoothSheafCommRing 𝓘(ℝ, Fin dMR → ℝ) 𝓘(ℝ, ℂ) M ℂ)
  let UM : M → Opens M := fun x =>
    ⟨(trivializationAt ℂ E x).baseSet, (trivializationAt ℂ E x).open_baseSet⟩
  have hUM : ∀ x : M, ∃ i, x ∈ UM i := fun x =>
    ⟨x, FiberBundle.mem_baseSet_trivializationAt ℂ E x⟩
  obtain ⟨gM, hgMval, hgMcoc⟩ := smoothLineBundleTransitionCocycle dMR M E hline
  let cocM := cechCochainOfPairs (U := UM) (P := FM.obj) gM
  have hvalM : ∀ (i j : M) (x : ↥(UM i ⊓ UM j)),
      (((Additive.toMul (cechPair cocM i j)).val).1 x : ℂ) =
        (trivializationAt ℂ E i).coordChangeL ℂ (trivializationAt ℂ E j) x.1 1 := by
    intro i j x
    show (((Additive.toMul (cechPair (cechCochainOfPairs gM) i j)).val).1 x : ℂ) = _
    rw [cechPair_cechCochainOfPairs]
    exact hgMval i j x
  have hcocM : ∀ i j k : M,
      FM.obj.map (homOfLE (show UM i ⊓ UM j ⊓ UM k ≤ UM i ⊓ UM j from inf_le_left)).op
          (cechPair cocM i j) +
        FM.obj.map (homOfLE (show UM i ⊓ UM j ⊓ UM k ≤ UM j ⊓ UM k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op (cechPair cocM j k) =
        FM.obj.map (homOfLE (show UM i ⊓ UM j ⊓ UM k ≤ UM i ⊓ UM k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op (cechPair cocM i k) := by
    intro i j k
    show FM.obj.map _ (cechPair (cechCochainOfPairs gM) i j) +
        FM.obj.map _ (cechPair (cechCochainOfPairs gM) j k) =
      FM.obj.map _ (cechPair (cechCochainOfPairs gM) i k)
    simp only [cechPair_cechCochainOfPairs]
    exact hgMcoc i j k
  have hzMneg : TopCat.Presheaf.cechD UM FM.obj 1 (-cocM) = 0 :=
    cechD_neg_eq_zero_of_pairs (Y := TopCat.of M) UM FM.obj cocM hcocM
  have htM : (smoothExponentialSequenceAndTransitionClass dMR M E hline).1.2.2 =
      TopCat.Sheaf.cechToH (top_unique fun x _ => Opens.mem_iSup.mpr (hUM x)) FM (-cocM)
        hzMneg :=
    transitionClass_eq_cechNeg_trivializationAt dMR M E hline cocM hvalM hcocM
  exact smoothBoundaryPullbackExt_tail hf E hline cocM hvalM hcocM hzMneg htM
end HodgeAtoms
