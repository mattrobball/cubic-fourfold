module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_exact
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.integer_cohomology_pullback_ext_formula
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_pullback_squares
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class_induced_pullback
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import HodgeAtoms.Nodes.«def».analytic_exponential_sequence_pullback_naturality

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle Abelian Limits
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The first Chern class defined by the exponential connecting map commutes with the canonical
pullback on integer sheaf cohomology for a holomorphic map of complex manifolds. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.induced_pullback_naturality"]
theorem inducedPullbackNaturality
    (d e : ℕ) (Y X : Type)
    [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
    [TopologicalSpace X] [ChartedSpace (Fin e → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin e → ℂ) ω X]
    (f : ContMDiffMap 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin d → ℂ) X Y ω)
    (L : Y → Type) [∀ y, AddCommMonoid (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)] :
    let fTop : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom ⟨(f : X → Y), f.contMDiff.continuous⟩
    letI : (Opens.map fTop).IsContinuous
        (Opens.grothendieckTopology (TopCat.of Y)) (Opens.grothendieckTopology (TopCat.of X)) :=
      (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
        (inferInstance : (Opens.map k).IsContinuous
          (Opens.grothendieckTopology B) (Opens.grothendieckTopology A))) fTop
    letI : RepresentablyFlat (Opens.map fTop) :=
      (fun {A B : TopCat.{0}} (k : A ⟶ B) =>
        (inferInstance : RepresentablyFlat (Opens.map k))) fTop
    letI : (Opens.map fTop).Final := TopCat.Hom.final_opensMap fTop
    letI : PreservesFiniteLimits ((Opens.map fTop).sheafPullback AddCommGrpCat.{0}
        (Opens.grothendieckTopology (TopCat.of Y)) (Opens.grothendieckTopology (TopCat.of X))) :=
      TopCat.Hom.preservesFiniteLimits_sheafPullback fTop
    let c := (Opens.map fTop).sheafPullbackConstantSheafIso AddCommGrpCat.{0}
      (Opens.grothendieckTopology (TopCat.of Y)) (Opens.grothendieckTopology (TopCat.of X))
      (AddCommGrpCat.of (ULift ℤ))
    ((Sheaf.H.map c.hom 2).comp
      (Sheaf.H.pullback
        ((Opens.map fTop).sheafPullback AddCommGrpCat.{0}
          (Opens.grothendieckTopology (TopCat.of Y)) (Opens.grothendieckTopology (TopCat.of X)))
        c.inv _ 2))
        (Sheaf.H.δ (exponentialSequence_shortExact d Y) 1 2 rfl
          (lineBundleClass d Y L)) =
      Sheaf.H.δ (exponentialSequence_shortExact e X) 1 2 rfl
        (lineBundleClass e X ((f : X → Y) *ᵖ L)) := by
  have naturality : AnalyticExponentialSequencePullbackNaturality f := by
    -- `f` pulls sheaves on `Y` back to sheaves on `X`. `α` identifies the pulled constant
    -- integer sheaf with the constant integer sheaf on `X`, and `uPull` is precomposition on
    -- holomorphic units.
    let fTop : TopCat.of X ⟶ TopCat.of Y :=
      TopCat.ofHom ⟨(f : X → Y), f.contMDiff.continuous⟩
    let JX := Opens.grothendieckTopology (TopCat.of X)
    let JY := Opens.grothendieckTopology (TopCat.of Y)
    let ZY : Sheaf JY AddCommGrpCat.{0} :=
      (constantSheaf JY AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))
    let ZX : Sheaf JX AddCommGrpCat.{0} :=
      (constantSheaf JX AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))
    let P : Sheaf JY AddCommGrpCat.{0} ⥤ Sheaf JX AddCommGrpCat.{0} :=
      TopCat.Sheaf.pullback AddCommGrpCat.{0} fTop
    have : RepresentablyFlat (Opens.map fTop) :=
      (fun {A B : TopCat.{0}} (g : A ⟶ B) => (inferInstance : RepresentablyFlat (Opens.map g))) fTop
    have : (Opens.map fTop).IsContinuous JY JX :=
      (fun {A B : TopCat.{0}} (g : A ⟶ B) =>
        (inferInstance : (Opens.map g).IsContinuous (Opens.grothendieckTopology B)
          (Opens.grothendieckTopology A))) fTop
    have : PreservesFiniteLimits P :=
      Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
        (Opens.map fTop) AddCommGrpCat.{0} JY JX
    have : P.IsLeftAdjoint := TopCat.Sheaf.instIsLeftAdjointPullback fTop AddCommGrpCat.{0}
    have : PreservesColimits P :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} fTop).leftAdjoint_preservesColimits
    have : P.Additive := Functor.additive_of_preserves_binary_products P
    have : PreservesFiniteColimits P := inferInstance
    let α : P.obj ZY ≅ ZX :=
      (Adjunction.leftAdjointUniq
        ((constantSheafAdj JY AddCommGrpCat.{0} Limits.isTerminalTop).comp
          (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} fTop))
        (constantSheafAdj JX AddCommGrpCat.{0} Limits.isTerminalTop)).app
          (AddCommGrpCat.of (ULift ℤ))
    let uPull : P.obj ((Sheaf.additiveUnitsFunctor JY).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)) ⟶
        (Sheaf.additiveUnitsFunctor JX).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X) :=
      holomorphicUnitPullback (d := e) (e := d) (Y := X) (X := Y) f
    letI : (Opens.map fTop).Final := TopCat.Hom.final_opensMap fTop
    letI : PreservesFiniteLimits ((Opens.map fTop).sheafPullback AddCommGrpCat.{0} JY JX) :=
      TopCat.Hom.preservesFiniteLimits_sheafPullback fTop
    let c := (Opens.map fTop).sheafPullbackConstantSheafIso AddCommGrpCat.{0} JY JX
      (AddCommGrpCat.of (ULift ℤ))
    have hConnecting :
        ∀ (ξ : (exponentialSequence d Y).X₃.H 1),
          ((Sheaf.H.map c.hom 2).comp
            (Sheaf.H.pullback ((Opens.map fTop).sheafPullback AddCommGrpCat.{0} JY JX) c.inv _ 2))
              (Sheaf.H.δ (exponentialSequence_shortExact d Y) 1 2 rfl ξ) =
            Sheaf.H.δ (exponentialSequence_shortExact e X) 1 2 rfl
              ((Sheaf.H.map uPull 1) ((Ext.mk₀ α.inv).comp
                (ξ.mapExactFunctor P) (zero_add 1))) := by
      intro ξ
      let SY := exponentialSequence d Y
      let SX := exponentialSequence e X
      let hY : SY.ShortExact := exponentialSequence_shortExact d Y
      let hX : SX.ShortExact := exponentialSequence_shortExact e X
      let SP := SY.map P
      let hP : SP.ShortExact := hY.map_of_exact P
      obtain ⟨τ₂, comm₁₂, comm₂₃⟩ := exponentialSequence_pullback_squares d e Y X f
      let φ : SP ⟶ SX := ShortComplex.homMk α.hom τ₂ uPull comm₁₂ comm₂₃
      have hpull :
          ((Sheaf.H.map c.hom 2).comp
            (Sheaf.H.pullback ((Opens.map fTop).sheafPullback AddCommGrpCat.{0} JY JX) c.inv _ 2))
            (Sheaf.H.δ hY 1 2 rfl ξ) =
          (((Ext.mk₀ α.inv).comp
              ((Sheaf.H.δ hY 1 2 rfl ξ).mapExactFunctor P)
              (zero_add 2)).comp
            (Ext.mk₀ α.hom) (add_zero 2)) :=
        integer_cohomology_pullback_ext_formula fTop 2 _
      have hδeq :
          Sheaf.H.δ hY 1 2 rfl ξ =
            ξ.comp hY.extClass rfl := by
        rfl
      -- Ext reassociation on variable objects. Rewriting the concrete sequence unfolds it.
      have comp_assoc_of_first_deg_zero
          {A B D E : Sheaf JX AddCommGrpCat.{0}} {a₂ a₃ a₂₃ : ℕ}
          (α0 : Ext A B 0) (β : Ext B D a₂) (γ : Ext D E a₃) (h₂₃ : a₂ + a₃ = a₂₃) :
          (α0.comp β (zero_add a₂)).comp γ h₂₃ =
            α0.comp (β.comp γ h₂₃) (zero_add a₂₃) := by
        have h := Ext.comp_assoc (a₁₂ := a₂) (a₂₃ := a₂₃) (a := a₂₃)
          α0 β γ (zero_add a₂) h₂₃ (show (0 + a₂) + a₃ = a₂₃ by omega)
        simpa [h₂₃] using h
      have reassoc {A B D E F : Sheaf JX AddCommGrpCat.{0}}
          (α0 : Ext A B 0) (ξ1 : Ext B D 1) (u0 : Ext D E 0) (ε : Ext E F 1) :
          α0.comp (ξ1.comp (u0.comp ε (zero_add 1)) rfl) (zero_add 2) =
            ((α0.comp ξ1 (zero_add 1)).comp u0 (add_zero 1)).comp ε rfl := by
        rw [← Ext.comp_assoc_of_second_deg_zero ξ1 u0 ε rfl]
        rw [← comp_assoc_of_first_deg_zero α0 (ξ1.comp u0 (add_zero 1)) ε rfl]
        rw [← Ext.comp_assoc_of_third_deg_zero α0 ξ1 u0 (zero_add 1)]
      have hmap : hY.extClass.mapExactFunctor P = hP.extClass :=
        Ext.mapExactFunctor_extClass (F := P) hY
      have hτ₁ : φ.τ₁ = α.hom := rfl
      have hτ₃ : φ.τ₃ = uPull := rfl
      have hnat := hP.extClass_naturality hX φ
      rw [hτ₁, hτ₃] at hnat
      have hmain :
          (((Ext.mk₀ α.inv).comp ((ξ.comp hY.extClass rfl).mapExactFunctor P) (zero_add 2)).comp
              (Ext.mk₀ α.hom) (add_zero 2)) =
            (((Ext.mk₀ α.inv).comp (ξ.mapExactFunctor P) (zero_add 1)).comp
                (Ext.mk₀ uPull) (add_zero 1)).comp
              hX.extClass rfl :=
        (congr_arg
            (fun e =>
              ((Ext.mk₀ α.inv).comp e (zero_add 2)).comp (Ext.mk₀ α.hom) (add_zero 2))
            (Ext.mapExactFunctor_comp (F := P) ξ hY.extClass rfl)).trans <|
        (congr_arg
            (fun e =>
              ((Ext.mk₀ α.inv).comp ((ξ.mapExactFunctor P).comp e rfl) (zero_add 2)).comp
                (Ext.mk₀ α.hom) (add_zero 2))
            hmap).trans <|
        (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ α.inv)
            ((ξ.mapExactFunctor P).comp hP.extClass rfl) (Ext.mk₀ α.hom) (zero_add 2)).trans <|
        (congr_arg (fun e => (Ext.mk₀ α.inv).comp e (zero_add 2))
            (Ext.comp_assoc_of_third_deg_zero (ξ.mapExactFunctor P) hP.extClass
              (Ext.mk₀ α.hom) rfl)).trans <|
        (congr_arg
            (fun e =>
              (Ext.mk₀ α.inv).comp ((ξ.mapExactFunctor P).comp e rfl) (zero_add 2))
            hnat).trans <|
        reassoc (Ext.mk₀ α.inv) (ξ.mapExactFunctor P) (Ext.mk₀ uPull) hX.extClass
      rw [hpull, hδeq, hmain]
      rfl
    exact hConnecting
  have h := naturality (lineBundleClass d Y L)
  have hClass := line_bundle_class_induced_pullback d e Y X f L
  rw [← hClass]
  exact h

end HodgeAtoms
