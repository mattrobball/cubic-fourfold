module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.presentation_point
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
import HodgeAtoms.Nodes.«def».qrr_flow.grr.slice_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_points
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_points
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

set_option quotPrecheck false in
/-- The object `x` of the stack `F` over the scheme `T`, in the total category. -/
local notation "at(" F "," T "," x ")" => (Pseudofunctor.CoGrothendieck.ι F T).obj x
set_option quotPrecheck false in
/-- The curve of an object of the stable-map stack. -/
local notation "crv(" z ")" => PointedPrestableFamily.total (PrestableMap.curve
  (ObjectProperty.FullSubcategory.obj (Core.of (Pseudofunctor.CoGrothendieck.fiber
    ((stableMapFamily Y n β).obj z)))))


open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
set_option quotPrecheck false in
local notation "target(" Y "," n "," β "," z ")" =>
  (Pseudofunctor.CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y)
      ((stableMapFamily Y n β).obj z).base.hom

/-- Strict slice sections cover the fibres of the universal curve and retain their target values. -/
theorem qrrFlowGRRFibreLaws (D : StableMapUniversalCurve Y n β) :
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let U := D.curve.toSchPseudofunctor
    let π : U ⟶ M := D.proj
    let C := stableMapFamily Y n β
    ∀ pt : ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
          (u : U.obj ⟨op T⟩),
          ((inclFibre (F := M₀) T g).obj η ≅ (π.app ⟨op T⟩).toFunctor.obj u) →
          (T ⟶ η.obj.of.obj.curve.total),
    ∀ pt' : ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩),
      (m ≅ (π.app ⟨op T⟩).toFunctor.obj u) → (T ⟶ crv(at(M,T,m))),
    (∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
      (η : M₀.obj ⟨op (Over.mk g)⟩) (u : U.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π.app ⟨op T⟩).toFunctor.obj u),
      pt' T ((inclFibre (F := M₀) T g).obj η) u α = pt T g η u α) →
        (∀ T g η u α, pt T g η u α ≫ η.obj.of.obj.curve.toBase = 𝟙 T) →
        (∀ T g η u α, ((D.f.app ⟨op T⟩).toFunctor.obj u).down.as =
          pt T g η u α ≫ η.obj.of.obj.map ≫ pullback.fst Y.structureMap g) →
        (∀ T g (η : M₀.obj ⟨op (Over.mk g)⟩) (z : T ⟶ η.obj.of.obj.curve.total),
          z ≫ η.obj.of.obj.curve.toBase = 𝟙 T →
          ∃ (u : U.obj ⟨op T⟩)
            (α : (inclFibre (F := M₀) T g).obj η ≅ (π.app ⟨op T⟩).toFunctor.obj u),
            pt T g η u α = z) →
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩)
      (α : m ≅ ((π).app ⟨op T⟩).toFunctor.obj u),
      ∃ h, pt' T m u α ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) ∧
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (s : T ⟶ crv(at(M,T,m))),
        (∃ h, s ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) →
        ∃ (u : U.obj ⟨op T⟩) (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj u), pt' T m u θ = s) ∧
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩)
      (α : m ≅ (D.proj.app ⟨op T⟩).toFunctor.obj u),
        ((D.f.app ⟨op T⟩).toFunctor.obj u).down.as =
          pt' T m u α ≫ target(Y,n,β,at(M,T,m))) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro M₀ M U π C pt pt' pt'_incl hS1 hS4 hS6
  have decomp := presentationPoints_decomp (Y := Y) (n := n) (β := β)
  refine ⟨?_, ?_, ?_⟩
  · intro T m u α
    obtain ⟨g, η, rfl⟩ := decomp T m
    rw [pt'_incl]
    exact ⟨rfl, hS1 T g η u α⟩
  · intro T m s hs
    obtain ⟨g, η, rfl⟩ := decomp T m
    obtain ⟨h, hh⟩ := hs
    have hh' : s ≫ η.obj.of.obj.curve.toBase = 𝟙 T := hh
    obtain ⟨u, α, hα⟩ := hS6 T g η s hh'
    exact ⟨u, α, (pt'_incl T g η u α).trans hα⟩
  · intro T m u α
    obtain ⟨g,η,rfl⟩ := decomp T m
    rw [pt'_incl]
    exact hS4 T g η u α

/-- Extend the assignment on strict fibres to arbitrary fibre objects.
Only vertical arrows and the chosen cartesian lifts are tested here. -/
theorem qrrFlowGRRPointLaws (D : StableMapUniversalCurve Y n β) :
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let U := D.curve.toSchPseudofunctor
    let π : U ⟶ M := D.proj
    let C := stableMapFamily Y n β
    ∃ (pt' : ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩),
      (m ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u) → (T ⟶ crv(at(M,T,m)))),
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩)
      (α : m ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u),
      ∃ h, pt' T m u α ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) ∧
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : m₁ ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u₂),
      θ ≫ α₂.hom = α₁.hom ≫ ((D.proj).app ⟨op T⟩).toFunctor.map ψ →
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
        (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂) ∧
    (∀ {T T' : Scheme.{0}} (φ : T ⟶ T') (m' : M.obj ⟨op T'⟩)
      (u' : U.obj ⟨op T'⟩) (α : m' ≅ ((D.proj).app ⟨op T'⟩).toFunctor.obj u'),
      pt' T (((M.map φ.op.toLoc).toFunctor).obj m')
          (((U.map φ.op.toLoc).toFunctor).obj u')
          (((M.map φ.op.toLoc).toFunctor).mapIso α ≪≫
            (Cat.Hom.toNatIso ((D.proj).naturality φ.op.toLoc)).symm.app u') ≫
        markedMapCurveMap (C.map (Pseudofunctor.CoGrothendieck.cartesianLift m' φ)) =
        φ ≫ pt' T' m' u' α) ∧
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩)
      (α₁ : m₁ ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u₂),
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
          (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂ →
      ∃! ψ : u₁ ⟶ u₂, θ ≫ α₂.hom = α₁.hom ≫ ((D.proj).app ⟨op T⟩).toFunctor.map ψ) ∧
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (s : T ⟶ crv(at(M,T,m))),
        (∃ h, s ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) →
        ∃ (u : U.obj ⟨op T⟩) (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj u), pt' T m u θ = s) ∧
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩)
      (α : m ≅ (D.proj.app ⟨op T⟩).toFunctor.obj u),
        ((D.f.app ⟨op T⟩).toFunctor.obj u).down.as =
          pt' T m u α ≫ target(Y,n,β,at(M,T,m))) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
  let U := D.curve.toSchPseudofunctor
  let C := stableMapFamily Y n β
  obtain ⟨π0, hπheq, pt, hS1, hS2, hS3, hS4, hS5, hS6⟩ :=
    qrrFlowGRRSlicePoints D
  have hπ : π0 = D.proj := eq_of_heq hπheq
  subst π0
  obtain ⟨pt', pt'_incl⟩ := presentationPoints_extend (Y := Y) (n := n) (β := β) D.proj pt
  have Qpull := @presentationPoints_pull Y n β U D.proj pt pt' pt'_incl @hS3
  obtain ⟨Qv, Quniq⟩ := presentationPoints_vertical (Y := Y) (n := n) (β := β)
    D.proj pt pt' pt'_incl hS2 hS5
  obtain ⟨Q1, Qexists, Qtarget⟩ := qrrFlowGRRFibreLaws D pt pt' pt'_incl hS1 hS4 hS6
  exact ⟨pt', Q1, Qv, Qpull, Quniq, Qexists, Qtarget⟩

end HodgeAtoms
