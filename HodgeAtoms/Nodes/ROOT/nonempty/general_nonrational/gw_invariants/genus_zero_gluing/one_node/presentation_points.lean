module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.presentation_point
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_curve_maps

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.presentation_transport
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
namespace HodgeAtoms
open Stack Pseudofunctor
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

/-- Every object of the stable map stack is included from a strict slice fibre. -/
theorem presentationPoints_decomp :
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩),
      ∃ (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩),
        m = (inclFibre (F := M₀) T g).obj η := by
    let _ := degreeStableMapProperty_isClosed Y n β
    intro M₀ M T m
    cases m
    rename_i x hB
    cases x
    rename_i B η
    cases hB
    exact ⟨B.hom, η, rfl⟩

/-- A point function on strict fibre objects extends to all objects of the stable map stack. -/
theorem presentationPoints_extend {U : SchPseudofunctor.{0}}
    (π : U ⟶ (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    ∀ pt : ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ)) (η : M₀.obj ⟨op (Over.mk g)⟩)
          (u : U.obj ⟨op T⟩),
          ((inclFibre (F := M₀) T g).obj η ≅ (π.app ⟨op T⟩).toFunctor.obj u) →
          (T ⟶ η.obj.of.obj.curve.total),
    ∃ pt' : ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩),
      (m ≅ (π.app ⟨op T⟩).toFunctor.obj u) → (T ⟶ crv(at(M,T,m))),
    (∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
      (η : M₀.obj ⟨op (Over.mk g)⟩) (u : U.obj ⟨op T⟩)
      (α : (inclFibre (F := M₀) T g).obj η ≅ (π.app ⟨op T⟩).toFunctor.obj u),
      pt' T ((inclFibre (F := M₀) T g).obj η) u α = pt T g η u α) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro M₀ M pt
  let pt' : ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩),
      (m ≅ ((π).app ⟨op T⟩).toFunctor.obj u) → (T ⟶ crv(at(M,T,m))) := by
    intro T m u α
    cases m
    rename_i x hB
    cases x
    rename_i B η
    cases hB
    exact pt B.left B.hom η u α
  exact ⟨pt', fun _ _ _ _ _ => rfl⟩

/-- Fibre compatibility and unique lifting extend from strict slice maps to all vertical arrows. -/
theorem presentationPoints_vertical {U : SchPseudofunctor.{0}}
    (π : U ⟶ (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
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
        (∀ T g (η₁ η₂ : M₀.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
          (u₁ u₂ : U.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
          (α₁ : (inclFibre (F := M₀) T g).obj η₁ ≅ (π.app ⟨op T⟩).toFunctor.obj u₁)
          (α₂ : (inclFibre (F := M₀) T g).obj η₂ ≅ (π.app ⟨op T⟩).toFunctor.obj u₂),
          (inclFibre (F := M₀) T g).map θ ≫ α₂.hom = α₁.hom ≫ (π.app ⟨op T⟩).toFunctor.map ψ →
          pt T g η₁ u₁ α₁ ≫ θ.hom.iso.hom.hom.curve.hom = pt T g η₂ u₂ α₂) →
        (∀ T g (η₁ η₂ : M₀.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂)
          (u₁ u₂ : U.obj ⟨op T⟩)
          (α₁ : (inclFibre (F := M₀) T g).obj η₁ ≅ (π.app ⟨op T⟩).toFunctor.obj u₁)
          (α₂ : (inclFibre (F := M₀) T g).obj η₂ ≅ (π.app ⟨op T⟩).toFunctor.obj u₂),
          pt T g η₁ u₁ α₁ ≫ θ.hom.iso.hom.hom.curve.hom = pt T g η₂ u₂ α₂ →
          ∃! ψ : u₁ ⟶ u₂,
            (inclFibre (F := M₀) T g).map θ ≫ α₂.hom = α₁.hom ≫ (π.app ⟨op T⟩).toFunctor.map ψ) →
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : m₁ ≅ (π.app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ (π.app ⟨op T⟩).toFunctor.obj u₂),
      θ ≫ α₂.hom = α₁.hom ≫ (π.app ⟨op T⟩).toFunctor.map ψ →
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
        (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂) ∧
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩)
      (α₁ : m₁ ≅ (π.app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ (π.app ⟨op T⟩).toFunctor.obj u₂),
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
          (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂ →
      ∃! ψ : u₁ ⟶ u₂, θ ≫ α₂.hom = α₁.hom ≫ (π.app ⟨op T⟩).toFunctor.map ψ) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro M₀ M C pt pt' pt'_incl hS2 hS5
  have decomp := presentationPoints_decomp (Y := Y) (n := n) (β := β)
  have Qc := qrrFlowGRRVerticalCurve (Y := Y) (n := n) (β := β)
  constructor
  · intro T m₁ m₂ θ u₁ u₂ ψ α₁ α₂ hsq
    obtain ⟨g₁, η₁, rfl⟩ := decomp T m₁
    obtain ⟨g₂, η₂, rfl⟩ := decomp T m₂
    have hg : g₁ = g₂ := Stack.SliceExtension.g_eq_of_hom θ
    subst hg
    let θs : η₁ ⟶ η₂ :=
      (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
        (inclFibre (F := M₀) T g₁)).preimage θ
    have hθs : (inclFibre (F := M₀) T g₁).map θs = θ :=
      CategoryTheory.Functor.map_preimage (inclFibre (F := M₀) T g₁) θ
    rw [← hθs] at hsq ⊢
    rw [Qc, pt'_incl, pt'_incl]
    exact hS2 T g₁ η₁ η₂ θs u₁ u₂ ψ α₁ α₂ hsq
  · intro T m₁ m₂ θ u₁ u₂ α₁ α₂ hpt
    obtain ⟨g₁, η₁, rfl⟩ := decomp T m₁
    obtain ⟨g₂, η₂, rfl⟩ := decomp T m₂
    have hg : g₁ = g₂ := Stack.SliceExtension.g_eq_of_hom θ
    subst hg
    let θs : η₁ ⟶ η₂ :=
      (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
        (inclFibre (F := M₀) T g₁)).preimage θ
    have hθs : (inclFibre (F := M₀) T g₁).map θs = θ :=
      CategoryTheory.Functor.map_preimage (inclFibre (F := M₀) T g₁) θ
    rw [← hθs, Qc, pt'_incl, pt'_incl] at hpt
    obtain ⟨ψ, hψ, huniq⟩ := hS5 T g₁ η₁ η₂ θs u₁ u₂ α₁ α₂ hpt
    refine ⟨ψ, ?_, fun ψ' hψ' => huniq ψ' ?_⟩
    · rwa [hθs] at hψ
    · rwa [← hθs] at hψ'

/-- Pullback compatibility for strict points implies compatibility with cartesian lifts. -/
theorem presentationPoints_pull {U : SchPseudofunctor.{0}}
    (π : U ⟶ (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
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
        (let π0 : U ⟶ sliceExtension M₀ := π
         ∀ {V T : Scheme.{0}} (f : V ⟶ T) (g : T ⟶ Spec (.of ℂ))
          (η : M₀.obj ⟨op (Over.mk g)⟩) (u : U.obj ⟨op T⟩)
          (α : (inclFibre (F := M₀) T g).obj η ≅ (π0.app ⟨op T⟩).toFunctor.obj u),
          let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
          let η' : M₀.obj ⟨op (Over.mk (f ≫ g))⟩ := (M₀.map fOver.op.toLoc).toFunctor.obj η
          let u' : U.obj ⟨op V⟩ :=
            (U.map f.op.toLoc).toFunctor.obj u
          let α' : (inclFibre (F := M₀) V (f ≫ g)).obj η' ≅ (π0.app ⟨op V⟩).toFunctor.obj u' :=
            eqToIso (inclFibre_pull_eq M₀ f g η) ≪≫
              ((sliceExtension M₀).map f.op.toLoc).toFunctor.mapIso α ≪≫
              (Cat.Hom.toNatIso (π0.naturality f.op.toLoc)).symm.app u
          pt V (f ≫ g) η' u' α' ≫ pullback.fst η.obj.of.obj.curve.toBase f = f ≫ pt T g η u α) →
    (∀ {T T' : Scheme.{0}} (φ : T ⟶ T') (m' : M.obj ⟨op T'⟩)
      (u' : U.obj ⟨op T'⟩) (α : m' ≅ (π.app ⟨op T'⟩).toFunctor.obj u'),
      pt' T (((M.map φ.op.toLoc).toFunctor).obj m')
          (((U.map φ.op.toLoc).toFunctor).obj u')
          (((M.map φ.op.toLoc).toFunctor).mapIso α ≪≫
            (Cat.Hom.toNatIso (π.naturality φ.op.toLoc)).symm.app u') ≫
        markedMapCurveMap (C.map (Pseudofunctor.CoGrothendieck.cartesianLift m' φ)) =
        φ ≫ pt' T' m' u' α) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro M₀ M C pt pt' pt'_incl hS3
  have decomp := presentationPoints_decomp (Y := Y) (n := n) (β := β)
  intro T T' φ m' u' α
  obtain ⟨g, η, rfl⟩ := decomp T' m'
  have hcm := presentationPoints_curveMap_inclCartesianLift (Y := Y) (n := n) (β := β) φ g η
  rw [pt'_incl, hcm]
  have hh := hS3 φ g η u' α
  dsimp only at hh
  rw [← pt'_incl] at hh
  have h0 : eqToIso (inclFibre_pull_eq M₀ φ g η) = Iso.refl _ := rfl
  rw [h0, Iso.refl_trans] at hh
  exact hh

/-- The section, existence and marking laws extend from points over the strict slice to all fibres. -/
theorem presentationPoints_fibreLaws {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let U := p.U.toSchPseudofunctor
    let π : U ⟶ M := p.π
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
        (∀ T g (η : M₀.obj ⟨op (Over.mk g)⟩) (b : Fin n)
          (α : (inclFibre (F := M₀) T g).obj η ≅
            (π.app ⟨op T⟩).toFunctor.obj
              (((p.σ b).app ⟨op T⟩).toFunctor.obj ((inclFibre (F := M₀) T g).obj η))),
          pt T g η (((p.σ b).app ⟨op T⟩).toFunctor.obj ((inclFibre (F := M₀) T g).obj η)) α =
            η.obj.of.obj.curve.marking b) →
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
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (b : Fin n)
        (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj (((p.σ b).app ⟨op T⟩).toFunctor.obj m)),
        ∃ h : T = (C.obj at(M,T,m)).base.left,
          pt' T m (((p.σ b).app ⟨op T⟩).toFunctor.obj m) θ =
            eqToHom h ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.marking b) := by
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
  · intro T m b θ
    obtain ⟨g, η, rfl⟩ := decomp T m
    refine ⟨rfl, ?_⟩
    rw [pt'_incl, hS4 T g η b θ, eqToHom_refl, Category.id_comp]
    rfl

/-- A fibre point function with the section, transport and lifting laws presents the universal curve with its markings. -/
theorem presentationPoints_assemble {U : SchPseudofunctor.{0}}
    (π : U ⟶ (stableMapDMRealization Y n β).X.toSchPseudofunctor)
    (σ : Fin n → ((stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶ U)) :
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let C := stableMapFamily Y n β
    let tot := Pseudofunctor.CoGrothendieck.map π
    ∀ (pt' : ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩),
      (m ≅ ((π).app ⟨op T⟩).toFunctor.obj u) → (T ⟶ crv(at(M,T,m)))),
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩)
      (α : m ≅ ((π).app ⟨op T⟩).toFunctor.obj u),
      ∃ h, pt' T m u α ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) →
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : m₁ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₂),
      θ ≫ α₂.hom = α₁.hom ≫ ((π).app ⟨op T⟩).toFunctor.map ψ →
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
        (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂) →
    (∀ {T T' : Scheme.{0}} (φ : T ⟶ T') (m' : M.obj ⟨op T'⟩)
      (u' : U.obj ⟨op T'⟩) (α : m' ≅ ((π).app ⟨op T'⟩).toFunctor.obj u'),
      pt' T (((M.map φ.op.toLoc).toFunctor).obj m')
          (((U.map φ.op.toLoc).toFunctor).obj u')
          (((M.map φ.op.toLoc).toFunctor).mapIso α ≪≫
            (Cat.Hom.toNatIso ((π).naturality φ.op.toLoc)).symm.app u') ≫
        markedMapCurveMap (C.map (Pseudofunctor.CoGrothendieck.cartesianLift m' φ)) =
        φ ≫ pt' T' m' u' α) →
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩)
      (α₁ : m₁ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₂),
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
          (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂ →
      ∃! ψ : u₁ ⟶ u₂, θ ≫ α₂.hom = α₁.hom ≫ ((π).app ⟨op T⟩).toFunctor.map ψ) →
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (s : T ⟶ crv(at(M,T,m))),
        (∃ h, s ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) →
        ∃ (u : U.obj ⟨op T⟩) (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj u), pt' T m u θ = s) →
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (b : Fin n)
        (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj (((σ b).app ⟨op T⟩).toFunctor.obj m)),
        ∃ h : T = (C.obj at(M,T,m)).base.left,
          pt' T m (((σ b).app ⟨op T⟩).toFunctor.obj m) θ =
            eqToHom h ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.marking b) →
    ∃ a : ∀ w : Pseudofunctor.CoGrothendieck U, w.base ⟶ crv(tot.obj w),
      (∀ w, ∃ h, a w ≫ (C.obj (tot.obj w)).fiber.of.obj.curve.toBase = eqToHom h) ∧
      (∀ {w w'} (f : w ⟶ w'), a w ≫ markedMapCurveMap (C.map (tot.map f)) = f.base ≫ a w') ∧
      (∀ (T : Scheme.{0}) (u u' : U.obj ⟨op T⟩)
        (θ : (π.app ⟨op T⟩).toFunctor.obj u ⟶ (π.app ⟨op T⟩).toFunctor.obj u'),
        a at(U,T,u) ≫ markedMapCurveMap
          (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = a at(U,T,u') →
        ∃! e : u ⟶ u', (π.app ⟨op T⟩).toFunctor.map e = θ) ∧
      (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (s : T ⟶ crv(at(M,T,m))),
        (∃ h, s ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) →
        ∃ (u : U.obj ⟨op T⟩) (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj u),
          s ≫ markedMapCurveMap
            (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ.hom)) = a at(U,T,u)) ∧
      (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (b : Fin n)
        (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj (((σ b).app ⟨op T⟩).toFunctor.obj m)),
        ∃ h : T = (C.obj at(M,T,m)).base.left,
          (eqToHom h ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.marking b) ≫ markedMapCurveMap
            (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ.hom)) =
              a at(U,T,((σ b).app ⟨op T⟩).toFunctor.obj m)) ∧
      ∀ w, a w = pt' w.base (tot.obj w).fiber w.fiber (Iso.refl _) := by
  intro M C tot pt' Q1 Qv Qpull Quniq Qexists Qmark
  refine Exists.intro (fun w => pt' w.base (tot.obj w).fiber
    w.fiber (Iso.refl _)) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro w
    exact Q1 w.base (tot.obj w).fiber w.fiber _
  · exact presentationPoints_transport (Y := Y) (n := n) (β := β) π pt' Qv Qpull
  · intro T u u' θ hθ
    obtain ⟨e, he, hu⟩ := Quniq T (((π).app ⟨op T⟩).toFunctor.obj u)
      (((π).app ⟨op T⟩).toFunctor.obj u') θ u u' (Iso.refl _) (Iso.refl _) hθ
    refine ⟨e, ?_, fun e' he' => hu e' ?_⟩
    · simpa using he.symm
    · simp
      exact he'.symm
  · intro T m s hs
    obtain ⟨u, α, hα⟩ := Qexists T m s hs
    refine ⟨u, α, ?_⟩
    have hh := Qv T m _ α.hom u u (𝟙 u) α (Iso.refl _) (by simp)
    rw [hα] at hh
    exact hh
  · intro T m b θ
    obtain ⟨h, hh⟩ := Qmark T m b θ
    refine ⟨h, ?_⟩
    have hQv := Qv T m _ θ.hom _ _ (𝟙 (((σ b).app ⟨op T⟩).toFunctor.obj m)) θ (Iso.refl _) (by simp)
    rw [hh] at hQv
    exact hQv

/-- The point function carries the point at an object to the point at its projection. -/
theorem presentationPoints_move {U : SchPseudofunctor.{0}}
    (π : U ⟶ (stableMapDMRealization Y n β).X.toSchPseudofunctor) :
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let C := stableMapFamily Y n β
    ∀ (pt' : ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩),
      (m ≅ ((π).app ⟨op T⟩).toFunctor.obj u) → (T ⟶ crv(at(M,T,m)))),
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : m₁ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₂),
      θ ≫ α₂.hom = α₁.hom ≫ ((π).app ⟨op T⟩).toFunctor.map ψ →
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
        (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂) →
    ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩) (α : m ≅ (π.app ⟨op T⟩).toFunctor.obj u),
      pt' T m u α ≫ markedMapCurveMap (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map α.hom)) =
        pt' T ((π.app ⟨op T⟩).toFunctor.obj u) u (Iso.refl _) := by
  intro M C pt' Qv T m u α
  have h : α.hom ≫ (Iso.refl ((π.app ⟨op T⟩).toFunctor.obj u)).hom = α.hom ≫ (π.app ⟨op T⟩).toFunctor.map (𝟙 u) :=
    congrArg (α.hom ≫ ·) ((π.app ⟨op T⟩).toFunctor.map_id u).symm
  have hh := Qv T m _ α.hom u u (𝟙 u) α (Iso.refl _) h
  exact hh

/-- A projection to the slice extension that agrees with the projection of a presentation is equal to it. -/
theorem presentationPoints_projection_eq {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ π0 : p.U.toSchPseudofunctor ⟶ sliceExtension (degreeStableMapProperty Y n β).fullsubcategory,
      HEq π0 p.π → π0 = p.π :=
  fun _ h => eq_of_heq h

/-- The presenting stack of the universal curve has a point function that satisfies the laws of sections of the curves,
and whose value at the image of an object of the tautological curve is the section of this object. -/
theorem exists_presentationPoints_function {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    letI := degreeStableMapProperty_isClosed Y n β
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let U := p.U.toSchPseudofunctor
    let π : U ⟶ M := p.π
    let C := stableMapFamily Y n β
    ∃ pt' : ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩),
      (m ≅ ((π).app ⟨op T⟩).toFunctor.obj u) → (T ⟶ crv(at(M,T,m))),
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩)
      (α : m ≅ ((π).app ⟨op T⟩).toFunctor.obj u),
      ∃ h, pt' T m u α ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) ∧
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : m₁ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₂),
      θ ≫ α₂.hom = α₁.hom ≫ ((π).app ⟨op T⟩).toFunctor.map ψ →
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
        (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂) ∧
    (∀ {T T' : Scheme.{0}} (φ : T ⟶ T') (m' : M.obj ⟨op T'⟩)
      (u' : U.obj ⟨op T'⟩) (α : m' ≅ ((π).app ⟨op T'⟩).toFunctor.obj u'),
      pt' T (((M.map φ.op.toLoc).toFunctor).obj m')
          (((U.map φ.op.toLoc).toFunctor).obj u')
          (((M.map φ.op.toLoc).toFunctor).mapIso α ≪≫
            (Cat.Hom.toNatIso ((π).naturality φ.op.toLoc)).symm.app u') ≫
        markedMapCurveMap (C.map (Pseudofunctor.CoGrothendieck.cartesianLift m' φ)) =
        φ ≫ pt' T' m' u' α) ∧
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩)
      (α₁ : m₁ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ ((π).app ⟨op T⟩).toFunctor.obj u₂),
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
          (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂ →
      ∃! ψ : u₁ ⟶ u₂, θ ≫ α₂.hom = α₁.hom ≫ ((π).app ⟨op T⟩).toFunctor.map ψ) ∧
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (s : T ⟶ crv(at(M,T,m))),
        (∃ h, s ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) →
        ∃ (u : U.obj ⟨op T⟩) (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj u), pt' T m u θ = s) ∧
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (b : Fin n)
        (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj (((p.σ b).app ⟨op T⟩).toFunctor.obj m)),
        ∃ h : T = (C.obj at(M,T,m)).base.left,
          pt' T m (((p.σ b).app ⟨op T⟩).toFunctor.obj m) θ =
            eqToHom h ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.marking b) ∧
      ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
        (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) (u : U.obj ⟨op T⟩)
        (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
        (_ : (p.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅
          ULiftHom.objUp.{1,1} u)
        (φ : @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
          (ULiftHom.objDown.{1,1} x.fst) η)
        (r : T ⟶ η.obj.of.obj.curve.total)
        (_ : r = yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫ φ.hom.hom.iso.hom.hom.curve.hom),
        let m : M.obj ⟨op T⟩ := (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).obj η
        ∃ α : m ≅ (π.app ⟨op T⟩).toFunctor.obj u, pt' T m u α = r := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let U := p.U.toSchPseudofunctor
  obtain ⟨π0, hπheq, pt, hS1, hS2, hS3, hS4, hS5, hS6, hS7⟩ :=
    exists_markedCotangent_point p
  have hπ := presentationPoints_projection_eq p π0 hπheq
  subst π0
  obtain ⟨pt', pt'_incl⟩ := presentationPoints_extend (Y := Y) (n := n) (β := β) p.π pt
  -- Keep the slice projection in the pullback law until after the strict objects are identified.
  have Qpull := @presentationPoints_pull Y n β U p.π pt pt' pt'_incl @hS3
  obtain ⟨Qv, Quniq⟩ := presentationPoints_vertical (Y := Y) (n := n) (β := β)
    p.π pt pt' pt'_incl hS2 hS5
  obtain ⟨Q1, Qexists, Qmark⟩ := presentationPoints_fibreLaws p pt pt' pt'_incl hS1 hS4 hS6
  refine Exists.intro pt' (And.intro Q1 (And.intro Qv (And.intro Qpull (And.intro Quniq (And.intro Qexists
    (And.intro Qmark ?_))))))
  intro T g η u x eu φ r hr
  obtain ⟨α, hα⟩ := hS7 T g η u x eu φ
  exact Exists.intro α ((pt'_incl T g _ _ α).trans (hα.trans hr.symm))

/-- The stack presenting the universal curve of a stable-map stack is the stack of points of the
curves: an object over a stable map is a point of its curve, naturally for all arrows, and arrows
over an arrow of stable maps are the ones that match the points. -/
theorem presentation_points {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let U := p.U.toSchPseudofunctor
    let π : U ⟶ M := p.π
    let C := stableMapFamily Y n β
    letI := degreeStableMapProperty_isClosed Y n β
    let tot := Pseudofunctor.CoGrothendieck.map π
    ∃ a : ∀ w : Pseudofunctor.CoGrothendieck U, w.base ⟶ crv(tot.obj w),
      (∀ w, ∃ h, a w ≫ (C.obj (tot.obj w)).fiber.of.obj.curve.toBase = eqToHom h) ∧
      (∀ {w w'} (f : w ⟶ w'), a w ≫ markedMapCurveMap (C.map (tot.map f)) = f.base ≫ a w') ∧
      (∀ (T : Scheme.{0}) (u u' : U.obj ⟨op T⟩)
        (θ : (π.app ⟨op T⟩).toFunctor.obj u ⟶ (π.app ⟨op T⟩).toFunctor.obj u'),
        a at(U,T,u) ≫ markedMapCurveMap
          (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = a at(U,T,u') →
        ∃! e : u ⟶ u', (π.app ⟨op T⟩).toFunctor.map e = θ) ∧
      (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (s : T ⟶ crv(at(M,T,m))),
        (∃ h, s ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) →
        ∃ (u : U.obj ⟨op T⟩) (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj u),
          s ≫ markedMapCurveMap
            (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ.hom)) = a at(U,T,u)) ∧
      (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (b : Fin n)
        (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj (((p.σ b).app ⟨op T⟩).toFunctor.obj m)),
        ∃ h : T = (C.obj at(M,T,m)).base.left,
          (eqToHom h ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.marking b) ≫ markedMapCurveMap
            (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ.hom)) =
              a at(U,T,((p.σ b).app ⟨op T⟩).toFunctor.obj m)) ∧
      ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
        (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) (u : U.obj ⟨op T⟩)
        (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
        (_ : (p.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅
          ULiftHom.objUp.{1,1} u)
        (φ : @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
          (ULiftHom.objDown.{1,1} x.fst) η)
        (r : T ⟶ η.obj.of.obj.curve.total)
        (_ : r = yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫ φ.hom.hom.iso.hom.hom.curve.hom),
        let m : M.obj ⟨op T⟩ := (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).obj η
        ∃ α : m ≅ (π.app ⟨op T⟩).toFunctor.obj u,
          (show T ⟶ crv(at(M,T,m)) from r) ≫
            markedMapCurveMap (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map α.hom)) = a at(U,T,u) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let U := p.U.toSchPseudofunctor
  obtain ⟨pt', Q1, Qv, Qpull, Quniq, Qexists, Qmark, Qpoint⟩ := exists_presentationPoints_function p
  obtain ⟨a, q₁, q₂, q₃, q₄, q₅, q₆⟩ := presentationPoints_assemble (Y := Y) (n := n) (β := β) p.π p.σ pt'
    Q1 Qv Qpull Quniq Qexists Qmark
  refine Exists.intro a (And.intro q₁ (And.intro q₂ (And.intro q₃ (And.intro q₄ (And.intro q₅ ?_)))))
  intro T g η u x eu φ r hr
  obtain ⟨α, g₁⟩ := Qpoint T g η u x eu φ r hr
  have g₂ := presentationPoints_move (Y := Y) (n := n) (β := β) p.π pt' Qv T _ u α
  have g₃ := (congrArg (· ≫ markedMapCurveMap ((stableMapFamily Y n β).map
    ((Pseudofunctor.CoGrothendieck.ι _ T).map α.hom))) g₁.symm).trans g₂
  exact Exists.intro α (g₃.trans (q₆ at(U,T,u)).symm)

end HodgeAtoms
