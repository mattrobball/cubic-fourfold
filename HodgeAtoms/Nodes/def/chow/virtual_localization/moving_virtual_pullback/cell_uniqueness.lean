module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Monoidal.Grp
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.trivial_action_eval_iso
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
public import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The group points of the rank-one split torus over a field commute. -/
theorem splitTorusGroupScheme_mul_comm {k : Type u} [Field k]
    (U : Over (Spec (CommRingCat.of k)))
    (g h : (yonedaGrp.obj
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))).obj (op U)) :
    g * h = h * g := by
  let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
  let T := HodgeAtoms.splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin 1))
  let e := HodgeAtoms.splitTorusOverSpecIso k (ULift.{u} (Fin 1))
  let X : GrpCat.{u} := (yonedaGrp.obj G).obj (op U)
  let Y : GrpCat.{u} := (yonedaGrp.obj T).obj (op U)
  let iso : X ≅ Y := (Functor.mapIso yonedaGrp e.symm).app (op U)
  let φ := fun x => iso.hom.hom x
  have hφmul : ∀ a b, φ (a * b) = φ a * φ b := fun a b => iso.hom.hom.map_mul a b
  have hcomm := HodgeAtoms.Stack.splitTorusOver_mul_comm (Spec (CommRingCat.of k))
    (ULift.{u} (Fin 1)) U (φ g) (φ h)
  have hleft : ∀ a : X, iso.inv.hom (iso.hom.hom a) = a := by
    intro a
    exact congrArg (fun k : X ⟶ X => k.hom a) iso.hom_inv_id
  have hinj : Function.Injective φ := by
    intro a b hab
    calc a = iso.inv.hom (iso.hom.hom a) := (hleft a).symm
      _ = iso.inv.hom (iso.hom.hom b) := by
        rw [show iso.hom.hom a = iso.hom.hom b from hab]
      _ = b := hleft b
  apply hinj
  rw [hφmul, hφmul]
  exact hcomm

/-- Two morphisms of coherent equivariant maps agree if their components at a pointed torsor
section agree in the total category of the action. -/
theorem coherentEquivariantMaps_hom_ext_of_component
    {S : Scheme.{u}} (G : Grp (Over S))
    (F : FppfSliceStack S)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U)
    (V₁ V₂ : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F.val)
      (letI := q.act; (⟨q.E⟩ : Mod (Over S) G.X)))
    (φ ψ : V₁ ⟶ V₂)
    (h : φ.val.app
        ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩ =
      ψ.val.app
        ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩) :
    φ = ψ := by
  letI := q.act
  letI := q.isTorsor
  let A := trivialCoherentAction (yonedaGrp.obj G) F.val
  let Q : Mod (Over S) G.X := ⟨q.E⟩
  let o : SchemeActionLabels G Q :=
    ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩
  let φ' := Functor.Fiber.fiberInclusion.map φ
  let ψ' := Functor.Fiber.fiberInclusion.map ψ
  have h' : φ'.app o = ψ'.app o := h
  let π := Pseudofunctor.Grothendieck.forget A.action
  let K := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj π
  let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})
  have hφ : K.IsHomLift (𝟙 b) φ' := φ.property
  have hψ : K.IsHomLift (𝟙 b) ψ' := ψ.property
  have hp := (IsHomLift.fac' K (𝟙 b) φ').trans (IsHomLift.fac' K (𝟙 b) ψ').symm
  have hb : ∀ p : SchemeActionLabels G Q, (φ'.app p).base = (ψ'.app p).base := fun p =>
    congrArg (fun t => NatTrans.app t p) hp
  apply Functor.Fiber.hom_ext
  refine NatTrans.ext (funext fun p => ?_)
  have hθ : Nonempty (o ⟶ p) :=
    ⟨(torsorSectionIsInitialLabelledPoint G Q q.π s hs).to p⟩
  obtain ⟨θ⟩ := hθ
  have hn : V₁.val.map θ ≫ φ'.app p = V₁.val.map θ ≫ ψ'.app p :=
    (φ'.naturality θ).trans ((congrArg (· ≫ V₂.val.map θ) h').trans (ψ'.naturality θ).symm)
  have hgroup : IsGroupoid (A.action.obj ⟨(V₁.val.obj p).base⟩) :=
    HodgeAtoms.action_fiber_isGroupoid A F.property.1 (V₁.val.obj p).base
  exact HodgeAtoms.groth_cancel (V₁.val.map θ) _ _ (hb p) hn

end HodgeAtoms.Stack
