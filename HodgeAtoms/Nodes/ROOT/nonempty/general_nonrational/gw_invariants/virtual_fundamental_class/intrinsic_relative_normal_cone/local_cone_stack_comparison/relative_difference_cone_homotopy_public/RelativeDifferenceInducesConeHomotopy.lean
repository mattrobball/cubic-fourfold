module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_pushforward_compositor
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Preadditive.FreydCategory.Homotopy
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.homotopy_isomorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.RelativeConeDualChainHomotopy
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.sliceQuotientObjects

public noncomputable section

open CategoryTheory Pseudofunctor Opposite AlgebraicGeometry MonoidalCategory
open scoped Pseudofunctor.StrongTrans AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "Forms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O




set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The slice quotient homotopy property for a difference of relative differentials,
including compatibility with zero-form torsor points and scalar pushforwards. -/
@[blueprint "relative_difference_cone_homotopy"]
def RelativeDifferenceInducesConeHomotopy
    {X : Scheme.{u}} {I I' V V' : X.Modules}
    (d' : I' ⟶ V') (d : I ⟶ V)
    (dq₀ dq₁ : V ⟶ V') (di₀ di₁ : I ⟶ I') (Δ : V ⟶ I')
    (_hdq : Δ ≫ d' = dq₁ - dq₀) (_hdi : d ≫ Δ = di₁ - di₀) : Prop :=
  let J := Scheme.fppfTopology.over X
  let O := 𝟙_ (Scheme.Modules X)
  ∀ (A' B' A B : Sheaf J AddCommGrpCat.{u})
    (eA' : A'.obj ⋙ forget AddCommGrpCat ≅ Forms V' O)
    (eB' : B'.obj ⋙ forget AddCommGrpCat ≅ Forms I' O)
    (eA : A.obj ⋙ forget AddCommGrpCat ≅ Forms V O)
    (eB : B.obj ⋙ forget AddCommGrpCat ≅ Forms I O),
    LinearFormsModelAdditive eA' → LinearFormsModelAdditive eB' →
    LinearFormsModelAdditive eA → LinearFormsModelAdditive eB →
  ∀ (δ' : A' ⟶ B') (δ : A ⟶ B) (u₀ u₁ : A' ⟶ A) (b₀ b₁ : B' ⟶ B)
    (comm₀ : δ' ≫ b₀ = u₀ ≫ δ) (comm₁ : δ' ≫ b₁ = u₁ ≫ δ),
    (IsDualLinearFormsMap d' eA' eB' δ' ∧ IsDualLinearFormsMap d eA eB δ ∧
      IsDualLinearFormsMap dq₀ eA' eA u₀ ∧ IsDualLinearFormsMap dq₁ eA' eA u₁ ∧
      IsDualLinearFormsMap di₀ eB' eB b₀ ∧ IsDualLinearFormsMap di₁ eB' eB b₁) →
  ∃ homotopy : RelativeConeDualChainHomotopy
      (Arrow.homMk (f := Arrow.mk δ') (g := Arrow.mk δ) u₀ b₀ comm₀.symm)
      (Arrow.homMk (f := Arrow.mk δ') (g := Arrow.mk δ) u₁ b₁ comm₁.symm),
    let k := homotopy.hom
    let hk₀ : δ' ≫ k = u₁ - u₀ := homotopy.comm.symm
    let hk₁ : k ≫ δ = b₁ - b₀ := homotopy.right_comm
    (∀ (T : Over X) (x : B'.obj.obj (op T)),
      eA.hom.app (op T) (k.hom.app (op T) x) =
        (PB T).map Δ ≫ eB'.hom.app (op T) x) ∧
    (∀ (T : Over X) (s : Γ(T.left, ⊤)) (x : B'.obj.obj (op T)),
      let scale := Scheme.Modules.globalSectionsSmul ((PB T).obj O) s
      let kT (y : B'.obj.obj (op T)) : (PB T).obj V ⟶ (PB T).obj O :=
        eA.hom.app (op T) (k.hom.app (op T) y)
      kT 0 = 0 ∧
        kT (eB'.inv.app (op T) (eB'.hom.app (op T) x ≫ scale)) = kT x ≫ scale) ∧
    ∀ (sheafify : ∀ T : Over X, HasWeakSheafify (J.over T) (Type u))
      (locallyBijective : ∀ T : Over X, (J.over T).WEqualsLocallyBijective (Type u)),
    letI := sheafify
    letI := locallyBijective
    (∀ (T : Over X),
      let Jₜ := J.over T
      let res := J.overPullback AddCommGrpCat T
      let Θ := QuotientObject.homotopyIso (J := Jₜ) (d := res.map δ') (d' := res.map δ)
        (φ₀ := res.map u₀) (ψ₀ := res.map u₁) (φ₁ := res.map b₀) (ψ₁ := res.map b₁)
        (comm := by simpa only [Functor.map_comp] using congrArg res.map comm₀)
        (comm' := by simpa only [Functor.map_comp] using congrArg res.map comm₁)
        (res.map k) (by rw [← Functor.map_comp, hk₀]; rfl)
        (by rw [← Functor.map_comp, hk₁]; rfl)
      let W := Over.mk (𝟙 T)
      ∀ (x : sliceQuotientObjects J A' B' δ' T)
        (p : x.torsor.sheaf.obj.obj (op W)), x.toB W p = 0 →
        (Θ.hom.app x).toIso.hom.hom.hom.app (op W)
            ((x.torsor.toMap ((abelianSheafToGrpSheaf Jₜ).map (res.map u₀))).hom.app (op W) p) =
          (x.torsor.toMap ((abelianSheafToGrpSheaf Jₜ).map (res.map u₁))).hom.app (op W) p) ∧
    (∀ (T : Over X) (r : Γ(T.left, ⊤)),
      let Jₜ := J.over T
      let res := J.overPullback AddCommGrpCat T
      let Θ := QuotientObject.homotopyIso (J := Jₜ) (d := res.map δ') (d' := res.map δ)
        (φ₀ := res.map u₀) (ψ₀ := res.map u₁) (φ₁ := res.map b₀) (ψ₁ := res.map b₁)
        (comm := by simpa only [Functor.map_comp] using congrArg res.map comm₀)
        (comm' := by simpa only [Functor.map_comp] using congrArg res.map comm₁)
        (res.map k) (by rw [← Functor.map_comp, hk₀]; rfl)
        (by rw [← Functor.map_comp, hk₁]; rfl)
      let Scales := fun (M : X.Modules) (L : Sheaf J AddCommGrpCat.{u})
          (e : L.obj ⋙ forget AddCommGrpCat ≅ Forms M O)
          (a : res.obj L ⟶ res.obj L) =>
        ∀ (W : Over T) (x : (res.obj L).obj.obj (op W)),
          let z : (PB W.left).obj M ⟶ (PB W.left).obj O := e.hom.app (op W.left) x
          e.hom.app (op W.left) (a.hom.app (op W) x) =
            z ≫ Scheme.Modules.globalSectionsSmul ((PB W.left).obj O) (W.hom.left.appTop r)
      ∃ (a' : res.obj A' ⟶ res.obj A') (b' : res.obj B' ⟶ res.obj B')
        (a : res.obj A ⟶ res.obj A) (b : res.obj B ⟶ res.obj B)
        (cs' : res.map δ' ≫ b' = a' ≫ res.map δ')
        (cs : res.map δ ≫ b = a ≫ res.map δ),
        Scales V' A' eA' a' ∧ Scales I' B' eB' b' ∧
        Scales V A eA a ∧ Scales I B eB b ∧
        ∃ (au₀ : a' ≫ res.map u₀ = res.map u₀ ≫ a)
          (bb₀ : b' ≫ res.map b₀ = res.map b₀ ≫ b)
          (au₁ : a' ≫ res.map u₁ = res.map u₁ ≫ a)
          (bb₁ : b' ≫ res.map b₁ = res.map b₁ ≫ b),
          let scale' := QuotientObject.pushforward (J := Jₜ) a' b' cs'
          let scale := QuotientObject.pushforward (J := Jₜ) a b cs
          let commute := fun (u : A' ⟶ A) (v : B' ⟶ B) (cu : δ' ≫ v = u ≫ δ)
              (eu : a' ≫ res.map u = res.map u ≫ a)
              (ev : b' ≫ res.map v = res.map v ≫ b) =>
            let w := (res.map_commSq (CommSq.mk cu)).w
            let c₁ := QuotientObject.canonicalPushforwardCompositor (J := Jₜ)
              a' b' cs' (res.map u) (res.map v) w
            let c₂ := QuotientObject.canonicalPushforwardCompositor (J := Jₜ)
              (res.map u) (res.map v) w a b cs
            c₁.symm ≪≫ eqToIso (by congr) ≪≫ c₂
          Functor.isoWhiskerLeft scale' Θ ≪≫ commute u₁ b₁ comm₁ au₁ bb₁ =
            commute u₀ b₀ comm₀ au₀ bb₀ ≪≫ Functor.isoWhiskerRight Θ scale)

end HodgeAtoms.Stack
