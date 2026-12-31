module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.joint_monoidal_assignment.base_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_cone_homotopy_public.IsDualLinearFormsMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.cone_setup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_slice_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.trivialQuotIsoOfSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_scaling

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)

/-- Comparison data between two smooth ambient cone quotient setups over `X`. -/
structure ConeQuotientComparison {X : Scheme.{0}} (S' S : ConeQuotientSetup X) where
  Vq : X.Modules
  dq : S.V ⟶ S'.V
  rq : S'.V ⟶ Vq
  f : S.I ⟶ S'.I
  AK : Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{0}
  eK : AK.obj ⋙ forget AddCommGrpCat ≅ LinearForms Vq (UnitModule X)
  addK : LinearFormsModelAdditive eK
  K : Over X
  relativeTangent : yoneda.obj K ≅ LinearForms Vq (UnitModule X)
  κ : K ⟶ S'.E
  u : S'.E ⟶ S.E
  α : S'.H ⟶ S.H
  zeroE : Over.mk (𝟙 X) ⟶ S.E
  φ₀ : S'.A ⟶ S.A
  φ₁ : S'.B ⟶ S.B
  ν : AK ⟶ S'.A
  comm : S'.δ ≫ φ₁ = φ₀ ≫ S.δ
  zero : ν ≫ φ₀ = 0
  dual_φ₀ : IsDualLinearFormsMap dq S'.eA S.eA φ₀
  dual_ν : IsDualLinearFormsMap rq eK S'.eA ν
  dual_φ₁ : IsDualLinearFormsMap f S'.eB S.eB φ₁
  tangent_u : ∀ (T : Over X) (v : T ⟶ S'.E),
    S.tangent.hom.app (op T) (v ≫ u) = (PB T).map dq ≫ S'.tangent.hom.app (op T) v
  tangent_κ : ∀ (T : Over X) (k : T ⟶ K),
    S'.tangent.hom.app (op T) (k ≫ κ) = (PB T).map rq ≫ relativeTangent.hom.app (op T) k
  eval_α : ∀ (T : Over X) (c : T ⟶ S'.H),
    S.eval.app (op T) (c ≫ α) = (PB T).map f ≫ S'.eval.app (op T) c
  act_α : ∀ (T : Over X) (v : T ⟶ S'.E) (c : T ⟶ S'.H),
    Act S'.act v c ≫ α = Act S.act (v ≫ u) (c ≫ α)
  smooth_u : Smooth u.left
  surj_u : Surjective u.left
  zeroE_tangent :
    let tg : (PB (Over.mk (𝟙 X))).obj S.V ⟶ (PB (Over.mk (𝟙 X))).obj (UnitModule X) :=
      S.tangent.hom.app (op (Over.mk (𝟙 X))) zeroE
    tg = 0
  pb_κ : IsPullback κ ((Over.mkIdTerminal (X := X)).from K) u zeroE
  smooth_α : Smooth α.left
  surj_α : Surjective α.left
  pb_act_α : IsPullback
    (Act S'.act (Limits.prod.fst (X := K) (Y := S'.H) ≫ κ) Limits.prod.snd)
    Limits.prod.snd α α
  scale_α : ∀ (T : Over X) (r : Γ(T.left, ⊤)) (c : T ⟶ S'.H),
    Act S'.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
        (AffineSpace.homOfVector_over _ _)) c ≫ α =
      Act S.scale (Over.homMk (AffineSpace.homOfVector T.hom (fun _ : PUnit.{1} => r))
        (AffineSpace.homOfVector_over _ _)) (c ≫ α)

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

local instance instSheafifyCmp (T : Over X) :
    HasWeakSheafify ((Scheme.fppfTopology.over X).over T) (Type 0) :=
  (fppfOver_sheafify_and_locallyBijective X).1 T

local instance instLocallyBijectiveCmp (T : Over X) :
    ((Scheme.fppfTopology.over X).over T).WEqualsLocallyBijective (Type 0) :=
  (fppfOver_sheafify_and_locallyBijective X).2 T

local instance instSheafifyCmpAll :
    ∀ T : Over X, HasWeakSheafify ((Scheme.fppfTopology.over X).over T) (Type 0) :=
  fun T => (fppfOver_sheafify_and_locallyBijective X).1 T

local instance instLocallyBijectiveCmpAll :
    ∀ T : Over X, ((Scheme.fppfTopology.over X).over T).WEqualsLocallyBijective (Type 0) :=
  fun T => (fppfOver_sheafify_and_locallyBijective X).2 T

private lemma linearForms_map_zero_apply {X : Scheme.{0}} (M : X.Modules)
    {T T' : Over X} (u : T' ⟶ T) :
    let m (s : (PB T).obj M ⟶ (PB T).obj (UnitModule X)) :
        (PB T').obj M ⟶ (PB T').obj (UnitModule X) :=
      (LinearForms M (UnitModule X)).map u.op s
    m 0 = 0 := by
  intro m
  have h0 : m 0 = m 0 + m 0 := by
    have h := linearForms_map_add M u
      (0 : (PB T).obj M ⟶ (PB T).obj (UnitModule X))
      (0 : (PB T).obj M ⟶ (PB T).obj (UnitModule X))
    simpa only [add_zero] using h
  have h1 := congrArg (· + (-(m 0))) h0.symm
  simpa only [add_assoc, add_neg_cancel, add_zero] using h1

/-! ### Point-level compatibility lemmas -/

def kOfVec (T : Over X) (k : T ⟶ D.K) : D.AK.obj.obj (op T) :=
  D.eK.inv.app (op T) (D.relativeTangent.hom.app (op T) k)

def zeroK : Over.mk (𝟙 X) ⟶ D.K :=
  D.relativeTangent.inv.app (op (Over.mk (𝟙 X)))
    (0 : (PB (Over.mk (𝟙 X))).obj D.Vq ⟶ (PB (Over.mk (𝟙 X))).obj (UnitModule X))

lemma jB_α (T : Over X) (c : T ⟶ S'.H) :
    S.jB T (c ≫ D.α) = D.φ₁.hom.app (op T) (S'.jB T c) := by
  apply (S.eB.app (op T)).toEquiv.injective
  change S.eB.hom.app (op T) (S.jB T (c ≫ D.α)) =
    S.eB.hom.app (op T) (D.φ₁.hom.app (op T) (S'.jB T c))
  rw [S.eB_hom_app_jB, IsDualLinearFormsMap_apply D.dual_φ₁ T (S'.jB T c), S'.eB_hom_app_jB]
  exact D.eval_α T c

lemma aOfVec_u (T : Over X) (v : T ⟶ S'.E) :
    S.aOfVec T (v ≫ D.u) = D.φ₀.hom.app (op T) (S'.aOfVec T v) := by
  apply (S.eA.app (op T)).toEquiv.injective
  change S.eA.hom.app (op T) (S.aOfVec T (v ≫ D.u)) =
    S.eA.hom.app (op T) (D.φ₀.hom.app (op T) (S'.aOfVec T v))
  rw [S.eA_hom_app_aOfVec, IsDualLinearFormsMap_apply D.dual_φ₀ T (S'.aOfVec T v), S'.eA_hom_app_aOfVec]
  exact D.tangent_u T v

lemma aOfVec_κ (T : Over X) (k : T ⟶ D.K) :
    S'.aOfVec T (k ≫ D.κ) = D.ν.hom.app (op T) (D.kOfVec T k) := by
  apply (S'.eA.app (op T)).toEquiv.injective
  change S'.eA.hom.app (op T) (S'.aOfVec T (k ≫ D.κ)) =
    S'.eA.hom.app (op T) (D.ν.hom.app (op T) (D.kOfVec T k))
  rw [S'.eA_hom_app_aOfVec, IsDualLinearFormsMap_apply D.dual_ν T (D.kOfVec T k)]
  have hk : D.eK.hom.app (op T) (D.kOfVec T k) = D.relativeTangent.hom.app (op T) k := by
    change D.eK.hom.app (op T) (D.eK.inv.app (op T) (D.relativeTangent.hom.app (op T) k)) =
      D.relativeTangent.hom.app (op T) k
    exact Iso.inv_hom_id_app_apply D.eK (op T) _
  rw [hk]
  exact D.tangent_κ T k

lemma φ₀_aOfVec_κ (T : Over X) (k : T ⟶ D.K) :
    D.φ₀.hom.app (op T) (S'.aOfVec T (k ≫ D.κ)) = 0 := by
  rw [D.aOfVec_κ T k]
  have h := congrArg (fun m => m.hom.app (op T) (D.kOfVec T k)) D.zero
  exact h

lemma aOfVec_zeroE (T : Over X) :
    S.aOfVec T ((Over.mkIdTerminal (X := X)).from T ≫ D.zeroE) = 0 := by
  apply (S.eA.app (op T)).toEquiv.injective
  let valA (z : S.A.obj.obj (op T)) : (PB T).obj S.V ⟶ (PB T).obj (UnitModule X) :=
    S.eA.hom.app (op T) z
  have h0 : valA 0 = 0 := LinearFormsModelAdditive_zero S.addA T
  change valA (S.aOfVec T ((Over.mkIdTerminal (X := X)).from T ≫ D.zeroE)) = valA 0
  have h1 : valA (S.aOfVec T ((Over.mkIdTerminal (X := X)).from T ≫ D.zeroE)) =
      S.tangent.hom.app (op T) ((Over.mkIdTerminal (X := X)).from T ≫ D.zeroE) :=
    S.eA_hom_app_aOfVec T ((Over.mkIdTerminal (X := X)).from T ≫ D.zeroE)
  rw [h1, h0]
  let tgT : (PB T).obj S.V ⟶ (PB T).obj (UnitModule X) :=
    S.tangent.hom.app (op T) ((Over.mkIdTerminal (X := X)).from T ≫ D.zeroE)
  let tg0 : (PB (Over.mk (𝟙 X))).obj S.V ⟶ (PB (Over.mk (𝟙 X))).obj (UnitModule X) :=
    S.tangent.hom.app (op (Over.mk (𝟙 X))) D.zeroE
  have hnat : tgT = ((LinearForms S.V (UnitModule X)).map
      ((Over.mkIdTerminal (X := X)).from T).op tg0 :
      (PB T).obj S.V ⟶ (PB T).obj (UnitModule X)) :=
    NatTrans.naturality_apply S.tangent.hom ((Over.mkIdTerminal (X := X)).from T).op D.zeroE
  change tgT = 0
  rw [hnat, show tg0 = 0 from D.zeroE_tangent]
  exact linearForms_map_zero_apply S.V ((Over.mkIdTerminal (X := X)).from T)

lemma aOfVec_zeroK_κ (T : Over X) :
    S'.aOfVec T (((Over.mkIdTerminal (X := X)).from T ≫ D.zeroK) ≫ D.κ) = 0 := by
  apply (S'.eA.app (op T)).toEquiv.injective
  let valA' (z : S'.A.obj.obj (op T)) : (PB T).obj S'.V ⟶ (PB T).obj (UnitModule X) :=
    S'.eA.hom.app (op T) z
  have h0 : valA' 0 = 0 := LinearFormsModelAdditive_zero S'.addA T
  change valA' (S'.aOfVec T (((Over.mkIdTerminal (X := X)).from T ≫ D.zeroK) ≫ D.κ)) = valA' 0
  have h1 : valA' (S'.aOfVec T (((Over.mkIdTerminal (X := X)).from T ≫ D.zeroK) ≫ D.κ)) =
      S'.tangent.hom.app (op T) (((Over.mkIdTerminal (X := X)).from T ≫ D.zeroK) ≫ D.κ) :=
    S'.eA_hom_app_aOfVec T (((Over.mkIdTerminal (X := X)).from T ≫ D.zeroK) ≫ D.κ)
  rw [h1, h0, D.tangent_κ]
  let rtT : (PB T).obj D.Vq ⟶ (PB T).obj (UnitModule X) :=
    D.relativeTangent.hom.app (op T) ((Over.mkIdTerminal (X := X)).from T ≫ D.zeroK)
  let rt0 : (PB (Over.mk (𝟙 X))).obj D.Vq ⟶ (PB (Over.mk (𝟙 X))).obj (UnitModule X) :=
    D.relativeTangent.hom.app (op (Over.mk (𝟙 X))) D.zeroK
  have hnat : rtT = ((LinearForms D.Vq (UnitModule X)).map
      ((Over.mkIdTerminal (X := X)).from T).op rt0 :
      (PB T).obj D.Vq ⟶ (PB T).obj (UnitModule X)) :=
    NatTrans.naturality_apply D.relativeTangent.hom ((Over.mkIdTerminal (X := X)).from T).op D.zeroK
  have hz : rt0 = 0 := by
    let z0 : (PB (Over.mk (𝟙 X))).obj D.Vq ⟶ (PB (Over.mk (𝟙 X))).obj (UnitModule X) := 0
    exact Iso.inv_hom_id_app_apply D.relativeTangent (op (Over.mk (𝟙 X))) z0
  change (PB T).map D.rq ≫ rtT = 0
  rw [hnat, hz]
  let m (s : (PB (Over.mk (𝟙 X))).obj D.Vq ⟶
      (PB (Over.mk (𝟙 X))).obj (UnitModule X)) :
      (PB T).obj D.Vq ⟶ (PB T).obj (UnitModule X) :=
    (LinearForms D.Vq (UnitModule X)).map ((Over.mkIdTerminal (X := X)).from T).op s
  have hm0 : m 0 = 0 := linearForms_map_zero_apply D.Vq ((Over.mkIdTerminal (X := X)).from T)
  change (PB T).map D.rq ≫ m 0 = 0
  rw [hm0, Limits.comp_zero]

lemma zero_comp_α : S'.zero ≫ D.α = S.zero := by
  apply S.jB_injective (Over.mk (𝟙 X))
  rw [D.jB_α]
  have h1 : S'.jB (Over.mk (𝟙 X)) S'.zero = 0 := by
    have h := S'.jB_zero_base (Over.mk (𝟙 X))
    have hid : (Over.mkIdTerminal (X := X)).from (Over.mk (𝟙 X)) = 𝟙 (Over.mk (𝟙 X)) :=
      (Over.mkIdTerminal (X := X)).hom_ext _ _
    rw [hid, Category.id_comp] at h
    exact h
  have h2 : S.jB (Over.mk (𝟙 X)) S.zero = 0 := by
    have h := S.jB_zero_base (Over.mk (𝟙 X))
    have hid : (Over.mkIdTerminal (X := X)).from (Over.mk (𝟙 X)) = 𝟙 (Over.mk (𝟙 X)) :=
      (Over.mkIdTerminal (X := X)).hom_ext _ _
    rw [hid, Category.id_comp] at h
    exact h
  rw [h1, map_zero, h2]

lemma exists_ker_lift (T : Over X) (a' : S'.A.obj.obj (op T))
    (h0 : D.φ₀.hom.app (op T) a' = 0) :
    ∃ k : T ⟶ D.K, S'.aOfVec T (k ≫ D.κ) = a' := by
  let v : T ⟶ S'.E := S'.vecOfA T a'
  have hv : v ≫ D.u = (Over.mkIdTerminal (X := X)).from T ≫ D.zeroE := by
    have ha : S.aOfVec T (v ≫ D.u) = S.aOfVec T ((Over.mkIdTerminal (X := X)).from T ≫ D.zeroE) := by
      rw [D.aOfVec_u, S'.aOfVec_vecOfA, h0, D.aOfVec_zeroE]
    have hvec := congrArg (S.vecOfA T) ha
    simpa [S.vecOfA_aOfVec] using hvec
  refine ⟨D.pb_κ.lift v ((Over.mkIdTerminal (X := X)).from T) hv, ?_⟩
  rw [D.pb_κ.lift_fst, S'.aOfVec_vecOfA]

lemma exists_fppf_lift_u (T : Over X) (a : S.A.obj.obj (op T)) :
    ∃ (W : Over X) (p : W ⟶ T) (a' : S'.A.obj.obj (op W)),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      D.φ₀.hom.app (op W) a' = S.A.obj.map p.op a := by
  haveI : Smooth D.u.left := D.smooth_u
  haveI : Surjective D.u.left := D.surj_u
  let v : T ⟶ S.E := S.vecOfA T a
  let P : Scheme.{0} := Limits.pullback v.left D.u.left
  let pL : P ⟶ T.left := Limits.pullback.fst v.left D.u.left
  let v'L : P ⟶ S'.E.left := Limits.pullback.snd v.left D.u.left
  let W : Over X := Over.mk (pL ≫ T.hom)
  let p : W ⟶ T := Over.homMk pL rfl
  have hv'w : v'L ≫ S'.E.hom = pL ≫ T.hom := by
    have h1 : v'L ≫ D.u.left = pL ≫ v.left := (Limits.pullback.condition (f := v.left) (g := D.u.left)).symm
    calc v'L ≫ S'.E.hom = v'L ≫ D.u.left ≫ S.E.hom := by rw [Over.w D.u]
      _ = (v'L ≫ D.u.left) ≫ S.E.hom := by rw [Category.assoc]
      _ = (pL ≫ v.left) ≫ S.E.hom := by rw [h1]
      _ = pL ≫ v.left ≫ S.E.hom := by rw [Category.assoc]
      _ = pL ≫ T.hom := by rw [Over.w v]
  let v' : W ⟶ S'.E := Over.homMk v'L hv'w
  have hcomp : v' ≫ D.u = p ≫ v := by
    ext1; exact (Limits.pullback.condition (f := v.left) (g := D.u.left)).symm
  have hSmooth : Smooth pL := inferInstance
  have hSurj : Surjective pL := inferInstance
  have hFlat : Flat pL := inferInstance
  have hLFP : LocallyOfFinitePresentation pL := inferInstance
  refine ⟨W, p, S'.aOfVec W v', hFlat, hSurj, hLFP, ?_⟩
  rw [← D.aOfVec_u W v', hcomp, ← S.aOfVec_vecOfA T a]
  exact (S.A_map_aOfVec p v).symm

lemma exists_fppf_lift_α (T : Over X) (b : T ⟶ S.H) :
    ∃ (W : Over X) (p : W ⟶ T) (c : W ⟶ S'.H),
      Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
      c ≫ D.α = p ≫ b := by
  haveI : Smooth D.α.left := D.smooth_α
  haveI : Surjective D.α.left := D.surj_α
  let P : Scheme.{0} := Limits.pullback b.left D.α.left
  let pL : P ⟶ T.left := Limits.pullback.fst b.left D.α.left
  let cL : P ⟶ S'.H.left := Limits.pullback.snd b.left D.α.left
  let W : Over X := Over.mk (pL ≫ T.hom)
  let p : W ⟶ T := Over.homMk pL rfl
  have hcw : cL ≫ S'.H.hom = pL ≫ T.hom := by
    have h1 : cL ≫ D.α.left = pL ≫ b.left := (Limits.pullback.condition (f := b.left) (g := D.α.left)).symm
    calc cL ≫ S'.H.hom = cL ≫ D.α.left ≫ S.H.hom := by rw [Over.w D.α]
      _ = (cL ≫ D.α.left) ≫ S.H.hom := by rw [Category.assoc]
      _ = (pL ≫ b.left) ≫ S.H.hom := by rw [h1]
      _ = pL ≫ b.left ≫ S.H.hom := by rw [Category.assoc]
      _ = pL ≫ T.hom := by rw [Over.w b]
  let c : W ⟶ S'.H := Over.homMk cL hcw
  have hSmooth : Smooth pL := inferInstance
  have hSurj : Surjective pL := inferInstance
  have hFlat : Flat pL := inferInstance
  have hLFP : LocallyOfFinitePresentation pL := inferInstance
  refine ⟨W, p, c, hFlat, hSurj, hLFP, ?_⟩
  ext1
  exact (Limits.pullback.condition (f := b.left) (g := D.α.left)).symm

/-! ### Restricting the monoidal stack pushforward to `F : S'.Q ⟶ S.Q` -/

/-- The monoidal stack morphism data between the ambient abelian quotient stacks. -/
def monoidalG (D : ConeQuotientComparison S' S) :
    QuotientObject.MonoidalStackMorphism (Scheme.fppfTopology.over X)
      S'.A S'.B S.A S.B S'.δ S.δ
      (Classical.choose (abelianQuotientStack_picardStructure (Scheme.fppfTopology.over X) S'.A S'.B S'.δ))
      (Classical.choose (abelianQuotientStack_picardStructure (Scheme.fppfTopology.over X) S.A S.B S.δ))
      (Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure (Scheme.fppfTopology.over X) S'.A S'.B S'.δ)))
      (Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure (Scheme.fppfTopology.over X) S.A S.B S.δ))) :=
  Classical.choose
    (QuotientObject.MonoidalStackMorphism.exists_fiberCompatible_sum_zero
      (J := Scheme.fppfTopology.over X) (d := S'.δ) (d' := S.δ))

/-- The ambient pushforward strong transformation `[B'/A'] ⟶ [B/A]`. -/
def push :
    Pseudofunctor.StrongTrans
      (abelianQuotientStack (Scheme.fppfTopology.over X) S'.A S'.B S'.δ)
      (abelianQuotientStack (Scheme.fppfTopology.over X) S.A S.B S.δ) :=
  D.monoidalG.trans D.φ₀ D.φ₁ D.comm

lemma push_app_eq_of_comm (T : Over X)
    (hcomm : ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S'.δ ≫
        ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map D.φ₁ =
      ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map D.φ₀ ≫
        ((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ) :
    (D.push.app ⟨op T⟩).toFunctor =
      QuotientObject.pushforward (J := (Scheme.fppfTopology.over X).over T)
        (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map D.φ₀)
        (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map D.φ₁) hcomm := by
  exact congrArg Cat.Hom.toFunctor (D.monoidalG.trans_app D.φ₀ D.φ₁ D.comm T)

lemma push_app_preserves_normalConeFactors (T : Over X)
    (x : S'.Q.obj ⟨op T⟩) :
    NormalConeFactors (Scheme.fppfTopology.over X) S.A S.B S.δ (yoneda.obj S.H) S.jB T
      ((D.push.app ⟨op T⟩).toFunctor.obj x.obj) := by
  let J := Scheme.fppfTopology.over X
  have hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫
      ((J.overPullback AddCommGrpCat T).map D.φ₁) =
      ((J.overPullback AddCommGrpCat T).map D.φ₀) ≫
        ((J.overPullback AddCommGrpCat T).map S.δ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
  have hobj : (D.push.app ⟨op T⟩).toFunctor.obj x.obj =
      (QuotientObject.pushforward (J := J.over T)
        ((J.overPullback AddCommGrpCat T).map D.φ₀)
        ((J.overPullback AddCommGrpCat T).map D.φ₁) hcommT).obj x.obj :=
    congrArg (fun F => F.obj x.obj) (D.push_app_eq_of_comm T hcommT)
  rw [hobj]
  refine ConeQuotientSetup.normalConeFactors_pushforward T _ _ _ ?_ x.obj
    ((normalConeObjectProperty_prop J S'.A S'.B S'.δ (yoneda.obj S'.H) S'.jB ⟨op T⟩ x.obj).mp x.property)
  intro W c
  exact ⟨c ≫ D.α, D.jB_α W.left c⟩

/-- The induced strong transformation `F : S'.Q ⟶ S.Q` obtained by restricting `D.push`. -/
def F : Pseudofunctor.StrongTrans S'.Q S.Q where
  app T := Functor.toCatHom
    { obj := fun x => ⟨(D.push.app T).toFunctor.obj x.obj,
        (normalConeObjectProperty_prop (Scheme.fppfTopology.over X) S.A S.B S.δ
          (yoneda.obj S.H) S.jB T _).mpr
          (D.push_app_preserves_normalConeFactors T.as.unop x)⟩
      map := fun f => ObjectProperty.homMk ((D.push.app T).toFunctor.map f.hom)
      map_id := fun x => congrArg ObjectProperty.homMk ((D.push.app T).toFunctor.map_id x.obj)
      map_comp := fun f g => congrArg ObjectProperty.homMk ((D.push.app T).toFunctor.map_comp f.hom g.hom) }
  naturality {T T'} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x =>
      { hom := ObjectProperty.homMk ((D.push.naturality f).hom.toNatTrans.app x.obj)
        inv := ObjectProperty.homMk ((D.push.naturality f).inv.toNatTrans.app x.obj)
        hom_inv_id := congrArg ObjectProperty.homMk (Cat.Hom.hom_inv_id_toNatTrans_app (D.push.naturality f) x.obj)
        inv_hom_id := congrArg ObjectProperty.homMk (Cat.Hom.inv_hom_id_toNatTrans_app (D.push.naturality f) x.obj) })
    (fun {x y} u => congrArg ObjectProperty.homMk ((D.push.naturality f).hom.toNatTrans.naturality u.hom)))
  naturality_naturality {T T' f g} η := by
    obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    apply Cat.Hom₂.ext; ext x
    apply ObjectProperty.hom_ext
    have h := congrArg (fun k => k.toNatTrans.app x.obj) (D.push.naturality_naturality (𝟙 f))
    exact h
  naturality_id T := by
    apply Cat.Hom₂.ext; ext x
    apply ObjectProperty.hom_ext
    have h := congrArg (fun k => k.toNatTrans.app x.obj) (D.push.naturality_id T)
    exact h
  naturality_comp {T₀ T₁ T₂} f g := by
    apply Cat.Hom₂.ext; ext x
    apply ObjectProperty.hom_ext
    have h := congrArg (fun k => k.toNatTrans.app x.obj) (D.push.naturality_comp f g)
    exact h
/-- Helper: `F` sends `S'.trivialQuotObj T c` to `S.trivialQuotObj T (c ≫ D.α)`. -/
def trivialQuotObjPushIso (T : Over X) (c : T ⟶ S'.H) :
    (D.F.app ⟨op T⟩).toFunctor.obj (S'.trivialQuotObj T c) ≅ S.trivialQuotObj T (c ≫ D.α) := by
  let J := Scheme.fppfTopology.over X
  let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
  let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
  have hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
      φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
  let G' := (abelianSheafToGrpSheaf (J.over T)).obj (S'.A.over T)
  let G := (abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)
  let φGrp := (abelianSheafToGrpSheaf (J.over T)).map φ₀T
  let x := (S'.trivialQuotObj T c).obj
  let y := (S.trivialQuotObj T (c ≫ D.α)).obj
  let uTriv : (Sheaf.Torsor.trivial G').sheaf ⟶ (Sheaf.Torsor.trivial G).sheaf :=
    ObjectProperty.homMk
      { app := fun W => ↾fun g => φGrp.hom.app W g
        naturality := fun {W₁ W₂} f => by ext g; exact NatTrans.naturality_apply φGrp.hom f g }
  let u : x.torsor.sheaf ⟶ y.torsor.sheaf :=
    (S'.trivialQuotObjTriv T c).iso.inv.hom ≫ uTriv ≫ (S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom
  have hu (W : (Over T)ᵒᵖ) (a : G'.obj.obj W) (p : x.torsor.sheaf.obj.obj W) :
      u.hom.app W (a • p) = φGrp.hom.app W a • u.hom.app W p := by
    have hsm := (S'.trivialQuotObjTriv T c).iso.inv.map_smul W a p
    refine (congrArg (fun z => (S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom.hom.app W
        (φGrp.hom.app W z)) hsm).trans ?_
    rw [Sheaf.Torsor.trivial_smul (G := G') a
      ((S'.trivialQuotObjTriv T c).iso.inv.hom.hom.app W p)]
    let q : G'.obj.obj W := (S'.trivialQuotObjTriv T c).iso.inv.hom.hom.app W p
    change (ConcreteCategory.hom ((S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom.hom.app W))
        ((ConcreteCategory.hom (φGrp.hom.app W)) (a * q)) =
      (ConcreteCategory.hom (φGrp.hom.app W)) a •
        (ConcreteCategory.hom ((S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom.hom.app W))
          ((ConcreteCategory.hom (φGrp.hom.app W)) q)
    have hmul : ∀ (x y : G'.obj.obj W),
        (ConcreteCategory.hom (φGrp.hom.app W)) (x * y) =
          (ConcreteCategory.hom (φGrp.hom.app W)) x *
            (ConcreteCategory.hom (φGrp.hom.app W)) y :=
      fun x y => map_mul (φGrp.hom.app W).hom x y
    rw [hmul a q]
    exact (S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.map_smul W (φGrp.hom.app W a)
      (φGrp.hom.app W q)
  let fwd : ((QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT).obj x).torsor ⟶ y.torsor :=
    x.torsor.mapLift (φ := φGrp) u hu
  have hsend (W : Over T) (p : x.torsor.sheaf.obj.obj (op W)) :
      fwd.hom.hom.app (op W) ((x.torsor.toMap φGrp).hom.app (op W) p) = u.hom.app (op W) p :=
    congrArg (fun k => k.hom.app (op W) p) (Sheaf.Torsor.toMap_mapLift u hu)
  have hcompat (W : Over T)
      (q : ((QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT).obj x).torsor.sheaf.obj.obj (op W)) :
      y.toB W (fwd.hom.hom.app (op W) q) =
        ((QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT).obj x).toB W q := by
    refine Eq.trans ?_ (QuotientObject.pushforwardToB_def φ₀T φ₁T hcommT x W q).symm
    apply (Classical.choose_spec (x.exists_unique_pushforward_toB φ₀T φ₁T hcommT W q)).2
    intro Y f p a hq
    have hstep1 : (S.B.over T).obj.map f.op (y.toB W (fwd.hom.hom.app (op W) q)) =
        y.toB Y (fwd.hom.hom.app (op Y)
          (((QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT).obj x).torsor.sheaf.obj.map f.op q)) :=
      (y.toB_natural f (fwd.hom.hom.app (op W) q)).trans
        (congrArg (y.toB Y) (NatTrans.naturality_apply fwd.hom.hom f.op q).symm)
    have hstep2 : y.toB Y (fwd.hom.hom.app (op Y)
          (((QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT).obj x).torsor.sheaf.obj.map f.op q)) =
        ((J.overPullback AddCommGrpCat T).map S.δ).hom.app (op Y) a + y.toB Y (u.hom.app (op Y) p) := by
      refine (congrArg (fun z => y.toB Y (fwd.hom.hom.app (op Y) z)) hq).trans ?_
      refine (congrArg (y.toB Y) ((fwd.map_smul (op Y) _ _).trans
        (congrArg (_ • ·) (hsend Y p)))).trans ?_
      exact y.equivariant Y a (u.hom.app (op Y) p)
    refine (hstep1.trans hstep2).trans ?_
    rw [add_comm]
    congr 1
    let g0 : G'.obj.obj (op Y) := (S'.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op Y) p
    obtain ⟨m, hm⟩ := (abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op Y)).surjective g0
    have hp : p = (S'.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op Y)
        (abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op Y) m) := by
      rw [hm]
      exact (congrArg (fun k => k.hom.hom.app (op Y) p)
        (S'.trivialQuotObjTriv T c).iso.inv_hom_id).symm
    have hu_p : u.hom.app (op Y) p = (S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom.hom.app (op Y)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op Y)
          (Multiplicative.ofAdd (φ₀T.hom.app (op Y) m.toAdd))) := by
      change (S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom.hom.app (op Y)
          (φGrp.hom.app (op Y) ((S'.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op Y) p)) = _
      have hm' : (abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op Y)) m =
          (S'.trivialQuotObjTriv T c).iso.inv.hom.hom.app (op Y) p := hm
      rw [← hm']
      exact congrArg ((S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom.hom.app (op Y))
        (abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv φ₀T (op Y) m)
    have hy_toB : y.toB Y (u.hom.app (op Y) p) =
        ((J.overPullback AddCommGrpCat T).map S.δ).hom.app (op Y) (φ₀T.hom.app (op Y) m.toAdd) +
          (show (S.B.over T).obj.obj (op Y) from S.jB Y.left (Y.hom ≫ c ≫ D.α)) := by
      rw [hu_p]
      refine ((S.trivialQuotObjTriv T (c ≫ D.α)).toB_eq Y (φ₀T.hom.app (op Y) m.toAdd)).trans ?_
      congr 1
      exact (S.jB_comp Y.hom (c ≫ D.α)).symm
    have hx_toB : x.toB Y p =
        ((J.overPullback AddCommGrpCat T).map S'.δ).hom.app (op Y) m.toAdd +
          (show (S'.B.over T).obj.obj (op Y) from S'.jB Y.left (Y.hom ≫ c)) := by
      rw [hp]
      refine ((S'.trivialQuotObjTriv T c).toB_eq Y m.toAdd).trans ?_
      congr 1
      exact (S'.jB_comp Y.hom c).symm
    rw [hy_toB, hx_toB, map_add]
    congr 1
    · exact (congrArg (fun k => k.hom.app (op Y) m.toAdd) hcommT).symm
    · rw [← Category.assoc, D.jB_α Y.left (Y.hom ≫ c)]; rfl
  let qIso : (QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT).obj x ≅ y :=
    (Groupoid.isoEquivHom _ _).symm ⟨asIso fwd, hcompat⟩
  have happ : ((D.F.app ⟨op T⟩).toFunctor.obj (S'.trivialQuotObj T c)).obj =
      (QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT).obj x := by
    change (D.push.app ⟨op T⟩).toFunctor.obj x = _
    exact congrArg (fun F => F.obj x) (D.push_app_eq_of_comm T hcommT)
  let qIso' : ((D.F.app ⟨op T⟩).toFunctor.obj (S'.trivialQuotObj T c)).obj ≅ y :=
    eqToIso happ ≪≫ qIso
  exact {
    hom := ObjectProperty.homMk qIso'.hom
    inv := ObjectProperty.homMk qIso'.inv
    hom_inv_id := congrArg ObjectProperty.homMk qIso'.hom_inv_id
    inv_hom_id := congrArg ObjectProperty.homMk qIso'.inv_hom_id }

end ConeQuotientComparison

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
