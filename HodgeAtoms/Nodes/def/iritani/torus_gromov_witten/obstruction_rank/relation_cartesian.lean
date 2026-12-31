module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.simplicial_lisse_module_extension
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair

import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.alg_space_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

public noncomputable section

open CategoryTheory.Limits
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison for the relation over its first projection is the
base change of the atlas comparison by the second projection. -/
theorem smoothAtlasFaceRelationCartesian
    {B : StackInGroupoids.{u}} {S₀ : Scheme.{u}}
    (h : StackInGroupoids.Hom B (schemeStack S₀))
    (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack (schemeStack S₀))
    (aS : SmoothAtlas (schemeStack S₀).toSchPseudofunctor)
    (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h)
    (m n : SemiSimplexCategoryᵒᵖ) (φ : m ⟶ n) :
    let U := representedSmoothCech B hB aB
    let V := representedSmoothCech (schemeStack S₀) hS aS
    let l := smoothAtlasCechMap h hB hS aS aB k comm
    ∀ (P : AlgSpace.{u}) (r : U.obj m ⟶ P) (j : P ⟶ U.obj n) (s : P ⟶ V.obj m),
      r ≫ j = U.map φ ∧ r ≫ s = l.app m ∧ smoothSpaceHom r ∧
      @IsTwoCartesian (ofAlgSpace P) (ofAlgSpace (U.obj n)) (ofAlgSpace (V.obj m)) (ofAlgSpace (V.obj n))
        (SpaceMap j) (SpaceMap s) (SpaceMap (l.app n)) (SpaceMap (V.map φ)) →
    let D := smoothAtlasSplitPair h hB hS aS aB k comm
    ∃ (Q : AlgSpace.{u}) (a : D.W.obj m ⟶ Q) (b : Q ⟶ D.W.obj n)
      (c : Q ⟶ U.obj m) (v : Q ⟶ P),
      a ≫ b = D.W.map φ ∧ a ≫ c = D.p₁.app m ∧ smoothSpaceHom a ∧
      @IsTwoCartesian (ofAlgSpace Q) (ofAlgSpace (D.W.obj n)) (ofAlgSpace (U.obj m)) (ofAlgSpace (U.obj n))
        (SpaceMap b) (SpaceMap c) (SpaceMap (D.p₁.app n)) (SpaceMap (U.map φ)) ∧
      @IsTwoCartesian (ofAlgSpace (D.W.obj m)) (ofAlgSpace (U.obj m)) (ofAlgSpace Q) (ofAlgSpace P)
        (SpaceMap (D.p₂.app m)) (SpaceMap a) (SpaceMap r) (SpaceMap v) := by
  intro U V l P r j s ⟨hrj, hrs, hr_sm, hP_cart⟩ D
  -- Step 0: Extract the presheaf pullback square for `P = U_n ×_{V_n} V_m` from `hP_cart`.
  have hP_pb : IsPullback j.hom s.hom (l.app n).hom (V.map φ).hom := by
    obtain ⟨cell, hlift⟩ := hP_cart.exists_lift_isEquivalence
    have hwP : j.hom ≫ (l.app n).hom = s.hom ≫ (V.map φ).hom := by
      ext T p
      exact hom_eq (V.obj n).obj (T := T.unop)
        ((cell.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk p)))
    have hP_pt : ∀ T : Scheme.{u}ᵒᵖ,
        IsPullback (j.hom.app T) (s.hom.app T) ((l.app n).hom.app T) ((V.map φ).hom.app T) := by
      intro T
      let L := (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        (SpaceMap (l.app n)) (SpaceMap (V.map φ)) (SpaceMap j) (SpaceMap s) cell).app ⟨T⟩
      have : L.toFunctor.IsEquivalence := hlift T
      refine (Types.isPullback_iff _ _ _ _).2 ⟨congrArg (fun f => f.app T) hwP, ?_, ?_⟩
      · intro p₁ p₂ ⟨hjEq, hsEq⟩
        let f₁ : ((SpaceMap j).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk p₁)) ⟶
            ((SpaceMap j).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk p₂)) :=
          homOfEq (U.obj n).obj (T := T.unop) hjEq
        let f₂ : ((SpaceMap s).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk p₁)) ⟶
            ((SpaceMap s).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk p₂)) :=
          homOfEq (V.obj m).obj (T := T.unop) hsEq
        let kL : L.toFunctor.obj (ULift.up (Discrete.mk p₁)) ⟶
            L.toFunctor.obj (ULift.up (Discrete.mk p₂)) :=
          ⟨f₁, f₂, Subsingleton.elim _ _⟩
        exact hom_eq P.obj (T := T.unop) (L.toFunctor.preimage kL)
      · intro un vm heq
        let z : CategoricalPullback ((SpaceMap (l.app n)).app ⟨T⟩).toFunctor
            ((SpaceMap (V.map φ)).app ⟨T⟩).toFunctor :=
          { fst := ULift.up (Discrete.mk un)
            snd := ULift.up (Discrete.mk vm)
            iso :=
              { hom := homOfEq (V.obj n).obj (T := T.unop) heq
                inv := homOfEq (V.obj n).obj (T := T.unop) heq.symm
                hom_inv_id := Subsingleton.elim _ _
                inv_hom_id := Subsingleton.elim _ _ } }
        let pObj := L.toFunctor.objPreimage z
        let e : L.toFunctor.obj pObj ≅ z := L.toFunctor.objObjPreimageIso z
        refine ⟨pObj.down.as, ?_, ?_⟩
        · exact hom_eq (U.obj n).obj (T := T.unop) e.hom.fst
        · exact hom_eq (V.obj m).obj (T := T.unop) e.hom.snd
    exact IsPullback.of_isLimit (evaluationJointlyReflectsLimits
      (PullbackCone.mk j.hom s.hom hwP) (fun T =>
        (isLimitMapConePullbackConeEquiv ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj T) hwP).symm
          (hP_pt T).isLimit))
  -- Step 1: Construct `Q = D.W.obj n ×_{U.obj n} U.obj m`, `a`, `b`, `c`, and `v`.
  let Qobj : SchemePresheaf.{u} := pullback (D.p₁.app n).hom (U.map φ).hom
  have hQ : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace Qobj :=
    isAlgebraicSpace_pullback (D.p₁.app n).hom (U.map φ).hom
      (D.W.obj n).property (U.obj m).property (U.obj n).property
  let Q : AlgSpace.{u} := ⟨Qobj, hQ⟩
  let b : Q ⟶ D.W.obj n := ObjectProperty.homMk (pullback.fst (D.p₁.app n).hom (U.map φ).hom)
  let c : Q ⟶ U.obj m := ObjectProperty.homMk (pullback.snd (D.p₁.app n).hom (U.map φ).hom)
  have hQ_pb : IsPullback b.hom c.hom (D.p₁.app n).hom (U.map φ).hom :=
    IsPullback.of_hasPullback (D.p₁.app n).hom (U.map φ).hom
  have hQ_cart : @IsTwoCartesian (ofAlgSpace Q) (ofAlgSpace (D.W.obj n))
      (ofAlgSpace (U.obj m)) (ofAlgSpace (U.obj n))
      (SpaceMap b) (SpaceMap c) (SpaceMap (D.p₁.app n)) (SpaceMap (U.map φ)) :=
    algSpacePullbackIsTwoCartesian hQ_pb
  have hnat1 : (D.W.map φ).hom ≫ (D.p₁.app n).hom = (D.p₁.app m).hom ≫ (U.map φ).hom :=
    congrArg (·.hom) (D.p₁.naturality φ)
  let a : D.W.obj m ⟶ Q :=
    ObjectProperty.homMk (pullback.lift (D.W.map φ).hom (D.p₁.app m).hom hnat1)
  have hab : a ≫ b = D.W.map φ := by
    apply ObjectProperty.hom_ext
    exact pullback.lift_fst _ _ _
  have hac : a ≫ c = D.p₁.app m := by
    apply ObjectProperty.hom_ext
    exact pullback.lift_snd _ _ _
  have hv_compat : (b.hom ≫ (D.p₂.app n).hom) ≫ (l.app n).hom =
      (c.hom ≫ (l.app m).hom) ≫ (V.map φ).hom := by
    have hht_n : (D.p₂.app n).hom ≫ (l.app n).hom = (D.p₁.app n).hom ≫ (l.app n).hom :=
      (congrArg (·.hom) (NatTrans.congr_app D.ht n)).symm
    have hnat_l : (U.map φ).hom ≫ (l.app n).hom = (l.app m).hom ≫ (V.map φ).hom :=
      congrArg (·.hom) (l.naturality φ)
    calc
      (b.hom ≫ (D.p₂.app n).hom) ≫ (l.app n).hom
          = b.hom ≫ ((D.p₂.app n).hom ≫ (l.app n).hom) := Category.assoc _ _ _
      _ = b.hom ≫ ((D.p₁.app n).hom ≫ (l.app n).hom) := by rw [hht_n]
      _ = (b.hom ≫ (D.p₁.app n).hom) ≫ (l.app n).hom := (Category.assoc _ _ _).symm
      _ = (c.hom ≫ (U.map φ).hom) ≫ (l.app n).hom := by rw [hQ_pb.w]
      _ = c.hom ≫ ((U.map φ).hom ≫ (l.app n).hom) := Category.assoc _ _ _
      _ = c.hom ≫ ((l.app m).hom ≫ (V.map φ).hom) := by rw [hnat_l]
      _ = (c.hom ≫ (l.app m).hom) ≫ (V.map φ).hom := (Category.assoc _ _ _).symm
  let v : Q ⟶ P :=
    ObjectProperty.homMk (hP_pb.lift (b.hom ≫ (D.p₂.app n).hom) (c.hom ≫ (l.app m).hom) hv_compat)
  have hvj : v.hom ≫ j.hom = b.hom ≫ (D.p₂.app n).hom := hP_pb.lift_fst _ _ _
  have hvs : v.hom ≫ s.hom = c.hom ≫ (l.app m).hom := hP_pb.lift_snd _ _ _
  have hw2 : (D.p₂.app m).hom ≫ r.hom = a.hom ≫ v.hom := by
    apply hP_pb.hom_ext
    · have hrj_h : r.hom ≫ j.hom = (U.map φ).hom := congrArg (·.hom) hrj
      have hab_h : a.hom ≫ b.hom = (D.W.map φ).hom := congrArg (·.hom) hab
      have hnat2 : (D.W.map φ).hom ≫ (D.p₂.app n).hom = (D.p₂.app m).hom ≫ (U.map φ).hom :=
        congrArg (·.hom) (D.p₂.naturality φ)
      calc
        ((D.p₂.app m).hom ≫ r.hom) ≫ j.hom
            = (D.p₂.app m).hom ≫ (r.hom ≫ j.hom) := Category.assoc _ _ _
        _ = (D.p₂.app m).hom ≫ (U.map φ).hom := by rw [hrj_h]
        _ = (D.W.map φ).hom ≫ (D.p₂.app n).hom := hnat2.symm
        _ = (a.hom ≫ b.hom) ≫ (D.p₂.app n).hom := by rw [hab_h]
        _ = a.hom ≫ (b.hom ≫ (D.p₂.app n).hom) := Category.assoc _ _ _
        _ = a.hom ≫ (v.hom ≫ j.hom) := by rw [hvj]
        _ = (a.hom ≫ v.hom) ≫ j.hom := (Category.assoc _ _ _).symm
    · have hrs_h : r.hom ≫ s.hom = (l.app m).hom := congrArg (·.hom) hrs
      have hac_h : a.hom ≫ c.hom = (D.p₁.app m).hom := congrArg (·.hom) hac
      have hht_m : (D.p₁.app m).hom ≫ (l.app m).hom = (D.p₂.app m).hom ≫ (l.app m).hom :=
        congrArg (·.hom) (NatTrans.congr_app D.ht m)
      calc
        ((D.p₂.app m).hom ≫ r.hom) ≫ s.hom
            = (D.p₂.app m).hom ≫ (r.hom ≫ s.hom) := Category.assoc _ _ _
        _ = (D.p₂.app m).hom ≫ (l.app m).hom := by rw [hrs_h]
        _ = (D.p₁.app m).hom ≫ (l.app m).hom := hht_m.symm
        _ = (a.hom ≫ c.hom) ≫ (l.app m).hom := by rw [hac_h]
        _ = a.hom ≫ (c.hom ≫ (l.app m).hom) := Category.assoc _ _ _
        _ = a.hom ≫ (v.hom ≫ s.hom) := by rw [hvs]
        _ = (a.hom ≫ v.hom) ≫ s.hom := (Category.assoc _ _ _).symm
  -- Step 2: Prove the second square is a presheaf pullback using `smoothAtlasSplitPair_face_section_bijective`.
  have hW_pb : IsPullback (D.p₂.app m).hom a.hom r.hom v.hom := by
    have hW_pt : ∀ T : Scheme.{u}ᵒᵖ,
        IsPullback ((D.p₂.app m).hom.app T) (a.hom.app T) (r.hom.app T) (v.hom.app T) := by
      intro T
      have hQ_T := (Types.isPullback_iff _ _ _ _).1 (hQ_pb.map ((evaluation _ _).obj T))
      have hThinS : Quiver.IsThin ((schemeStack S₀).toSchPseudofunctor.obj ⟨T⟩) := by
        have hSub : ∀ (F : SchPseudofunctor.{u}),
            F = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj S₀) →
            Quiver.IsThin (F.obj ⟨T⟩) := by
          rintro _ rfl x y
          exact inferInstance
        exact hSub (schemeStack S₀).toSchPseudofunctor (schemeStack_toSchPseudofunctor S₀)
      obtain ⟨hInj, hSurj⟩ := smoothAtlasSplitPair_face_section_bijective h hB hS aS aB k comm φ T hThinS
      have hab_T : ∀ w : (D.W.obj m).obj.obj T, b.hom.app T (a.hom.app T w) = (D.W.map φ).hom.app T w :=
        fun w => ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hab) T) w
      have hac_T : ∀ w : (D.W.obj m).obj.obj T, c.hom.app T (a.hom.app T w) = (D.p₁.app m).hom.app T w :=
        fun w => ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hac) T) w
      have hrj_T : ∀ u : (U.obj m).obj.obj T, j.hom.app T (r.hom.app T u) = (U.map φ).hom.app T u :=
        fun u => ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrj) T) u
      have hrs_T : ∀ u : (U.obj m).obj.obj T, s.hom.app T (r.hom.app T u) = (l.app m).hom.app T u :=
        fun u => ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hrs) T) u
      have hvj_T : ∀ q : Q.obj.obj T, j.hom.app T (v.hom.app T q) = (D.p₂.app n).hom.app T (b.hom.app T q) :=
        fun q => ConcreteCategory.congr_hom (NatTrans.congr_app hvj T) q
      have hvs_T : ∀ q : Q.obj.obj T, s.hom.app T (v.hom.app T q) = (l.app m).hom.app T (c.hom.app T q) :=
        fun q => ConcreteCategory.congr_hom (NatTrans.congr_app hvs T) q
      refine (Types.isPullback_iff _ _ _ _).2 ⟨congrArg (fun f => f.app T) hw2, ?_, ?_⟩
      · intro w₁ w₂ ⟨hp₂, haEq⟩
        have hp₁ : (D.p₁.app m).hom.app T w₁ = (D.p₁.app m).hom.app T w₂ := by
          rw [← hac_T w₁, ← hac_T w₂, haEq]
        have hWφ : (D.W.map φ).hom.app T w₁ = (D.W.map φ).hom.app T w₂ := by
          rw [← hab_T w₁, ← hab_T w₂, haEq]
        exact hInj w₁ w₂ hp₁ hp₂ hWφ
      · intro u₂ q hrv
        let w_n := b.hom.app T q
        let u₁ := c.hom.app T q
        have h1 : (D.p₁.app n).hom.app T w_n = (U.map φ).hom.app T u₁ :=
          ConcreteCategory.congr_hom hQ_T.1 q
        have h2 : (D.p₂.app n).hom.app T w_n = (U.map φ).hom.app T u₂ := by
          rw [← hvj_T q, ← hrv, hrj_T u₂]
        have hl : (l.app m).hom.app T u₁ = (l.app m).hom.app T u₂ := by
          rw [← hvs_T q, ← hrv, hrs_T u₂]
        obtain ⟨w_m, hwp₁, hwp₂, hwφ⟩ := hSurj u₁ u₂ w_n h1 h2 hl
        have haq : a.hom.app T w_m = q :=
          hQ_T.2.1 (a.hom.app T w_m) q ⟨(hab_T w_m).trans hwφ, (hac_T w_m).trans hwp₁⟩
        exact ⟨w_m, hwp₂, haq⟩
    exact IsPullback.of_isLimit (evaluationJointlyReflectsLimits
      (PullbackCone.mk (D.p₂.app m).hom a.hom hw2) (fun T =>
        (isLimitMapConePullbackConeEquiv ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj T) hw2).symm
          (hW_pt T).isLimit))
  -- Step 3: Conclude 2-Cartesianness of the second square and smoothness of `a` by base change.
  have hW_cart : @IsTwoCartesian (ofAlgSpace (D.W.obj m)) (ofAlgSpace (U.obj m))
      (ofAlgSpace Q) (ofAlgSpace P)
      (SpaceMap (D.p₂.app m)) (SpaceMap a) (SpaceMap r) (SpaceMap v) :=
    algSpacePullbackIsTwoCartesian hW_pb
  have ha_sm : smoothSpaceHom a :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hW_cart) hr_sm
  exact ⟨Q, a, b, c, v, hab, hac, ha_sm, hQ_cart, hW_cart⟩

end HodgeAtoms.Stack
