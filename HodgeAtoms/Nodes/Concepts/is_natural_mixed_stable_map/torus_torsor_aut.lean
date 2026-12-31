module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.torus_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.isom_action
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullMap_fac
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.ext_of_cart
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.slice_translation_algebra
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mod

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Natural coordinates on a split torus give unique natural coordinates
on automorphisms of its torsors. -/
theorem exists_torusTorsor_autScalingOfPoints (T : Grp (Over S)) [IsAffineHom T.X.hom] (hT : IsSplitTorusOver T)
    (A : Scheme.{0} → Type) [∀ U, CommGroup (A U)]
    (pull : ∀ {V U : Scheme.{0}}, (V ⟶ U) → A U →* A V)
    (pid : ∀ U u, pull (𝟙 U) u = u)
    (pc : ∀ {V U W : Scheme.{0}} (f : V ⟶ U) (g : U ⟶ W) u,
      pull (f ≫ g) u = pull f (pull g u))
    (toG : ∀ W : Over S, A W.left ≃* (W ⟶ T.X))
    (toG_nat : ∀ {W' W : Over S} (f : W' ⟶ W) (u : A W.left),
      f ≫ toG W u = toG W' (pull f.left u)) :
    let BT := (quotientStackOver (T).X (Over.mk (𝟙 S))).X.toSchPseudofunctor
    ∃ scale : ∀ (U : Scheme.{0}), A U → ∀ P : BT.obj ⟨op U⟩, P ≅ P,
      (∀ (U : Scheme.{0}) (P : BT.obj ⟨op U⟩), (scale U 1 P).hom = 𝟙 P) ∧
      (∀ (U : Scheme.{0}) (u v : A U) (P : BT.obj ⟨op U⟩),
        (scale U (u * v) P).hom = (scale U u P).hom ≫ (scale U v P).hom) ∧
      (∀ (U : Scheme.{0}) (u : A U) {P Q : BT.obj ⟨op U⟩} (f : P ⟶ Q),
        f ≫ (scale U u Q).hom = (scale U u P).hom ≫ f) ∧
      (∀ {U' U : Scheme.{0}} (k : U' ⟶ U) (u : A U) (P : BT.obj ⟨op U⟩),
        (BT.map k.op.toLoc).toFunctor.map (scale U u P).hom =
          (scale U' (pull k u)
            ((BT.map k.op.toLoc).toFunctor.obj P)).hom) ∧
      (∀ (U : Scheme.{0}) (P : BT.obj ⟨op U⟩) (φ : P ⟶ P),
        ∃! u : A U, (scale U u P).hom = φ) := by
  intro BT
  have : IsCommMonObj (T).X := hT.isCommMonObj
  let F := quotientSlice (T).X (Over.mk (𝟙 S))
  let scaleTot (A : F.CoGrothendieck) (g : A.base ⟶ (T).X) : A ⟶ A :=
    (Pseudofunctor.CoGrothendieck.ι F A.base).map (torsorTranslationIso T A.fiber g).hom
  let unitToG {U : Scheme.{0}} (P : (totalProj F).Fiber U) (u : A U) : P.1.base ⟶ (T).X :=
    toG P.1.base (pull (eqToHom P.2) u)
  have unitToG_eq : ∀ {U' U : Scheme.{0}} (k : U' ⟶ U)
      {P : (totalProj F).Fiber U'} {Q : (totalProj F).Fiber U}
      (m : P.1 ⟶ Q.1) (hm : (totalProj F).IsHomLift k m) (u : A U),
      m.base ≫ unitToG Q u = unitToG P (pull k u) := by
    intro U' U k P Q m hm u
    unfold unitToG
    erw [toG_nat]
    congr 1
    have hfac : m.base.left = eqToHom P.2 ≫ k ≫ eqToHom Q.2.symm := IsHomLift.fac' (totalProj F) k m
    have hbase : m.base.left ≫ eqToHom Q.2 = eqToHom P.2 ≫ k := by
      erw [hfac, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact (pc m.base.left (eqToHom Q.2) u).symm.trans ((congrArg (fun f => pull f u) hbase).trans (pc (eqToHom P.2) k u))
  let scaleHom (U : Scheme.{0}) (u : A U) (P : (totalProj F).Fiber U) : P ⟶ P :=
    ⟨scaleTot P.1 (unitToG P u), by
      apply IsHomLift.of_fac' (totalProj F) (𝟙 U) _ P.2 P.2
      change 𝟙 P.1.base.left = eqToHom P.2 ≫ 𝟙 U ≫ eqToHom P.2.symm
      rw [Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl⟩
  have hOne : ∀ (U : Scheme.{0}) (P : (totalProj F).Fiber U), scaleHom U 1 P = 𝟙 P := by
    intro U P
    apply SliceExtension.hom_ext
    change scaleTot P.1 (unitToG P 1) = 𝟙 P.1
    have h1 : unitToG P 1 = 1 := by
      unfold unitToG
      erw [map_one, map_one]
    rw [h1]
    dsimp only [scaleTot]
    have ht : (torsorTranslationIso T P.1.fiber 1).hom = 𝟙 P.1.fiber := by
      let := P.1.fiber.act
      apply QuotientStackHom.ext
      erw [torsorTranslationIso_hom_u, MonObj.comp_one, one_smul]
      rfl
    rw [ht]
    exact (Pseudofunctor.CoGrothendieck.ι F P.1.base).map_id P.1.fiber
  have hMul : ∀ (U : Scheme.{0}) (u v : A U) (P : (totalProj F).Fiber U),
      scaleHom U (u * v) P = scaleHom U u P ≫ scaleHom U v P := by
    intro U u v P
    apply SliceExtension.hom_ext
    change scaleTot P.1 (unitToG P (u * v)) =
      scaleTot P.1 (unitToG P u) ≫ scaleTot P.1 (unitToG P v)
    have hmul : unitToG P (u * v) = unitToG P u * unitToG P v := by
      unfold unitToG
      erw [map_mul, map_mul]
    rw [hmul]
    dsimp only [scaleTot]
    erw [← Functor.map_comp]
    congr 1
    apply QuotientStackHom.ext
    let := P.1.fiber.act
    change _ = (torsorTranslationIso T P.1.fiber (unitToG P u)).hom.u ≫
      (torsorTranslationIso T P.1.fiber (unitToG P v)).hom.u
    have comp {V : Over S} (x : QuotientStackObj (T).X (Over.mk (𝟙 S)) V)
        (a b : V ⟶ (T).X) :
        (torsorTranslationIso T x (a*b)).hom.u =
          (torsorTranslationIso T x a).hom.u ≫ (torsorTranslationIso T x b).hom.u := by
      let := x.act
      have hπ : ((x.π ≫ a) • (𝟙 x.E)) ≫ x.π = x.π := by
        rw [Hom.smul_def, Category.assoc, x.isTorsor.actOver, lift_snd_assoc, Category.id_comp]
      rw [torsorTranslationIso_hom_u, torsorTranslationIso_hom_u, torsorTranslationIso_hom_u,
        ModObj.comp_smul, ← Category.assoc, hπ, Category.comp_id, ← mul_smul, ← MonObj.comp_mul,
        mul_comm b a]
    exact comp _ _ _
  let scale (U : Scheme.{0}) (u : A U) (P : (totalProj F).Fiber U) : P ≅ P :=
    { hom := scaleHom U u P
      inv := scaleHom U u⁻¹ P
      hom_inv_id := by rw [← hMul, mul_inv_cancel, hOne]
      inv_hom_id := by rw [← hMul, inv_mul_cancel, hOne] }
  refine ⟨scale, hOne, hMul, ?_, ?_, ?_⟩
  · intro U u P Q f
    apply SliceExtension.hom_ext
    change f.1 ≫ scaleTot Q.1 (unitToG Q u) = scaleTot P.1 (unitToG P u) ≫ f.1

    have h1 : f.1.base ≫ unitToG Q u = unitToG P u := by
      have := unitToG_eq (𝟙 U) f.1 f.2 u
      simpa only [pid] using this
    exact (torsorTranslationIso_total_nat T f.1 _ _ h1).symm
  · intro U' U k u P
    let cart := Eq.mp (congrArg (fun b => ((SliceExtension.pull k).obj P).1 ⟶ Subtype.val b)
        (SliceExtension.mk_eta P))
        (Pseudofunctor.CoGrothendieck.cartesianLift
          ((SliceExtension.base_eq P).symm ▸ P.1.fiber)
          (Over.homMk k rfl : Over.mk (k ≫ SliceExtension.g P) ⟶ Over.mk (SliceExtension.g P)))
    have hsc : (totalProj F).IsStronglyCartesian k cart :=
      SliceExtension.cart_isStronglyCartesian k P
    have hcartLift := hsc.toIsHomLift
    have fac : ((SliceExtension.pull k).map (scaleHom U u P)).1 ≫ cart =
        cart ≫ (scaleHom U u P).1 := SliceExtension.pullMap_fac k (scaleHom U u P)
    apply SliceExtension.ext_of_cart k cart
    refine fac.trans ?_
    change cart ≫ scaleTot P.1 (unitToG P u) =
      scaleTot ((SliceExtension.pull k).obj P).1
        (unitToG ((SliceExtension.pull k).obj P) (pull k u)) ≫ cart
    exact (torsorTranslationIso_total_nat T cart _ _ (unitToG_eq k cart hcartLift u)).symm
  · intro U P φ
    have hbase : (𝟙 P.1 : P.1 ⟶ P.1).base = φ.1.base := by
      apply Over.OverMorphism.ext
      have := φ.2
      have hfac : φ.1.base.left = eqToHom P.2 ≫ 𝟙 U ≫ eqToHom P.2.symm :=
        IsHomLift.fac' (totalProj F) (𝟙 U) φ.1
      change 𝟙 P.1.base.left = φ.1.base.left
      rw [hfac, Category.id_comp, eqToHom_trans, eqToHom_refl]
      rfl
    obtain ⟨g, hg, -⟩ := torsorMap_existsUnique_ratio T (𝟙 P.1) φ.1 hbase
    have hφ_eq : φ.1 = scaleTot P.1 g := by
      apply torsorTotalSpace_map_injective T
      · exact hbase.symm
      · let := P.1.fiber.act
        unfold scaleTot
        refine hg.symm.trans ?_
        refine Eq.trans ?_ (torsorTotalSpace_map_iota T (torsorTranslationIso T P.1.fiber g).hom).symm
        refine Eq.trans ?_ (torsorTranslationIso_hom_u T P.1.fiber g).symm
        have hid : ((torsorTotalSpace T).map (𝟙 P.1)).hom = 𝟙 P.1.fiber.E := by
          rw [CategoryTheory.Functor.map_id]
          rfl
        exact congrArg (fun e => (P.1.fiber.π ≫ g) • e) hid
    let u₀ : A U := pull (eqToHom P.2.symm) ((toG P.1.base).symm g)
    have hu₀ : unitToG P u₀ = g := by
      dsimp only [unitToG, u₀]
      have h1 : pull (eqToHom P.2)
          (pull (eqToHom P.2.symm) ((toG P.1.base).symm g)) =
          (toG P.1.base).symm g := by
        rw [← pc, eqToHom_trans, eqToHom_refl, pid]
      rw [h1, MulEquiv.apply_symm_apply]
    refine ⟨u₀, ?_, ?_⟩
    · apply SliceExtension.hom_ext
      change scaleTot P.1 (unitToG P u₀) = φ.1
      rw [hu₀, hφ_eq]
    · intro u hu
      have h1 : scaleTot P.1 (unitToG P u) = scaleTot P.1 g := (congrArg Subtype.val hu).trans hφ_eq
      have h3 : unitToG P u = g := by
        have h2 := torsorTranslation_eq_of_comm T (𝟙 P.1) (unitToG P u) g (by
          exact (Category.comp_id _).trans (h1.trans (Category.id_comp _).symm))
        exact h2.trans (Category.id_comp g)
      have h4 : (toG P.1.base).symm (unitToG P u) = (toG P.1.base).symm g := congrArg _ h3
      unfold unitToG at h4
      erw [MulEquiv.symm_apply_apply] at h4
      have h5 := congrArg (pull (eqToHom P.2.symm)) h4
      rw [← pc, eqToHom_trans, eqToHom_refl, pid] at h5
      exact h5

/-- Every object of `BG_m(U)` carries a canonical scaling automorphism by any global unit of `U`,
which is a group homomorphism in the unit, natural in fibre morphisms and scheme pullbacks, and
accounts uniquely for every automorphism of every object of `BG_m(U)`. -/
theorem exists_torusTorsor_autScaling (hT : IsSplitTorusOver T₁) :
    let BT := (quotientStackOver (T₁).X (Over.mk (𝟙 S))).X.toSchPseudofunctor
    ∃ scale : ∀ (U : Scheme.{0}), Γ(U, ⊤)ˣ → ∀ P : BT.obj ⟨op U⟩, P ≅ P,
      (∀ (U : Scheme.{0}) (P : BT.obj ⟨op U⟩), (scale U 1 P).hom = 𝟙 P) ∧
      (∀ (U : Scheme.{0}) (u v : Γ(U, ⊤)ˣ) (P : BT.obj ⟨op U⟩),
        (scale U (u * v) P).hom = (scale U u P).hom ≫ (scale U v P).hom) ∧
      (∀ (U : Scheme.{0}) (u : Γ(U, ⊤)ˣ) {P Q : BT.obj ⟨op U⟩} (f : P ⟶ Q),
        f ≫ (scale U u Q).hom = (scale U u P).hom ≫ f) ∧
      (∀ {U' U : Scheme.{0}} (k : U' ⟶ U) (u : Γ(U, ⊤)ˣ) (P : BT.obj ⟨op U⟩),
        (BT.map k.op.toLoc).toFunctor.map (scale U u P).hom =
          (scale U' (Units.map k.appTop.hom.toMonoidHom u)
            ((BT.map k.op.toLoc).toFunctor.obj P)).hom) ∧
      (∀ (U : Scheme.{0}) (P : BT.obj ⟨op U⟩) (φ : P ⟶ P),
        ∃! u : Γ(U, ⊤)ˣ, (scale U u P).hom = φ) := by
  intro BT
  have : IsCommMonObj (T₁).X := hT.isCommMonObj
  obtain ⟨χ, hχ, -⟩ := exists_splitTorusPoints ℂ (ULift (Fin 1))
  let i₀ : ULift (Fin 1) := ⟨0⟩
  let toG (W : Over S) : Γ(W.left, ⊤)ˣ ≃* (W ⟶ (T₁).X) :=
    { toFun := fun u => (χ W).symm (fun _ => u)
      invFun := fun g => χ W g i₀
      left_inv := fun u => congrFun ((χ W).apply_symm_apply (fun _ => u)) i₀
      right_inv := fun g => by
        apply (χ W).injective
        funext j
        rw [(χ W).apply_symm_apply, Subsingleton.elim j i₀]
      map_mul' := fun u v => by
        change (χ W).symm (fun _ => u * v) = (χ W).symm (fun _ => u) * (χ W).symm (fun _ => v)
        rw [← (χ W).symm.map_mul]
        rfl }
  have toG_nat : ∀ {W' W : Over S} (f : W' ⟶ W) (u : Γ(W.left, ⊤)ˣ),
      f ≫ toG W u = toG W' (Units.map f.left.appTop.hom.toMonoidHom u) := by
    intro W' W f u
    apply (toG W').symm.injective
    rw [MulEquiv.symm_apply_apply]
    change χ W' (f ≫ toG W u) i₀ = _
    rw [hχ]
    congr 1
    exact (toG W).symm_apply_apply u
  exact exists_torusTorsor_autScalingOfPoints T₁ hT (fun U => Γ(U, ⊤)ˣ)
    (fun f => Units.map f.appTop.hom.toMonoidHom) (by intros; simp)
    (by intros; rw [Scheme.Hom.comp_appTop]; apply Units.ext; rfl) toG toG_nat

local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

/-- The two coordinates of an automorphism of a rank-two split torus torsor. -/
theorem exists_torusTorsor_autScalingPair (hT : IsSplitTorusOver T₂) :
    let BT := (quotientStackOver (T₂).X (Over.mk (𝟙 S))).X.toSchPseudofunctor
    ∃ scale : ∀ (U : Scheme.{0}), (Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ) → ∀ P : BT.obj ⟨op U⟩, P ≅ P,
      (∀ (U : Scheme.{0}) (P : BT.obj ⟨op U⟩), (scale U 1 P).hom = 𝟙 P) ∧
      (∀ (U : Scheme.{0}) (u v : (Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ)) (P : BT.obj ⟨op U⟩),
        (scale U (u * v) P).hom = (scale U u P).hom ≫ (scale U v P).hom) ∧
      (∀ (U : Scheme.{0}) (u : (Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ)) {P Q : BT.obj ⟨op U⟩} (f : P ⟶ Q),
        f ≫ (scale U u Q).hom = (scale U u P).hom ≫ f) ∧
      (∀ {U' U : Scheme.{0}} (k : U' ⟶ U) (u : (Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ)) (P : BT.obj ⟨op U⟩),
        (BT.map k.op.toLoc).toFunctor.map (scale U u P).hom =
          (scale U' (Units.map k.appTop.hom.toMonoidHom u.1, Units.map k.appTop.hom.toMonoidHom u.2)
            ((BT.map k.op.toLoc).toFunctor.obj P)).hom) ∧
      (∀ (U : Scheme.{0}) (P : BT.obj ⟨op U⟩) (φ : P ⟶ P),
        ∃! u : (Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ), (scale U u P).hom = φ) := by
  intro BT
  have : IsCommMonObj (T₂).X := hT.isCommMonObj
  obtain ⟨χ, hχ, -⟩ := exists_splitTorusPoints ℂ (ULift (Fin 2))
  let C (U : Scheme.{0}) := Γ(U, ⊤)ˣ × Γ(U, ⊤)ˣ
  let pull {V U : Scheme.{0}} (f : V ⟶ U) : C U →* C V :=
    (Units.map f.appTop.hom.toMonoidHom).prodMap (Units.map f.appTop.hom.toMonoidHom)
  let coord (W : Over S) : (W ⟶ (T₂).X) ≃* C W.left :=
    { toFun := fun g => (χ W g ⟨0⟩, χ W g ⟨1⟩)
      invFun := fun u => (χ W).symm (fun i => if i.down = 0 then u.1 else u.2)
      left_inv := fun g => by
        apply (χ W).injective
        rw [MulEquiv.apply_symm_apply]
        funext i
        obtain ⟨i⟩ := i
        fin_cases i <;> rfl
      right_inv := fun u => by simp
      map_mul' := fun g h => by rw [map_mul]; rfl }
  refine exists_torusTorsor_autScalingOfPoints T₂ hT C (@pull) ?_ ?_ (fun W => (coord W).symm) ?_
  · intro U u
    change (Units.map (Scheme.Hom.appTop (𝟙 U)).hom.toMonoidHom u.1,
      Units.map (Scheme.Hom.appTop (𝟙 U)).hom.toMonoidHom u.2) = u
    simp
  · intro V U W f g u
    unfold pull
    rw [Scheme.Hom.comp_appTop]
    apply Prod.ext <;> apply Units.ext <;> rfl
  · intro W' W f u
    apply (coord W').injective
    rw [MulEquiv.apply_symm_apply]
    change (χ W' (f ≫ (coord W).symm u) ⟨0⟩, χ W' (f ≫ (coord W).symm u) ⟨1⟩) = _
    rw [hχ, hχ]
    exact congrArg (pull f.left) ((coord W).apply_symm_apply u)

end HodgeAtoms.Stack
