module

public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_trivial_extension_thickening
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.thickening_etale_lift_object
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans TensorProduct

universe u

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory

/-- Uniqueness of étale lifts of a stack point along a square-zero thickening: if two lifts
`(x₁, β₁)` and `(x₂, β₂)` of `y` on `T` agree together with their 2-cells after restriction along
a square-zero thickening `j : T₀ ⟶ T`, then they are equal on `T` together with their 2-cells. -/
theorem etaleStackPoint_lift_unique {A : Scheme.{u}} {Z : StackInGroupoids.{u}}
    (w : StackInGroupoids.Hom (Stack.schemeStack A) Z)
    (hw : Stack.IsRepresentableWith (Stack.HoldsViaSome @Etale) w)
    {T₀ T : Scheme.{u}} (j : T₀ ⟶ T)
    (hj : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening j)
    (y : Z.toSchPseudofunctor.obj (.mk (op T)))
    (x₁ x₂ : (Stack.schemeStack A).toSchPseudofunctor.obj (.mk (op T)))
    (β₁ : (w.app (.mk (op T))).toFunctor.obj x₁ ≅ y)
    (β₂ : (w.app (.mk (op T))).toFunctor.obj x₂ ≅ y)
    (hx : ((Stack.schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x₁ =
      ((Stack.schemeStack A).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj x₂)
    (hβ : (w.naturality j.op.toLoc).hom.toNatTrans.app x₁ ≫
        (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map β₁.hom =
      (w.app (.mk (op T₀))).toFunctor.map (eqToHom hx) ≫
        (w.naturality j.op.toLoc).hom.toNatTrans.app x₂ ≫
        (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map β₂.hom) :
    ∃ h : x₁ = x₂,
      β₁.hom = (w.app (.mk (op T))).toFunctor.map (eqToHom h) ≫ β₂.hom := by
  let i : (Stack.schemeStack T).toSchPseudofunctor.obj (.mk (op T)) :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T)).symm (𝟙 T)
  obtain ⟨t, ⟨c⟩⟩ : ∃ t : (Stack.schemeStack T).toSchPseudofunctor.StrongTrans Z.toSchPseudofunctor,
      Nonempty ((t.app (.mk (op T))).toFunctor.obj i ≅ y) :=
    ⟨(TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T Z).inverse.obj y,
      ⟨(TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T Z).counitIso.app y⟩⟩
  obtain ⟨R, hR⟩ := ((Stack.isRepresentableWith_iff w).1 hw).2.2 T t
  let P₁ : CategoricalPullback (w.app (.mk (op T))).toFunctor (t.app (.mk (op T))).toFunctor :=
    ⟨x₁, i, β₁ ≪≫ c.symm⟩
  let P₂ : CategoricalPullback (w.app (.mk (op T))).toFunctor (t.app (.mk (op T))).toFunctor :=
    ⟨x₂, i, β₂ ≪≫ c.symm⟩
  have := R.isEquivalence (op T)
  obtain ⟨s₁, ⟨m₁⟩⟩ : ∃ s₁ : R.space.obj (op T), Nonempty (R.objOf s₁ ≅ P₁) := by
    refine ⟨((R.equiv (op T)).objPreimage P₁).down.as, ⟨?_⟩⟩
    rw [R.objOf_eq]
    exact (R.equiv (op T)).objObjPreimageIso P₁
  obtain ⟨s₂, ⟨m₂⟩⟩ : ∃ s₂ : R.space.obj (op T), Nonempty (R.objOf s₂ ≅ P₂) := by
    refine ⟨((R.equiv (op T)).objPreimage P₂).down.as, ⟨?_⟩⟩
    rw [R.objOf_eq]
    exact (R.equiv (op T)).objObjPreimageIso P₂
  have hbase : ∀ (s : R.space.obj (op T))
      (P : CategoricalPullback (w.app (.mk (op T))).toFunctor (t.app (.mk (op T))).toFunctor),
      P.snd = i → (R.objOf s ≅ P) → R.toBase.app (op T) s = 𝟙 T := by
    intro s P hPsnd m
    rw [Stack.SpaceRep.toBase_app]
    have hm : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T) (R.objOf s).snd =
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op T) P.snd :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) m.hom.snd
    rw [hm, hPsnd]
    simp only [i, Equiv.apply_symm_apply]
  have hs₁ : R.toBase.app (op T) s₁ = 𝟙 T := hbase s₁ P₁ rfl m₁
  have hs₂ : R.toBase.app (op T) s₂ = 𝟙 T := hbase s₂ P₂ rfl m₂
  let M := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} w t j.op
  have n₁ : R.objOf (R.space.map j.op s₁) ≅ M.obj (R.objOf s₁) := by
    rw [R.objOf_eq, R.objOf_eq]
    exact (R.naturality j.op).app ⟨⟨s₁⟩⟩
  have n₂ : R.objOf (R.space.map j.op s₂) ≅ M.obj (R.objOf s₂) := by
    rw [R.objOf_eq, R.objOf_eq]
    exact (R.naturality j.op).app ⟨⟨s₂⟩⟩
  let isoM : M.obj P₁ ≅ M.obj P₂ :=
    { hom :=
        { fst := eqToHom hx
          snd := 𝟙 _
          w := by
            have htwo : ∀ (P : CategoricalPullback (w.app (.mk (op T))).toFunctor
                (t.app (.mk (op T))).toFunctor),
                (M.obj P).iso.hom =
                  (w.naturality j.op.toLoc).hom.toNatTrans.app P.fst ≫
                    (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map P.iso.hom ≫
                    (t.naturality j.op.toLoc).inv.toNatTrans.app P.snd := fun P => by
              dsimp [M, TauCeti.Stack.twoFiberProduct.map]
              simp
            rw [htwo P₁, htwo P₂]
            change (w.app (.mk (op T₀))).toFunctor.map (eqToHom hx) ≫
                ((w.naturality j.op.toLoc).hom.toNatTrans.app x₂ ≫
                  (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (β₂.hom ≫ c.inv) ≫
                  (t.naturality j.op.toLoc).inv.toNatTrans.app i) =
              ((w.naturality j.op.toLoc).hom.toNatTrans.app x₁ ≫
                (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (β₁.hom ≫ c.inv) ≫
                (t.naturality j.op.toLoc).inv.toNatTrans.app i) ≫
              (t.app (.mk (op T₀))).toFunctor.map (𝟙 _)
            rw [CategoryTheory.Functor.map_id]
            erw [Category.comp_id]
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
            simp only [← Category.assoc]
            rw [hβ]
            simp only [Category.assoc] }
      inv :=
        { fst := eqToHom hx.symm
          snd := 𝟙 _
          w := by
            have htwo : ∀ (P : CategoricalPullback (w.app (.mk (op T))).toFunctor
                (t.app (.mk (op T))).toFunctor),
                (M.obj P).iso.hom =
                  (w.naturality j.op.toLoc).hom.toNatTrans.app P.fst ≫
                    (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map P.iso.hom ≫
                    (t.naturality j.op.toLoc).inv.toNatTrans.app P.snd := fun P => by
              dsimp [M, TauCeti.Stack.twoFiberProduct.map]
              simp
            rw [htwo P₁, htwo P₂]
            change (w.app (.mk (op T₀))).toFunctor.map (eqToHom hx.symm) ≫
                ((w.naturality j.op.toLoc).hom.toNatTrans.app x₁ ≫
                  (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (β₁.hom ≫ c.inv) ≫
                  (t.naturality j.op.toLoc).inv.toNatTrans.app i) =
              ((w.naturality j.op.toLoc).hom.toNatTrans.app x₂ ≫
                (Z.toSchPseudofunctor.map j.op.toLoc).toFunctor.map (β₂.hom ≫ c.inv) ≫
                (t.naturality j.op.toLoc).inv.toNatTrans.app i) ≫
              (t.app (.mk (op T₀))).toFunctor.map (𝟙 _)
            rw [CategoryTheory.Functor.map_id]
            erw [Category.comp_id]
            rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
            simp only [Category.assoc]
            rw [← Category.assoc ((w.naturality j.op.toLoc).hom.toNatTrans.app x₁), hβ]
            simp only [Category.assoc]
            rw [← Category.assoc ((w.app (.mk (op T₀))).toFunctor.map (eqToHom hx.symm)),
              ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
              CategoryTheory.Functor.map_id, Category.id_comp] }
      hom_inv_id := by ext <;> exact Discrete.hom_eq
      inv_hom_id := by ext <;> exact Discrete.hom_eq }
  have hresIso : R.objOf (R.space.map j.op s₁) ≅ R.objOf (R.space.map j.op s₂) :=
    n₁ ≪≫ M.mapIso m₁ ≪≫ isoM ≪≫ (M.mapIso m₂).symm ≪≫ n₂.symm
  have hres : R.space.map j.op s₁ = R.space.map j.op s₂ := by
    have := R.isEquivalence (op T₀)
    rw [R.objOf_eq, R.objOf_eq] at hresIso
    exact Pseudofunctor.ofPresheaf.eq_of_hom ((R.equiv (op T₀)).preimageIso hresIso).hom
  let q : (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶ AlgSpace.ofScheme.obj T :=
    ObjectProperty.homMk R.toBase
  have hsEq : s₁ = s₂ := by
    have hbij := (HodgeAtoms.thickeningEtaleSectionBijective j hj
      ⟨R.space, R.isAlgebraicSpace⟩ q hR).1
    exact congrArg Subtype.val (hbij (a₁ := ⟨s₁, hs₁⟩) (a₂ := ⟨s₂, hs₂⟩)
      (Subtype.ext hres))
  let e : P₁ ≅ P₂ := m₁.symm ≪≫ eqToIso (congrArg R.objOf hsEq) ≪≫ m₂
  have hxEq : x₁ = x₂ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) (op T)).injective
      (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj A) e.hom.fst)
  refine ⟨hxEq, ?_⟩
  have hfst : e.hom.fst = eqToHom hxEq := Discrete.hom_eq
  have hsnd : e.hom.snd = 𝟙 i := Discrete.hom_eq
  have hw := e.hom.w
  rw [hfst, hsnd, CategoryTheory.Functor.map_id, Category.comp_id] at hw
  change (w.app (.mk (op T))).toFunctor.map (eqToHom hxEq) ≫ (β₂.hom ≫ c.inv) =
    β₁.hom ≫ c.inv at hw
  rw [← Category.assoc] at hw
  exact (cancel_mono c.inv).mp hw.symm

/-- For any commutative `R`-algebra `B`, ideal `I ≤ B`, and monoid `M`, the quotient map
`(B ⧸ I ^ 2) ⊗[R] MonoidAlgebra R M →ₐ[R] (B ⧸ I) ⊗[R] MonoidAlgebra R M` is surjective with
square-zero kernel, so its `Spec.map` is a square-zero thickening. -/
theorem specMap_monoidAlgebra_tensor_thickening {R : Type u} [CommRing R]
    {B : Type u} [CommRing B] [Algebra R B] (I : Ideal B) (M : Type u) [CommMonoid M] :
    let π : ((B ⧸ I ^ 2) ⊗[R] MonoidAlgebra R M) →ₐ[R] ((B ⧸ I) ⊗[R] MonoidAlgebra R M) :=
      Algebra.TensorProduct.map
        (Ideal.Quotient.factorₐ R (Ideal.pow_le_self (by norm_num : 2 ≠ 0)))
        (AlgHom.id R (MonoidAlgebra R M))
    Function.Surjective π ∧
    (∀ x y, π x = 0 → π y = 0 → x * y = 0) ∧
    HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
      (Spec.map (CommRingCat.ofHom π.toRingHom)) := by
  intro π
  let q : (B ⧸ I ^ 2) →ₐ[R] (B ⧸ I) :=
    Ideal.Quotient.factorₐ R (Ideal.pow_le_self (by norm_num : 2 ≠ 0))
  have hqSurj : Function.Surjective q := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk (I ^ 2) b, rfl⟩
  have hqSq : ∀ a b : B ⧸ I ^ 2, q a = 0 → q b = 0 → a * b = 0 := by
    intro a b ha hb
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hx : x ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp ha
    have hy : y ∈ I := (Ideal.Quotient.eq_zero_iff_mem).mp hb
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, sq]
    exact Ideal.mul_mem_mul hx hy
  have hSurj : Function.Surjective π := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨x₁, rfl⟩ := h₁
      obtain ⟨x₂, rfl⟩ := h₂
      exact ⟨x₁ + x₂, map_add π x₁ x₂⟩
    | tmul a f =>
      obtain ⟨b, rfl⟩ := hqSurj a
      exact ⟨b ⊗ₜ[R] f, rfl⟩
  have hcoeff : ∀ (x : (B ⧸ I ^ 2) ⊗[R] MonoidAlgebra R M) (m : M),
      TauCeti.Comodule.tensorCoeffEquiv R M (B ⧸ I) (π x) m =
        q (TauCeti.Comodule.tensorCoeffEquiv R M (B ⧸ I ^ 2) x m) := by
    intro x m
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | tmul a f =>
      change TauCeti.Comodule.tensorCoeffEquiv R M (B ⧸ I) (q a ⊗ₜ[R] f) m = _
      rw [TauCeti.Comodule.tensorCoeffEquiv_tmul, TauCeti.Comodule.tensorCoeffEquiv_tmul]
      simp [Finsupp.mapRange_apply, map_smul]
  have hExpand : ∀ (x : (B ⧸ I ^ 2) ⊗[R] MonoidAlgebra R M),
      x = (TauCeti.Comodule.tensorCoeffEquiv R M (B ⧸ I ^ 2) x).sum
        (fun m a => a ⊗ₜ[R] MonoidAlgebra.single m (1 : R)) := by
    intro x
    apply (TauCeti.Comodule.tensorCoeffEquiv R M (B ⧸ I ^ 2)).injective
    have h1 := (TauCeti.Comodule.tensorCoeffEquiv R M (B ⧸ I ^ 2) x).sum_single
    conv_lhs => rw [← h1]
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← TauCeti.Comodule.tensorCoeffEquiv_symm_single, LinearEquiv.apply_symm_apply]
  have hSq : ∀ x y, π x = 0 → π y = 0 → x * y = 0 := by
    intro x y hx hy
    have hx' : ∀ m, q (TauCeti.Comodule.tensorCoeffEquiv R M (B ⧸ I ^ 2) x m) = 0 := fun m => by
      rw [← hcoeff x m, hx, map_zero, Finsupp.zero_apply]
    have hy' : ∀ n, q (TauCeti.Comodule.tensorCoeffEquiv R M (B ⧸ I ^ 2) y n) = 0 := fun n => by
      rw [← hcoeff y n, hy, map_zero, Finsupp.zero_apply]
    rw [hExpand x, hExpand y, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, hqSq _ _ (hx' m) (hy' n), TensorProduct.zero_tmul]
  exact ⟨hSurj, hSq, (specMap_thickening_of_sq_zero (CommRingCat.ofHom π.toRingHom) hSurj hSq).1⟩

/-- Over an affine open `jS : Spec R ⟶ S`, the base-changed split torus
`(Over.pullback jS).mapGrp.obj (splitTorusOver S ι)` is canonically isomorphic as a group scheme
over `Spec R` to `TauCeti.SplitTorus.groupScheme R ι`. -/
def splitTorusBaseChangeIso {S : Scheme.{u}} {R : Type u} [CommRing R]
    (jS : Spec (CommRingCat.of R) ⟶ S) (ι : Type u) [Finite ι] :
    (Over.pullback jS).mapGrp.obj (splitTorusOver S ι) ≅
      TauCeti.SplitTorus.groupScheme R ι :=
  let e1 : (Over.pullback jS).mapGrp.obj (splitTorusOver S ι) ≅
      (Over.pullback jS).mapGrp.obj
        ((Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
          (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι)) :=
    eqToIso (congrArg ((Over.pullback jS).mapGrp.obj) (splitTorusOver_def S ι))
  let e2 : (Over.pullback jS).mapGrp.obj
        ((Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
          (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι)) ≅
      (Over.pullback (jS ≫ specULiftZIsTerminal.from S)).mapGrp.obj
        (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι) :=
    (Functor.mapGrpCompIso (F := Over.pullback (specULiftZIsTerminal.from S))
      (G := Over.pullback jS)).symm.app (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι) ≪≫
    (Functor.mapGrpNatIso (Over.pullbackComp jS (specULiftZIsTerminal.from S)).symm).app
      (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι)
  let e3 : (Over.pullback (jS ≫ specULiftZIsTerminal.from S)).mapGrp.obj
        (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι) ≅
      splitTorusOver (Spec (CommRingCat.of R)) ι :=
    eqToIso (congrArg (fun f => (Over.pullback f).mapGrp.obj
        (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι))
      (specULiftZIsTerminal.hom_ext _ _)) ≪≫
    eqToIso (splitTorusOver_def (Spec (CommRingCat.of R)) ι).symm
  e1 ≪≫ e2 ≪≫ e3 ≪≫ splitTorusOverSpecIso R ι

end HodgeAtoms
