module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.geometric_lift_fiber_power
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Component projections of the iterated fiber power, each lying over `p`. -/
private noncomputable def geometricLiftCompData {I T : Scheme.{u}} (p : I ⟶ T) :
    ∀ m : ℕ, { c : Fin m → ((geometricLiftFiberPower p m).left ⟶ I) //
      ∀ i, c i ≫ p = (geometricLiftFiberPower p m).hom }
  | 0 => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1 => by
      letI : Limits.HasBinaryProducts (Over T) :=
        CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
      let prev := geometricLiftCompData p n
      let X := geometricLiftFiberPower p n
      let Y : Over T := Over.mk p
      have hOver : geometricLiftFiberPower p (n + 1) = Limits.prod X Y :=
        geometricLiftFiberPower_succ p n
      let e : (geometricLiftFiberPower p (n + 1)).left ⟶ (Limits.prod X Y).left :=
        (eqToHom hOver).left
      let fst := (Limits.prod.fst (X := X) (Y := Y)).left
      let snd := (Limits.prod.snd (X := X) (Y := Y)).left
      let c : Fin (n + 1) → ((geometricLiftFiberPower p (n + 1)).left ⟶ I) :=
        Fin.lastCases (e ≫ snd) (fun i' => e ≫ fst ≫ prev.1 i')
      refine ⟨c, ?_⟩
      intro i
      have hhom : e ≫ (Limits.prod X Y).hom = (geometricLiftFiberPower p (n + 1)).hom :=
        Over.w (eqToHom hOver)
      have hfst : fst ≫ X.hom = (Limits.prod X Y).hom :=
        Over.w (Limits.prod.fst (X := X) (Y := Y))
      have hsnd : snd ≫ p = (Limits.prod X Y).hom := by
        simpa [snd, Y] using Over.w (Limits.prod.snd (X := X) (Y := Y))
      refine Fin.lastCases ?_ ?_ i
      · simp only [c, Fin.lastCases_last, Category.assoc, hsnd, hhom]
      · intro i'
        simp only [c, Fin.lastCases_castSucc, Category.assoc, prev.2]
        rw [hfst, hhom]

private noncomputable def geometricLiftComp {I T : Scheme.{u}} (p : I ⟶ T) (m : ℕ)
    (i : Fin m) : (geometricLiftFiberPower p m).left ⟶ I :=
  (geometricLiftCompData p m).val i

private theorem geometricLiftComp_comp {I T : Scheme.{u}} (p : I ⟶ T) (m : ℕ) (i : Fin m) :
    geometricLiftComp p m i ≫ p = (geometricLiftFiberPower p m).hom :=
  (geometricLiftCompData p m).property i

private theorem geometricLiftComp_last {I T : Scheme.{u}} (p : I ⟶ T) (n : ℕ) :
    geometricLiftComp p (n + 1) (Fin.last n) =
      (eqToHom (geometricLiftFiberPower_succ p n)).left ≫
        (Limits.prod.snd (X := geometricLiftFiberPower p n) (Y := Over.mk p)).left := by
  let : Limits.HasBinaryProducts (Over T) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  unfold geometricLiftComp geometricLiftCompData
  simp [Fin.lastCases_last]

private theorem geometricLiftComp_castSucc {I T : Scheme.{u}} (p : I ⟶ T) (n : ℕ) (i : Fin n) :
    geometricLiftComp p (n + 1) i.castSucc =
      (eqToHom (geometricLiftFiberPower_succ p n)).left ≫
        (Limits.prod.fst (X := geometricLiftFiberPower p n) (Y := Over.mk p)).left ≫
          geometricLiftComp p n i := by
  let : Limits.HasBinaryProducts (Over T) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  conv_lhs =>
    rw [geometricLiftComp]
    unfold geometricLiftCompData
  simp [Fin.lastCases_castSucc, geometricLiftComp]

/-- A geometric `m`-tuple of lifts induces a map into the iterated fiber power. -/
private noncomputable def geometricLiftTupleData {I T : Scheme.{u}} (p : I ⟶ T)
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ T) :
    ∀ m : ℕ, (σ : Fin m → {f : Spec (.of K) ⟶ I // f ≫ p = g}) →
      { φ : Spec (.of K) ⟶ (geometricLiftFiberPower p m).left //
        φ ≫ (geometricLiftFiberPower p m).hom = g ∧
        ∀ i, φ ≫ geometricLiftComp p m i = (σ i).val }
  | 0, _ => by
      have hOver : geometricLiftFiberPower p 0 = Over.mk (𝟙 T) :=
        geometricLiftFiberPower_zero p
      let eInv : T ⟶ (geometricLiftFiberPower p 0).left := (eqToHom hOver.symm).left
      refine ⟨g ≫ eInv, ?_, fun i => Fin.elim0 i⟩
      have he : eInv ≫ (eqToHom hOver).left = 𝟙 T := by
        simp [eInv]
      have hhom := Over.w (eqToHom hOver)
      have hhom' : (geometricLiftFiberPower p 0).hom = (eqToHom hOver).left := by
        simpa [Over.mk_hom] using hhom.symm
      rw [Category.assoc, hhom', he, Category.comp_id]
  | n + 1, σ => by
      letI : Limits.HasBinaryProducts (Over T) :=
        CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
      let σPrev : Fin n → {f : Spec (.of K) ⟶ I // f ≫ p = g} := fun i => σ i.castSucc
      let prev := geometricLiftTupleData p g n σPrev
      let X := geometricLiftFiberPower p n
      let Y : Over T := Over.mk p
      have hOver : geometricLiftFiberPower p (n + 1) = Limits.prod X Y :=
        geometricLiftFiberPower_succ p n
      let eInv : (Limits.prod X Y).left ⟶ (geometricLiftFiberPower p (n + 1)).left :=
        (eqToHom hOver.symm).left
      let last : Spec (.of K) ⟶ I := (σ (Fin.last n)).val
      have hlast : last ≫ p = g := (σ (Fin.last n)).property
      have hY : Y.hom = p := by simp [Y]
      have hagree : prev.val ≫ X.hom = last ≫ Y.hom := by
        rw [prev.property.1, hY, hlast]
      haveI hBP : Limits.HasBinaryProduct X Y :=
        (CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
          (B := T)).has_limit (Limits.pair X Y)
      let iso := @CategoryTheory.Over.prodLeftIsoPullback Scheme.{u} _ T X Y inferInstance hBP
      let ψ : Spec (.of K) ⟶ (Limits.prod X Y).left :=
        Limits.pullback.lift prev.val last hagree ≫ iso.inv
      refine ⟨ψ ≫ eInv, ?_, ?_⟩
      · have hE : eInv ≫ (geometricLiftFiberPower p (n + 1)).hom = (Limits.prod X Y).hom :=
          Over.w (eqToHom hOver.symm)
        have hsnd : (Limits.prod.snd (X := X) (Y := Y)).left ≫ p = (Limits.prod X Y).hom := by
          simpa [hY] using Over.w (Limits.prod.snd (X := X) (Y := Y))
        have hψsnd : ψ ≫ (Limits.prod.snd (X := X) (Y := Y)).left = last := by
          simp [ψ, iso, Over.prodLeftIsoPullback_inv_snd]
        calc
          (ψ ≫ eInv) ≫ (geometricLiftFiberPower p (n + 1)).hom
            = ψ ≫ (Limits.prod X Y).hom := by rw [Category.assoc, hE]
          _ = ψ ≫ ((Limits.prod.snd (X := X) (Y := Y)).left ≫ p) := by rw [← hsnd]
          _ = (ψ ≫ (Limits.prod.snd (X := X) (Y := Y)).left) ≫ p := (Category.assoc _ _ _).symm
          _ = last ≫ p := by rw [hψsnd]
          _ = g := hlast
      · intro i
        have hcancel : eInv ≫ (eqToHom hOver).left = 𝟙 _ := by
          simp [eInv]
        have hψfst : ψ ≫ (Limits.prod.fst (X := X) (Y := Y)).left = prev.val := by
          simp [ψ, iso, Over.prodLeftIsoPullback_inv_fst]
        have hψsnd : ψ ≫ (Limits.prod.snd (X := X) (Y := Y)).left = last := by
          simp [ψ, iso, Over.prodLeftIsoPullback_inv_snd]
        have hdrop {Z : Scheme.{u}} (rest : (Limits.prod X Y).left ⟶ Z) :
            (ψ ≫ eInv) ≫ ((eqToHom hOver).left ≫ rest) = ψ ≫ rest := by
          rw [Category.assoc, ← Category.assoc eInv, hcancel, Category.id_comp]
        refine Fin.lastCases ?_ ?_ i
        · rw [geometricLiftComp_last, hdrop, hψsnd]
        · intro i'
          rw [geometricLiftComp_castSucc, hdrop, ← Category.assoc, hψfst]
          exact prev.property.2 i'

/-- The geometric lift-count locus is the image of a closed subset of the iterated fiber power.
The diagonal hypotheses provide the closed locus of tuples with pairwise distinct lifts. -/
@[blueprint "geometric_lift_count_as_closed_image"]
theorem geometricLiftCount_as_closed_image {I T : Scheme.{u}} (p : I ⟶ T)
    [IsFinite p]
    (hdiag : IsOpenImmersion (Limits.pullback.diagonal p) ∧
      IsClosedImmersion (Limits.pullback.diagonal p)) (m : ℕ) :
    ∃ C : Set (geometricLiftFiberPower p m).left, IsClosed C ∧
      {s : T | ∃ K : Type u, ∃ hK : Field K,
        letI : Field K := hK
        ∃ hAlg : IsAlgClosed K,
          letI : IsAlgClosed K := hAlg
          ∃ g : Spec (.of K) ⟶ T, g default = s ∧
            Nonempty (Fin m ↪ {σ : Spec (.of K) ⟶ I // σ ≫ p = g})} =
        (geometricLiftFiberPower p m).hom.base '' C := by
  classical
  by_cases hm : m = 0
  · subst hm
    refine ⟨Set.univ, isClosed_univ, ?_⟩
    have himage : (geometricLiftFiberPower p 0).hom.base '' (Set.univ :
        Set (geometricLiftFiberPower p 0).left) = Set.univ := by
      rw [geometricLiftFiberPower_zero]
      change ((𝟙 T : T ⟶ T).base '' Set.univ) = Set.univ
      simp [Scheme.Hom.id_base, ContinuousMap.coe_id]
    rw [himage]
    ext s
    simp only [Set.mem_univ, iff_true]
    let K := AlgebraicClosure (T.residueField s)
    let g : Spec (.of K) ⟶ T :=
      Spec.map (CommRingCat.ofHom (algebraMap (T.residueField s) K)) ≫
        T.fromSpecResidueField s
    refine ⟨K, inferInstance, inferInstance, g, ?_, ?_⟩
    · change (T.fromSpecResidueField s)
        ((Spec.map (CommRingCat.ofHom (algebraMap (T.residueField s) K))).base default) = s
      exact Scheme.fromSpecResidueField_apply s _
    · exact ⟨⟨Fin.elim0, fun i => i.elim0⟩⟩
  · have _hm : m ≠ 0 := hm
    let : IsOpenImmersion (Limits.pullback.diagonal p) := hdiag.1
    let X := (geometricLiftFiberPower p m).left
    let π : X ⟶ T := (geometricLiftFiberPower p m).hom
    let agree (i j : Fin m) : X ⟶ Limits.pullback p p :=
      Limits.pullback.lift (geometricLiftComp p m i) (geometricLiftComp p m j)
        (by rw [geometricLiftComp_comp, geometricLiftComp_comp])
    let incl (i j : Fin m) :=
      Limits.pullback.fst (agree i j) (Limits.pullback.diagonal p)
    let bad : Set X :=
      ⋃ (q : {q : Fin m × Fin m // q.1 ≠ q.2}), Set.range (incl q.1.1 q.1.2)
    have hbad : IsOpen bad :=
      isOpen_iUnion fun q => IsOpenImmersion.isOpen_range (incl q.1.1 q.1.2)
    refine ⟨badᶜ, isClosed_compl_iff.mpr hbad, ?_⟩
    ext s
    constructor
    swap
    · rintro ⟨x, hx, rfl⟩
      let κ := X.residueField x
      let K := AlgebraicClosure κ
      let γ : Spec (.of K) ⟶ X :=
        Spec.map (CommRingCat.ofHom (algebraMap κ K)) ≫ X.fromSpecResidueField x
      let g : Spec (.of K) ⟶ T := γ ≫ π
      have hγ : γ default = x := by
        dsimp only [γ]
        rw [Scheme.Hom.comp_apply]
        exact Scheme.fromSpecResidueField_apply x _
      have hg : g default = π x := by
        dsimp only [g]
        rw [Scheme.Hom.comp_apply, hγ]
      let σ : Fin m → {f : Spec (.of K) ⟶ I // f ≫ p = g} := fun i =>
        ⟨γ ≫ geometricLiftComp p m i, by
          rw [Category.assoc, geometricLiftComp_comp]⟩
      have hinj : Function.Injective σ := by
        intro a b hab
        by_contra hne
        have heq : γ ≫ geometricLiftComp p m a = γ ≫ geometricLiftComp p m b :=
          congrArg Subtype.val hab
        have hcone : γ ≫ agree a b =
            (γ ≫ geometricLiftComp p m a) ≫ Limits.pullback.diagonal p := by
          apply Limits.pullback.hom_ext
          · simp [agree, Limits.pullback.diagonal_fst]
          · simp [agree, Limits.pullback.diagonal_snd, heq]
        let factor :=
          Limits.pullback.lift γ (γ ≫ geometricLiftComp p m a) hcone
        have hfactor : factor ≫ incl a b = γ := by
          dsimp only [incl]
          exact Limits.pullback.lift_fst γ (γ ≫ geometricLiftComp p m a) hcone
        have hxbad : x ∈ bad := by
          refine Set.mem_iUnion.mpr ⟨⟨(a, b), hne⟩, ?_⟩
          refine ⟨factor default, ?_⟩
          calc
            (incl a b) (factor default) = (factor ≫ incl a b) default :=
              (Scheme.Hom.comp_apply _ _ _).symm
            _ = γ default := by rw [hfactor]
            _ = x := hγ
        exact hx hxbad
      exact ⟨K, inferInstance, inferInstance, g, hg, ⟨⟨σ, hinj⟩⟩⟩
    · rintro ⟨K, _, _, g, hg, ⟨e⟩⟩
      let σ : Fin m → {f : Spec (.of K) ⟶ I // f ≫ p = g} := fun i => e i
      let tup := geometricLiftTupleData p g m σ
      let φ : Spec (.of K) ⟶ X := tup.val
      have hφπ : φ ≫ π = g := tup.property.1
      have hφc : ∀ i, φ ≫ geometricLiftComp p m i = (σ i).val := tup.property.2
      let x : X := φ default
      have hxπ : π x = s := by
        calc
          π x = π (φ default) := by dsimp only [x]
          _ = (φ ≫ π) default := (Scheme.Hom.comp_apply _ _ _).symm
          _ = g default := by rw [hφπ]
          _ = s := hg
      have hxC : x ∈ badᶜ := by
        intro hbad
        obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hbad
        let i : Fin m := q.1.1
        let j : Fin m := q.1.2
        have hij : i ≠ j := q.2
        have hsub : Set.range φ ⊆ Set.range (incl i j) := by
          rintro _ ⟨z, rfl⟩
          have hz : z = default := Subsingleton.elim _ _
          simpa [hz, x] using hq
        let l := IsOpenImmersion.lift (incl i j) φ hsub
        have hl : l ≫ incl i j = φ := IsOpenImmersion.lift_fac (incl i j) φ hsub
        have hcomp : incl i j ≫ geometricLiftComp p m i =
            incl i j ≫ geometricLiftComp p m j := by
          have hfst : agree i j ≫ Limits.pullback.fst p p = geometricLiftComp p m i := by
            dsimp only [agree]
            exact Limits.pullback.lift_fst _ _ _
          have hsnd : agree i j ≫ Limits.pullback.snd p p = geometricLiftComp p m j := by
            dsimp only [agree]
            exact Limits.pullback.lift_snd _ _ _
          have hL : incl i j ≫ geometricLiftComp p m i =
              Limits.pullback.snd (agree i j) (Limits.pullback.diagonal p) := by
            calc
              incl i j ≫ geometricLiftComp p m i
                = incl i j ≫ (agree i j ≫ Limits.pullback.fst p p) := by rw [← hfst]
              _ = (incl i j ≫ agree i j) ≫ Limits.pullback.fst p p :=
                  (Category.assoc _ _ _).symm
              _ = (Limits.pullback.snd (agree i j) (Limits.pullback.diagonal p) ≫
                    Limits.pullback.diagonal p) ≫ Limits.pullback.fst p p := by
                  dsimp only [incl]
                  rw [Limits.pullback.condition]
              _ = Limits.pullback.snd (agree i j) (Limits.pullback.diagonal p) ≫
                    (Limits.pullback.diagonal p ≫ Limits.pullback.fst p p) :=
                  Category.assoc _ _ _
              _ = Limits.pullback.snd (agree i j) (Limits.pullback.diagonal p) ≫ 𝟙 I := by
                  rw [Limits.pullback.diagonal_fst]
              _ = Limits.pullback.snd (agree i j) (Limits.pullback.diagonal p) :=
                  Category.comp_id _
          have hR : incl i j ≫ geometricLiftComp p m j =
              Limits.pullback.snd (agree i j) (Limits.pullback.diagonal p) := by
            calc
              incl i j ≫ geometricLiftComp p m j
                = incl i j ≫ (agree i j ≫ Limits.pullback.snd p p) := by rw [← hsnd]
              _ = (incl i j ≫ agree i j) ≫ Limits.pullback.snd p p :=
                  (Category.assoc _ _ _).symm
              _ = (Limits.pullback.snd (agree i j) (Limits.pullback.diagonal p) ≫
                    Limits.pullback.diagonal p) ≫ Limits.pullback.snd p p := by
                  dsimp only [incl]
                  rw [Limits.pullback.condition]
              _ = Limits.pullback.snd (agree i j) (Limits.pullback.diagonal p) ≫
                    (Limits.pullback.diagonal p ≫ Limits.pullback.snd p p) :=
                  Category.assoc _ _ _
              _ = Limits.pullback.snd (agree i j) (Limits.pullback.diagonal p) ≫ 𝟙 I := by
                  rw [Limits.pullback.diagonal_snd]
              _ = Limits.pullback.snd (agree i j) (Limits.pullback.diagonal p) :=
                  Category.comp_id _
          exact hL.trans hR.symm
        have heq : (e i).val = (e j).val := by
          calc
            (e i).val = φ ≫ geometricLiftComp p m i := (hφc i).symm
            _ = (l ≫ incl i j) ≫ geometricLiftComp p m i := by rw [hl]
            _ = l ≫ incl i j ≫ geometricLiftComp p m i := Category.assoc _ _ _
            _ = l ≫ incl i j ≫ geometricLiftComp p m j := by rw [hcomp]
            _ = (l ≫ incl i j) ≫ geometricLiftComp p m j := (Category.assoc _ _ _).symm
            _ = φ ≫ geometricLiftComp p m j := by rw [hl]
            _ = (e j).val := hφc j
        exact hij (e.injective (Subtype.ext heq))
      refine ⟨x, hxC, ?_⟩
      simpa [π] using hxπ

end HodgeAtoms.Stack.IntegralSubstack

end
