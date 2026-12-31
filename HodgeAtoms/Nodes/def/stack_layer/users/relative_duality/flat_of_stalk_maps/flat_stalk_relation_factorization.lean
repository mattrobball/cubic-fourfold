module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.Algebra.Category.Ring.FilteredColimits

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe w

@[blueprint "flat_stalk_relation_factorization"]
theorem flat_stalk_relation_factorization {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} :
    letI : J.HasSheafCompose (forget₂ CommRingCat RingCat.{w}) := inferInstance
    letI : HasWeakSheafify J AddCommGrpCat.{w} := inferInstance
    letI : J.WEqualsLocallyBijective AddCommGrpCat.{w} := inferInstance
    ∀ {R S : Sheaf J CommRingCat.{w}} (α : R ⟶ S)
      {P : ObjectProperty (GrothendieckTopology.Point.{w} J)}
      (hflat : ∀ (p : GrothendieckTopology.Point.{w} J), P p →
        RingHom.Flat (((p.sheafFiber (A := CommRingCat.{w})).map α).hom)),
      let M := (SheafOfModules.pushforward
        ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map α ≫
          (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf S))).obj
        (SheafOfModules.unit (ringCatSheaf S))
      ∀ {U : C} (n : ℕ) (a : Fin n → R.obj.obj (Opposite.op U))
        (s : Fin n → M.val.obj (Opposite.op U)),
        (hrel : ∑ i, a i • s i = 0) →
        ∀ (p : GrothendieckTopology.Point.{w} J), P p →
          ∀ (x : p.fiber.obj U),
            ∃ (V : C) (g : V ⟶ U) (y : p.fiber.obj V),
              p.fiber.map g y = x ∧
                Module.IsTrivialRelation (fun i => R.obj.map g.op (a i))
                  (fun i => M.val.map g.op (s i)) := by
  intro R S α P hflat M U n a s hrel p hp x
  let : Algebra ((p.presheafFiber (A := CommRingCat.{w})).obj R.obj)
      ((p.presheafFiber (A := CommRingCat.{w})).obj S.obj) :=
    ((p.presheafFiber (A := CommRingCat.{w})).map α.hom).hom.toAlgebra
  have hFlatAlg : Module.Flat ((p.presheafFiber (A := CommRingCat.{w})).obj R.obj)
      ((p.presheafFiber (A := CommRingCat.{w})).obj S.obj) := hflat p hp
  have hsmul : ∀ (W : C) (r : R.obj.obj (Opposite.op W)) (t : M.val.obj (Opposite.op W)),
      r • t = (α.hom.app (Opposite.op W) r) * (show S.obj.obj (Opposite.op W) from t) := by
    intro W r t
    rfl
  have hmap : ∀ {W₁ W₂ : C} (f : W₁ ⟶ W₂) (t : M.val.obj (Opposite.op W₂)),
      (show S.obj.obj (Opposite.op W₁) from M.val.map f.op t) =
        S.obj.map f.op (show S.obj.obj (Opposite.op W₂) from t) := by
    intro W₁ W₂ f t
    rfl
  -- Push the relation to the stalk at p
  let a_p : Fin n → (p.presheafFiber (A := CommRingCat.{w})).obj R.obj :=
    fun i => p.toPresheafFiber U x R.obj (a i)
  let s_p : Fin n → (p.presheafFiber (A := CommRingCat.{w})).obj S.obj :=
    fun i => p.toPresheafFiber U x S.obj (s i)
  have hrel_p : ∑ i : Fin n, a_p i • s_p i = 0 := by
    have hrel' : ∑ i : Fin n, (α.hom.app (Opposite.op U) (a i)) *
        (show S.obj.obj (Opposite.op U) from s i) = 0 := hrel
    have h0 := congrArg (p.toPresheafFiber U x S.obj) hrel'
    rw [map_sum, map_zero] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    change ((p.presheafFiber (A := CommRingCat.{w})).map α.hom)
        (p.toPresheafFiber U x R.obj (a i)) * p.toPresheafFiber U x S.obj (s i) =
      p.toPresheafFiber U x S.obj (α.hom.app (Opposite.op U) (a i)) *
        p.toPresheafFiber U x S.obj (s i)
    congr 1
    exact p.toPresheafFiber_naturality_apply α.hom U x (a i)
  -- Apply the equational criterion in the stalk
  obtain ⟨m, b_p, t_p, hs_p, ha_p⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel_p
  -- Helper: finitely many objects in p.fiber.Elements have a common lower bound
  have exists_common_obj_fin : ∀ {k : ℕ} (Z : Fin k → p.fiber.Elements),
      ∃ (W : p.fiber.Elements), Nonempty (∀ j : Fin k, W ⟶ Z j) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Functor.elementsMk p.fiber U x, ⟨fun j => Fin.elim0 j⟩⟩
    | succ k ih =>
      intro Z
      obtain ⟨W₁, ⟨u₁⟩⟩ := ih (fun j => Z j.castSucc)
      let W₂ : p.fiber.Elements :=
        (IsFiltered.max (Opposite.op W₁) (Opposite.op (Z (Fin.last k)))).unop
      let f₁ : W₂ ⟶ W₁ := (IsFiltered.leftToMax (Opposite.op W₁) (Opposite.op (Z (Fin.last k)))).unop
      let f₂ : W₂ ⟶ Z (Fin.last k) :=
        (IsFiltered.rightToMax (Opposite.op W₁) (Opposite.op (Z (Fin.last k)))).unop
      refine ⟨W₂, ⟨fun j => Fin.lastCases f₂ (fun i => f₁ ≫ u₁ i) j⟩⟩
  have exists_common_obj : ∀ {ι : Type} [Fintype ι] (Z : ι → p.fiber.Elements),
      ∃ (W : p.fiber.Elements), Nonempty (∀ j : ι, W ⟶ Z j) := by
    intro ι _ Z
    let e := Fintype.equivFin ι
    obtain ⟨W, ⟨u⟩⟩ := exists_common_obj_fin (fun j => Z (e.symm j))
    exact ⟨W, ⟨fun j => u (e j) ≫ eqToHom (by simp)⟩⟩
  -- Helper: finitely many refinements of a fixed object have a common refinement
  have exists_common_ref_fin : ∀ {k : ℕ} {X₀ : p.fiber.Elements}
      (Z : Fin k → p.fiber.Elements) (f : ∀ j, Z j ⟶ X₀),
      ∃ (W : p.fiber.Elements) (g : W ⟶ X₀),
        Nonempty (∀ j : Fin k, { u : W ⟶ Z j // u ≫ f j = g }) := by
    intro k
    induction k with
    | zero =>
      intro X₀ _ _
      exact ⟨X₀, 𝟙 X₀, ⟨fun j => Fin.elim0 j⟩⟩
    | succ k ih =>
      intro X₀ Z f
      obtain ⟨W₁, g₁, ⟨u₁⟩⟩ := ih (fun j => Z j.castSucc) (fun j => f j.castSucc)
      let W₂ : p.fiber.Elements :=
        (IsFiltered.max (Opposite.op W₁) (Opposite.op (Z (Fin.last k)))).unop
      let a₁ : W₂ ⟶ W₁ := (IsFiltered.leftToMax (Opposite.op W₁) (Opposite.op (Z (Fin.last k)))).unop
      let a₂ : W₂ ⟶ Z (Fin.last k) :=
        (IsFiltered.rightToMax (Opposite.op W₁) (Opposite.op (Z (Fin.last k)))).unop
      let W₃ : p.fiber.Elements :=
        (IsFiltered.coeq (a₁ ≫ g₁).op (a₂ ≫ f (Fin.last k)).op).unop
      let c : W₃ ⟶ W₂ := (IsFiltered.coeqHom (a₁ ≫ g₁).op (a₂ ≫ f (Fin.last k)).op).unop
      have hc : c ≫ a₁ ≫ g₁ = c ≫ a₂ ≫ f (Fin.last k) := by
        have h := IsFiltered.coeq_condition (a₁ ≫ g₁).op (a₂ ≫ f (Fin.last k)).op
        exact congrArg Quiver.Hom.unop h
      refine ⟨W₃, c ≫ a₁ ≫ g₁, ⟨fun j => Fin.lastCases
        ⟨c ≫ a₂, by simpa [Category.assoc] using hc.symm⟩
        (fun i => ⟨c ≫ a₁ ≫ (u₁ i).1, by simp [Category.assoc, (u₁ i).2]⟩) j⟩⟩
  have exists_common_ref : ∀ {ι : Type} [Fintype ι] {X₀ : p.fiber.Elements}
      (Z : ι → p.fiber.Elements) (f : ∀ j, Z j ⟶ X₀),
      ∃ (W : p.fiber.Elements) (g : W ⟶ X₀),
        Nonempty (∀ j : ι, { u : W ⟶ Z j // u ≫ f j = g }) := by
    intro ι _ X₀ Z f
    let e := Fintype.equivFin ι
    obtain ⟨W, g, ⟨u⟩⟩ := exists_common_ref_fin (fun j => Z (e.symm j)) (fun j => f (e.symm j))
    have aux : ∀ {j₁ j₂ : ι} (_ : j₁ = j₂) (v : W ⟶ Z j₁), v ≫ f j₁ = g →
        { v' : W ⟶ Z j₂ // v' ≫ f j₂ = g } := by
      rintro j₁ _ rfl v hv
      exact ⟨v, hv⟩
    exact ⟨W, g, ⟨fun j => aux (e.symm_apply_apply j) (u (e j)).1 (u (e j)).2⟩⟩
  -- Choose lifts for all b_p i k and t_p k
  choose Wb yb b0 hb0 using fun (q : Fin n × Fin m) =>
    p.toPresheafFiber_jointly_surjective (A := CommRingCat.{w}) (P := R.obj) (b_p q.1 q.2)
  choose Wt yt t0 ht0 using fun (k : Fin m) =>
    p.toPresheafFiber_jointly_surjective (A := CommRingCat.{w}) (P := S.obj) (t_p k)
  -- Collect all objects into a single family
  let objFam : Unit ⊕ (Fin n × Fin m) ⊕ Fin m → p.fiber.Elements
    | Sum.inl () => Functor.elementsMk p.fiber U x
    | Sum.inr (Sum.inl q) => Functor.elementsMk p.fiber (Wb q) (yb q)
    | Sum.inr (Sum.inr k) => Functor.elementsMk p.fiber (Wt k) (yt k)
  obtain ⟨E₁, ⟨u₁⟩⟩ := exists_common_obj objFam
  let g₁ : E₁.obj ⟶ U := (u₁ (Sum.inl ())).hom
  have hg₁ : p.fiber.map g₁ E₁.val = x := (u₁ (Sum.inl ())).2
  let b₁ : Fin n → Fin m → R.obj.obj (Opposite.op E₁.obj) := fun i k =>
    R.obj.map (u₁ (Sum.inr (Sum.inl (i, k)))).hom.op (b0 (i, k))
  let t₁ : Fin m → S.obj.obj (Opposite.op E₁.obj) := fun k =>
    S.obj.map (u₁ (Sum.inr (Sum.inr k))).hom.op (t0 k)
  have hb₁ : ∀ i k, p.toPresheafFiber E₁.obj E₁.val R.obj (b₁ i k) = b_p i k := by
    intro i k
    have hw := p.toPresheafFiber_w_apply (u₁ (Sum.inr (Sum.inl (i, k)))).hom E₁.val R.obj (b0 (i, k))
    have h2 : p.fiber.map (u₁ (Sum.inr (Sum.inl (i, k)))).hom E₁.val = yb (i, k) :=
      (u₁ (Sum.inr (Sum.inl (i, k)))).2
    rw [h2] at hw
    exact hw.trans (hb0 (i, k))
  have ht₁ : ∀ k, p.toPresheafFiber E₁.obj E₁.val S.obj (t₁ k) = t_p k := by
    intro k
    have hw := p.toPresheafFiber_w_apply (u₁ (Sum.inr (Sum.inr k))).hom E₁.val S.obj (t0 k)
    have h2 : p.fiber.map (u₁ (Sum.inr (Sum.inr k))).hom E₁.val = yt k :=
      (u₁ (Sum.inr (Sum.inr k))).2
    rw [h2] at hw
    exact hw.trans (ht0 k)
  -- For each i : Fin n, the s-equation holds on a refinement of E₁
  have hs_ref : ∀ i : Fin n, ∃ (Z : p.fiber.Elements) (f : Z ⟶ E₁),
      S.obj.map f.hom.op (S.obj.map g₁.op (s i)) =
        S.obj.map f.hom.op (∑ k : Fin m, α.hom.app (Opposite.op E₁.obj) (b₁ i k) * t₁ k) := by
    intro i
    have heq : p.toPresheafFiber E₁.obj E₁.val S.obj (S.obj.map g₁.op (s i)) =
        p.toPresheafFiber E₁.obj E₁.val S.obj
          (∑ k : Fin m, α.hom.app (Opposite.op E₁.obj) (b₁ i k) * t₁ k) := by
      have lhs : p.toPresheafFiber E₁.obj E₁.val S.obj (S.obj.map g₁.op (s i)) = s_p i := by
        have hw := p.toPresheafFiber_w_apply g₁ E₁.val S.obj (s i)
        rwa [hg₁] at hw
      rw [lhs, hs_p i, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, ht₁ k]
      change ((p.presheafFiber (A := CommRingCat.{w})).map α.hom) (b_p i k) * t_p k = _
      rw [← hb₁ i k]
      congr 1
      exact p.toPresheafFiber_naturality_apply α.hom E₁.obj E₁.val (b₁ i k)
    obtain ⟨Y, f, y, hfy, hEq⟩ := (p.toPresheafFiber_eq_iff' E₁.obj E₁.val _ _).mp heq
    exact ⟨Functor.elementsMk p.fiber Y y, ⟨f, hfy⟩, hEq⟩
  -- For each k : Fin m, the a-equation holds on a refinement of E₁
  have ha_ref : ∀ k : Fin m, ∃ (Z : p.fiber.Elements) (f : Z ⟶ E₁),
      R.obj.map f.hom.op (∑ i : Fin n, R.obj.map g₁.op (a i) * b₁ i k) =
        R.obj.map f.hom.op 0 := by
    intro k
    have heq : p.toPresheafFiber E₁.obj E₁.val R.obj
          (∑ i : Fin n, R.obj.map g₁.op (a i) * b₁ i k) =
        p.toPresheafFiber E₁.obj E₁.val R.obj 0 := by
      rw [map_sum, map_zero, ← ha_p k]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, hb₁ i k]
      congr 1
      have hw := p.toPresheafFiber_w_apply g₁ E₁.val R.obj (a i)
      rwa [hg₁] at hw
    obtain ⟨Y, f, y, hfy, hEq⟩ := (p.toPresheafFiber_eq_iff' E₁.obj E₁.val _ _).mp heq
    exact ⟨Functor.elementsMk p.fiber Y y, ⟨f, hfy⟩, hEq⟩
  choose Zs fs hfs using hs_ref
  choose Za fa hfa using ha_ref
  let Zref : Fin n ⊕ Fin m → p.fiber.Elements
    | Sum.inl i => Zs i
    | Sum.inr k => Za k
  let fref : ∀ idx, Zref idx ⟶ E₁
    | Sum.inl i => fs i
    | Sum.inr k => fa k
  obtain ⟨E₂, g₂, ⟨u₂⟩⟩ := exists_common_ref Zref fref
  refine ⟨E₂.obj, g₂.hom ≫ g₁, E₂.val, ?_, m,
    fun i k => R.obj.map g₂.hom.op (b₁ i k),
    fun k => S.obj.map g₂.hom.op (t₁ k), ?_, ?_⟩
  · rw [Functor.map_comp]
    change p.fiber.map g₁ (p.fiber.map g₂.hom E₂.val) = x
    rw [g₂.2, hg₁]
  · intro i
    have hgi : (u₂ (Sum.inl i)).1.hom ≫ (fs i).hom = g₂.hom :=
      congrArg (fun h => h.hom) (u₂ (Sum.inl i)).2
    have hs_i := congrArg (S.obj.map (u₂ (Sum.inl i)).1.hom.op) (hfs i)
    have hLHS : S.obj.map (g₂.hom ≫ g₁).op (s i) =
        S.obj.map (u₂ (Sum.inl i)).1.hom.op (S.obj.map (fs i).hom.op (S.obj.map g₁.op (s i))) := by
      rw [← hgi, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
      rfl
    have hRHS : S.obj.map (u₂ (Sum.inl i)).1.hom.op
          (S.obj.map (fs i).hom.op (∑ k : Fin m, α.hom.app (Opposite.op E₁.obj) (b₁ i k) * t₁ k)) =
        ∑ k : Fin m, (α.hom.app (Opposite.op E₂.obj) (R.obj.map g₂.hom.op (b₁ i k))) *
          (S.obj.map g₂.hom.op (t₁ k)) := by
      have hcompS : S.obj.map (u₂ (Sum.inl i)).1.hom.op (S.obj.map (fs i).hom.op
            (∑ k : Fin m, α.hom.app (Opposite.op E₁.obj) (b₁ i k) * t₁ k)) =
          S.obj.map g₂.hom.op (∑ k : Fin m, α.hom.app (Opposite.op E₁.obj) (b₁ i k) * t₁ k) := by
        rw [← hgi, op_comp, Functor.map_comp]
        rfl
      rw [hcompS, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]
      congr 1
      exact (NatTrans.naturality_apply α.hom g₂.hom.op (b₁ i k)).symm
    change (show S.obj.obj (Opposite.op E₂.obj) from M.val.map (g₂.hom ≫ g₁).op (s i)) =
      ∑ k : Fin m, (R.obj.map g₂.hom.op (b₁ i k)) • (show M.val.obj (Opposite.op E₂.obj) from S.obj.map g₂.hom.op (t₁ k))
    rw [hmap]
    refine hLHS.trans (hs_i.trans (hRHS.trans ?_))
    refine Finset.sum_congr rfl fun k _ => (hsmul E₂.obj _ _).symm
  · intro k
    have hgk : (u₂ (Sum.inr k)).1.hom ≫ (fa k).hom = g₂.hom :=
      congrArg (fun h => h.hom) (u₂ (Sum.inr k)).2
    have ha_k := congrArg (R.obj.map (u₂ (Sum.inr k)).1.hom.op) (hfa k)
    have hcompR : ∀ z : R.obj.obj (Opposite.op E₁.obj),
        R.obj.map (u₂ (Sum.inr k)).1.hom.op (R.obj.map (fa k).hom.op z) =
          R.obj.map g₂.hom.op z := by
      intro z
      rw [← hgk, op_comp, Functor.map_comp]
      rfl
    rw [hcompR, hcompR, map_sum, map_zero] at ha_k
    refine Eq.trans ?_ ha_k
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, op_comp, Functor.map_comp]
    rfl

end HodgeAtoms
