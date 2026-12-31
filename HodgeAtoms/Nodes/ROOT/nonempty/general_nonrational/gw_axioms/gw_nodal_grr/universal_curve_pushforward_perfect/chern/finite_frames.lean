module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import StacksFrontier.CategoryTheory.Sites.Modules.FiniteLocallyFreeOfRankExtension
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RankDecomposition
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CokernelFinitePresentation

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace HodgeAtoms.Stack

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}

/-- If an epimorphism of sheaves of modules over a sheaf of commutative rings maps a finite free
module onto a free module on an infinite set, then over every object the rings of sections vanish on a
covering. -/
theorem exists_sieve_subsingleton_of_epi_free {R : Sheaf J CommRingCat.{w}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {T : C} {K I : Type w} [Finite K] [Infinite I]
    (g : SheafOfModules.free (R := TauCeti.SheafOfModules.ringCatSheaf R) K ⟶
      SheafOfModules.free I) (hg : Epi g) :
    ∃ S : Sieve T, S ∈ J T ∧ ∀ ⦃Z : C⦄ (h : Z ⟶ T), S h →
      Subsingleton ((TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (op Z)) := by
  classical
  have := hg
  let R' := TauCeti.SheafOfModules.ringCatSheaf R
  have := Fintype.ofFinite K
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq I (Nat.card K + 1)
  -- Maps out of a free module are determined by the basis, and can be given on it.
  have hom_ext {A : Type w} {X : SheafOfModules.{w} R'} (a b : SheafOfModules.free A ⟶ X)
      (h : ∀ i, SheafOfModules.ιFree i ≫ a = SheafOfModules.ιFree i ≫ b) : a = b :=
    Sigma.hom_ext _ _ h
  let desc {A : Type w} {X : SheafOfModules.{w} R'} (a : A → (SheafOfModules.unit R' ⟶ X)) :
      SheafOfModules.free (R := R') A ⟶ X := Sigma.desc a
  have ι_desc {A : Type w} {X : SheafOfModules.{w} R'} (a : A → (SheafOfModules.unit R' ⟶ X))
      (i : A) : SheafOfModules.ιFree i ≫ desc a = a i := Sigma.ι_desc a i
  let ι (k : s) : SheafOfModules.unit R' ⟶ SheafOfModules.free (R := R') s :=
    SheafOfModules.ιFree k
  let π (k : s) : SheafOfModules.free (R := R') s ⟶ SheafOfModules.unit R' :=
    desc (fun j => if j = k then 𝟙 _ else 0)
  let ιK (k : K) : SheafOfModules.unit R' ⟶ SheafOfModules.free (R := R') K :=
    SheafOfModules.ιFree k
  let πK (k : K) : SheafOfModules.free (R := R') K ⟶ SheafOfModules.unit R' :=
    desc (fun j => if j = k then 𝟙 _ else 0)
  have hπK (j k : K) : ιK j ≫ πK k = if j = k then 𝟙 _ else 0 := ι_desc _ j
  have hsum : ∑ k : K, πK k ≫ ιK k = 𝟙 (SheafOfModules.free (R := R') K) := by
    refine hom_ext _ _ fun j => ?_
    refine (Preadditive.comp_sum _ _ _).trans ?_
    refine (Finset.sum_eq_single j (fun k _ hk => ?_)
      (fun h => absurd (Finset.mem_univ j) h)).trans ?_
    · change ιK j ≫ πK k ≫ ιK k = 0
      rw [← Category.assoc, hπK, if_neg (Ne.symm hk), zero_comp]
    · change ιK j ≫ πK j ≫ ιK j = ιK j ≫ 𝟙 _
      rw [← Category.assoc, hπK, if_pos rfl, Category.id_comp, Category.comp_id]
  -- A retraction of `free I` onto the summands indexed by `s`.
  let r : SheafOfModules.free (R := R') I ⟶ SheafOfModules.free (R := R') s :=
    desc (fun i => if h : i ∈ s then ι ⟨i, h⟩ else 0)
  let m : SheafOfModules.free (R := R') s ⟶ SheafOfModules.free (R := R') I :=
    desc (fun k => SheafOfModules.ιFree k.1)
  have hmr : m ≫ r = 𝟙 _ := by
    refine hom_ext _ _ fun k => ?_
    have hm : SheafOfModules.ιFree k ≫ m = SheafOfModules.ιFree (R := R') k.1 := ι_desc _ k
    have hr : SheafOfModules.ιFree (R := R') k.1 ≫ r = if h : k.1 ∈ s then ι ⟨k.1, h⟩ else 0 :=
      ι_desc _ k.1
    rw [← Category.assoc, hm, hr, dif_pos k.2, Category.comp_id]
  have : IsSplitEpi r := IsSplitEpi.mk' ⟨m, hmr⟩
  let G := g ≫ r
  -- The basis sections of `free s` lift locally along `G`.
  have hlift (k : s) := Stacks.SheafOfModules.EpiMono.exists_covering_of_epi G
    ((ι k).val.app (op T) (1 : R'.obj.obj (op T)))
  choose S hS hS' using hlift
  have hinf : Finset.univ.inf S ∈ J T :=
    Finset.inf_induction (p := fun S' => S' ∈ J T) (J.top_mem T)
      (fun _ ha _ hb => J.intersection_covering ha hb) (fun k _ => hS k)
  refine ⟨_, hinf, fun Z h hh => ?_⟩
  have ht (k : s) := hS' k h (Finset.inf_le (f := S) (Finset.mem_univ k) _ hh)
  choose t ht using ht
  let t' (k : s) : (SheafOfModules.free (R := R') K).val.obj (op Z) := t k
  let : CommRing (R'.obj.obj (op Z)) := inferInstanceAs (CommRing (R.obj.obj (op Z)))
  by_contra hA
  rw [not_subsingleton_iff_nontrivial] at hA
  -- Then there is a surjection from `A ^ K` onto `A ^ s`, which is too large.
  have hιt (k : s) : G.val.app (op Z) (t' k) = (ι k).val.app (op Z) (1 : R'.obj.obj (op Z)) := by
    refine (ht k).trans ?_
    refine (PresheafOfModules.naturality_apply (ι k).val h.op (1 : R'.obj.obj (op T))).symm.trans ?_
    exact congrArg _ (map_one (R'.obj.map h.op).hom)
  have hlin (M N : SheafOfModules.{w} R') (f : M ⟶ N) (a : R'.obj.obj (op Z))
      (x : M.val.obj (op Z)) : f.val.app (op Z) (a • x) = a • f.val.app (op Z) x :=
    (f.val.app (op Z)).hom.map_smul a x
  let v (k : K) : (SheafOfModules.free (R := R') K).val.obj (op Z) :=
    (ιK k).val.app (op Z) (1 : R'.obj.obj (op Z))
  let c (x : (SheafOfModules.free (R := R') K).val.obj (op Z)) (k : K) : R'.obj.obj (op Z) :=
    (πK k).val.app (op Z) x
  let ψ : (K → R'.obj.obj (op Z)) →ₗ[R'.obj.obj (op Z)] (s → R'.obj.obj (op Z)) :=
    LinearMap.pi fun j =>
      (((π j).val.app (op Z)).hom).comp
        (((G.val.app (op Z)).hom).comp (Fintype.linearCombination (R'.obj.obj (op Z)) v))
  have hcoord (x : (SheafOfModules.free (R := R') K).val.obj (op Z)) :
      Fintype.linearCombination (R'.obj.obj (op Z)) v (c x) = x := by
    have h1 (k : K) : (πK k ≫ ιK k).val.app (op Z) x = c x k • v k := by
      refine Eq.trans ?_ (hlin _ _ (ιK k) _ (1 : R'.obj.obj (op Z)))
      exact congrArg _ (mul_one (c x k)).symm
    let ev : (SheafOfModules.free (R := R') K ⟶ SheafOfModules.free K) →+
        (SheafOfModules.free (R := R') K).val.obj (op Z) :=
      { toFun := fun f => f.val.app (op Z) x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have h2 := map_sum ev (fun k => πK k ≫ ιK k) Finset.univ
    rw [hsum] at h2
    rw [Fintype.linearCombination_apply]
    exact (Finset.sum_congr rfl fun k _ => (h1 k).symm).trans h2.symm
  have hπι (j k : s) : (π j).val.app (op Z) ((ι k).val.app (op Z) (1 : R'.obj.obj (op Z))) =
      (if k = j then (1 : R'.obj.obj (op Z)) else 0) := by
    have h1 : ι k ≫ π j = if k = j then 𝟙 _ else 0 := ι_desc _ k
    have h2 := congrArg (fun f => f.val.app (op Z) (1 : R'.obj.obj (op Z))) h1
    refine h2.trans ?_
    split_ifs <;> rfl
  have hterm (i j : s) : ((π i).val.app (op Z)).hom (((G.val.app (op Z)).hom) (t' j)) =
      (if j = i then (1 : R'.obj.obj (op Z)) else 0) :=
    (congrArg _ (hιt j)).trans (hπι i j)
  have hψ : Function.Surjective ψ := by
    intro y
    let x : (SheafOfModules.free (R := R') K).val.obj (op Z) := ∑ j : s, y j • t' j
    refine ⟨c x, funext fun i => ?_⟩
    change ((π i).val.app (op Z)).hom (((G.val.app (op Z)).hom)
      (Fintype.linearCombination (R'.obj.obj (op Z)) v (c x))) = y i
    rw [hcoord x]
    simp only [x, map_sum, map_smul]
    refine (Finset.sum_eq_single i (fun j _ hj => ?_)
      (fun h => absurd (Finset.mem_univ i) h)).trans ?_
    · rw [hterm, if_neg hj]
      exact mul_zero (y j)
    · rw [hterm, if_pos rfl]
      exact mul_one (y i)
  have hcard := card_le_of_surjective (R'.obj.obj (op Z)) ψ hψ
  rw [Fintype.card_coe, hs, Nat.card_eq_fintype_card] at hcard
  omega

variable {R : Sheaf J CommRingCat.{w}} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w}]
  [∀ V : C, (J.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A finite locally free sheaf of modules over a sheaf of commutative rings is, over a covering
family of every object, a coproduct of finitely many copies of the structure sheaf. -/
theorem exists_cover_isColimitCofan_of_isFiniteLocallyFree
    (M : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R))
    (hM : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf R) M) (U : C) :
    ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ U), Sieve.ofArrows V f ∈ J U ∧
      ∀ i, ∃ (n : ℕ) (ι : Fin n →
        (SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf R).over (V i)) ⟶ M.over (V i))),
        Nonempty (IsColimit (Cofan.mk _ ι)) := by
  classical
  let R' := TauCeti.SheafOfModules.ringCatSheaf R
  have : M.IsLocallyFree := hM.1
  have : M.IsFinitePresentation := hM.2
  obtain ⟨q, hq⟩ := SheafOfModules.IsLocallyFree.exists_isLocallyFreeData (M := M)
  obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  -- Objects mapping to both covers have the frames on a further cover.
  have key (Z : C) (i : q.I) (a : Z ⟶ q.X i) (j : p.I) (b : Z ⟶ p.X j) :
      ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ Z), Sieve.ofArrows V f ∈ J Z ∧
        ∀ i, ∃ (n : ℕ) (ι : Fin n → (SheafOfModules.unit (R'.over (V i)) ⟶ M.over (V i))),
          Nonempty (IsColimit (Cofan.mk _ ι)) := by
    let π : SheafOfModules.free (q.generators i).I ⟶ M.over (q.X i) := (q.generators i).π
    have : IsIso π := hq.isIso i
    let e : SheafOfModules.free (R := R'.over Z) (q.generators i).I ≅ M.over Z :=
      Stacks.SheafOfModules.freeIsoOverMap M a _ (asIso π)
    by_cases hI : Finite (q.generators i).I
    · have := Fintype.ofFinite (q.generators i).I
      let φ : (∐ fun _ : Fin (Fintype.card (q.generators i).I) =>
          SheafOfModules.unit (R'.over Z)) ≅ M.over Z :=
        Sigma.whiskerEquiv (g := fun _ : (q.generators i).I => SheafOfModules.unit (R'.over Z))
          (Fintype.equivFin (q.generators i).I).symm (fun _ => Iso.refl _) ≪≫ e
      refine ⟨PUnit, fun _ => Z, fun _ => 𝟙 Z, ?_, fun _ => ⟨_,
        fun k => Sigma.ι (fun _ : Fin (Fintype.card (q.generators i).I) =>
          SheafOfModules.unit (R'.over Z)) k ≫ φ.hom,
        ⟨IsColimit.ofIsoColimit (coproductIsCoproduct _) (Cocone.ext φ (fun _ => rfl))⟩⟩⟩
      refine J.superset_covering (fun Y g _ => ?_) (J.top_mem Z)
      simpa using Sieve.downward_closed _
        (Sieve.ofArrows_mk (fun _ : PUnit.{max u v + 1} => Z) (fun _ => 𝟙 Z) PUnit.unit) g
    · rw [not_finite_iff_infinite] at hI
      have : Finite (p.generators j).I := (hp.isFiniteType j).finite
      have : PreservesColimitsOfSize.{w, w} (SheafOfModules.overMap.{w} R' b) :=
        Stacks.SheafOfModules.overMap_preservesColimits R' b
      have : (SheafOfModules.overMap.{w} R' b).PreservesEpimorphisms :=
        Stacks.SheafOfModules.LocalCokernel.overMap_preservesEpimorphisms b
      let πp : SheafOfModules.free (p.generators j).I ⟶ M.over (p.X j) := (p.generators j).π
      have : Epi πp := (p.generators j).epi
      let e' : SheafOfModules.free (R := R'.over Z) (p.generators j).I ⟶ M.over Z :=
        (SheafOfModules.mapFreeIso (SheafOfModules.overMap R' b) (p.generators j).I
          (SheafOfModules.overMapUnitIso b).symm).hom ≫ (SheafOfModules.overMap R' b).map πp ≫
          ((SheafOfModules.overFunctorMap R' b).app M).hom
      have : Epi e' := by
        have : Epi ((SheafOfModules.overMap R' b).map πp) := inferInstance
        exact epi_comp _ _
      let g : SheafOfModules.free (R := R'.over Z) (p.generators j).I ⟶
          SheafOfModules.free (q.generators i).I := e' ≫ e.inv
      have : Epi g := epi_comp _ _
      obtain ⟨S, hS, hsub⟩ := exists_sieve_subsingleton_of_epi_free (R := R.over Z)
        (J := J.over Z) (T := Over.mk (𝟙 Z)) g this
      refine ⟨Σ W : Over Z, { h : W ⟶ Over.mk (𝟙 Z) // S h }, fun x => x.1.left,
        fun x => x.1.hom, ?_, fun x => ?_⟩
      · refine J.superset_covering (fun Y a ha => ?_) ((J.mem_over_iff S).mp hS)
        have h1 := (Sieve.overEquiv_iff S a).mp ha
        have h2 := Sieve.ofArrows_mk (fun x : Σ W : Over Z, { h : W ⟶ Over.mk (𝟙 Z) // S h } =>
          x.1.left) (fun x => x.1.hom) ⟨_, _, h1⟩
        simpa using h2
      · have hzero (V : (Over x.1.left)ᵒᵖ) :
            Subsingleton ((R'.over x.1.left).obj.obj V) := by
          have : Subsingleton (R'.obj.obj (op x.1.left)) := hsub x.2.1 x.2.2
          exact (R'.obj.map V.unop.hom.op).hom.codomain_trivial
        have hz : IsZero (M.over x.1.left) :=
          TauCeti.SheafOfModules.isZero_of_forall_subsingleton hzero _
        exact ⟨0, fun k => k.elim0, ⟨{
          desc := fun _ => hz.to_ _
          fac := fun _ k => k.as.elim0
          uniq := fun _ _ _ => hz.eq_of_src _ _ }⟩⟩
  let K : Type (max u v) := Σ Z : C, { g : Z ⟶ U // Sieve.ofObjects q.X U g ∧ Sieve.ofObjects p.X U g }
  have hK : Sieve.ofArrows (fun x : K => x.1) (fun x => x.2.1) ∈ J U :=
    J.superset_covering (fun Z g hg => Sieve.ofArrows_mk (fun x : K => x.1) (fun x => x.2.1)
      ⟨Z, g, hg⟩) (J.intersection_covering (q.coversTop U) (p.coversTop U))
  have hx (x : K) : ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ x.1), Sieve.ofArrows V f ∈ J x.1 ∧
      ∀ i, ∃ (n : ℕ) (ι : Fin n → (SheafOfModules.unit (R'.over (V i)) ⟶ M.over (V i))),
        Nonempty (IsColimit (Cofan.mk _ ι)) := by
    obtain ⟨i, ⟨a⟩⟩ := x.2.2.1
    obtain ⟨j, ⟨b⟩⟩ := x.2.2.2
    exact key x.1 i a j b
  choose I V f hf hframe using hx
  exact ⟨Σ x : K, I x, fun y => V y.1 y.2, fun y => f y.1 y.2 ≫ y.1.2.1,
    Stacks.CategoryTheory.Sieve.ofArrows_sigma_comp_mem J hK hf, fun y => hframe y.1 y.2⟩

omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- A sheaf of modules which is, over a covering family of every object, a coproduct of finitely
many copies of the structure sheaf is finite locally free. -/
theorem isFiniteLocallyFree_of_cover_isColimitCofan
    (M : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R))
    (h : ∀ U : C, ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ U), Sieve.ofArrows V f ∈ J U ∧
      ∀ i, ∃ (n : ℕ) (ι : Fin n →
        (SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf R).over (V i)) ⟶ M.over (V i))),
        Nonempty (IsColimit (Cofan.mk _ ι))) :
    SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf R) M := by
  let R' := TauCeti.SheafOfModules.ringCatSheaf R
  choose I V f hf n ι hc using h
  let e (p : Σ U : C, I U) : SheafOfModules.free (R := R'.over (V p.1 p.2))
      (ULift.{w} (Fin (n p.1 p.2))) ≅ M.over (V p.1 p.2) :=
    Sigma.whiskerEquiv (g := fun _ : Fin (n p.1 p.2) => SheafOfModules.unit (R'.over (V p.1 p.2)))
      Equiv.ulift (fun _ => Iso.refl _) ≪≫ colimit.isoColimitCocone ⟨_, (hc p.1 p.2).some⟩
  let q : M.LocalGeneratorsData.{max u v} :=
    { I := Σ U : C, I U
      X := fun p => V p.1 p.2
      coversTop := fun U => J.superset_covering (by
        rintro Z g ⟨_, a, _, ⟨i⟩, rfl⟩
        exact ⟨⟨U, i⟩, ⟨a⟩⟩) (hf U)
      generators := fun p =>
        { I := ULift.{w} (Fin (n p.1 p.2))
          s := (M.over (V p.1 p.2)).freeHomEquiv (e p).hom
          epi := by simp only [Equiv.symm_apply_apply]; infer_instance } }
  have : q.IsLocallyFreeData := ⟨fun p => by
    change IsIso ((M.over (V p.1 p.2)).freeHomEquiv.symm
      ((M.over (V p.1 p.2)).freeHomEquiv (e p).hom))
    rw [Equiv.symm_apply_apply]
    infer_instance⟩
  have : q.IsFiniteType := ⟨fun p => ⟨inferInstanceAs (Finite (ULift.{w} (Fin (n p.1 p.2))))⟩⟩
  exact ⟨q.isLocallyFree, q.isFinitePresentation⟩

/-- The middle term of a short exact sequence of sheaves of modules with finite locally free outer
terms is finite locally free. -/
theorem isFiniteLocallyFree_of_shortExact_site
    (S : ShortComplex (SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R)))
    (hS : S.ShortExact)
    (h₁ : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf R) S.X₁)
    (h₃ : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf R) S.X₃) :
    SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf R) S.X₂ := by
  let R' := TauCeti.SheafOfModules.ringCatSheaf R
  refine isFiniteLocallyFree_of_cover_isColimitCofan S.X₂ fun U => ?_
  have : Epi S.g := hS.epi_g
  obtain ⟨I, V, f, hf, h3V⟩ := exists_cover_isColimitCofan_of_isFiniteLocallyFree S.X₃ h₃ U
  choose c κ hκ using h3V
  choose I' W g hg h1W using fun i =>
    exists_cover_isColimitCofan_of_isFiniteLocallyFree S.X₁ h₁ (V i)
  choose a ι hι using h1W
  let κW : ∀ i j, Fin (c i) → (SheafOfModules.unit (R'.over (W i j)) ⟶ S.X₃.over (W i j)) :=
    fun i j k => (SheafOfModules.overMap R' (g i j)).map (κ i k) ≫
      ((SheafOfModules.overFunctorMap R' (g i j)).app S.X₃).hom
  have hκW : ∀ i j, IsColimit (Cofan.mk _ (κW i j)) :=
    fun i j => Stacks.SheafOfModules.isColimitCofanOver S.X₃ (g i j) (κ i) (hκ i).some
  choose T hT hl using fun i j =>
    Stacks.SheafOfModules.exists_sieve_lift_units S.g (W i j) (κW i j)
  let K : ∀ i, I' i → Type (max u v) := fun i j => Σ Z : C, { h : Z ⟶ W i j // T i j h }
  have hK : ∀ i j, Sieve.ofArrows (fun x : K i j => x.1) (fun x => x.2.val) ∈ J (W i j) :=
    fun i j => J.superset_covering (fun Z h hh =>
      Sieve.ofArrows_mk (fun x : K i j => x.1) (fun x => x.2.val) ⟨Z, h, hh⟩) (hT i j)
  refine ⟨Σ i, Σ j : I' i, K i j, fun x => x.2.2.1, fun x => (x.2.2.2.val ≫ g x.1 x.2.1) ≫ f x.1,
    Stacks.CategoryTheory.Sieve.ofArrows_sigma_comp_mem J hf
      (fun i => Stacks.CategoryTheory.Sieve.ofArrows_sigma_comp_mem J (hg i) (hK i)), ?_⟩
  rintro ⟨i, j, Z, h, hh⟩
  choose l hl' using hl i j h hh
  exact ⟨_, Stacks.SheafOfModules.exists_isColimitCofan_of_shortExact hS Z _
    (Stacks.SheafOfModules.isColimitCofanOver S.X₁ h (ι i j) (hι i j).some) _
    (Stacks.SheafOfModules.isColimitCofanOver S.X₃ h (κW i j) (hκW i j)) l hl'⟩

end HodgeAtoms.Stack
