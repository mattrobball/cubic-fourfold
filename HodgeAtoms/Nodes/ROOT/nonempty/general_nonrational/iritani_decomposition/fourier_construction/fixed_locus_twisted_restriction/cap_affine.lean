module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.along.api
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_dense

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A natural bijection on module-valued tests over split affine charts
gives an isomorphism on the quotient, including its linearization. -/
theorem bigJFixed_cap_affine {X : StackInGroupoids.{0}} (L₁ L₂ : StackFiniteLocallyFreeModule X) :
  let obj {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
      X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
  let sections₁ {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : ModuleCat.{0} R :=
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L₁.carrier.val.obj (op (obj x)))
  let sections₂ {R : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : ModuleCat.{0} R :=
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L₂.carrier.val.obj (op (obj x)))
  letI {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  letI {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  ∀ I : ∀ R : CommRingCat.{0}, X.toSchPseudofunctor.obj ⟨op (Spec R)⟩ → Type 1,
  let p := fun i : Σ R, Σ x, I R x => obj i.2.1
  (inducedFunctor p).IsCoverDense
    ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology) →
  ∀ Φ : ∀ (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (_i : I R x) (N : ModuleCat.{0} R),
    (sections₁ x ⟶ N) ≃ (sections₂ x ⟶ N),
  (
    ∀ {R A : CommRingCat.{0}} (f : R ⟶ A) (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩) (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (i : I A x) (j : I R y) (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
      (N : ModuleCat.{0} R) (P : ModuleCat.{0} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
      (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
      (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
      ∀ (ω : sections₁ y ⟶ N) (ω' : sections₁ x ⟶ P),
        (∀ a, ω' (L₁.carrier.val.map t.op a) = (g (TrivSqZeroExt.inr (ω a))).snd) →
        ∀ b, Φ A x i P ω' (L₂.carrier.val.map t.op b) =
          (g (TrivSqZeroExt.inr (Φ R y j N ω b))).snd) →

  Nonempty (L₂.carrier ≅ L₁.carrier) := by
  intro obj sections₁ sections₂ I p dense Φ hΦ
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let uR (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (i : I R x) :=
    Φ R x i (sections₁ x) (𝟙 _)
  have hnat_aff : ∀ {R A : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩) (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (i : I A x) (j : I R y) (t : obj x ⟶ obj y) (b : L₂.carrier.val.obj (op (obj y))),
      uR A x i (L₂.carrier.val.map t.op b) = L₁.carrier.val.map t.op (uR R y j b) := by
    intro R A x y i j t b
    let f : R ⟶ A := Spec.preimage t.base
    have ht : t.base = Spec.map f := (Spec.map_preimage t.base).symm
    have hΓf : ∀ r : R, (Scheme.Γ.map t.base.op).hom ((Scheme.ΓSpecIso R).inv.hom r) =
        (Scheme.ΓSpecIso A).inv.hom (f r) := by
      intro r
      have hnat := Scheme.ΓSpecIso_inv_naturality f
      have h1 : (f ≫ (Scheme.ΓSpecIso A).inv).hom r =
          ((Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop).hom r :=
        congrArg (fun m => m.hom r) hnat
      rw [← ht] at h1
      exact h1.symm
    let N : ModuleCat.{0} R := sections₁ y
    let P : ModuleCat.{0} A := sections₁ x
    let map₁ : N → P := fun s => L₁.carrier.val.map t.op s
    have hmap₁_zero : map₁ 0 = 0 := map_zero (L₁.carrier.val.map t.op).hom
    have hmap₁_add : ∀ s₁ s₂ : N, map₁ (s₁ + s₂) = map₁ s₁ + map₁ s₂ :=
      fun s₁ s₂ => map_add (L₁.carrier.val.map t.op).hom s₁ s₂
    have hmap₁_smul : ∀ (r : R) (s : N), map₁ (r • s) = f r • map₁ s := by
      intro r s
      have h1 := (L₁.carrier.val.map t.op).hom.map_smul ((Scheme.ΓSpecIso R).inv.hom r) s
      change map₁ ((Scheme.ΓSpecIso R).inv.hom r • s) =
        (Scheme.ΓSpecIso A).inv.hom (f r) • map₁ s
      have h1' : map₁ ((Scheme.ΓSpecIso R).inv.hom r • s) =
          (Scheme.Γ.map t.base.op).hom ((Scheme.ΓSpecIso R).inv.hom r) • map₁ s := h1
      rw [h1', hΓf r]
    let g : TrivSqZeroExt R N →+* TrivSqZeroExt A P :=
      { toFun := fun z => TrivSqZeroExt.inl (f z.fst) + TrivSqZeroExt.inr (map₁ z.snd)
        map_one' := by
          apply TrivSqZeroExt.ext
          · simp
          · simp [hmap₁_zero]
        map_mul' := fun z₁ z₂ => by
          apply TrivSqZeroExt.ext
          · simp
          · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
              zero_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
              TrivSqZeroExt.fst_inr, add_zero, hmap₁_add]
            change map₁ (z₁.fst • z₂.snd) + map₁ (z₂.fst • z₁.snd) =
              f z₁.fst • map₁ z₂.snd + f z₂.fst • map₁ z₁.snd
            rw [hmap₁_smul, hmap₁_smul]
        map_zero' := by
          apply TrivSqZeroExt.ext
          · simp
          · simp [hmap₁_zero]
        map_add' := fun z₁ z₂ => by
          apply TrivSqZeroExt.ext
          · simp
          · simp [hmap₁_add] }
    have hgl : ∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r) := fun r => by
      apply TrivSqZeroExt.ext
      · simp [g]
      · simp [g, hmap₁_zero]
    have hgr : ∀ s, (g (TrivSqZeroExt.inr s)).fst = 0 := fun s => by
      simp [g]
    have hgr_snd : ∀ s, (g (TrivSqZeroExt.inr s)).snd = map₁ s := fun s => by
      simp [g]
    have eq := hΦ f x y i j t ht N P g hgl hgr (𝟙 N) (𝟙 P) (fun a => (hgr_snd a).symm) b
    exact eq.trans (hgr_snd _)
  let uAff (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (i : I R x) :
      L₂.carrier.val.obj (op (obj x)) ⟶ L₁.carrier.val.obj (op (obj x)) :=
    ModuleCat.ofHom
        { toFun := uR R x i
          map_add' := (uR R x i).hom.map_add
          map_smul' := fun r s => by
            have hr : r = (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom.hom r) :=
              (congrArg (fun m => m.hom r) (Scheme.ΓSpecIso R).hom_inv_id).symm
            conv_lhs => rw [hr]
            conv_rhs => rw [hr]
            exact (uR R x i).hom.map_smul ((Scheme.ΓSpecIso R).hom.hom r) s }

  have he (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (i : I R x)
      (N : ModuleCat.{0} R) (ω : sections₁ x ⟶ N) :
      uR R x i ≫ ω = Φ R x i N ω := by
    ext b
    let g : TrivSqZeroExt R (sections₁ x) →+* TrivSqZeroExt R N :=
      (TrivSqZeroExt.map ω.hom).toRingHom
    have hid (L : StackFiniteLocallyFreeModule X) (a : L.carrier.val.obj (op (obj x))) :
        L.carrier.val.map (𝟙 (obj x)).op a = a := by
      rw [op_id]
      exact congrArg (fun m => m.hom a) (L.carrier.val.map_id (op (obj x)))
    have h := hΦ (𝟙 R) x x i i (𝟙 (obj x)) (by simp [obj]) (sections₁ x) N g
      (fun r => TrivSqZeroExt.map_inl ω.hom r) (fun s => by simp [g]) (𝟙 _) ω
      (fun a => by rw [hid]; simp [g]) b
    erw [hid] at h
    rw [h]
    simp [g, uR]

  have iso (R : CommRingCat.{0}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (i : I R x) :
      IsIso (uAff R x i) := by
    obtain ⟨v,hv⟩ := (Φ R x i (sections₂ x)).surjective (𝟙 _)
    have h₁ : uR R x i ≫ v = 𝟙 _ := (he R x i _ v).trans hv
    have h₂ : v ≫ uR R x i = 𝟙 _ := by
      apply (Φ R x i _).injective
      rw [← he, ← he, ← Category.assoc, h₁, Category.id_comp, Category.comp_id]
    have bij : Function.Bijective (uAff R x i).hom :=
      Function.bijective_iff_has_inverse.mpr ⟨fun z => v z,
        fun z => ConcreteCategory.congr_hom h₁ z, fun z => ConcreteCategory.congr_hom h₂ z⟩
    exact (LinearEquiv.ofBijective _ bij).toModuleIso.isIso_hom
  exact bigJFixed_cap_dense p L₂ L₁ (fun s => asIso (uAff s.1 s.2.1 s.2.2))
    (fun x y t z => hnat_aff _ _ x.2.2 y.2.2 t z)

end HodgeAtoms
