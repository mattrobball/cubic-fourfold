module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app

/-!
# Smooth-atlas descent of universal closedness on stack points

If a morphism of stacks in groupoids `π : X ⟶ Z` has the property that every scheme base change
`|X ×_Z h_U| → |h_U|` is a closed map, then for any algebraic stack `T` and morphism `t : T ⟶ Z`,
the base-change map `|X ×_Z T| → |T|` is also a closed map. Here `X, Z` are arbitrary stacks in
groupoids and only `T` is algebraic: the atlas of `T` supplies an open surjective map on points,
and closedness descends along it. Stacks Project Tags 04XE (Points) and 04YW (separated
morphisms) are background only; the points fibre-product lemma in Tag 04XE assumes all four
stacks algebraic, so this generality is proved directly.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If every scheme base change of `π : X ⟶ Z` induces a closed map on point spaces, then so does
the base change along any morphism `t : T ⟶ Z` from an algebraic stack `T`. -/
@[blueprint "two_fibre_product_snd_closed_of_scheme_closed"]
theorem twoFibreProductSnd_isClosedMap_of_scheme {X Z T : StackInGroupoids.{u}}
    (hT : IsAlgebraicStack T)
    (π : StackInGroupoids.Hom X Z) (t : StackInGroupoids.Hom T Z)
    (hsch : ∀ (U : Scheme.{u}) (u : StackInGroupoids.Hom (schemeStack U) Z),
      @IsClosedMap _ _
        (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π u))
        (dmFiniteTypeProperStacks.pointsTopology (schemeStack U))
        (Classical.choose (stackPoints_map_continuous
          (X := twoFibreProductStack π u) (Y := schemeStack U)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π u)))) :
    @IsClosedMap _ _
      (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π t))
      (dmFiniteTypeProperStacks.pointsTopology T)
      (Classical.choose (stackPoints_map_continuous
        (X := twoFibreProductStack π t) (Y := T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t))) := by
  classical
  -- Step 1: Pick a smooth atlas `p : h_U ⟶ T` of `T`.
  obtain ⟨A⟩ := hT.nonempty_smoothAtlas
  let U : Scheme.{u} := A.U
  let p : StackInGroupoids.Hom (schemeStack U) T := A.map
  let u : StackInGroupoids.Hom (schemeStack U) Z := p.vcomp t
  have hp_props := points_atlas_and_space_agreement.2 (X := T) A
  have hp_open : @IsOpenMap _ _ inferInstance (dmFiniteTypeProperStacks.pointsTopology T)
      (StackPoints.ofScheme p) := hp_props.2.1
  have hp_surj : Function.Surjective (StackPoints.ofScheme p) := hp_props.2.2
  -- Step 2: Build the base-change morphism `lift : X ×_Z h_U ⟶ X ×_Z T`.
  have htwo_iso : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      {a b : Scheme.{u}ᵒᵖ} (v : a ⟶ b)
      (x : CategoricalPullback (f.app ⟨a⟩).toFunctor (g.app ⟨a⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g v).obj x).iso.hom =
        (f.naturality v.toLoc).hom.toNatTrans.app x.fst ≫
          (G.map v.toLoc).toFunctor.map x.iso.hom ≫
          (g.naturality v.toLoc).inv.toNatTrans.app x.snd := by
    intro F G H f g a b v x
    rfl
  let liftApp (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} π u).obj b ⥤ (TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).obj b :=
    { obj := fun x => ⟨x.fst, (p.app b).toFunctor.obj x.snd, x.iso⟩
      map := fun k => ⟨k.fst, (p.app b).toFunctor.map k.snd, k.w⟩
      map_id := fun x => CategoricalPullback.hom_ext rfl ((p.app b).toFunctor.map_id x.snd)
      map_comp := fun f g => CategoricalPullback.hom_ext rfl ((p.app b).toFunctor.map_comp f.snd g.snd) }
  let liftNat {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (v : a ⟶ b) :
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π u).map v).toFunctor ⋙ liftApp b ≅
        liftApp a ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).map v).toFunctor :=
    NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl _)
        ((Cat.Hom.toNatIso (p.naturality v)).app x.snd) (by
          rcases a with ⟨a⟩; rcases b with ⟨b⟩
          have H := Pseudofunctor.StrongTrans.comp_naturality_hom_app p t v x.snd
          have key : (t.naturality v).inv.toNatTrans.app ((p.app ⟨a⟩).toFunctor.obj x.snd) =
              (u.naturality v).inv.toNatTrans.app x.snd ≫
                (t.app ⟨b⟩).toFunctor.map ((p.naturality v).hom.toNatTrans.app x.snd) := by
            let IA := (Cat.Hom.toNatIso (u.naturality v)).app x.snd
            let IB := (Cat.Hom.toNatIso (t.naturality v)).app ((p.app ⟨a⟩).toFunctor.obj x.snd)
            show IB.inv = IA.inv ≫
              (t.app ⟨b⟩).toFunctor.map ((p.naturality v).hom.toNatTrans.app x.snd)
            exact ((Iso.inv_comp_eq IA).mpr ((Iso.eq_comp_inv IB).mpr H.symm)).symm
          change (π.app ⟨b⟩).toFunctor.map (𝟙 _) ≫
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t v.as).obj ((liftApp ⟨a⟩).obj x)).iso.hom =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π u v.as).obj x).iso.hom ≫
              (t.app ⟨b⟩).toFunctor.map ((p.naturality v).hom.toNatTrans.app x.snd)
          erw [htwo_iso π t v.as, htwo_iso π u v.as]
          rw [CategoryTheory.Functor.map_id]
          erw [Category.id_comp]
          change _ ≫ _ ≫ (t.naturality v).inv.toNatTrans.app ((p.app ⟨a⟩).toFunctor.obj x.snd) = _
          rw [key]
          exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm))
      (fun {x y} k => by
        apply CategoricalPullback.hom_ext
        · erw [CategoricalPullback.comp_fst, CategoricalPullback.comp_fst,
            Category.comp_id, Category.id_comp]
          rfl
        · exact (p.naturality v).hom.toNatTrans.naturality k.snd)
  let lift : TauCeti.Stack.twoFiberProduct.{u + 1, u} π u ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π t :=
    { app := fun b => (liftApp b).toCatHom
      naturality := fun v => Cat.Hom.isoMk (liftNat v)
      naturality_naturality := fun {a b v w} η => by
        obtain rfl : v = w := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        simp only [PrelaxFunctor.map₂_id]
        ext x
        apply CategoricalPullback.hom_ext
        · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
          rfl
        · change (p.app b).toFunctor.map (𝟙 _) ≫ (p.naturality v).hom.toNatTrans.app x.snd =
            (p.naturality v).hom.toNatTrans.app x.snd ≫ 𝟙 _
          simp
      naturality_id := fun a => by
        ext x
        have hp_id := congrArg (fun τ => τ.toNatTrans.app x.snd) (p.naturality_id a)
        apply CategoricalPullback.hom_ext
        · exact (Category.id_comp _).trans <|
            (twoFibreProductMapId_app.{u, u + 1} π t a.as ((liftApp a).obj x)).1.trans <|
              (twoFibreProductMapId_app.{u, u + 1} π u a.as x).1.symm.trans (by
                change _ = _ ≫ 𝟙 _ ≫ 𝟙 _
                simp
                erw [Category.comp_id]
                rfl)
        · exact (congrArg ((p.naturality (𝟙 a)).hom.toNatTrans.app x.snd ≫ ·)
            (twoFibreProductMapId_app.{u, u + 1} π t a.as ((liftApp a).obj x)).2.1).trans <|
            hp_id.trans (congrArg (· ≫ _) (congrArg (p.app a).toFunctor.map
              (twoFibreProductMapId_app.{u, u + 1} π u a.as x).2.1.symm))
      naturality_comp := fun {a b c} v w => by
        ext x
        have hp_comp := congrArg (fun τ => τ.toNatTrans.app x.snd) (p.naturality_comp v w)
        apply CategoricalPullback.hom_ext
        · exact (Category.id_comp _).trans <|
            (twoFibreProductMapComp_app.{u, u + 1} π t v.as w.as ((liftApp a).obj x)).1.trans <|
              (twoFibreProductMapComp_app.{u, u + 1} π u v.as w.as x).1.symm.trans (by
                change _ = _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫
                  (X.toSchPseudofunctor.map w).toFunctor.map (𝟙 _) ≫ 𝟙 _
                simp
                erw [Category.comp_id]
                rfl)
        · exact (congrArg ((p.naturality (v ≫ w)).hom.toNatTrans.app x.snd ≫ ·)
            (twoFibreProductMapComp_app.{u, u + 1} π t v.as w.as ((liftApp a).obj x)).2.1).trans <|
            hp_comp.trans (congrArg (· ≫ _) (congrArg (p.app c).toFunctor.map
              (twoFibreProductMapComp_app.{u, u + 1} π u v.as w.as x).2.1.symm)) }
  let liftSt : StackInGroupoids.Hom (twoFibreProductStack π u) (twoFibreProductStack π t) := lift
  -- Step 3: Continuous point maps and their agreement on field points.
  let fT := Classical.choose (stackPoints_map_continuous
    (X := twoFibreProductStack π t) (Y := T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t))
  have hfT_spec := Classical.choose_spec (stackPoints_map_continuous
    (X := twoFibreProductStack π t) (Y := T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π t))
  let fU := Classical.choose (stackPoints_map_continuous
    (X := twoFibreProductStack π u) (Y := schemeStack U) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π u))
  have hfU_spec := Classical.choose_spec (stackPoints_map_continuous
    (X := twoFibreProductStack π u) (Y := schemeStack U) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π u))
  have hfU_closed : @IsClosedMap _ _
      (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π u))
      (dmFiniteTypeProperStacks.pointsTopology (schemeStack U)) fU := hsch U u
  let flift := Classical.choose (stackPoints_map_continuous liftSt)
  have hflift_spec := Classical.choose_spec (stackPoints_map_continuous liftSt)
  let fp := Classical.choose (stackPoints_map_continuous p)
  have hfp_spec := Classical.choose_spec (stackPoints_map_continuous p)
  -- Compatibility: `fp (fU z) = fT (flift z)` for all `z`.
  have hsq : ∀ z, fp (fU z) = fT (flift z) := by
    intro z
    induction z using Quot.ind with
    | _ a =>
      rcases a with ⟨S, hS, w⟩
      have h1 : fU (Quot.mk _ ⟨S, hS, w⟩) = Quot.mk _ ⟨S, hS, w.snd⟩ :=
        hfU_spec.2 ⟨S, hS, w⟩
      have h2 : fp (Quot.mk _ ⟨S, hS, w.snd⟩) =
          Quot.mk _ ⟨S, hS, (p.app ⟨op S⟩).toFunctor.obj w.snd⟩ :=
        hfp_spec.2 ⟨S, hS, w.snd⟩
      have h3 : flift (Quot.mk _ ⟨S, hS, w⟩) =
          Quot.mk _ ⟨S, hS, (liftApp ⟨op S⟩).obj w⟩ :=
        hflift_spec.2 ⟨S, hS, w⟩
      have h4 : fT (Quot.mk _ ⟨S, hS, (liftApp ⟨op S⟩).obj w⟩) =
          Quot.mk _ ⟨S, hS, (p.app ⟨op S⟩).toFunctor.obj w.snd⟩ :=
        hfT_spec.2 ⟨S, hS, (liftApp ⟨op S⟩).obj w⟩
      rw [h1, h2, h3, h4]
  -- Compatibility: `fp (StackPoints.ofScheme (𝟙 (schemeStack U)) x) = StackPoints.ofScheme p x`.
  have hfp_sch : ∀ x : U,
      fp (StackPoints.ofScheme (𝟙 (schemeStack U)) x) = StackPoints.ofScheme p x := by
    intro x
    let K := Spec (U.residueField x)
    let hK : IsSpecOfField K := ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let c : K ⟶ U := U.fromSpecResidueField x
    let idObj : (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ := ⟨⟨𝟙 U⟩⟩
    have h1 : fp (Quot.mk _ ⟨K, hK,
        ((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idObj⟩) =
      Quot.mk _ ⟨K, hK,
        (p.app ⟨op K⟩).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idObj)⟩ :=
      hfp_spec.2 ⟨K, hK,
        ((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idObj⟩
    change fp (Quot.mk _ ⟨K, hK,
      ((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idObj⟩) =
      Quot.mk _ ⟨K, hK,
        (T.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
          ((p.app ⟨op U⟩).toFunctor.obj idObj)⟩
    rw [h1]
    refine Quot.sound ⟨K, hK, 𝟙 K, 𝟙 K, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso (T.toSchPseudofunctor.mapId ⟨op K⟩)).app _ ≪≫
      (Cat.Hom.toNatIso (p.naturality c.op.toLoc)).app idObj ≪≫
      (Cat.Hom.toNatIso (T.toSchPseudofunctor.mapId ⟨op K⟩)).symm.app _
  -- Step 4: Exactness of the defining relation of `StackPoints T`.
  let RT := fun a b : StackFieldPoint T.toSchPseudofunctor =>
    ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
      Nonempty ((T.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
        (T.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x)
  have hRT_exact : ∀ a b, (Quot.mk RT a : StackPoints T) = Quot.mk RT b → RT a b := by
    intro a b hab
    have hrefl : ∀ x, RT x x := fun x => ⟨x.S, x.isSpecOfField, 𝟙 _, 𝟙 _, ⟨Iso.refl _⟩⟩
    have hsymm : ∀ x y, RT x y → RT y x := fun _ _ ⟨L, hL, i, j, ⟨e⟩⟩ => ⟨L, hL, j, i, ⟨e.symm⟩⟩
    have htrans : ∀ x y z, RT x y → RT y z → RT x z := by
      rintro x y z ⟨L₁, hL₁, i₁, j₁, ⟨e₁⟩⟩ ⟨L₂, hL₂, i₂, j₂, ⟨e₂⟩⟩
      rcases hL₁ with ⟨K₁, hK₁, ⟨eK₁⟩⟩
      rcases y.isSpecOfField with ⟨K₂, hK₂, ⟨eK₂⟩⟩
      rcases hL₂ with ⟨K₃, hK₃, ⟨eK₃⟩⟩
      let _ : Field K₁ := hK₁.toField
      let _ : Field K₂ := hK₂.toField
      let _ : Field K₃ := hK₃.toField
      let φ₁ : K₂ ⟶ K₁ := Spec.preimage (eK₁.inv ≫ j₁ ≫ eK₂.hom)
      let φ₂ : K₂ ⟶ K₃ := Spec.preimage (eK₃.inv ≫ i₂ ≫ eK₂.hom)
      let _ : Algebra K₂ K₁ := φ₁.hom.toAlgebra
      let _ : Algebra K₂ K₃ := φ₂.hom.toAlgebra
      have hNT : Nontrivial (TensorProduct K₂ K₁ K₃) := by
        obtain ⟨ℓ₁, hℓ₁⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K₂ K₁)
          (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K₂ K₁)))
        obtain ⟨ℓ₃, hℓ₃⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K₂ K₃)
          (LinearMap.ker_eq_bot.mpr (RingHom.injective (algebraMap K₂ K₃)))
        let bil : K₁ →ₗ[K₂] K₃ →ₗ[K₂] K₂ :=
          LinearMap.mk₂ K₂ (fun a c => ℓ₁ a * ℓ₃ c)
            (fun a₁ a₂ c => by simp [add_mul])
            (fun r a c => by simp [mul_assoc])
            (fun a c₁ c₂ => by simp [mul_add])
            (fun r a c => by simp [mul_left_comm])
        refine ⟨⟨1, 0, fun h10 => ?_⟩⟩
        have hev := congrArg (TensorProduct.lift bil) h10
        have h1_1 : ℓ₁ 1 = 1 := by simpa using LinearMap.congr_fun hℓ₁ 1
        have h3_1 : ℓ₃ 1 = 1 := by simpa using LinearMap.congr_fun hℓ₃ 1
        change ℓ₁ 1 * ℓ₃ 1 = 0 at hev
        rw [h1_1, h3_1, mul_one] at hev
        exact one_ne_zero hev
      obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct K₂ K₁ K₃)
      let K₄ : CommRingCat.{u} := CommRingCat.of (TensorProduct K₂ K₁ K₃ ⧸ m)
      let qm : CommRingCat.of (TensorProduct K₂ K₁ K₃) ⟶ K₄ :=
        CommRingCat.ofHom (Ideal.Quotient.mk m)
      let ψ₁ : K₁ ⟶ K₄ :=
        CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft (R := K₂) (S := K₂) (A := K₁) (B := K₃)).toRingHom ≫ qm
      let ψ₂ : K₃ ⟶ K₄ :=
        CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := K₂) (A := K₁) (B := K₃)).toRingHom ≫ qm
      have hψ : φ₁ ≫ ψ₁ = φ₂ ≫ ψ₂ := by
        ext r
        change Ideal.Quotient.mk m (algebraMap K₂ K₁ r ⊗ₜ[K₂] (1 : K₃)) =
          Ideal.Quotient.mk m ((1 : K₁) ⊗ₜ[K₂] algebraMap K₂ K₃ r)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      let p₁ : Spec K₄ ⟶ L₁ := Spec.map ψ₁ ≫ eK₁.inv
      let p₂ : Spec K₄ ⟶ L₂ := Spec.map ψ₂ ≫ eK₃.inv
      have hp_comm : p₁ ≫ j₁ = p₂ ≫ i₂ := by
        apply (cancel_mono eK₂.hom).mp
        simp only [Category.assoc]
        calc p₁ ≫ j₁ ≫ eK₂.hom
            = Spec.map ψ₁ ≫ (eK₁.inv ≫ j₁ ≫ eK₂.hom) := by simp [p₁, Category.assoc]
          _ = Spec.map ψ₁ ≫ Spec.map φ₁ := by rw [Spec.map_preimage]
          _ = Spec.map (φ₁ ≫ ψ₁) := (Spec.map_comp φ₁ ψ₁).symm
          _ = Spec.map (φ₂ ≫ ψ₂) := by rw [hψ]
          _ = Spec.map ψ₂ ≫ Spec.map φ₂ := Spec.map_comp φ₂ ψ₂
          _ = p₂ ≫ i₂ ≫ eK₂.hom := by rw [Spec.map_preimage]; simp [p₂, Category.assoc]
      refine ⟨Spec K₄, ⟨K₄, (Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mp hm,
        ⟨Iso.refl _⟩⟩, p₁ ≫ i₁, p₂ ≫ j₂, ⟨?_⟩⟩
      let FT := T.toSchPseudofunctor
      have hcomp1 := Cat.Hom.toNatIso (FT.mapComp i₁.op.toLoc p₁.op.toLoc)
      have hcomp2 := Cat.Hom.toNatIso (FT.mapComp j₁.op.toLoc p₁.op.toLoc)
      have hcomp3 := Cat.Hom.toNatIso (FT.mapComp i₂.op.toLoc p₂.op.toLoc)
      have hcomp4 := Cat.Hom.toNatIso (FT.mapComp j₂.op.toLoc p₂.op.toLoc)
      have hmid : (FT.map (p₁ ≫ j₁).op.toLoc).toFunctor.obj y.x ≅
          (FT.map (p₂ ≫ i₂).op.toLoc).toFunctor.obj y.x := eqToIso (by rw [hp_comm])
      exact hcomp1.app x.x ≪≫ (FT.map p₁.op.toLoc).toFunctor.mapIso e₁ ≪≫
        (hcomp2.app y.x).symm ≪≫ hmid ≪≫ hcomp3.app y.x ≪≫
        (FT.map p₂.op.toLoc).toFunctor.mapIso e₂ ≪≫ (hcomp4.app z.x).symm
    let S_RT : Setoid _ :=
      ⟨RT, hrefl, fun h => hsymm _ _ h, fun h1 h2 => htrans _ _ _ h1 h2⟩
    have hq : Quotient.mk S_RT a = Quotient.mk S_RT b :=
      congrArg (Quot.lift (Quotient.mk S_RT) (fun _ _ h => Quotient.sound h)) hab
    exact Quotient.exact hq
  -- Step 5: Prove `IsClosed (fT '' C)` for any closed `C`.
  intro C hC
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points T) :=
    dmFiniteTypeProperStacks.pointsTopology T
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack U)) :=
    dmFiniteTypeProperStacks.pointsTopology (schemeStack U)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (twoFibreProductStack π u)) :=
    dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π u)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points (twoFibreProductStack π t)) :=
    dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π t)
  -- It suffices to show the preimage under the open surjection `StackPoints.ofScheme p` is closed.
  suffices hpre : IsClosed (StackPoints.ofScheme p ⁻¹' (fT '' C)) by
    rw [← isOpen_compl_iff] at hpre ⊢
    have hcomp_eq : StackPoints.ofScheme p '' (StackPoints.ofScheme p ⁻¹' (fT '' C)ᶜ) = (fT '' C)ᶜ :=
      Set.image_preimage_eq _ hp_surj
    rw [← hcomp_eq]
    exact hp_open _ hpre
  -- Show `StackPoints.ofScheme p ⁻¹' (fT '' C) =
  --   StackPoints.ofScheme (𝟙 (schemeStack U)) ⁻¹' (fU '' (flift ⁻¹' C))`.
  have hset : StackPoints.ofScheme p ⁻¹' (fT '' C) =
      StackPoints.ofScheme (𝟙 (schemeStack U)) ⁻¹' (fU '' (flift ⁻¹' C)) := by
    ext x
    constructor
    · rintro ⟨z₀, hz₀C, hz₀eq⟩
      induction z₀ using Quot.ind with
      | _ a₀ =>
        rcases a₀ with ⟨S, hS, w₀⟩
        have hfT_w0 : fT (Quot.mk _ ⟨S, hS, w₀⟩) = Quot.mk _ ⟨S, hS, w₀.snd⟩ :=
          hfT_spec.2 ⟨S, hS, w₀⟩
        rw [hfT_w0] at hz₀eq
        let K := Spec (U.residueField x)
        let hK : IsSpecOfField K := ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
        let c : K ⟶ U := U.fromSpecResidueField x
        let idObj : (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ := ⟨⟨𝟙 U⟩⟩
        have hrel : RT ⟨S, hS, w₀.snd⟩
            ⟨K, hK, (T.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
              ((p.app ⟨op U⟩).toFunctor.obj idObj)⟩ :=
          hRT_exact _ _ hz₀eq
        rcases hrel with ⟨L, hL, i, j, ⟨eT⟩⟩
        let jc : (schemeStack U).toSchPseudofunctor.obj ⟨op L⟩ := ⟨⟨j ≫ c⟩⟩
        have hjc_eq : pt (yoneda.obj U) (T := L)
            (((schemeStack U).toSchPseudofunctor.map (j ≫ c).op.toLoc).toFunctor.obj idObj) =
            j ≫ c :=
          (pt_map (yoneda.obj U) (j ≫ c) idObj).symm.trans (Category.comp_id (j ≫ c))
        have subU : ∀ {M N : (schemeStack U).toSchPseudofunctor.obj ⟨op L⟩}
            (f₁ f₂ : M ⟶ N), f₁ = f₂ := by
          intro M N f₁ f₂; cases f₁; cases f₂; congr
        let eU : ((schemeStack U).toSchPseudofunctor.map (j ≫ c).op.toLoc).toFunctor.obj idObj ≅ jc :=
          ⟨homOfEq (yoneda.obj U) hjc_eq, homOfEq (yoneda.obj U) hjc_eq.symm, subU _ _, subU _ _⟩
        let eT_jc : (T.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj w₀.snd ≅
            (p.app ⟨op L⟩).toFunctor.obj jc :=
          eT ≪≫
          (Cat.Hom.toNatIso (T.toSchPseudofunctor.mapComp c.op.toLoc j.op.toLoc)).symm.app
            ((p.app ⟨op U⟩).toFunctor.obj idObj) ≪≫
          (Cat.Hom.toNatIso (p.naturality (j ≫ c).op.toLoc)).symm.app idObj ≪≫
          (p.app ⟨op L⟩).toFunctor.mapIso eU
        let wL_iso : (π.app ⟨op L⟩).toFunctor.obj
              ((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj w₀.fst) ≅
            (u.app ⟨op L⟩).toFunctor.obj jc :=
          (Cat.Hom.toNatIso (π.naturality i.op.toLoc)).app w₀.fst ≪≫
          (Z.toSchPseudofunctor.map i.op.toLoc).toFunctor.mapIso w₀.iso ≪≫
          (Cat.Hom.toNatIso (t.naturality i.op.toLoc)).symm.app w₀.snd ≪≫
          (t.app ⟨op L⟩).toFunctor.mapIso eT_jc
        let wL : (TauCeti.Stack.twoFiberProduct.{u + 1, u} π u).obj ⟨op L⟩ :=
          ⟨(X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj w₀.fst, jc, wL_iso⟩
        let z : StackPoints (twoFibreProductStack π u) := Quot.mk _ ⟨L, hL, wL⟩
        refine ⟨z, ?_, ?_⟩
        · show flift z ∈ C
          have hflift_z : flift z = Quot.mk _ ⟨S, hS, w₀⟩ := by
            have hfl := hflift_spec.2 ⟨L, hL, wL⟩
            change flift (Quot.mk _ ⟨L, hL, wL⟩) =
              Quot.mk _ ⟨L, hL, (liftApp ⟨op L⟩).obj wL⟩ at hfl
            rw [hfl]
            refine Quot.sound ⟨L, hL, 𝟙 L, i, ⟨?_⟩⟩
            refine (Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.{u + 1, u} π t).mapId ⟨op L⟩)).app
                ((liftApp ⟨op L⟩).obj wL) ≪≫
              CategoricalPullback.mkIso (Iso.refl _) eT_jc.symm ?_
            change (π.app ⟨op L⟩).toFunctor.map (𝟙 _) ≫
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π t i.op).obj w₀).iso.hom =
              wL_iso.hom ≫ (t.app ⟨op L⟩).toFunctor.map eT_jc.inv
            rw [htwo_iso π t i.op w₀, CategoryTheory.Functor.map_id]
            erw [Category.id_comp]
            simp only [wL_iso, Iso.trans_hom, Functor.mapIso_hom]
            erw [Category.assoc, Category.assoc, Category.assoc,
              ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
              CategoryTheory.Functor.map_id, Category.comp_id]
            rfl
          rw [hflift_z]
          exact hz₀C
        · show fU z = StackPoints.ofScheme (𝟙 (schemeStack U)) x
          have hfu := hfU_spec.2 ⟨L, hL, wL⟩
          change fU (Quot.mk _ ⟨L, hL, wL⟩) = Quot.mk _ ⟨L, hL, jc⟩ at hfu
          rw [hfu]
          refine Quot.sound ⟨L, hL, 𝟙 L, j, ⟨?_⟩⟩
          have hleft : pt (yoneda.obj U) (T := L)
              (((schemeStack U).toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj jc) =
              j ≫ c :=
            (pt_map (yoneda.obj U) (𝟙 L) jc).symm.trans (Category.id_comp (j ≫ c))
          have hright : pt (yoneda.obj U) (T := L)
              (((schemeStack U).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
                (((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idObj)) =
              j ≫ c := by
            have h1 := (pt_map (yoneda.obj U) j
              (((schemeStack U).toSchPseudofunctor.map c.op.toLoc).toFunctor.obj idObj)).symm
            have h2 := (pt_map (yoneda.obj U) c idObj).symm
            exact h1.trans ((congrArg ((yoneda.obj U).map j.op) h2).trans (by
              change j ≫ (c ≫ 𝟙 U) = j ≫ c
              rw [Category.comp_id]))
          exact ⟨homOfEq (yoneda.obj U) (hleft.trans hright.symm),
            homOfEq (yoneda.obj U) (hright.trans hleft.symm), subU _ _, subU _ _⟩
    · rintro ⟨z, hzC, hzeq⟩
      refine ⟨flift z, hzC, ?_⟩
      rw [← hsq z, hzeq, hfp_sch x]
  rw [hset]
  have hcont_id : Continuous (StackPoints.ofScheme (𝟙 (schemeStack U))) :=
    continuous_iSup_rng (i := U) (continuous_iSup_rng (i := 𝟙 (schemeStack U)) continuous_coinduced_rng)
  exact (hfU_closed _ (hC.preimage hflift_spec.1)).preimage hcont_id

end HodgeAtoms.Stack
