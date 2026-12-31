module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Homology.Functor.Extend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.quotientSnoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.koszulRingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.quotient.api
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap.api
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation.api

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The map from the Koszul complex of `r_1, …, r_c, t` over `A` to the Koszul complex of the class of
`t` over `B = A ⧸ (r)`: it is compatible with the augmentations, and followed by a map with top value `1`
it is contraction with the last coordinate followed by the augmentation of the Koszul complex of `r`. -/
theorem exists_koszulCochain_quotient {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) (t : A)
    (δ : koszulCochain (Fin.snoc r t : Fin (c + 1) → A) ⟶ (koszulCochain r)⟦(1 : ℤ)⟧)
    (hδ :
        (koszulCochainXIso (Fin.snoc r t : Fin (c + 1) → A) (k := 0 + 1) (n := -((0 + 1 : ℕ) : ℤ)) rfl).inv ≫
          δ.f (-((0 + 1 : ℕ) : ℤ)) ≫
          ((koszulCochain r).shiftFunctorObjXIso 1 (-((0 + 1 : ℕ) : ℤ)) (-((0 : ℕ) : ℤ)) (by omega)).hom ≫
          (koszulCochainXIso r (k := 0) (n := -((0 : ℕ) : ℤ)) rfl).hom =
        (ModuleCat.ofHom (exteriorPower.map 0 (LinearMap.funLeft A A Fin.castSucc) ∘ₗ
            TauCeti.koszulDifferential (LinearMap.proj (Fin.last c)) 0) :
          (TauCeti.koszulComplex (dotProductEquiv A (Fin (c + 1)) (Fin.snoc r t))).X 1 ⟶
            (TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).X 0)) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let t' : Fin 1 → B := fun _ => Ideal.Quotient.mk I t
    let B₀ := B ⧸ Ideal.span (Set.range (dotProductEquiv B (Fin 1) t'))
    let r' : Fin (c + 1) → A := Fin.snoc r t
    let B' := A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin (c + 1)) r'))
    let G := ModuleCat.restrictScalars.{u} (Ideal.Quotient.mk I)
    ∀ (β : ModuleCat.of A (ULift.{u} B') ⟶ G.obj (ModuleCat.of B (ULift.{u} B₀)))
      (γ : G.obj (ModuleCat.of B B) ⟶ ModuleCat.of A (ULift.{u} B)),
      (∀ x : A, β.hom (ULift.up (Ideal.Quotient.mk _ x) : ULift.{u} B') =
        (ULift.up (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ x)) : ULift.{u} B₀)) →
      (∀ x : B, γ.hom x = (ULift.up x : ULift.{u} B)) →
      ∃ π : koszulCochain r' ⟶ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (koszulCochain t'),
        π ≫ (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (koszulCochainAug t') ≫
            (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).hom.app _ =
          koszulCochainAug r' ≫ (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).map β ∧
        ∀ q : koszulCochain t' ⟶
            (CochainComplex.singleFunctor (ModuleCat.{u} B) (-((1 : ℕ) : ℤ))).obj (ModuleCat.of B B),
          koszulTopValue t' q = (1 : B) →
          π ≫ (G.mapHomologicalComplex (ComplexShape.up ℤ)).map q ≫
              (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ)
                (-((1 : ℕ) : ℤ))).hom.app _ ≫
              (CochainComplex.singleFunctor (ModuleCat.{u} A) (-((1 : ℕ) : ℤ))).map γ =
            δ ≫ (koszulCochainAug r)⟦(1 : ℤ)⟧' ≫
              ((CochainComplex.singleFunctors (ModuleCat.{u} A)).shiftIso 1 (-((1 : ℕ) : ℤ)) 0
                (by omega)).hom.app _ := by
  intro I B t' B₀ r' B' G β γ hβ hγ
  let e := ComplexShape.embeddingDownNat
  let K0 := TauCeti.koszulComplex (dotProductEquiv A (Fin (c + 1)) r')
  let Kt := TauCeti.koszulComplex (dotProductEquiv B (Fin 1) t')
  let φ : A →+* B := Ideal.Quotient.mk I
  have hr_zero : ∀ i : Fin c, φ (r i) = 0 := by
    intro i
    change Ideal.Quotient.mk I (r i) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hI : I = Ideal.span (Set.range r) := span_range_dotProductEquiv_eq r
    rw [hI]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨ψ, hψ⟩ := exists_koszulComplex_ringMap φ r'
  let g : (Fin (c + 1) → B) →ₗ[B] (Fin 1 → B) :=
    LinearMap.funLeft B B (fun _ : Fin 1 => Fin.last c)
  have hg : (dotProductEquiv B (Fin 1) t') ∘ₗ g =
      dotProductEquiv B (Fin (c + 1)) (φ ∘ r') := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, dotProductEquiv_apply_apply, dotProductEquiv_apply_apply]
    have hgv : g v = fun _ : Fin 1 => v (Fin.last c) := by
      funext i
      simp [g, LinearMap.funLeft]
    rw [hgv]
    rw [dotProduct, dotProduct, Fin.sum_univ_one, Fin.sum_univ_castSucc]
    have hzero : ∀ i : Fin c, (φ ∘ r') i.castSucc * v i.castSucc = 0 := by
      intro i
      have hri : r' i.castSucc = r i := by
        dsimp only [r']
        exact Fin.snoc_castSucc (α := fun _ : Fin (c + 1) => A) (x := t) (p := r) (i := i)
      simp [Function.comp_apply, hri, hr_zero i]
    rw [Finset.sum_eq_zero (fun i _ => hzero i), zero_add]
    have hlast : (φ ∘ r') (Fin.last c) = t' 0 := by
      have hrlast : r' (Fin.last c) = t := by
        dsimp only [r']
        exact Fin.snoc_last (α := fun _ : Fin (c + 1) => A) (x := t) (p := r)
      simp [Function.comp_apply, hrlast, t', φ]
    rw [hlast]
  let κ : TauCeti.koszulComplex (dotProductEquiv B (Fin (c + 1)) (φ ∘ r')) ⟶
      TauCeti.koszulComplex (dotProductEquiv B (Fin 1) t') :=
    TauCeti.koszulComplex.map g hg
  let χ : TauCeti.koszulComplex (dotProductEquiv A (Fin (c + 1)) r') ⟶
      (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj
        (TauCeti.koszulComplex (dotProductEquiv B (Fin 1) t')) :=
    ψ ≫ (G.mapHomologicalComplex (ComplexShape.down ℕ)).map κ
  let π0 : K0.extend e ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Kt.extend e) :=
    (e.extendFunctor (ModuleCat.{u} A)).map χ ≫
      (G.mapHomologicalComplexExtendObjIso e Kt).inv
  have hχ_apply (k : ℕ) (v : Fin k → Fin (c + 1) → A) :
      (χ.f k).hom (exteriorPower.ιMulti A k v) =
        exteriorPower.ιMulti B k (fun i => g (φ ∘ v i)) := by
    have hχ_f : χ.f k = ψ.f k ≫ G.map (κ.f k) := rfl
    rw [hχ_f, ModuleCat.hom_comp]
    change (G.map (κ.f k)).hom ((ψ.f k).hom (exteriorPower.ιMulti A k v)) = _
    rw [hψ k v]
    rw [TauCeti.koszulComplex.map_f]
    change (exteriorPower.map k g) (exteriorPower.ιMulti B k (fun i => φ ∘ v i)) = _
    rw [exteriorPower.map_apply_ιMulti]
    rfl
  have hk : ∀ k : ℕ, e.f k = -(k : ℤ) := fun k => rfl
  have hπ0_f (k : ℕ) :
      π0.f (-(k : ℤ)) =
        (K0.extendXIso e (hk k)).hom ≫
          χ.f k ≫
            G.map ((Kt.extendXIso e (hk k)).inv) := by
    have hinv_f :
        (G.mapHomologicalComplexExtendObjIso e Kt).inv.f (-(k : ℤ)) =
          (((G.mapHomologicalComplex (ComplexShape.down ℕ)).obj Kt).extendXIso e
              (hk k)).hom ≫
            G.map ((Kt.extendXIso e (hk k)).inv) := by
      let Liso := Kt.extendXIso e (hk k)
      let M := (G.mapHomologicalComplex (ComplexShape.down ℕ)).obj Kt
      have hhom := congrArg (fun z => z.f (-(k : ℤ)))
        (G.mapHomologicalComplexExtendObjIso e Kt).hom_inv_id
      simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at hhom
      rw [CategoryTheory.Functor.mapHomologicalComplexExtendObjIso_hom_f,
        CategoryTheory.Functor.mapHomologicalComplexExtendXIso_hom
          (F := G) (e := e) (K := Kt) (i := k) (i' := -(k : ℤ)) (h := hk k)] at hhom
      apply (cancel_epi (G.map Liso.hom ≫ (M.extendXIso e (hk k)).inv)).mp
      rw [hhom]
      dsimp only [Liso, M]
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, Iso.hom_inv_id]
      simp
    dsimp only [π0]
    rw [HomologicalComplex.comp_f]
    rw [ComplexShape.Embedding.extendFunctor_map]
    rw [HomologicalComplex.extendMap_f (h := hk k)]
    rw [hinv_f]
    dsimp only [Kt]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc]
  have hsrc : koszulCochain r' = K0.extend e := koszulCochain_def r'
  have htrg : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Kt.extend e) =
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (koszulCochain t') :=
    congrArg (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (koszulCochain_def t').symm
  let π : koszulCochain r' ⟶
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (koszulCochain t') :=
    eqToHom hsrc ≫ π0 ≫ eqToHom htrg
  have hπ_f (k : ℕ) :
      π.f (-(k : ℤ)) =
        (koszulCochainXIso r' (k := k) (n := -(k : ℤ)) rfl).hom ≫
          χ.f k ≫
            G.map ((koszulCochainXIso t' (k := k) (n := -(k : ℤ)) rfl).inv) := by
    have hleft : (eqToHom hsrc).f (-(k : ℤ)) ≫ (K0.extendXIso e (hk k)).hom =
        (koszulCochainXIso r' (k := k) (n := -(k : ℤ)) rfl).hom := by
      rw [HomologicalComplex.eqToHom_f]
      exact (koszulCochainXIso_hom_eq r' (k := k) (n := -(k : ℤ)) rfl).symm
    have hright : G.map ((Kt.extendXIso e (hk k)).inv) ≫ (eqToHom htrg).f (-(k : ℤ)) =
        G.map ((koszulCochainXIso t' (k := k) (n := -(k : ℤ)) rfl).inv) := by
      have hcast : (eqToHom htrg).f (-(k : ℤ)) =
          G.map (eqToHom (congrArg
            (fun K : CochainComplex (ModuleCat.{u} B) ℤ => K.X (-(k : ℤ)))
            (koszulCochain_def t')).symm) := by
        rw [HomologicalComplex.eqToHom_f, eqToHom_map]
      rw [hcast, ← Functor.map_comp]
      exact congrArg (fun z => G.map z)
        (koszulCochainXIso_inv_eq t' (k := k) (n := -(k : ℤ)) rfl).symm
    dsimp only [π]
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hπ0_f k]
    rw [← Category.assoc, ← Category.assoc]
    rw [hleft]
    simp only [Category.assoc]
    rw [hright]
  have hπ_zero : π.f 0 =
      (koszulCochainXIso r' (k := 0) (n := 0) rfl).hom ≫
        χ.f 0 ≫
          G.map ((koszulCochainXIso t' (k := 0) (n := 0) rfl).inv) := by
    simpa using hπ_f 0
  have hπ_neg_one : π.f (-((1 : ℕ) : ℤ)) =
      (koszulCochainXIso r' (k := 1) (n := -((1 : ℕ) : ℤ)) rfl).hom ≫
        χ.f 1 ≫
          G.map ((koszulCochainXIso t' (k := 1) (n := -((1 : ℕ) : ℤ)) rfl).inv) := by
    simpa using hπ_f 1
  have hdeg : ∀ {R E : Type u} [CommRing R] [AddCommGroup E] [Module R E]
      (ψd : Module.Dual R E) (w : Fin 0 → E),
      (koszulAugmentationChainMap R E ψd).f 0 (exteriorPower.ιMulti R 0 w) =
        ULift.up (Ideal.Quotient.mk (Ideal.span (Set.range ψd)) (1 : R)) := by
    intro R E _ _ _ ψd w
    apply ULift.ext
    rw [koszulAugmentationChainMap_f_zero_down_apply, koszulDegreeZeroAugmentation_def]
    change Ideal.Quotient.mk (Ideal.span (Set.range ψd))
      (ExteriorAlgebra.algebraMapInv
        ((exteriorPower.ιMulti R 0 w : ⋀[R]^0 E) : ExteriorAlgebra R E)) =
        Ideal.Quotient.mk (Ideal.span (Set.range ψd)) (1 : R)
    congr 1
    rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_zero_apply, map_one]
  let Rfun : (TauCeti.koszulComplex (dotProductEquiv A (Fin (c + 1)) (Fin.snoc r t))).X 1 ⟶
      (TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).X 0 :=
    ModuleCat.ofHom (exteriorPower.map 0 (LinearMap.funLeft A A Fin.castSucc) ∘ₗ
      TauCeti.koszulDifferential (LinearMap.proj (Fin.last c)) 0)
  have hδ' : (koszulCochainXIso (Fin.snoc r t : Fin (c + 1) → A)
        (k := 1) (n := -((1 : ℕ) : ℤ)) rfl).inv ≫
      δ.f (-((1 : ℕ) : ℤ)) ≫
        (koszulCochainXIso r (k := 0) (n := 0) rfl).hom = Rfun := by
    simpa [Rfun] using hδ
  refine ⟨π, ?_, ?_⟩
  · apply HomologicalComplex.to_single_hom_ext (j := (0 : ℤ))
    simp only [HomologicalComplex.comp_f, Category.assoc]
    rw [hπ_zero]
    simp only [CategoryTheory.Functor.mapHomologicalComplex_map_f]
    rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
    rw [koszulCochainAug_f_zero r', koszulCochainAug_f_zero t']
    have hsingleβ : ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).map β).f 0 =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (ModuleCat.of A (ULift.{u} B'))).hom ≫ β ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (G.obj (ModuleCat.of B (ULift.{u} B₀)))).inv := by
      change ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).map β).f 0 = _
      rw [HomologicalComplex.single_map_f_self]
    rw [hsingleβ]
    dsimp only [B₀, B']
    simp only [CategoryTheory.Functor.map_comp, Category.assoc,
      ChainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv,
      Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
    rw [← CategoryTheory.Functor.mapIso_inv, ← CategoryTheory.Functor.mapIso_hom]
    simp only [Iso.inv_hom_id_assoc]
    let upT := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (ModuleCat.of B (ULift.{u} (B ⧸ Ideal.span (Set.range (dotProductEquiv B (Fin 1) t')))))
    have hupT_inv : G.map upT.inv = (G.mapIso upT).inv :=
      (CategoryTheory.Functor.mapIso_inv G upT).symm
    have hupT_hom : G.map upT.hom = (G.mapIso upT).hom :=
      (CategoryTheory.Functor.mapIso_hom G upT).symm
    rw [hupT_inv, hupT_hom, Iso.inv_hom_id_assoc]
    apply (cancel_epi (koszulCochainXIso r' (k := 0) (n := 0) rfl).hom).mpr
    simp only [← Category.assoc]
    apply (cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (G.obj (ModuleCat.of B
        (ULift.{u} (B ⧸ Ideal.span (Set.range (dotProductEquiv B (Fin 1) t'))))))).inv).mpr
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change (G.map ((koszulAugmentationChainMap B (Fin 1 → B)
        (dotProductEquiv B (Fin 1) t')).f 0)).hom
        ((χ.f 0).hom (exteriorPower.ιMulti A 0 v)) =
      β.hom ((koszulAugmentationChainMap A (Fin (c + 1) → A)
        (dotProductEquiv A (Fin (c + 1)) r')).f 0 (exteriorPower.ιMulti A 0 v))
    rw [hχ_apply 0 v]
    change (koszulAugmentationChainMap B (Fin 1 → B) (dotProductEquiv B (Fin 1) t')).f 0
        (exteriorPower.ιMulti B 0 (fun i => g (φ ∘ v i))) =
      β.hom ((koszulAugmentationChainMap A (Fin (c + 1) → A)
        (dotProductEquiv A (Fin (c + 1)) r')).f 0 (exteriorPower.ιMulti A 0 v))
    rw [hdeg (dotProductEquiv B (Fin 1) t') (fun i => g (φ ∘ v i)),
      hdeg (dotProductEquiv A (Fin (c + 1)) r') v, hβ 1]
    simp
  · intro q hq
    dsimp only [r'] at *
    apply HomologicalComplex.to_single_hom_ext (j := -((1 : ℕ) : ℤ))
    simp only [HomologicalComplex.comp_f, Category.assoc]
    rw [hπ_neg_one]
    simp only [CategoryTheory.Functor.mapHomologicalComplex_map_f]
    have hsm := HomologicalComplex.singleMapHomologicalComplex_hom_app_self
      (F := G) (c := ComplexShape.up ℤ) (j := -((1 : ℕ) : ℤ)) (X := ModuleCat.of B B)
    rw [hsm]
    have hsingleγ :
        ((CochainComplex.singleFunctor (ModuleCat.{u} A) (-((1 : ℕ) : ℤ))).map γ).f (-((1 : ℕ) : ℤ)) =
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-((1 : ℕ) : ℤ))
            (G.obj (ModuleCat.of B B))).hom ≫ γ ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-((1 : ℕ) : ℤ))
            (ModuleCat.of A (ULift.{u} B))).inv := by
      change ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ)
        (-((1 : ℕ) : ℤ))).map γ).f (-((1 : ℕ) : ℤ)) = _
      rw [HomologicalComplex.single_map_f_self]
    rw [hsingleγ]
    have hshiftaug : (((koszulCochainAug r)⟦(1 : ℤ)⟧').f (-((1 : ℕ) : ℤ))) =
        (koszulCochainAug r).f 0 := by
      rw [CochainComplex.shiftFunctor_map_f']
      congr 1
    rw [hshiftaug, koszulCochainAug_f_zero r]
    dsimp only [B₀, B', t']
    simp only [CategoryTheory.Functor.map_comp, ChainComplex.single₀ObjXSelf, Iso.refl_hom,
      Iso.refl_inv, Category.id_comp, Category.comp_id, CategoryTheory.Functor.map_id]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc]
    have hδmove : δ.f (-((1 : ℕ) : ℤ)) ≫
        (koszulCochainXIso r (k := 0) (n := 0) rfl).hom =
        (koszulCochainXIso (Fin.snoc r t : Fin (c + 1) → A)
          (k := 1) (n := -((1 : ℕ) : ℤ)) rfl).hom ≫ Rfun := by
      have h1 := congrArg (fun z =>
        (koszulCochainXIso (Fin.snoc r t : Fin (c + 1) → A)
          (k := 1) (n := -((1 : ℕ) : ℤ)) rfl).hom ≫ z) hδ'
      rw [Iso.hom_inv_id_assoc] at h1
      exact h1
    conv_rhs => rw [← Category.assoc]
    rw [hδmove]
    conv_rhs => rw [Category.assoc]
    apply (cancel_epi (koszulCochainXIso (Fin.snoc r t : Fin (c + 1) → A)
      (k := 1) (n := -((1 : ℕ) : ℤ)) rfl).hom).mpr
    have hsuffix :
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (ModuleCat.of A (ULift.{u} (A ⧸
            Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))).inv ≫
          (((CochainComplex.singleFunctors (ModuleCat.{u} A)).shiftIso 1
            (-((1 : ℕ) : ℤ)) 0 (by omega)).hom.app
              (ModuleCat.of A (ULift.{u} (A ⧸
                Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))).f (-((1 : ℕ) : ℤ)) =
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-((1 : ℕ) : ℤ))
          (ModuleCat.of A (ULift.{u} (A ⧸
            Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))).inv := by
      rfl
    rw [hsuffix]
    simp only [← Category.assoc]
    apply (cancel_mono ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-((1 : ℕ) : ℤ))
      (ModuleCat.of A (ULift.{u} (A ⧸
        Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))).inv)).mpr
    let upX := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-((1 : ℕ) : ℤ))
      (ModuleCat.of B B)
    let topMap : (TauCeti.koszulComplex (dotProductEquiv B (Fin 1) t')).X 1 ⟶
        ModuleCat.of B B :=
      (koszulCochainXIso t' (k := 1) (n := -((1 : ℕ) : ℤ)) rfl).inv ≫
        q.f (-((1 : ℕ) : ℤ)) ≫ upX.hom
    have htop : topMap.hom (exteriorPower.ιMulti B 1
        (fun j : Fin 1 => Pi.single j (1 : B))) = 1 := by
      rw [koszulTopValue_def t' q] at hq
      simpa [topMap, upX, ModuleCat.hom_comp, LinearMap.comp_apply] using hq
    apply ModuleCat.hom_ext
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    let xlast : A := v 0 (Fin.last c)
    have hχ_val : (χ.f 1).hom (exteriorPower.ιMulti A 1 v) =
        (φ xlast) • exteriorPower.ιMulti B 1
          (fun j : Fin 1 => Pi.single j (1 : B)) := by
      rw [hχ_apply 1 v]
      apply (exteriorPower.oneEquiv B (Fin 1 → B)).injective
      rw [map_smul, exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]
      funext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      simp [xlast, g, LinearMap.funLeft, Function.comp_apply, φ]
    have hRfun : Rfun.hom (exteriorPower.ιMulti A 1 v) =
        xlast • exteriorPower.ιMulti A 0 (fun i : Fin 0 => Fin.elim0 i) := by
      dsimp [Rfun, xlast]
      change (exteriorPower.map 0 (LinearMap.funLeft A A Fin.castSucc)
        (TauCeti.koszulDifferential (LinearMap.proj (Fin.last c)) 0
          (exteriorPower.ιMulti A 1 v))) = _
      rw [TauCeti.koszulDifferential_ιMulti, Fin.sum_univ_succ]
      simp only [Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_mul,
        LinearMap.proj_apply]
      rw [map_smul]
      congr 1
      rw [exteriorPower.map_apply_ιMulti]
      congr 1
      funext i
      exact Fin.elim0 i
    change γ.hom (topMap.hom ((χ.f 1).hom (exteriorPower.ιMulti A 1 v))) =
      ((koszulAugmentationChainMap A (Fin c → A)
        (dotProductEquiv A (Fin c) r)).f 0).hom
        (Rfun.hom (exteriorPower.ιMulti A 1 v))
    rw [hχ_val]
    erw [map_smul]
    erw [htop]
    simp only [smul_eq_mul, mul_one]
    rw [hγ]
    rw [hRfun]
    erw [map_smul]
    erw [hdeg (dotProductEquiv A (Fin c) r) (fun i : Fin 0 => Fin.elim0 i)]
    apply ULift.ext
    rw [ULift.smul_down]
    change φ xlast = xlast • (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) (1 : A))
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_one, mul_one]

end HodgeAtoms
