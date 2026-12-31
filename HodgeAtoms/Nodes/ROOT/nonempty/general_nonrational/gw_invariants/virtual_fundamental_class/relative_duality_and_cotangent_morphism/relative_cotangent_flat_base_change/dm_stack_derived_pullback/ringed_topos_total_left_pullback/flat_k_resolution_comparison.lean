module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.FlatKResolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists

/-!
# Flat K-flat resolutions compute the total left derived module pullback

For a ringed-topos morphism `φ`, Mathlib's total left derived functor `Lφ*` of the
degreewise module pullback (the functor `ringedToposTotalLeftPullback R S φ`), evaluated on a complex `K` is identified with the
localization of the degreewise pullback of any `FlatKResolution` of `K`. The comparison is
the canonical one given by the counit of Mathlib's total left derived functor, and it is
compatible with chain maps of resolutions and with roofs in the source derived category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The derived pullback is computed by every flat K-flat resolution. The comparison is
characterized by the derived counit and respects chain maps of resolutions. Every derived
morphism can be represented between any chosen resolutions by a roof of flat K-flat complexes.
Applying the ordinary pullback to the legs of any such roof computes the derived map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.flat_k_resolution_comparison"]
theorem ringedToposTotalLeftPullback_flatKResolution_comparison
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    let Mod := SheafOfModules.{w} (ringCatSheaf R)
    let q := HomotopyCategory.quotient Mod (ComplexShape.up ℤ)
    let L := DerivedCategory.Qh (C := Mod)
    let W := HomotopyCategory.quasiIso Mod (ComplexShape.up ℤ)
    let Q := q ⋙ L
    ∃ hAdd : (modulePullback R S φ).Additive,
      letI : (modulePullback R S φ).Additive := hAdd
      let T := (modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh)
      let F := (@Functor.mapHomotopyCategory _ _ _ _ _ _ _ (modulePullback R S φ)
        hAdd (ComplexShape.up ℤ)) ⋙ DerivedCategory.Qh
      ∃ hDerived : F.HasLeftDerivedFunctor W,
        let LF := @Functor.totalLeftDerived _ _ _ _ _ _ F L W _ hDerived
        let ε := @Functor.totalLeftDerivedCounit _ _ _ _ _ _ F L W _ hDerived
        ∃ e : ∀ (X : CochainComplex Mod ℤ) (r : FlatKResolution R X),
            LF.obj (Q.obj X) ≅ T.obj r.P,
          (∀ (X : CochainComplex Mod ℤ) (r : FlatKResolution R X),
            LF.map (Q.map r.toK) ≫ (e X r).hom = ε.app (q.obj r.P)) ∧
          (∀ (X Y : CochainComplex Mod ℤ) (r : FlatKResolution R X) (s : FlatKResolution R Y)
              (h : X ⟶ Y) (g : r.P ⟶ s.P), g ≫ s.toK = r.toK ≫ h →
            LF.map (Q.map h) ≫ (e Y s).hom = (e X r).hom ≫ T.map g) ∧
          (∀ (X Y : CochainComplex Mod ℤ) (f : Q.obj X ⟶ Q.obj Y)
              (r : FlatKResolution R X) (s : FlatKResolution R Y),
            let represents := fun (M : CochainComplex Mod ℤ) (a : M ⟶ r.P) (b : M ⟶ s.P) =>
              Q.map a ≫ Q.map r.toK ≫ f = Q.map b ≫ Q.map s.toK
            (∃ (M : CochainComplex Mod ℤ) (a : M ⟶ r.P) (b : M ⟶ s.P),
              CochainComplex.IsKFlat M ∧ (∀ n, Flat R (M.X n)) ∧
              QuasiIso a ∧ represents M a b) ∧
            (∀ (M : CochainComplex Mod ℤ) (a : M ⟶ r.P) (b : M ⟶ s.P),
              CochainComplex.IsKFlat M → (∀ n, Flat R (M.X n)) →
              QuasiIso a → represents M a b →
              ∃ ha : IsIso (T.map a),
                LF.map f ≫ (e Y s).hom =
                  (e X r).hom ≫ @inv _ _ _ _ (T.map a) ha ≫ T.map b)) := by
  -- The pushforward of the structure map is a right adjoint, as in
  -- `ringedToposTotalLeftPullback`, so the K-flat derivability package applies.
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  let : (SheafOfModules.pushforward α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  obtain ⟨hAdd, ⟨_, hDerived⟩⟩ := modulePullback_preserves_kflat_and_quasi_iso R S φ
  let : (modulePullback R S φ).Additive := hAdd
  let F :=
    (@Functor.mapHomotopyCategory _ _ _ _ _ _ _ (modulePullback R S φ) hAdd
        (ComplexShape.up ℤ)) ⋙
      DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
  let L := DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf R))
  let : Functor.HasLeftDerivedFunctor F W := hDerived
  let LF := Functor.totalLeftDerived F L W
  let ε := Functor.totalLeftDerivedCounit F L W
  let q := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
  let qS := HomotopyCategory.quotient (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)
  let φc := (modulePullback R S φ).mapHomologicalComplex (ComplexShape.up ℤ)
  let Q := q ⋙ L
  let T := φc ⋙ (qS ⋙ DerivedCategory.Qh)
  let Φ := LocalizerMorphism.ofEq
    (W₁ := (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)).inverseImage
      (ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k))))
    (W₂ := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
      (ComplexShape.up ℤ))
    (F := ObjectProperty.ι (fun X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R))
      (ComplexShape.up ℤ) => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)))
    rfl
  have : Φ.IsLeftDerivabilityStructure := kflatFlatTerms_isLeftDerivabilityStructure R
  have hDer : Φ.Derives F := by
    intro X Y f hf
    have hQ : QuasiIso f.hom.out :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 <| by
        rw [HomotopyCategory.quotient_map_out]
        exact hf
    have hPull : QuasiIso (φc.map f.hom.out) :=
      modulePullback_preserves_quasiIso R S φ _ _ X.property.2 Y.property.2
        X.property.1 Y.property.1 _ hQ
    have hIso : IsIso (DerivedCategory.Qh.map (qS.map (φc.map f.hom.out))) :=
      Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) _
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
    dsimp only [Φ, F]
    rw [LocalizerMorphism.ofEq_functor, Functor.comp_map, Functor.comp_map,
      ObjectProperty.ι_map, ← HomotopyCategory.quotient_map_out f.hom]
    exact hIso
  have eps_iso (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
      (hK : CochainComplex.IsKFlat P) (hFlat : ∀ n, Flat R (P.X n)) :
      IsIso (ε.app (q.obj P)) := by
    have hprop : CochainComplex.IsKFlat ((q.obj P).as) ∧ ∀ k, Flat R (((q.obj P).as).X k) := by
      rw [HomotopyCategory.quotient_obj_as]
      exact ⟨hK, hFlat⟩
    have hIso := hDer.isIso' ε ⟨q.obj P, hprop⟩
    simp only [Φ] at hIso
    exact hIso
  have toK_iso (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
      (r : FlatKResolution R X) :
      IsIso (LF.map (L.map (q.map r.toK))) := by
    have : IsIso (L.map (q.map r.toK)) :=
      Localization.inverts L W _
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff r.toK).2 r.quasi_iso)
    infer_instance
  -- `eHom X r = L(Q(toK))⁻¹ ≫ ε_P`. The counit is an isomorphism on a flat K-flat
  -- complex, and `Q(toK)` is an isomorphism because `toK` is a quasi-isomorphism.
  let eHom (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
      (r : FlatKResolution R X) :
      LF.obj (L.obj (q.obj X)) ⟶ DerivedCategory.Qh.obj (qS.obj (φc.obj r.P)) :=
    have := toK_iso X r
    have := eps_iso r.P r.kFlat r.flat_terms
    inv (LF.map (L.map (q.map r.toK))) ≫ ε.app (q.obj r.P)
  let eInv (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
      (r : FlatKResolution R X) :
      DerivedCategory.Qh.obj (qS.obj (φc.obj r.P)) ⟶ LF.obj (L.obj (q.obj X)) :=
    have := toK_iso X r
    have := eps_iso r.P r.kFlat r.flat_terms
    inv (ε.app (q.obj r.P)) ≫ LF.map (L.map (q.map r.toK))
  have e_hom_inv (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
      (r : FlatKResolution R X) : eHom X r ≫ eInv X r = 𝟙 _ := by
    have := toK_iso X r
    have := eps_iso r.P r.kFlat r.flat_terms
    simp [eHom, eInv]
  have e_inv_hom (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
      (r : FlatKResolution R X) : eInv X r ≫ eHom X r = 𝟙 _ := by
    have := toK_iso X r
    have := eps_iso r.P r.kFlat r.flat_terms
    simp [eHom, eInv]
  let e (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
      (r : FlatKResolution R X) :
      LF.obj (L.obj (q.obj X)) ≅ DerivedCategory.Qh.obj (qS.obj (φc.obj r.P)) :=
    Iso.mk (eHom X r) (eInv X r) (e_hom_inv X r) (e_inv_hom X r)
  have canonical (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
      (r : FlatKResolution R X) :
      LF.map (L.map (q.map r.toK)) ≫ (e X r).hom = ε.app (q.obj r.P) := by
    have := toK_iso X r
    have := eps_iso r.P r.kFlat r.flat_terms
    change LF.map (L.map (q.map r.toK)) ≫
        (inv (LF.map (L.map (q.map r.toK))) ≫ ε.app (q.obj r.P)) =
      ε.app (q.obj r.P)
    rw [IsIso.hom_inv_id_assoc]
  have naturality (X Y : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
      (r : FlatKResolution R X) (s : FlatKResolution R Y) (hm : X ⟶ Y) (g : r.P ⟶ s.P)
      (hg : g ≫ s.toK = r.toK ≫ hm) :
      LF.map (L.map (q.map hm)) ≫ (e Y s).hom =
        (e X r).hom ≫ DerivedCategory.Qh.map (qS.map (φc.map g)) := by
    have := toK_iso X r
    have := toK_iso Y s
    have := eps_iso r.P r.kFlat r.flat_terms
    have := eps_iso s.P s.kFlat s.flat_terms
    set uX := LF.map (L.map (q.map r.toK))
    set uY := LF.map (L.map (q.map s.toK))
    set εX := ε.app (q.obj r.P)
    set εY := ε.app (q.obj s.P)
    have hsq : uX ≫ LF.map (L.map (q.map hm)) = LF.map (L.map (q.map g)) ≫ uY := by
      simp only [uX, uY]
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
        ← Functor.map_comp, ← Functor.map_comp, ← hg]
    have hnat : LF.map (L.map (q.map g)) ≫ εY = εX ≫ F.map (q.map g) := by
      simpa only [εX, εY, Functor.comp_map] using ε.naturality (q.map g)
    have hFg : F.map (q.map g) = DerivedCategory.Qh.map (qS.map (φc.map g)) := by
      simp only [F, Functor.comp_map]
      rw [Functor.mapHomotopyCategory_map]
    apply (cancel_epi uX).1
    change uX ≫ (LF.map (L.map (q.map hm)) ≫ (inv uY ≫ εY)) =
      uX ≫ ((inv uX ≫ εX) ≫ DerivedCategory.Qh.map (qS.map (φc.map g)))
    have step1 : uX ≫ (LF.map (L.map (q.map hm)) ≫ (inv uY ≫ εY)) =
        (uX ≫ LF.map (L.map (q.map hm))) ≫ (inv uY ≫ εY) :=
      (Category.assoc _ _ _).symm
    have step2 : (uX ≫ LF.map (L.map (q.map hm))) ≫ (inv uY ≫ εY) =
        (LF.map (L.map (q.map g)) ≫ uY) ≫ (inv uY ≫ εY) := by
      rw [hsq]
    have step3 : (LF.map (L.map (q.map g)) ≫ uY) ≫ (inv uY ≫ εY) =
        LF.map (L.map (q.map g)) ≫ (uY ≫ (inv uY ≫ εY)) :=
      Category.assoc _ _ _
    have step4 : LF.map (L.map (q.map g)) ≫ (uY ≫ (inv uY ≫ εY)) =
        LF.map (L.map (q.map g)) ≫ εY := by
      rw [IsIso.hom_inv_id_assoc]
    have step6 : εX ≫ F.map (q.map g) =
        uX ≫ (inv uX ≫ (εX ≫ F.map (q.map g))) :=
      (IsIso.hom_inv_id_assoc (f := uX) (εX ≫ F.map (q.map g))).symm
    have step7 : uX ≫ (inv uX ≫ (εX ≫ F.map (q.map g))) =
        uX ≫ ((inv uX ≫ εX) ≫ F.map (q.map g)) := by
      simp
    have step8 : uX ≫ ((inv uX ≫ εX) ≫ F.map (q.map g)) =
        uX ≫ ((inv uX ≫ εX) ≫ DerivedCategory.Qh.map (qS.map (φc.map g))) := by
      rw [hFg]
    exact step1.trans (step2.trans (step3.trans (step4.trans (hnat.trans
      (step6.trans (step7.trans step8))))))
  have counit_naturality {A B : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ}
      (g : A ⟶ B) :
      LF.map (Q.map g) ≫ ε.app (q.obj B) = ε.app (q.obj A) ≫ T.map g := by
    have hnat : LF.map (L.map (q.map g)) ≫ ε.app (q.obj B) =
        ε.app (q.obj A) ≫ F.map (q.map g) := by
      simpa only [Functor.comp_map] using ε.naturality (q.map g)
    have hFg : F.map (q.map g) = T.map g := by
      simp only [F, T, Functor.comp_map]
      rw [Functor.mapHomotopyCategory_map]
    simpa only [Q, Functor.comp_map, hFg] using hnat
  have leg (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
      (r : FlatKResolution R X) {M : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ}
      (a : M ⟶ r.P) :
      LF.map (Q.map a ≫ Q.map r.toK) ≫ (e X r).hom =
        ε.app (q.obj M) ≫ T.map a := by
    have hcanonical : LF.map (Q.map r.toK) ≫ (e X r).hom = ε.app (q.obj r.P) :=
      canonical X r
    rw [Functor.map_comp, Category.assoc, hcanonical]
    exact counit_naturality a
  refine ⟨hAdd, hDerived, e, canonical, naturality, ?_⟩
  intro X Y f r s
  constructor
  · have : IsIso (Q.map s.toK) :=
      Localization.inverts L W _ ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 s.quasi_iso)
    let f' := Q.map r.toK ≫ f ≫ inv (Q.map s.toK)
    obtain ⟨ρ, hρ⟩ :=
      Localization.exists_rightFraction (X := q.obj r.P) (Y := q.obj s.P) L W f'
    have hrho := ρ.map_s_comp_map L (Localization.inverts L W)
    rw [← hρ] at hrho
    obtain ⟨N, a, ha, b, rfl⟩ := ρ.cases
    obtain ⟨N, rfl⟩ := HomotopyCategory.quotient_obj_surjective N
    obtain ⟨a, rfl⟩ := q.map_surjective a
    obtain ⟨b, rfl⟩ := q.map_surjective b
    change Q.map a ≫ f' = Q.map b at hrho
    have hroof : Q.map a ≫ Q.map r.toK ≫ f = Q.map b ≫ Q.map s.toK := by
      simpa only [f', Category.assoc, IsIso.inv_hom_id, Category.comp_id] using
        congrArg (· ≫ Q.map s.toK) hrho
    obtain ⟨t⟩ := (FlatKResolution.exists R).1 N
    have : QuasiIso a := (HomotopyCategory.quotient_map_mem_quasiIso_iff a).1 ha
    have := t.quasi_iso
    refine ⟨t.P, t.toK ≫ a, t.toK ≫ b, t.kFlat, t.flat_terms, inferInstance, ?_⟩
    change Q.map (t.toK ≫ a) ≫ Q.map r.toK ≫ f = Q.map (t.toK ≫ b) ≫ Q.map s.toK
    simp only [Functor.map_comp, Category.assoc, hroof]
  · intro M a b hM hFlat ha hab
    change Q.map a ≫ Q.map r.toK ≫ f = Q.map b ≫ Q.map s.toK at hab
    have : IsIso (Q.map a) :=
      Localization.inverts L W _ ((HomotopyCategory.quotient_map_mem_quasiIso_iff a).2 ha)
    have : IsIso (Q.map r.toK) :=
      Localization.inverts L W _ ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 r.quasi_iso)
    have hPull := modulePullback_preserves_quasiIso R S φ M r.P hFlat r.flat_terms hM r.kFlat a ha
    have hTa : IsIso (T.map a) :=
      Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) _
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
    refine ⟨hTa, ?_⟩
    change LF.map f ≫ (e Y s).hom = (e X r).hom ≫ inv (T.map a) ≫ T.map b
    apply (cancel_epi (LF.map (Q.map a ≫ Q.map r.toK))).1
    calc
      _ = LF.map (Q.map b ≫ Q.map s.toK) ≫ (e Y s).hom := by
        rw [← Functor.map_comp_assoc, Category.assoc, hab]
      _ = ε.app (q.obj M) ≫ T.map b := leg Y s b
      _ = _ := by
        rw [← Category.assoc, leg X r a, Category.assoc, IsIso.hom_inv_id_assoc]

end CategoryTheory.Sheaf
