module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.AB

public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace Opposite

universe u

attribute [local instance 2000] Subobject.completeSemilatticeSup

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.finitely_generated_subsheaf_filtration.finite_image_family"]
theorem HodgeAtoms.finitely_generated_subsheaf_filtration_finite_image_family
    {T : TopCat.{u}}
    (G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (Z : Opens T → Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u})
    (one : ∀ W : Opens T, (Z W).obj.obj (op W))
    (φ : ∀ p : Σ W : Opens T, G.obj.obj (op W), Z p.1 ⟶ G)
    (hφ : ∀ p, (φ p).hom.app (op p.1) (one p.1) = p.2) :
    let J := Opens.grothendieckTopology T
    letI : HasFiniteBiproducts (Sheaf J AddCommGrpCat.{u}) := Abelian.hasFiniteBiproducts
    letI : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) := inferInstance
    letI : HasColimitsOfSize.{u, u} (Sheaf J AddCommGrpCat.{u}) :=
      IsGrothendieckAbelian.hasColimits.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
    letI : HasCoproducts.{u} (Sheaf J AddCommGrpCat.{u}) :=
      ⟨fun I => (IsGrothendieckAbelian.hasColimits.{u, u, u + 1}
        (C := Sheaf J AddCommGrpCat.{u})).has_colimits_of_shape (Discrete I)⟩
    letI : WellPowered.{u} (Sheaf J AddCommGrpCat.{u}) :=
      IsGrothendieckAbelian.wellPowered.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
    let gen : List (Σ W : Opens T, G.obj.obj (op W)) → Subobject G := fun σ =>
      imageSubobject (biproduct.desc fun i : Fin σ.length => φ (σ.get i))
    let FG : Set (Subobject G) := Set.range gen
    let F : FG ⥤ Sheaf J AddCommGrpCat.{u} :=
      (Monotone.functor (f := fun X : FG => (X : Subobject G)) fun _ _ h => h) ⋙
        Subobject.underlying
    let cocone : Cocone F :=
      { pt := G
        ι := { app := fun X => (X : Subobject G).arrow
               naturality := fun X Y f => by
                 simp [F, Monotone.functor] } }
    (FG.Nonempty ∧ DirectedOn (· ≤ ·) FG ∧ sSup FG = ⊤ ∧ Nonempty (IsColimit cocone)) ∧
      (gen [] = ⊥ ∧
        ∀ (σ : List (Σ W : Opens T, G.obj.obj (op W))) (i : ℕ) (hi : i < σ.length),
          ∃ h : gen (σ.take i) ≤ gen (σ.take (i + 1)),
            ∃ hf : Subobject.Factors (gen (σ.take (i + 1))) (φ (σ.get ⟨i, hi⟩)),
              Epi (Subobject.factorThru (gen (σ.take (i + 1))) (φ (σ.get ⟨i, hi⟩)) hf ≫
                cokernel.π (Subobject.ofLE _ _ h))) := by
  classical
  let J := Opens.grothendieckTopology T
  let : HasFiniteBiproducts (Sheaf J AddCommGrpCat.{u}) := Abelian.hasFiniteBiproducts
  let : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) := inferInstance
  let : HasColimitsOfSize.{u, u} (Sheaf J AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.hasColimits.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
  let : HasCoproducts.{u} (Sheaf J AddCommGrpCat.{u}) :=
    ⟨fun I => (IsGrothendieckAbelian.hasColimits.{u, u, u + 1}
      (C := Sheaf J AddCommGrpCat.{u})).has_colimits_of_shape (Discrete I)⟩
  let : WellPowered.{u} (Sheaf J AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.wellPowered.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
  let gen : List (Σ W : Opens T, G.obj.obj (op W)) → Subobject G := fun σ =>
    imageSubobject (biproduct.desc fun i : Fin σ.length => φ (σ.get i))
  let FG : Set (Subobject G) := Set.range gen
  let F : FG ⥤ Sheaf J AddCommGrpCat.{u} :=
    (Monotone.functor (f := fun X : FG => (X : Subobject G)) fun _ _ h => h) ⋙
      Subobject.underlying
  let cocone : Cocone F :=
    { pt := G
      ι := { app := fun X => (X : Subobject G).arrow
             naturality := fun X Y f => by
               simp [F, Monotone.functor] } }
  change (FG.Nonempty ∧ DirectedOn (· ≤ ·) FG ∧ sSup FG = ⊤ ∧ Nonempty (IsColimit cocone)) ∧ _
  have hfactors (σ : List (Σ W : Opens T, G.obj.obj (op W)))
      (a : Σ W : Opens T, G.obj.obj (op W)) (ha : a ∈ σ) :
      (gen σ).Factors (φ a) := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    rw [← biproduct.ι_desc (fun j : Fin σ.length => φ (σ.get j)) j]
    exact imageSubobject_factors_comp_self _ _
  have hle (σ τ : List (Σ W : Opens T, G.obj.obj (op W)))
      (hinc : ∀ a ∈ σ, a ∈ τ) : gen σ ≤ gen τ := by
    apply imageSubobject_le _ (biproduct.desc fun j : Fin σ.length =>
      (gen τ).factorThru (φ (σ.get j)) (hfactors τ _ (hinc _ (List.get_mem _ _))))
    apply biproduct.hom_ext'
    intro j
    simp
  have hne : FG.Nonempty := ⟨gen [], [], rfl⟩
  have hdir : DirectedOn (· ≤ ·) FG := by
    rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩
    exact ⟨gen (σ ++ τ), ⟨σ ++ τ, rfl⟩,
      hle _ _ (fun _ ha => List.mem_append_left _ ha),
      hle _ _ (fun _ ha => List.mem_append_right _ ha)⟩
  have htop : sSup FG = ⊤ := by
    let S := sSup FG
    have hcontains (p : Σ W : Opens T, G.obj.obj (op W)) : S.Factors (φ p) :=
      Subobject.factors_of_le _ (le_sSup (show gen [p] ∈ FG from ⟨[p], rfl⟩))
        (hfactors [p] p (List.mem_singleton_self p))
    have hsurj (W : Opens T) : Function.Surjective (S.arrow.hom.app (op W)) := by
      intro s
      let p : Σ W : Opens T, G.obj.obj (op W) := ⟨W, s⟩
      let lift := S.factorThru (φ p) (hcontains p)
      refine ⟨(lift.hom.app (op W)) (one W), ?_⟩
      have hw := congrArg (fun f => f.hom.app (op W))
        (Subobject.factorThru_arrow S (φ p) (hcontains p))
      have hv := ConcreteCategory.congr_hom hw (one W)
      change (S.arrow.hom.app (op W)) ((lift.hom.app (op W)) (one W)) = s
      change (S.arrow.hom.app (op W)) ((lift.hom.app (op W)) (one W)) =
        (φ p).hom.app (op W) (one W) at hv
      exact hv.trans (hφ p)
    have happ : ∀ W, Epi (S.arrow.hom.app W) := fun W =>
      (AddCommGrpCat.epi_iff_surjective _).mpr (hsurj W.unop)
    have : Epi S.arrow.hom := NatTrans.epi_of_epi_app _
    have : Epi S.arrow := (sheafToPresheaf J AddCommGrpCat.{u}).epi_of_epi_map
      (show Epi ((sheafToPresheaf J AddCommGrpCat.{u}).map S.arrow) from
        inferInstanceAs (Epi S.arrow.hom))
    exact (Subobject.isIso_arrow_iff_eq_top S).mp (isIso_of_mono_of_epi S.arrow)
  have hcol : Nonempty (IsColimit cocone) := by
    let : Nonempty FG := hne.to_subtype
    let : IsDirectedOrder FG := ⟨fun X Y => by
      obtain ⟨Z, hZ, hXZ, hYZ⟩ := hdir X.val X.property Y.val Y.property
      exact ⟨⟨Z, hZ⟩, hXZ, hYZ⟩⟩
    let : IsFiltered FG := inferInstance
    let e := equivSmallModel.{u} FG
    let : IsFiltered (SmallModel.{u} FG) := IsFiltered.of_equivalence e
    let D : SmallModel.{u} FG ⥤ MonoOver G :=
      e.inverse ⋙ (Monotone.functor (f := fun X : FG => (X : Subobject G)) fun _ _ h => h) ⋙
        Subobject.representative
    let c : Cocone (D ⋙ MonoOver.forget G) :=
      { pt := Over.mk (𝟙 G)
        ι := { app := fun X => Over.homMk ((D.obj X).obj.hom) (by simp)
               naturality := by
                 intro X Y f
                 ext1
                 change (D.map f).hom.left ≫ (D.obj Y).obj.hom = (D.obj X).obj.hom ≫ 𝟙 G
                 simpa only [Category.comp_id] using MonoOver.w (D.map f) } }
    have : Mono c.pt.hom := by
      change Mono (𝟙 G)
      infer_instance
    have hs : Subobject.mk c.pt.hom = ⨆ X, Subobject.mk (D.obj X).obj.hom := by
      change Subobject.mk (𝟙 G) = _
      rw [Subobject.mk_eq_top_of_isIso]
      rw [← htop]
      apply le_antisymm
      · apply sSup_le
        intro X hX
        let a : FG := ⟨X, hX⟩
        let b := e.functor.obj a
        have he : e.inverse.obj b = a := by
          exact le_antisymm (leOfHom (e.unitIso.inv.app a)) (leOfHom (e.unitIso.hom.app a))
        exact le_iSup_of_le b (by simp [D, Monotone.functor, b, he, a])
      · apply iSup_le
        intro X
        simpa [D, Monotone.functor] using (le_sSup (e.inverse.obj X).property :
          ((e.inverse.obj X : FG) : Subobject G) ≤ sSup FG)
    have hc := IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup D c hs
    have hc' : IsColimit (cocone.whisker e.inverse) := by
      exact hc
    exact ⟨(Functor.Final.isColimitWhiskerEquiv e.inverse cocone) hc'⟩
  refine ⟨⟨hne, hdir, htop, hcol⟩, ?_⟩
  constructor
  · change imageSubobject
      (biproduct.desc
        (fun i : Fin 0 => φ (([] : List (Σ W : Opens T, G.obj.obj (op W))).get i))) = ⊥
    have hempty : biproduct.desc
        (fun i : Fin 0 => φ (([] : List (Σ W : Opens T, G.obj.obj (op W))).get i)) = 0 := by
      apply biproduct.hom_ext'
      intro i
      exact Fin.elim0 i
    rw [hempty, imageSubobject_zero]
  · intro σ i hi
    have h : gen (σ.take i) ≤ gen (σ.take (i + 1)) :=
      hle _ _ (fun _ ha => List.take_subset_take_left σ (Nat.le_succ i) ha)
    have hsplit : σ.take (i + 1) = σ.take i ++ [σ.get ⟨i, hi⟩] :=
      List.take_succ_eq_append_getElem hi
    have hlast : (gen (σ.take (i + 1))).Factors (φ (σ.get ⟨i, hi⟩)) :=
      hfactors _ _ (by rw [hsplit]; exact List.mem_append_right _ (List.mem_singleton_self _))
    refine ⟨h, hlast, ?_⟩
    let ψ := (gen (σ.take (i + 1))).factorThru (φ (σ.get ⟨i, hi⟩)) hlast
    let q := cokernel.π (Subobject.ofLE _ _ h)
    change Epi (ψ ≫ q)
    apply Preadditive.epi_of_cancel_zero
    intro Y g hg
    apply (cancel_epi q).mp
    rw [comp_zero]
    apply (cancel_epi (factorThruImageSubobject
      (biproduct.desc fun j : Fin (σ.take (i + 1)).length => φ ((σ.take (i + 1)).get j)))).mp
    rw [comp_zero]
    have hzero (a : Σ W : Opens T, G.obj.obj (op W)) (ha : a ∈ σ.take (i + 1)) :
        (gen (σ.take (i + 1))).factorThru (φ a) (hfactors _ _ ha) ≫ q ≫ g = 0 := by
      have hm : a ∈ σ.take i ∨ a = σ.get ⟨i, hi⟩ := by
        rwa [hsplit, List.mem_append, List.mem_singleton] at ha
      rcases hm with hm | rfl
      · have hthrough : (gen (σ.take (i + 1))).factorThru (φ a) (hfactors _ _ ha) =
            (gen (σ.take i)).factorThru (φ a) (hfactors _ _ hm) ≫ Subobject.ofLE _ _ h := by
          apply (cancel_mono (gen (σ.take (i + 1))).arrow).mp
          simp
        rw [hthrough]
        simp [q]
      · simpa only [ψ, Category.assoc] using hg
    apply biproduct.hom_ext'
    intro j
    let a := (σ.take (i + 1)).get j
    have hlift : biproduct.ι (fun j : Fin (σ.take (i + 1)).length =>
        Z ((σ.take (i + 1)).get j).1) j ≫ factorThruImageSubobject
          (biproduct.desc fun j : Fin (σ.take (i + 1)).length =>
            φ ((σ.take (i + 1)).get j)) =
        (gen (σ.take (i + 1))).factorThru (φ a) (hfactors _ _ (List.get_mem _ _)) := by
      apply (cancel_mono (gen (σ.take (i + 1))).arrow).mp
      simp [gen, a]
    simp only [← Category.assoc, comp_zero]
    rw [hlift]
    simpa only [Category.assoc] using hzero a (List.get_mem _ _)

/-! Finitely generated subsheaves of an abelian sheaf are directed, exhaust the sheaf, and admit
successive quotients generated by one extension-by-zero generator. We present `j_! ℤ_U` as the
sheafification of the presheaf which is `ULift ℤ` on opens contained in `U` and zero elsewhere;
this is the free abelian presheaf on the open representable, followed by sheafification. This is
the standard extension-by-zero construction, equivalent to sheafifying the restriction of the
constant sheaf as in `extension_by_zero_stalks`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.finitely_generated_subsheaf_filtration"]
theorem HodgeAtoms.finitely_generated_subsheaf_filtration {T : TopCat.{u}}
    (G : Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) :
    let J := Opens.grothendieckTopology T
    letI : HasFiniteBiproducts (Sheaf J AddCommGrpCat.{u}) := Abelian.hasFiniteBiproducts
    letI : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) := inferInstance
    letI : HasColimitsOfSize.{u, u} (Sheaf J AddCommGrpCat.{u}) :=
      IsGrothendieckAbelian.hasColimits.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
    letI : HasCoproducts.{u} (Sheaf J AddCommGrpCat.{u}) :=
      ⟨fun I => (IsGrothendieckAbelian.hasColimits.{u, u, u + 1}
        (C := Sheaf J AddCommGrpCat.{u})).has_colimits_of_shape (Discrete I)⟩
    letI : WellPowered.{u} (Sheaf J AddCommGrpCat.{u}) :=
      IsGrothendieckAbelian.wellPowered.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
    let sub : Opens T → ∀ _ : Opens T, AddSubgroup (ULift.{u} ℤ) := fun W V =>
      @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥
    let P : Opens T → T.Presheaf AddCommGrpCat.{u} := fun W =>
      { obj := fun V => AddCommGrpCat.of (sub W V.unop)
        map := fun {V V'} f => AddCommGrpCat.ofHom
          (AddMonoidHom.codRestrict ((sub W V.unop).subtype)
            (sub W V'.unop)
            (fun x => by
              by_cases hVW : V.unop ≤ W
              · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
                simp [sub, hV'W]
              · have hx0 : (x : ULift.{u} ℤ) = 0 := by
                  simpa [sub, hVW] using x.2
                simp [hx0]))
        map_id := fun V => by
          ext x
          simp
        map_comp := fun f g => by
          ext x
          simp }
    let Z : Opens T → Sheaf J AddCommGrpCat.{u} := fun W =>
      (presheafToSheaf J AddCommGrpCat.{u}).obj (P W)
    let one : ∀ W : Opens T, (Z W).obj.obj (op W) := fun W =>
      ((toSheafify J (P W)).app (op W)).hom ⟨1, by simp [sub]⟩
    (∀ (W : Opens T) (s : G.obj.obj (op W)), ∃! φ : Z W ⟶ G, φ.hom.app (op W) (one W) = s) ∧
    ∀ φ : ∀ p : Σ W : Opens T, G.obj.obj (op W), Z p.1 ⟶ G,
      (∀ p, (φ p).hom.app (op p.1) (one p.1) = p.2) →
      let gen : List (Σ W : Opens T, G.obj.obj (op W)) → Subobject G := fun σ =>
        imageSubobject (biproduct.desc fun i : Fin σ.length => φ (σ.get i))
      let FG : Set (Subobject G) := Set.range gen
      let F : FG ⥤ Sheaf J AddCommGrpCat.{u} :=
        (Monotone.functor (f := fun X : FG => (X : Subobject G)) fun _ _ h => h) ⋙
          Subobject.underlying
      let cocone : Cocone F :=
        { pt := G
          ι := { app := fun X => (X : Subobject G).arrow
                 naturality := fun X Y f => by
                   simp [F, Monotone.functor] } }
      (FG.Nonempty ∧ DirectedOn (· ≤ ·) FG ∧ sSup FG = ⊤ ∧ Nonempty (IsColimit cocone)) ∧
      (gen [] = ⊥ ∧
        ∀ (σ : List (Σ W : Opens T, G.obj.obj (op W))) (i : ℕ) (hi : i < σ.length),
          ∃ h : gen (σ.take i) ≤ gen (σ.take (i + 1)),
            ∃ π : Z (σ.get ⟨i, hi⟩).1 ⟶ cokernel (Subobject.ofLE _ _ h), Epi π) := by
  classical
  let J := Opens.grothendieckTopology T
  let : HasFiniteBiproducts (Sheaf J AddCommGrpCat.{u}) := Abelian.hasFiniteBiproducts
  let : IsGrothendieckAbelian.{u} (Sheaf J AddCommGrpCat.{u}) := inferInstance
  let : HasColimitsOfSize.{u, u} (Sheaf J AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.hasColimits.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
  let : HasCoproducts.{u} (Sheaf J AddCommGrpCat.{u}) :=
    ⟨fun I => (IsGrothendieckAbelian.hasColimits.{u, u, u + 1}
      (C := Sheaf J AddCommGrpCat.{u})).has_colimits_of_shape (Discrete I)⟩
  let : WellPowered.{u} (Sheaf J AddCommGrpCat.{u}) :=
    IsGrothendieckAbelian.wellPowered.{u, u, u + 1} (C := Sheaf J AddCommGrpCat.{u})
  let sub : Opens T → ∀ V : Opens T, AddSubgroup (ULift.{u} ℤ) := fun W V =>
    @ite _ (V ≤ W) (Classical.propDecidable _) ⊤ ⊥
  let P : Opens T → T.Presheaf AddCommGrpCat.{u} := fun W =>
    { obj := fun V => AddCommGrpCat.of (sub W V.unop)
      map := fun {V V'} f => AddCommGrpCat.ofHom
        (AddMonoidHom.codRestrict ((sub W V.unop).subtype)
          (sub W V'.unop)
          (fun x => by
            by_cases hVW : V.unop ≤ W
            · have hV'W : V'.unop ≤ W := f.unop.le.trans hVW
              simp [sub, hV'W]
            · have hx0 : (x : ULift.{u} ℤ) = 0 := by
                simpa [sub, hVW] using x.2
              simp [hx0]))
      map_id := fun V => by
        ext x
        simp
      map_comp := fun f g => by
        ext x
        simp }
  let Z : Opens T → Sheaf J AddCommGrpCat.{u} := fun W =>
    (presheafToSheaf J AddCommGrpCat.{u}).obj (P W)
  let one : ∀ W : Opens T, (Z W).obj.obj (op W) := fun W =>
    ((toSheafify J (P W)).app (op W)).hom ⟨1, by simp [sub]⟩
  refine ⟨?_, ?_⟩
  · intro W s
    let res : ∀ V : Opens T, G.obj.obj (op V) := fun V =>
      if h : V ≤ W then (G.obj.map (homOfLE h).op).hom s else 0
    let η : P W ⟶ G.obj :=
      { app := fun V => AddCommGrpCat.ofHom
          ((AddMonoidHom.mk' (fun n : ULift.{u} ℤ => (n.down : ℤ) • res V.unop)
              (by intro a b; simp [add_zsmul])).comp
            (sub W V.unop).subtype)
        naturality := by
          intro V V' f
          ext x
          by_cases h : V.unop ≤ W
          · have h' : V'.unop ≤ W := f.unop.le.trans h
            have hrel : (homOfLE h').op = (homOfLE h).op ≫ f := by
              apply Subsingleton.elim
            have hmap : G.obj.map (homOfLE h').op =
                G.obj.map (homOfLE h).op ≫ G.obj.map f := by
              rw [hrel, Functor.map_comp]
            have hres : (G.obj.map (homOfLE h').op).hom s =
                (G.obj.map f).hom ((G.obj.map (homOfLE h).op).hom s) := by
              simpa [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom hmap s
            simp [P, sub, res, h, h', hres]
          · have hx0 : (x : ULift.{u} ℤ) = 0 := by
              simpa [sub, h] using x.2
            simp [P, sub, h, hx0, res] }
    let φ : Z W ⟶ G := ⟨sheafifyLift J η G.property⟩
    refine ⟨φ, ?_, ?_⟩
    · change (((toSheafify J (P W) ≫ sheafifyLift J η G.property).app (op W)).hom)
        ⟨1, by simp [sub]⟩ = s
      rw [toSheafify_sheafifyLift]
      have hunit : ((sub W W).subtype ⟨1, by simp [sub]⟩).down = 1 := by
        simp [sub]
      simp [η, res, sub, hunit]
    · intro ψ hψ
      apply CategoryTheory.Sheaf.hom_ext
      change ψ.hom = sheafifyLift J η G.property
      apply sheafifyLift_unique
      ext V x
      by_cases h : V.unop ≤ W
      ·
        have hnat := (toSheafify J (P W) ≫ ψ.hom).naturality (homOfLE h).op
        have hval : ((toSheafify J (P W) ≫ ψ.hom).app (op W)).hom ⟨1, by simp [sub]⟩ = s := by
          simpa [one, ConcreteCategory.comp_apply, NatTrans.comp_app] using hψ
        have hnat' := ConcreteCategory.congr_hom hnat ⟨1, by simp [sub]⟩
        simp only [ConcreteCategory.comp_apply] at hnat'
        rw [hval] at hnat'
        have hx : x = (x.1.down : ℤ) • (⟨1, by simp [sub, h]⟩ : sub W V.unop) := by
          apply Subtype.ext
          apply ULift.ext
          simp
        rw [hx]
        simp only [map_zsmul]
        have hnatScaled := congrArg (fun z : G.obj.obj V => (x.1.down : ℤ) • z) hnat'
        simpa [P, η, res, sub, h] using hnatScaled
      · have hx0 : (x : ULift.{u} ℤ) = 0 := by
          simpa [sub, h] using x.2
        have hx : x = 0 := by
          apply Subtype.ext
          exact hx0
        subst x
        simp
  · intro φ hφ
    obtain ⟨hA, h0, hstep⟩ :=
      HodgeAtoms.finitely_generated_subsheaf_filtration_finite_image_family G Z one φ hφ
    exact ⟨hA, h0, fun σ i hi => by
      obtain ⟨h, hf, he⟩ := hstep σ i hi
      exact ⟨h, _, he⟩⟩
