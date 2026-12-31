module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_triv_torsor

/-! # Values of equivariant maps and the trivial-torsor automorphism

For a scheme `V` with an action of `G`, an object of the total category of torsors with
equivariant maps into `V` has a value map from its total space to `V`. A functor sending points of
`V` to trivial torsors, cartesian over them, evaluates at the unit section to an automorphism of
`V`, and detects which points factor through an invariant open. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {S : Scheme.{u}} (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

section Value

variable {FP : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (V : Over S) [ModObj G.X V]
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) FP)
  (hA : A.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor')

/-- The equivariant map from the total space of the torsor of `y` to `V`. -/
def egValueMap (y : StackActionQuotientTotal G A) :
    (torsorTotalSpace G).obj y.base ⟶ ({ X := V, mod := inferInstance } : Mod (Over S) G.X) :=
  ((coherentEquivariantMaps_scheme_equiv G V A hA
    ((torsorTotalSpace G).obj y.base)).functor.obj y.fiber).as

/-- The value map is the map named by the coherent equivariant map of the object. -/
lemma egValueMap_eq (y : StackActionQuotientTotal G A) :
    egValueMap G V A hA y = ((coherentEquivariantMaps_scheme_equiv G V A hA
      ((torsorTotalSpace G).obj y.base)).functor.obj y.fiber).as := (rfl)

/-- The value map is compatible with arrows of the total category. -/
lemma egValueMap_hom {y y' : StackActionQuotientTotal G A} (h : y ⟶ y') :
    egValueMap G V A hA y = (torsorTotalSpace G).map h.base ≫ egValueMap G V A hA y' := by
  have h1 := Discrete.eq_of_hom ((coherentEquivariantMaps_scheme_equiv G V A hA
    ((torsorTotalSpace G).obj y.base)).functor.map h.fiber)
  have h2 := coherentEquivariantMaps_scheme_equiv_precomp G V A hA
    ((torsorTotalSpace G).map h.base) y'.fiber
  exact h1.trans h2

/-- An arrow of torsors compatible with the value maps comes from an arrow of the total
category. -/
lemma egValueMap_lift {y y' : StackActionQuotientTotal G A} (b : y.base ⟶ y'.base)
    (h : egValueMap G V A hA y = (torsorTotalSpace G).map b ≫ egValueMap G V A hA y') :
    ∃ n : y ⟶ y', n.base = b := by
  have h2 := coherentEquivariantMaps_scheme_equiv_precomp G V A hA
    ((torsorTotalSpace G).map b) y'.fiber
  let e := coherentEquivariantMaps_scheme_equiv G V A hA ((torsorTotalSpace G).obj y.base)
  have h3 : e.functor.obj y.fiber = e.functor.obj
      ((coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map b)).obj y'.fiber) :=
    Discrete.ext (h.trans h2.symm)
  exact ⟨⟨b, e.functor.preimage (eqToHom h3)⟩, rfl⟩

end Value

/-- The base of the trivial torsor on `U` is `U`. -/
private lemma egTrivialBase (U : Over S) : ((trivialTorsorFunctor G).obj U).base = U :=
  Functor.congr_obj (trivialTorsorFunctor_forget G) U

section Unit

variable {FP : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (V : Over S) [ModObj G.X V]
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) FP)
  (hA : A.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor')

/-- The value of an object over a trivial torsor at the unit section. -/
private def egUnitValue (y : StackActionQuotientTotal G A) (U : Over S)
    (hy : y.base = (trivialTorsorFunctor G).obj U) : U ⟶ V :=
  eqToHom (egTrivialBase G U).symm ≫ (trivialTorsorPointedFamily G).sec U ≫
    ((torsorTotalSpace G).map (eqToHom hy.symm)).hom ≫ (egValueMap G V A hA y).hom

private lemma egUnitValue_hom {y y' : StackActionQuotientTotal G A} {U U' : Over S}
    (hy : y.base = (trivialTorsorFunctor G).obj U)
    (hy' : y'.base = (trivialTorsorFunctor G).obj U') (n : y ⟶ y') (g : U ⟶ U')
    (hn : n.base = eqToHom hy ≫ (trivialTorsorFunctor G).map g ≫ eqToHom hy'.symm) :
    egUnitValue G V A hA y U hy = g ≫ egUnitValue G V A hA y' U' hy' := by
  have h1 : (torsorTotalSpace G).map (eqToHom hy.symm) ≫ (torsorTotalSpace G).map n.base =
      (torsorTotalSpace G).map ((trivialTorsorFunctor G).map g) ≫
        (torsorTotalSpace G).map (eqToHom hy'.symm) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hn, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  have h2 : ((trivialTorsorFunctor G).map g).base =
      eqToHom (egTrivialBase G U) ≫ g ≫ eqToHom (egTrivialBase G U').symm :=
    Functor.congr_hom (trivialTorsorFunctor_forget G) g
  have h3 := (trivialTorsorPointedFamily G).sec_map g
  have h4 : ((torsorTotalSpace G).map (eqToHom hy.symm)).hom ≫ (egValueMap G V A hA y).hom =
      ((torsorTotalSpace G).map ((trivialTorsorFunctor G).map g)).hom ≫
        ((torsorTotalSpace G).map (eqToHom hy'.symm)).hom ≫ (egValueMap G V A hA y').hom := by
    have h5 := congrArg (fun k => (k ≫ egValueMap G V A hA y').hom) h1
    rw [egValueMap_hom G V A hA n]
    simpa only [Category.assoc, Mod.comp_hom'] using h5
  unfold egUnitValue
  rw [h4, reassoc_of% h3, h2]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma egUnitValue_injective {y y' : StackActionQuotientTotal G A} {U : Over S}
    (hy : y.base = (trivialTorsorFunctor G).obj U)
    (hy' : y'.base = (trivialTorsorFunctor G).obj U)
    (h : egUnitValue G V A hA y U hy = egUnitValue G V A hA y' U hy') :
    ∃ n : y ⟶ y', n.base = eqToHom (hy.trans hy'.symm) := by
  let Q := ((trivialTorsorFunctor G).obj U).fiber
  let e := torsorSectionEquiv G Q ((trivialTorsorPointedFamily G).sec U)
    ((trivialTorsorPointedFamily G).sec_π U) V
  have h1 : (torsorTotalSpace G).map (eqToHom hy.symm) ≫ egValueMap G V A hA y =
      (torsorTotalSpace G).map (eqToHom hy'.symm) ≫ egValueMap G V A hA y' := by
    refine e.injective ?_
    refine (torsorSectionEquiv_apply G Q _ _ V _).trans
      (Eq.trans ?_ (torsorSectionEquiv_apply G Q _ _ V _).symm)
    exact (cancel_epi (eqToHom (egTrivialBase G U).symm)).1 h
  refine egValueMap_lift G V A hA _ ?_
  have h2 := congrArg (fun k => (torsorTotalSpace G).map (eqToHom hy) ≫ k) h1
  simpa only [← Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.id_comp] using h2

private lemma egUnitValue_surjective (U : Over S) (v : U ⟶ V) :
    ∃ (y : StackActionQuotientTotal G A) (hy : y.base = (trivialTorsorFunctor G).obj U),
      egUnitValue G V A hA y U hy = v := by
  let P := (trivialTorsorFunctor G).obj U
  let e₀ := torsorSectionEquiv G P.fiber ((trivialTorsorPointedFamily G).sec U)
    ((trivialTorsorPointedFamily G).sec_π U) V
  let φ := e₀.symm (eqToHom (egTrivialBase G U) ≫ v)
  let e := coherentEquivariantMaps_scheme_equiv G V A hA ((torsorTotalSpace G).obj P)
  let y : StackActionQuotientTotal G A := ⟨P, e.inverse.obj ⟨φ⟩⟩
  have h1 : egValueMap G V A hA y = φ := Discrete.eq_of_hom (e.counitIso.hom.app ⟨φ⟩)
  refine ⟨y, rfl, ?_⟩
  have h2 : (trivialTorsorPointedFamily G).sec U ≫ φ.hom = eqToHom (egTrivialBase G U) ≫ v :=
    (torsorSectionEquiv_apply G P.fiber _ _ V φ).symm.trans (e₀.apply_symm_apply _)
  unfold egUnitValue
  rw [h1, eqToHom_refl, CategoryTheory.Functor.map_id]
  change eqToHom (egTrivialBase G U).symm ≫ (trivialTorsorPointedFamily G).sec U ≫
    𝟙 _ ≫ φ.hom = v
  erw [Category.id_comp, h2, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Unit

/-- Solving a factorisation through identifications of objects for its first arrow. -/
private lemma egCollapse {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {U z : C}
    (hz : z = U) {y x : D} (k : y ⟶ x) (e : x = F.obj z) {u : y = F.obj U}
    (h : k ≫ eqToHom e ≫ F.map (eqToHom hz) = eqToHom u) :
    k = eqToHom u ≫ F.map (eqToHom hz.symm) ≫ eqToHom e.symm := by
  subst hz e
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at h ⊢
  exact h.trans (by simp)

section Automorphism

variable (V : Over S) [ModObj G.X V]
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G)
    (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)))
  (hA : A.action = (schemeActionPoints G V ⋙ discreteCat.{u, u + 1}).toPseudofunctor')

/-- A functor from points of `V` to trivial torsors, cartesian over them, evaluates at the unit
section to an automorphism `α` of `V`; a point's image has its value map in an invariant open
`U₀` exactly when `α` carries the point into `U₀`. -/
theorem egUnit_automorphism
    (Φ : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).CoGrothendieck ⥤
      StackActionQuotientTotal G A)
    (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget _ ⋙ trivialTorsorFunctor G)
    (full : ∀ {z z' : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).CoGrothendieck}
      (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
        n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
          eqToHom (Functor.congr_obj hΦ z) ≫ (trivialTorsorFunctor G).map g →
            ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n)
    (ess : ∀ (y : StackActionQuotientTotal G A) (U : Over S)
      (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
        ∃ (z : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).CoGrothendieck)
          (hz : z.base = U) (k : y ≅ Φ.obj z),
          k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
            (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom) :
    ∃ α : V ≅ V, ∀ (U₀ : Over S) [ModObj G.X U₀] (eps : U₀ ⟶ V) [IsModHom G.X eps]
      (U : Over S) (v : U ⟶ V),
      (∃ w : ((torsorTotalSpace G).obj (Φ.obj ⟨U, ⟨⟨v⟩⟩⟩).base).X ⟶ U₀,
          w ≫ eps = (egValueMap G V A hA (Φ.obj ⟨U, ⟨⟨v⟩⟩⟩)).hom) ↔
        ∃ t : U ⟶ U₀, t ≫ eps = v ≫ α.hom := by
  let pointOf : ∀ (U : Over S), (U ⟶ V) →
      (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).CoGrothendieck := fun U v => ⟨U, ⟨⟨v⟩⟩⟩
  let val : ∀ (U : Over S) (v : U ⟶ V), U ⟶ V := fun U v =>
    egUnitValue G V A hA (Φ.obj (pointOf U v)) U (Functor.congr_obj hΦ (pointOf U v))
  let a : V ⟶ V := val V (𝟙 V)
  have hmap : ∀ {z z' : (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj V)).CoGrothendieck}
      (m : z ⟶ z'), (Φ.map m).base = eqToHom (Functor.congr_obj hΦ z) ≫
        (trivialTorsorFunctor G).map m.base ≫ eqToHom (Functor.congr_obj hΦ z').symm :=
    fun m => Functor.congr_hom hΦ m
  have key : ∀ (U : Over S) (v : U ⟶ V), val U v = v ≫ a := by
    intro U v
    let m : pointOf U v ⟶ pointOf V (𝟙 V) :=
      ⟨v, eqToHom (by
        change (⟨⟨v⟩⟩ : ULift.{u + 1} (Discrete (U ⟶ V))) = ⟨⟨v ≫ 𝟙 V⟩⟩
        rw [Category.comp_id])⟩
    exact egUnitValue_hom G V A hA _ _ (Φ.map m) v (hmap m)
  have surj : ∀ (U : Over S) (w : U ⟶ V), ∃ v : U ⟶ V, v ≫ a = w := by
    intro U w
    obtain ⟨y, hy, hval⟩ := egUnitValue_surjective G V A hA U w
    obtain ⟨z, hz, k, hk⟩ := ess y U (eqToIso hy)
    have hk' : k.hom.base = eqToHom hy ≫ (trivialTorsorFunctor G).map (eqToHom hz.symm) ≫
        eqToHom (Functor.congr_obj hΦ z).symm := by
      have hk2 : k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
          (trivialTorsorFunctor G).map (eqToHom hz) = eqToHom hy := hk
      exact egCollapse (trivialTorsorFunctor G) hz k.hom.base (Functor.congr_obj hΦ z) hk2
    have h1 := egUnitValue_hom G V A hA hy (Functor.congr_obj hΦ z) k.hom (eqToHom hz.symm) hk'
    obtain ⟨zb, zf⟩ := z
    exact ⟨eqToHom hz.symm ≫ zf.down.as, by
      rw [Category.assoc, ← key zb zf.down.as, ← hval]
      exact h1.symm⟩
  have inj : ∀ (U : Over S) (v₁ v₂ : U ⟶ V), v₁ ≫ a = v₂ ≫ a → v₁ = v₂ := by
    intro U v₁ v₂ h
    rw [← key, ← key] at h
    obtain ⟨n, hn⟩ := egUnitValue_injective G V A hA _ _ h
    have hcond : n.base ≫ eqToHom (Functor.congr_obj hΦ (pointOf U v₂)) =
        eqToHom (Functor.congr_obj hΦ (pointOf U v₁)) ≫
          (trivialTorsorFunctor G).map (𝟙 U : (pointOf U v₁).base ⟶ (pointOf U v₂).base) := by
      have hid : (trivialTorsorFunctor G).map (𝟙 U : (pointOf U v₁).base ⟶ (pointOf U v₂).base) =
          𝟙 _ := (trivialTorsorFunctor G).map_id U
      rw [hn]
      refine (eqToHom_trans _ _).trans ?_
      refine Eq.trans ?_ (congrArg (eqToHom (Functor.congr_obj hΦ (pointOf U v₁)) ≫ ·) hid.symm)
      exact (Category.comp_id _).symm
    obtain ⟨m, ⟨hm, -⟩, -⟩ := full n (𝟙 U : (pointOf U v₁).base ⟶ (pointOf U v₂).base) hcond
    have h2 := Discrete.eq_of_hom m.fiber
    change v₁ = m.base ≫ v₂ at h2
    rw [h2, hm]
    exact Category.id_comp _
  obtain ⟨b, hb⟩ := surj V (𝟙 V)
  have hab : a ≫ b = 𝟙 V := inj V _ _ (by
    rw [Category.assoc, hb, Category.comp_id, Category.id_comp])
  refine ⟨⟨a, b, hab, hb⟩, fun U₀ _ eps _ U v => ?_⟩
  change _ ↔ ∃ t : U ⟶ U₀, t ≫ eps = v ≫ a
  rw [← key]
  let y := Φ.obj (pointOf U v)
  let hy : y.base = (trivialTorsorFunctor G).obj U := Functor.congr_obj hΦ (pointOf U v)
  change (∃ w : ((torsorTotalSpace G).obj y.base).X ⟶ U₀, w ≫ eps = (egValueMap G V A hA y).hom) ↔
    ∃ t : U ⟶ U₀, t ≫ eps = egUnitValue G V A hA y U hy
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨eqToHom (egTrivialBase G U).symm ≫ (trivialTorsorPointedFamily G).sec U ≫
      ((torsorTotalSpace G).map (eqToHom hy.symm)).hom ≫ w, ?_⟩
    unfold egUnitValue
    simp only [Category.assoc, hw]
  · rintro ⟨t, ht⟩
    let Q := ((trivialTorsorFunctor G).obj U).fiber
    let e₀ := torsorSectionEquiv G Q ((trivialTorsorPointedFamily G).sec U)
      ((trivialTorsorPointedFamily G).sec_π U) U₀
    let eV := torsorSectionEquiv G Q ((trivialTorsorPointedFamily G).sec U)
      ((trivialTorsorPointedFamily G).sec_π U) V
    let φ₀ := e₀.symm (eqToHom (egTrivialBase G U) ≫ t)
    let epsm : ({ X := U₀, mod := inferInstance } : Mod (Over S) G.X) ⟶
        { X := V, mod := inferInstance } := { hom := eps }
    have hφ₀ : (trivialTorsorPointedFamily G).sec U ≫ φ₀.hom =
        eqToHom (egTrivialBase G U) ≫ t :=
      (torsorSectionEquiv_apply G Q _ _ U₀ φ₀).symm.trans (e₀.apply_symm_apply _)
    have h1 : φ₀ ≫ epsm =
        (torsorTotalSpace G).map (eqToHom hy.symm) ≫ egValueMap G V A hA y := by
      refine eV.injective ?_
      refine (torsorSectionEquiv_apply G Q _ _ V _).trans
        (Eq.trans ?_ (torsorSectionEquiv_apply G Q _ _ V _).symm)
      change (trivialTorsorPointedFamily G).sec U ≫ φ₀.hom ≫ eps =
        (trivialTorsorPointedFamily G).sec U ≫
          ((torsorTotalSpace G).map (eqToHom hy.symm)).hom ≫ (egValueMap G V A hA y).hom
      erw [reassoc_of% hφ₀, ht]
      unfold egUnitValue
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    refine ⟨((torsorTotalSpace G).map (eqToHom hy)).hom ≫ φ₀.hom, ?_⟩
    have h2 := congrArg (fun k => ((torsorTotalSpace G).map (eqToHom hy) ≫ k).hom) h1
    have h3 : (torsorTotalSpace G).map (eqToHom hy) ≫ (torsorTotalSpace G).map (eqToHom hy.symm) =
        𝟙 _ := by
      rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
    refine (Category.assoc _ _ _).trans (h2.trans ?_)
    change (((torsorTotalSpace G).map (eqToHom hy) ≫
      (torsorTotalSpace G).map (eqToHom hy.symm)) ≫ egValueMap G V A hA y).hom = _
    rw [h3, Category.id_comp]

end Automorphism

end HodgeAtoms.Stack
