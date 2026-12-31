module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square

/-! # Squares of stacks from squares of categories equivalent to their total categories

The total categories of the corners of a square of pseudofunctors are compared with categories over
the base by equivalences over the base. A square of the comparison categories that commutes on the
nose and is a 2-pullback gives a 2-Cartesian square of pseudofunctors. -/

public section

open CategoryTheory Opposite Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u v w w' v₁ v₂ v₃ v₄ v₅ v₆ v₇ v₈ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

namespace HodgeAtoms.Stack

/-- Verticality in hom-lift form: if `π.map m` is the `eqToHom` along an equality
`π.obj a = π.obj b`, then `m` lifts the identity at `π.obj a`. -/
private theorem isHomLift_id_of_exists {T : Type*} [Category* T] {C : Type*} [Category* C]
    {π : T ⥤ C} {a b : T} {m : a ⟶ b}
    (h : ∃ h : π.obj a = π.obj b, π.map m = eqToHom h) :
    π.IsHomLift (𝟙 (π.obj a)) m := by
  obtain ⟨h, hm⟩ := h
  refine IsHomLift.of_fac' π (𝟙 _) m rfl h.symm ?_
  simpa using hm

/-- If `m` lifts an identity arrow for `π`, then `π.map m` is an `eqToHom`. -/
private theorem exists_eqToHom_of_isHomLift_id {T : Type*} [Category* T] {C : Type*} [Category* C]
    {π : T ⥤ C} {a b : T} {m : a ⟶ b} {R : C} (h : π.IsHomLift (𝟙 R) m) :
    ∃ h : π.obj a = π.obj b, π.map m = eqToHom h := by
  haveI := h
  refine ⟨(IsHomLift.domain_eq π (𝟙 R) m).trans (IsHomLift.codomain_eq π (𝟙 R) m).symm, ?_⟩
  simpa [eqToHom_trans] using IsHomLift.fac' π (𝟙 R) m

/-- Transport a hom-lift along a functor equality `c ⋙ π = πE`, forwards. -/
private theorem isHomLift_map {E T C : Type*} [Category* E] [Category* T] [Category* C]
    {π : T ⥤ C} {c : E ⥤ T} {πE : E ⥤ C} (hc : c ⋙ π = πE) {R S : C} {f : R ⟶ S}
    {a b : E} {m : a ⟶ b} (hm : πE.IsHomLift f m) : π.IsHomLift f (c.map m) := by
  subst hc
  obtain ⟨⟩ := hm
  exact Functor.IsHomLift.map _

/-- Transport a hom-lift along a functor equality `c ⋙ π = πE`, backwards. -/
private theorem isHomLift_of_map {E T C : Type*} [Category* E] [Category* T] [Category* C]
    {π : T ⥤ C} {c : E ⥤ T} {πE : E ⥤ C} (hc : c ⋙ π = πE) {R S : C} {f : R ⟶ S}
    {a b : E} {m : a ⟶ b} (hm : π.IsHomLift f (c.map m)) : πE.IsHomLift f m := by
  subst hc
  obtain ⟨⟩ := hm
  exact Functor.IsHomLift.map _

/-- Whiskering along `c ⋙ π = πE`: if the composite downstairs is an `eqToHom`, then
`c.map m ≫ ε` lifts the identity at `π.obj (c.obj a)`. -/
private theorem isHomLift_whisker {E T C : Type*} [Category* E] [Category* T] [Category* C]
    {π : T ⥤ C} {c : E ⥤ T} {πE : E ⥤ C} (hc : c ⋙ π = πE) {a b : E} {t : T} (m : a ⟶ b)
    (ε : c.obj b ⟶ t) (d : C) (h₁ : π.obj (c.obj b) = πE.obj b) (h₂ : π.obj t = d)
    (h₃ : πE.obj a = d)
    (hm : πE.map m ≫ (eqToHom h₁.symm ≫ π.map ε ≫ eqToHom h₂) = eqToHom h₃) :
    π.IsHomLift (𝟙 (π.obj (c.obj a))) (c.map m ≫ ε) := by
  subst hc h₂
  have h' : π.map (c.map m) ≫ π.map ε = eqToHom h₃ := by simpa using hm
  exact isHomLift_id_of_exists ⟨h₃, by rw [π.map_comp, h']⟩

variable {C : Type u} [Category.{v} C]

/-- Let `c` be an equivalence over the base from the total category of a pseudofunctor in groupoids
to a category `T` over the base. Every functor over the base from a total category to `T` is, up to
an isomorphism over the base, the total functor of a strong transformation followed by `c`. -/
@[blueprint "strong_transformation_of_functor_to_model"]
theorem exists_strongTrans_of_model {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    {T : Type u₁} [Category.{v₁} T] (π : T ⥤ C)
    (c : H.CoGrothendieck ⥤ T) [c.IsEquivalence] (hc : c ⋙ π = CoGrothendieck.forget H)
    (g : F.CoGrothendieck ⥤ T) (hg : g ⋙ π = CoGrothendieck.forget F) :
    ∃ (α : F ⟶ H) (e : CoGrothendieck.map α ⋙ c ≅ g),
      ∀ x, ∃ h : π.obj (c.obj ((CoGrothendieck.map α).obj x)) = π.obj (g.obj x),
        π.map (e.hom.app x) = eqToHom h := by
  let ε : (g ⋙ c.inv) ⋙ c ≅ g :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft g c.asEquivalence.counitIso ≪≫
      g.rightUnitor
  obtain ⟨α, e₀, he₀⟩ := strongTrans_of_fibredFunctor hH (g ⋙ c.inv)
    (Functor.isoWhiskerLeft (g ⋙ c.inv) (eqToIso hc).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ε π ≪≫ eqToIso hg)
  refine ⟨α, Functor.isoWhiskerRight e₀ c ≪≫ ε, fun x => ?_⟩
  refine exists_eqToHom_of_isHomLift_id (isHomLift_whisker hc (e₀.hom.app x) (ε.hom.app x)
    x.base (Functor.congr_obj hc _) (Functor.congr_obj hg x) rfl ?_)
  refine Eq.trans ?_ ((he₀ x).trans (eqToHom_refl _ _).symm)
  congr 1
  simp [eqToHom_app]

section Abstract

variable {EF : Type u₁} {EP : Type u₂} {EH : Type u₃} {EY : Type u₄}
  {TF : Type u₅} {TP : Type u₆} {TH : Type u₇} {TY : Type u₈}
  [Category.{v₁} EF] [Category.{v₂} EP] [Category.{v₃} EH] [Category.{v₄} EY]
  [Category.{v₅} TF] [Category.{v₆} TP] [Category.{v₇} TH] [Category.{v₈} TY]
  {K : EF ⥤ EP} {Q : EP ⥤ EH} {p : EF ⥤ EY} {t : EY ⥤ EH}
  {K' : TF ⥤ TP} {Q' : TP ⥤ TH} {p' : TF ⥤ TY} {t' : TY ⥤ TH}
  {cF : EF ⥤ TF} {cP : EP ⥤ TP} {cH : EH ⥤ TH} {cY : EY ⥤ TY}

/-- Arrows of the transported square: the pair of images of an arrow determines the arrow. -/
theorem full_transport [cF.IsEquivalence] [cP.Faithful] [cY.Faithful] [cH.Faithful]
    (eK : K ⋙ cP ≅ cF ⋙ K') (eQ : Q ⋙ cH ≅ cP ⋙ Q') (ep : p ⋙ cY ≅ cF ⋙ p')
    (et : t ⋙ cH ≅ cY ⋙ t') (ε : K' ⋙ Q' ≅ p' ⋙ t') (η : K ⋙ Q ≅ p ⋙ t)
    (hη : ∀ x, cH.map (η.hom.app x) = eQ.hom.app (K.obj x) ≫ Q'.map (eK.hom.app x) ≫
      ε.hom.app (cF.obj x) ≫ t'.map (ep.inv.app x) ≫ et.inv.app (p.obj x))
    (full : ∀ {x y : TF} (n : K'.obj x ⟶ K'.obj y) (g : p'.obj x ⟶ p'.obj y),
      Q'.map n ≫ ε.hom.app y = ε.hom.app x ≫ t'.map g → ∃! h : x ⟶ y, K'.map h = n ∧ p'.map h = g)
    {x y : EF} (β : K.obj x ⟶ K.obj y) (γ : p.obj x ⟶ p.obj y)
    (hβγ : Q.map β ≫ η.hom.app y = η.hom.app x ≫ t.map γ) :
    ∃! m : x ⟶ y, K.map m = β ∧ p.map m = γ := by
  have hK : ∀ m : x ⟶ y, K'.map (cF.map m) = eK.inv.app x ≫ cP.map (K.map m) ≫ eK.hom.app y :=
    fun m => (NatIso.naturality_1 eK m).symm
  have hp : ∀ m : x ⟶ y, p'.map (cF.map m) = ep.inv.app x ≫ cY.map (p.map m) ≫ ep.hom.app y :=
    fun m => (NatIso.naturality_1 ep m).symm
  have key : Q'.map (eK.inv.app x ≫ cP.map β ≫ eK.hom.app y) ≫ ε.hom.app (cF.obj y) =
      ε.hom.app (cF.obj x) ≫ t'.map (ep.inv.app x ≫ cY.map γ ≫ ep.hom.app y) := by
    have h := congrArg cH.map hβγ
    rw [cH.map_comp, cH.map_comp, hη, hη] at h
    have h1 := eQ.hom.naturality β
    have h2 := et.inv.naturality γ
    dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h2
    rw [reassoc_of% h1, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← h2, cancel_epi] at h
    have h3 : Q'.map (cP.map β) ≫ Q'.map (eK.hom.app y) ≫ ε.hom.app (cF.obj y) ≫
          t'.map (ep.inv.app y) =
        Q'.map (eK.hom.app x) ≫ ε.hom.app (cF.obj x) ≫ t'.map (ep.inv.app x) ≫
          t'.map (cY.map γ) := by
      rw [← cancel_mono (et.inv.app (p.obj y))]
      simpa only [Category.assoc] using h
    rw [← cancel_mono (t'.map (ep.inv.app y))]
    simp only [Functor.map_comp, Category.assoc]
    have h5 : t'.map (ep.hom.app y) ≫ t'.map (ep.inv.app y) = 𝟙 _ := by
      rw [← t'.map_comp, ep.hom_inv_id_app, t'.map_id]
    have h6 : Q'.map (eK.inv.app x) ≫ Q'.map (eK.hom.app x) = 𝟙 _ := by
      rw [← Q'.map_comp, eK.inv_hom_id_app, Q'.map_id]
    rw [h3, reassoc_of% h6, h5]
    exact congrArg (fun z => ε.hom.app (cF.obj x) ≫ t'.map (ep.inv.app x) ≫ z)
      (Category.comp_id _).symm
  obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := full _ _ key
  refine ⟨cF.preimage h, ⟨cP.map_injective ?_, cY.map_injective ?_⟩, ?_⟩
  · have e := hK (cF.preimage h)
    rw [cF.map_preimage, h₁, cancel_epi, cancel_mono] at e
    exact e.symm
  · have e := hp (cF.preimage h)
    rw [cF.map_preimage, h₂, cancel_epi, cancel_mono] at e
    exact e.symm
  · rintro m ⟨rfl, rfl⟩
    exact cF.map_injective ((hu _ ⟨hK m, hp m⟩).trans (cF.map_preimage h).symm)

/-- Objects of the transported square: a compatible pair comes from an object. -/
theorem ess_transport [cF.IsEquivalence] [cP.IsEquivalence] [cY.IsEquivalence]
    [cH.Faithful]
    (eK : K ⋙ cP ≅ cF ⋙ K') (eQ : Q ⋙ cH ≅ cP ⋙ Q') (ep : p ⋙ cY ≅ cF ⋙ p')
    (et : t ⋙ cH ≅ cY ⋙ t') (ε : K' ⋙ Q' ≅ p' ⋙ t') (η : K ⋙ Q ≅ p ⋙ t)
    (hη : ∀ x, cH.map (η.hom.app x) = eQ.hom.app (K.obj x) ≫ Q'.map (eK.hom.app x) ≫
      ε.hom.app (cF.obj x) ≫ t'.map (ep.inv.app x) ≫ et.inv.app (p.obj x))
    (ess : ∀ (y : TP) (c : TY) (ζ : Q'.obj y ≅ t'.obj c), ∃ (z : TF) (k : y ≅ K'.obj z)
      (l : c ≅ p'.obj z), Q'.map k.hom ≫ ε.hom.app z = ζ.hom ≫ t'.map l.hom)
    (b : EP) (c : EY) (ζ : Q.obj b ≅ t.obj c) :
    ∃ (a : EF) (β : b ≅ K.obj a) (γ : c ≅ p.obj a),
      Q.map β.hom ≫ η.hom.app a = ζ.hom ≫ t.map γ.hom := by
  obtain ⟨z, k, l, hkl⟩ := ess (cP.obj b) (cY.obj c)
    ((eQ.app b).symm ≪≫ cH.mapIso ζ ≪≫ et.app c)
  let i : cF.obj (cF.objPreimage z) ≅ z := cF.objObjPreimageIso z
  let a := cF.objPreimage z
  let β : b ≅ K.obj a := cP.preimageIso (k ≪≫ K'.mapIso i.symm ≪≫ (eK.app a).symm)
  let γ : c ≅ p.obj a := cY.preimageIso (l ≪≫ p'.mapIso i.symm ≪≫ (ep.app a).symm)
  have hβ : cP.map β.hom = k.hom ≫ K'.map i.inv ≫ eK.inv.app a := cP.map_preimage _
  have hγ : cY.map γ.hom = l.hom ≫ p'.map i.inv ≫ ep.inv.app a := cY.map_preimage _
  refine ⟨a, β, γ, cH.map_injective ?_⟩
  have h1 := eQ.hom.naturality β.hom
  have h2 := et.inv.naturality γ.hom
  have h3 := ε.hom.naturality i.inv
  dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h2 h3
  have hkl' : Q'.map k.hom ≫ ε.hom.app z =
      eQ.inv.app b ≫ cH.map ζ.hom ≫ et.hom.app c ≫ t'.map l.hom := by
    simpa using hkl
  rw [cH.map_comp, cH.map_comp, hη, reassoc_of% h1, hβ]
  have h4 : cH.map (t.map γ.hom) =
      et.hom.app c ≫ t'.map (cY.map γ.hom) ≫ et.inv.app (p.obj a) := by
    rw [h2, ← Category.assoc, et.hom_inv_id_app]
    exact (Category.id_comp _).symm
  rw [h4, hγ]
  simp only [Functor.map_comp, Category.assoc]
  have h6 : Q'.map (eK.inv.app a) ≫ Q'.map (eK.hom.app a) = 𝟙 _ := by
    rw [← Q'.map_comp, eK.inv_hom_id_app, Q'.map_id]
  rw [reassoc_of% h6, reassoc_of% h3, reassoc_of% hkl', eQ.hom_inv_id_app_assoc]

end Abstract

variable {F P H Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}

/-- The same, for a square of categories commuting up to an isomorphism `ε` over the base. -/
theorem exists_twoCartesianSquareAt_of_models_iso
    (hP : IsGroupoidValued P) (hH : IsGroupoidValued H) (hY : IsGroupoidValued Y)
    (q : P ⟶ H) (p : F ⟶ Y)
    {TF : Type u₅} {TP : Type u₆} {TH : Type u₇} {TY : Type u₈}
    [Category.{v₅} TF] [Category.{v₆} TP] [Category.{v₇} TH] [Category.{v₈} TY]
    (πF : TF ⥤ C) (πP : TP ⥤ C) (πH : TH ⥤ C) (πY : TY ⥤ C)
    {K' : TF ⥤ TP} {Q' : TP ⥤ TH} {p' : TF ⥤ TY} {t' : TY ⥤ TH}
    (hK' : K' ⋙ πP = πF) (hQ' : Q' ⋙ πH = πP) (ht' : t' ⋙ πH = πY)
    (cF : F.CoGrothendieck ⥤ TF) (cP : P.CoGrothendieck ⥤ TP)
    (cH : H.CoGrothendieck ⥤ TH) (cY : Y.CoGrothendieck ⥤ TY)
    [cF.IsEquivalence] [cP.IsEquivalence] [cH.IsEquivalence] [cY.IsEquivalence]
    (hcF : cF ⋙ πF = CoGrothendieck.forget F) (hcP : cP ⋙ πP = CoGrothendieck.forget P)
    (hcH : cH ⋙ πH = CoGrothendieck.forget H) (hcY : cY ⋙ πY = CoGrothendieck.forget Y)
    (eQ : CoGrothendieck.map q ⋙ cH ≅ cP ⋙ Q')
    (heQ : ∀ x, ∃ h, πH.map (eQ.hom.app x) = eqToHom h)
    (ep : CoGrothendieck.map p ⋙ cY ≅ cF ⋙ p')
    (hep : ∀ x, ∃ h, πY.map (ep.hom.app x) = eqToHom h)
    (ε : K' ⋙ Q' ≅ p' ⋙ t')
    (hε : ∀ x, ∃ h, πH.map (ε.hom.app x) = eqToHom h)
    (full : ∀ {x y : TF} (n : K'.obj x ⟶ K'.obj y) (g : p'.obj x ⟶ p'.obj y),
      Q'.map n ≫ ε.hom.app y = ε.hom.app x ≫ t'.map g →
        ∃! h : x ⟶ y, K'.map h = n ∧ p'.map h = g)
    (ess : ∀ (y : TP) (c : TY) (ζ : Q'.obj y ≅ t'.obj c), ∃ (z : TF) (k : y ≅ K'.obj z)
      (l : c ≅ p'.obj z),
        Q'.map k.hom ≫ ε.hom.app z = ζ.hom ≫ t'.map l.hom) :
    ∃ (k : F ⟶ P) (t : Y ⟶ H) (eK : CoGrothendieck.map k ⋙ cP ≅ cF ⋙ K')
      (et : CoGrothendieck.map t ⋙ cH ≅ cY ⋙ t') (S : TwoCartesianSquareAt q t k p),
      (∀ x, ∃ h, πP.map (eK.hom.app x) = eqToHom h) ∧
      (∀ x, ∃ h, πH.map (et.hom.app x) = eqToHom h) ∧
      ∀ (T : C) (y : F.obj ⟨op T⟩),
        cH.map ((CoGrothendieck.ι H T).map ((S.comm.hom.as.app ⟨op T⟩).toNatTrans.app y)) =
          eQ.hom.app ((CoGrothendieck.map k).obj ⟨T, y⟩) ≫ Q'.map (eK.hom.app ⟨T, y⟩) ≫
            ε.hom.app (cF.obj ⟨T, y⟩) ≫ t'.map (ep.inv.app ⟨T, y⟩) ≫
              et.inv.app ((CoGrothendieck.map p).obj ⟨T, y⟩) := by
  obtain ⟨k, eK, heK⟩ := exists_strongTrans_of_model (fun U => hP U.unop) πP cP hcP (cF ⋙ K')
    ((congrArg (cF ⋙ ·) hK').trans hcF)
  obtain ⟨t, et, het⟩ := exists_strongTrans_of_model (fun U => hH U.unop) πH cH hcH (cY ⋙ t')
    ((congrArg (cY ⋙ ·) ht').trans hcY)
  let θ : (CoGrothendieck.map k ⋙ CoGrothendieck.map q) ⋙ cH ≅
      (CoGrothendieck.map p ⋙ CoGrothendieck.map t) ⋙ cH :=
    NatIso.ofComponents (fun x => eQ.app ((CoGrothendieck.map k).obj x) ≪≫
      Q'.mapIso (eK.app x) ≪≫ ε.app (cF.obj x) ≪≫ t'.mapIso (ep.app x).symm ≪≫
        (et.app ((CoGrothendieck.map p).obj x)).symm) (fun {x y} m => by
      have h1 := eQ.hom.naturality ((CoGrothendieck.map k).map m)
      have h2 := congrArg Q'.map (eK.hom.naturality m)
      have h3 := ε.hom.naturality (cF.map m)
      have h4 := congrArg t'.map (ep.inv.naturality m)
      have h5 := et.inv.naturality ((CoGrothendieck.map p).map m)
      dsimp only [Functor.comp_map, Functor.comp_obj] at h1 h2 h3 h4 h5
      rw [Q'.map_comp, Q'.map_comp] at h2
      rw [t'.map_comp, t'.map_comp] at h4
      dsimp only [Functor.comp_map, Functor.comp_obj, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
        Iso.symm_hom, Iso.app_inv]
      simp only [Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5])
  let η : CoGrothendieck.map k ⋙ CoGrothendieck.map q ≅
      CoGrothendieck.map p ⋙ CoGrothendieck.map t := 
    NatIso.ofComponents (fun x => cH.preimageIso (θ.app x)) (fun {x y} m => cH.map_injective (by
      rw [cH.map_comp, cH.map_comp]
      exact (congrArg (_ ≫ ·) (cH.map_preimage _)).trans ((θ.hom.naturality m).trans
        (congrArg (· ≫ _) (cH.map_preimage _).symm))))
  have hη : ∀ x, cH.map (η.hom.app x) = eQ.hom.app ((CoGrothendieck.map k).obj x) ≫
      Q'.map (eK.hom.app x) ≫ ε.hom.app (cF.obj x) ≫ t'.map (ep.inv.app x) ≫
        et.inv.app ((CoGrothendieck.map p).obj x) := fun x => cH.map_preimage _
  have hη' : ∀ x, ∃ h, (CoGrothendieck.forget H).map (η.hom.app x) = eqToHom h := fun x => by
    haveI h1 : πH.IsHomLift (𝟙 (πH.obj (((CoGrothendieck.map q) ⋙ cH).obj
        ((CoGrothendieck.map k).obj x)))) (eQ.hom.app ((CoGrothendieck.map k).obj x)) :=
      isHomLift_id_of_exists (heQ _)
    haveI h2 : πH.IsHomLift (𝟙 (πP.obj (cP.obj ((CoGrothendieck.map k).obj x))))
        (Q'.map (eK.hom.app x)) :=
      isHomLift_map hQ' (isHomLift_id_of_exists (heK x))
    haveI h3 : πH.IsHomLift (𝟙 (πH.obj ((K' ⋙ Q').obj (cF.obj x)))) (ε.hom.app (cF.obj x)) :=
      isHomLift_id_of_exists (hε _)
    haveI h4 : πH.IsHomLift (𝟙 (πY.obj (((CoGrothendieck.map p) ⋙ cY).obj x)))
        (t'.map (ep.inv.app x)) :=
      isHomLift_map ht' (by
        haveI : πY.IsHomLift (𝟙 (πY.obj (((CoGrothendieck.map p) ⋙ cY).obj x))) (ep.app x).hom :=
          isHomLift_id_of_exists (hep x)
        exact IsHomLift.lift_id_inv πY _ (ep.app x))
    haveI h5 : πH.IsHomLift (𝟙 (πH.obj (((CoGrothendieck.map t) ⋙ cH).obj
        ((CoGrothendieck.map p).obj x)))) (et.inv.app ((CoGrothendieck.map p).obj x)) := by
      haveI : πH.IsHomLift (𝟙 (πH.obj (((CoGrothendieck.map t) ⋙ cH).obj
          ((CoGrothendieck.map p).obj x)))) (et.app _).hom :=
        isHomLift_id_of_exists (het _)
      exact IsHomLift.lift_id_inv πH _ (et.app _)
    haveI h45 : πH.IsHomLift (𝟙 (πY.obj (((CoGrothendieck.map p) ⋙ cY).obj x)))
        (t'.map (ep.inv.app x) ≫ et.inv.app ((CoGrothendieck.map p).obj x)) :=
      IsHomLift.comp_lift_id_right' πH (𝟙 (πY.obj (((CoGrothendieck.map p) ⋙ cY).obj x)))
        (t'.map (ep.inv.app x))
        (πH.obj (((CoGrothendieck.map t) ⋙ cH).obj ((CoGrothendieck.map p).obj x)))
        (et.inv.app ((CoGrothendieck.map p).obj x))
    haveI h345 : πH.IsHomLift (𝟙 (πH.obj ((K' ⋙ Q').obj (cF.obj x))))
        (ε.hom.app (cF.obj x) ≫ (t'.map (ep.inv.app x) ≫
          et.inv.app ((CoGrothendieck.map p).obj x))) :=
      IsHomLift.comp_lift_id_right' πH (𝟙 (πH.obj ((K' ⋙ Q').obj (cF.obj x))))
        (ε.hom.app (cF.obj x)) (πY.obj (((CoGrothendieck.map p) ⋙ cY).obj x))
        (t'.map (ep.inv.app x) ≫ et.inv.app ((CoGrothendieck.map p).obj x))
    haveI h2345 : πH.IsHomLift (𝟙 (πP.obj (cP.obj ((CoGrothendieck.map k).obj x))))
        (Q'.map (eK.hom.app x) ≫ (ε.hom.app (cF.obj x) ≫ (t'.map (ep.inv.app x) ≫
          et.inv.app ((CoGrothendieck.map p).obj x)))) :=
      IsHomLift.comp_lift_id_right' πH (𝟙 (πP.obj (cP.obj ((CoGrothendieck.map k).obj x))))
        (Q'.map (eK.hom.app x)) (πH.obj ((K' ⋙ Q').obj (cF.obj x)))
        (ε.hom.app (cF.obj x) ≫ (t'.map (ep.inv.app x) ≫
          et.inv.app ((CoGrothendieck.map p).obj x)))
    have key : πH.IsHomLift (𝟙 (πH.obj (((CoGrothendieck.map q) ⋙ cH).obj
        ((CoGrothendieck.map k).obj x)))) (cH.map (η.hom.app x)) := by
      rw [hη x]
      exact IsHomLift.comp_lift_id_right' πH
        (𝟙 (πH.obj (((CoGrothendieck.map q) ⋙ cH).obj ((CoGrothendieck.map k).obj x))))
        (eQ.hom.app ((CoGrothendieck.map k).obj x))
        (πP.obj (cP.obj ((CoGrothendieck.map k).obj x)))
        (Q'.map (eK.hom.app x) ≫ (ε.hom.app (cF.obj x) ≫ (t'.map (ep.inv.app x) ≫
          et.inv.app ((CoGrothendieck.map p).obj x))))
    exact exists_eqToHom_of_isHomLift_id (isHomLift_of_map hcH key)
  let η₀ : CoGrothendieck.map (k ≫ q) ≅ CoGrothendieck.map (p ≫ t) :=
    CoGrothendieck.mapCompIso k q ≪≫ η ≪≫ (CoGrothendieck.mapCompIso p t).symm
  have hη₀ : ∀ x, η₀.hom.app x = η.hom.app x := fun x =>
    (Category.id_comp _).trans (Category.comp_id _)
  obtain ⟨cell, hcell⟩ := exists_strongTransIso_of_total (k ≫ q) (p ≫ t) η₀ (fun x => by
    rw [hη₀ x]
    obtain ⟨h, hh⟩ := hη' x
    exact hh)
  have hcell' : ∀ (T : C) (y : F.obj ⟨op T⟩),
      (CoGrothendieck.ι H T).map ((cell.hom.as.app ⟨op T⟩).toNatTrans.app y) =
        η.hom.app ⟨T, y⟩ := fun T y => (hcell T y).trans (hη₀ _)
  obtain ⟨S, hS⟩ := exists_twoCartesianSquareAt_of_total q t k p hP hH hY cell η hcell'
    (fun β γ h => full_transport eK eQ ep et ε η hη full β γ h)
    (fun b c ι => ess_transport eK eQ ep et ε η hη ess b c ι)
  refine ⟨k, t, eK, et, S, heK, het, fun T y => ?_⟩
  rw [hS, hcell' T y, hη]

/-- A square of categories over the base that commutes on the nose and is a 2-pullback, whose
corners are equivalent over the base to the total categories of pseudofunctors in groupoids, comes
from a 2-Cartesian square of pseudofunctors with two prescribed opposite edges. -/
@[blueprint "two_cartesian_square_of_models"]
theorem exists_twoCartesianSquareAt_of_models
    (hP : IsGroupoidValued P) (hH : IsGroupoidValued H) (hY : IsGroupoidValued Y)
    (q : P ⟶ H) (p : F ⟶ Y)
    {TF : Type u₅} {TP : Type u₆} {TH : Type u₇} {TY : Type u₈}
    [Category.{v₅} TF] [Category.{v₆} TP] [Category.{v₇} TH] [Category.{v₈} TY]
    (πF : TF ⥤ C) (πP : TP ⥤ C) (πH : TH ⥤ C) (πY : TY ⥤ C)
    {K' : TF ⥤ TP} {Q' : TP ⥤ TH} {p' : TF ⥤ TY} {t' : TY ⥤ TH}
    (hK' : K' ⋙ πP = πF) (hQ' : Q' ⋙ πH = πP) (ht' : t' ⋙ πH = πY)
    (cF : F.CoGrothendieck ⥤ TF) (cP : P.CoGrothendieck ⥤ TP)
    (cH : H.CoGrothendieck ⥤ TH) (cY : Y.CoGrothendieck ⥤ TY)
    [cF.IsEquivalence] [cP.IsEquivalence] [cH.IsEquivalence] [cY.IsEquivalence]
    (hcF : cF ⋙ πF = CoGrothendieck.forget F) (hcP : cP ⋙ πP = CoGrothendieck.forget P)
    (hcH : cH ⋙ πH = CoGrothendieck.forget H) (hcY : cY ⋙ πY = CoGrothendieck.forget Y)
    (eQ : CoGrothendieck.map q ⋙ cH ≅ cP ⋙ Q')
    (heQ : ∀ x, ∃ h, πH.map (eQ.hom.app x) = eqToHom h)
    (ep : CoGrothendieck.map p ⋙ cY ≅ cF ⋙ p')
    (hep : ∀ x, ∃ h, πY.map (ep.hom.app x) = eqToHom h)
    (sq : K' ⋙ Q' = p' ⋙ t')
    (full : ∀ {x y : TF} (n : K'.obj x ⟶ K'.obj y) (g : p'.obj x ⟶ p'.obj y),
      Q'.map n ≫ eqToHom (Functor.congr_obj sq y) = eqToHom (Functor.congr_obj sq x) ≫ t'.map g →
        ∃! h : x ⟶ y, K'.map h = n ∧ p'.map h = g)
    (ess : ∀ (y : TP) (c : TY) (ζ : Q'.obj y ≅ t'.obj c), ∃ (z : TF) (k : y ≅ K'.obj z)
      (l : c ≅ p'.obj z),
        Q'.map k.hom ≫ eqToHom (Functor.congr_obj sq z) = ζ.hom ≫ t'.map l.hom) :
    ∃ (k : F ⟶ P) (t : Y ⟶ H) (eK : CoGrothendieck.map k ⋙ cP ≅ cF ⋙ K')
      (et : CoGrothendieck.map t ⋙ cH ≅ cY ⋙ t') (S : TwoCartesianSquareAt q t k p),
      (∀ x, ∃ h, πP.map (eK.hom.app x) = eqToHom h) ∧
      (∀ x, ∃ h, πH.map (et.hom.app x) = eqToHom h) ∧
      ∀ (T : C) (y : F.obj ⟨op T⟩),
        cH.map ((CoGrothendieck.ι H T).map ((S.comm.hom.as.app ⟨op T⟩).toNatTrans.app y)) =
          eQ.hom.app ((CoGrothendieck.map k).obj ⟨T, y⟩) ≫ Q'.map (eK.hom.app ⟨T, y⟩) ≫
            eqToHom (Functor.congr_obj sq (cF.obj ⟨T, y⟩)) ≫ t'.map (ep.inv.app ⟨T, y⟩) ≫
              et.inv.app ((CoGrothendieck.map p).obj ⟨T, y⟩) := by
  have hε : ∀ x, (eqToIso sq).hom.app x = eqToHom (Functor.congr_obj sq x) :=
    fun x => eqToHom_app sq x
  obtain ⟨k, t, eK, et, S, heK, het, h⟩ := exists_twoCartesianSquareAt_of_models_iso hP hH hY q p
    πF πP πH πY hK' hQ' ht' cF cP cH cY hcF hcP hcH hcY eQ heQ ep hep (eqToIso sq)
    (fun x => ⟨_, (congrArg πH.map (hε x)).trans (eqToHom_map πH _)⟩)
    (fun {x y} n g hn => full n g (by rw [← hε, ← hε]; exact hn))
    (fun y c ζ => by
      obtain ⟨z, k, l, h⟩ := ess y c ζ
      exact ⟨z, k, l, by rw [hε]; exact h⟩)
  refine ⟨k, t, eK, et, S, heK, het, fun T y => ?_⟩
  rw [← hε]
  exact h T y

/-- Let `q : P ⟶ H`, `p : F ⟶ Y` and `t : Y ⟶ H` be maps of pseudofunctors in groupoids whose total
functors are equivalent to three sides of a 2-pullback square of categories. If the fourth side of
that square gives a functor over the base, then there is a map `k : F ⟶ P` that completes `q`, `t`
and `p` to a 2-Cartesian square. Here the corner categories carry no functor to the base. -/
theorem exists_twoCartesianSquareAt_of_equivalences
    (hP : IsGroupoidValued P) (hH : IsGroupoidValued H) (hY : IsGroupoidValued Y)
    (q : P ⟶ H) (p : F ⟶ Y) (t : Y ⟶ H)
    {TF : Type u₅} {TP : Type u₆} {TY : Type u₈}
    [Category.{v₅} TF] [Category.{v₆} TP] [Category.{v₈} TY]
    {K' : TF ⥤ TP} {Q' : TP ⥤ H.CoGrothendieck} {p' : TF ⥤ TY} {t' : TY ⥤ H.CoGrothendieck}
    (cF : F.CoGrothendieck ⥤ TF) (cP : P.CoGrothendieck ⥤ TP) (cY : Y.CoGrothendieck ⥤ TY)
    [cF.IsEquivalence] [cP.IsEquivalence] [cY.IsEquivalence]
    (eQ : CoGrothendieck.map q ≅ cP ⋙ Q') (et : CoGrothendieck.map t ≅ cY ⋙ t')
    (ep : CoGrothendieck.map p ⋙ cY ≅ cF ⋙ p') (ε : K' ⋙ Q' ≅ p' ⋙ t')
    (full : ∀ {x y : TF} (n : K'.obj x ⟶ K'.obj y) (g : p'.obj x ⟶ p'.obj y),
      Q'.map n ≫ ε.hom.app y = ε.hom.app x ≫ t'.map g →
        ∃! h : x ⟶ y, K'.map h = n ∧ p'.map h = g)
    (ess : ∀ (y : TP) (c : TY) (ζ : Q'.obj y ≅ t'.obj c), ∃ (z : TF) (k : y ≅ K'.obj z)
      (l : c ≅ p'.obj z),
        Q'.map k.hom ≫ ε.hom.app z = ζ.hom ≫ t'.map l.hom) :
    ∃ k : F ⟶ P, Nonempty (TwoCartesianSquareAt q t k p) := by
  let f : F.CoGrothendieck ⥤ P.CoGrothendieck := cF ⋙ K' ⋙ cP.inv
  let u : f ⋙ cP ≅ cF ⋙ K' := Functor.isoWhiskerLeft (cF ⋙ K') cP.asEquivalence.counitIso
  let θ : f ⋙ CoGrothendieck.map q ≅ CoGrothendieck.map p ⋙ CoGrothendieck.map t :=
    Functor.isoWhiskerLeft f eQ ≪≫ Functor.isoWhiskerRight u Q' ≪≫ Functor.isoWhiskerLeft cF ε ≪≫
      Functor.isoWhiskerRight ep.symm t' ≪≫
        Functor.isoWhiskerLeft (CoGrothendieck.map p) et.symm
  let over : f ⋙ CoGrothendieck.forget P ≅ CoGrothendieck.forget F :=
    Functor.isoWhiskerRight θ (CoGrothendieck.forget H)
  obtain ⟨k, e, he⟩ := strongTrans_of_fibredFunctor (fun U => hP U.unop) f over
  let eK : CoGrothendieck.map k ⋙ cP ≅ cF ⋙ K' := Functor.isoWhiskerRight e cP ≪≫ u
  let η : CoGrothendieck.map k ⋙ CoGrothendieck.map q ≅
      CoGrothendieck.map p ⋙ CoGrothendieck.map t :=
    Functor.isoWhiskerRight e (CoGrothendieck.map q) ≪≫ θ
  have hη : ∀ x, (𝟭 _).map (η.hom.app x) =
      ((CoGrothendieck.map q).rightUnitor ≪≫ eQ).hom.app ((CoGrothendieck.map k).obj x) ≫
        Q'.map (eK.hom.app x) ≫ ε.hom.app (cF.obj x) ≫ t'.map (ep.inv.app x) ≫
          ((CoGrothendieck.map t).rightUnitor ≪≫ et).inv.app ((CoGrothendieck.map p).obj x) :=
    fun x => by
      have h1 := eQ.hom.naturality (e.hom.app x)
      dsimp only [Functor.comp_map, Functor.comp_obj] at h1
      simp only [Functor.id_map, η, θ, eK, Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app,
        Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
        Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Functor.rightUnitor_inv_app,
        Functor.map_comp, Category.comp_id, Category.assoc, Iso.symm_hom]
      rw [reassoc_of% h1]
      exact (Category.id_comp _).symm
  let η₀ : CoGrothendieck.map (k ≫ q) ≅ CoGrothendieck.map (p ≫ t) :=
    CoGrothendieck.mapCompIso k q ≪≫ η ≪≫ (CoGrothendieck.mapCompIso p t).symm
  have hη₀ : ∀ x, η₀.hom.app x = η.hom.app x := fun x =>
    (Category.id_comp _).trans (Category.comp_id _)
  obtain ⟨cell, hcell⟩ := exists_strongTransIso_of_total (k ≫ q) (p ≫ t) η₀ (fun x => by
    rw [hη₀ x]
    exact he x)
  have hcell' : ∀ (T : C) (y : F.obj ⟨op T⟩),
      (CoGrothendieck.ι H T).map ((cell.hom.as.app ⟨op T⟩).toNatTrans.app y) =
        η.hom.app ⟨T, y⟩ := fun T y => (hcell T y).trans (hη₀ _)
  obtain ⟨sq, _⟩ := exists_twoCartesianSquareAt_of_total q t k p hP hH hY cell η hcell'
    (fun β γ h => full_transport (cH := 𝟭 _) eK ((CoGrothendieck.map q).rightUnitor ≪≫ eQ) ep
      ((CoGrothendieck.map t).rightUnitor ≪≫ et) ε η hη full β γ h)
    (fun b c ι => ess_transport (cH := 𝟭 _) eK ((CoGrothendieck.map q).rightUnitor ≪≫ eQ) ep
      ((CoGrothendieck.map t).rightUnitor ≪≫ et) ε η hη ess b c ι)
  exact ⟨k, ⟨sq⟩⟩

end HodgeAtoms.Stack
