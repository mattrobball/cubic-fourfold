module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The amalgamation of two pullback squares is again a pullback over either factor. Here `MF` and
`MF'` are the pullbacks of `MX` and `MX'` along `f` (the second one is used), `P = MF ×_F MF'`,
`Q = MX ×_X MX'`, and `L : P ⥤ Q` is the induced functor; then `P = MF ×_{MX} Q`. -/
private theorem isEquivalence_amalgamation {A : Type*} [Category A] [IsGroupoid A]
    {B : Type*} [Category B] [IsGroupoid B]
    {M M' N N' : Type*} [Category M] [Category M'] [Category N] [Category N']
    [IsGroupoid M] [IsGroupoid M'] [IsGroupoid N] [IsGroupoid N']
    {P Q : Type*} [Category P] [Category Q] [IsGroupoid Q]
    (f : A ⥤ B) (g : M ⥤ A) (g' : M' ⥤ A) (h : N ⥤ B) (h' : N' ⥤ B)
    (w : M ⥤ N) (w' : M' ⥤ N')
    (σ : g ⋙ f ≅ w ⋙ h) (σ' : g' ⋙ f ≅ w' ⋙ h')
    (hσ' : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f h' M').obj
      ⟨g', w', σ'⟩).IsEquivalence)
    (π : P ⥤ M) (π' : P ⥤ M') (γ : π ⋙ g ≅ π' ⋙ g')
    (hγ : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback g g' P).obj
      ⟨π, π', γ⟩).IsEquivalence)
    (ρ : Q ⥤ N) (ρ' : Q ⥤ N') (δ : ρ ⋙ h ≅ ρ' ⋙ h')
    (hδ : ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback h h' Q).obj
      ⟨ρ, ρ', δ⟩).IsEquivalence)
    (L : P ⥤ Q) (e : L ⋙ ρ ≅ π ⋙ w) (e' : L ⋙ ρ' ≅ π' ⋙ w')
    (hcomm : ∀ z, h.map (e.hom.app z) ≫ σ.inv.app (π.obj z) ≫ f.map (γ.hom.app z) ≫
        σ'.hom.app (π'.obj z) = δ.hom.app (L.obj z) ≫ h'.map (e'.hom.app z))
    (Φ : P ⥤ CategoricalPullback w ρ)
    (Φ₁ : Φ ⋙ CategoricalPullback.π₁ w ρ ≅ π)
    (Φ₂ : Φ ⋙ CategoricalPullback.π₂ w ρ ≅ L)
    (hΦ : ∀ z, w.map (Φ₁.hom.app z) ≫ e.inv.app z =
      (Φ.obj z).iso.hom ≫ ρ.map (Φ₂.hom.app z)) :
    Φ.IsEquivalence := by
  have hfaith' : ∀ {x y : M'} (a b : x ⟶ y), g'.map a = g'.map b → w'.map a = w'.map b →
      a = b := by
    intro x y a b h1 h2
    have := hσ'
    exact ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f h' M').obj
      ⟨g', w', σ'⟩).map_injective (CategoricalPullback.hom_ext h1 h2)
  have hfull' : ∀ {x y : M'} (a : g'.obj x ⟶ g'.obj y) (b : w'.obj x ⟶ w'.obj y),
      f.map a ≫ σ'.hom.app y = σ'.hom.app x ≫ h'.map b →
        ∃ c : x ⟶ y, g'.map c = a ∧ w'.map c = b := by
    intro x y a b hab
    have := hσ'
    let F' := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f h' M').obj
      ⟨g', w', σ'⟩
    obtain ⟨c, hc⟩ := F'.map_surjective (X := x) (Y := y) ⟨a, b, hab⟩
    exact ⟨c, congrArg (fun m => m.fst) hc, congrArg (fun m => m.snd) hc⟩
  have hsurj' : ∀ (y : A) (n : N') (i : f.obj y ≅ h'.obj n), ∃ (x : M') (a : g'.obj x ≅ y)
      (b : w'.obj x ≅ n), f.map a.hom ≫ i.hom = σ'.hom.app x ≫ h'.map b.hom := by
    intro y n i
    have := hσ'
    let F' := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f h' M').obj
      ⟨g', w', σ'⟩
    let t : CategoricalPullback f h' := ⟨y, n, i⟩
    let j := F'.objObjPreimageIso t
    exact ⟨F'.objPreimage t, (CategoricalPullback.π₁ f h').mapIso j,
      (CategoricalPullback.π₂ f h').mapIso j, j.hom.w⟩
  have hπfaith : ∀ {x y : P} (a b : x ⟶ y), π.map a = π.map b → π'.map a = π'.map b → a = b := by
    intro x y a b h1 h2
    have := hγ
    exact ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback g g' P).obj
      ⟨π, π', γ⟩).map_injective (CategoricalPullback.hom_ext h1 h2)
  have hπfull : ∀ {x y : P} (a : π.obj x ⟶ π.obj y) (b : π'.obj x ⟶ π'.obj y),
      g.map a ≫ γ.hom.app y = γ.hom.app x ≫ g'.map b →
        ∃ c : x ⟶ y, π.map c = a ∧ π'.map c = b := by
    intro x y a b hab
    have := hγ
    let G' := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback g g' P).obj
      ⟨π, π', γ⟩
    obtain ⟨c, hc⟩ := G'.map_surjective (X := x) (Y := y) ⟨a, b, hab⟩
    exact ⟨c, congrArg (fun m => m.fst) hc, congrArg (fun m => m.snd) hc⟩
  have hπsurj : ∀ (m : M) (m' : M') (i : g.obj m ≅ g'.obj m'), ∃ (z : P) (a : π.obj z ≅ m)
      (b : π'.obj z ≅ m'), g.map a.hom ≫ i.hom = γ.hom.app z ≫ g'.map b.hom := by
    intro m m' i
    have := hγ
    let G' := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback g g' P).obj
      ⟨π, π', γ⟩
    let t : CategoricalPullback g g' := ⟨m, m', i⟩
    let j := G'.objObjPreimageIso t
    exact ⟨G'.objPreimage t, (CategoricalPullback.π₁ g g').mapIso j,
      (CategoricalPullback.π₂ g g').mapIso j, j.hom.w⟩
  have hQfaith : ∀ {x y : Q} (a b : x ⟶ y), ρ.map a = ρ.map b → ρ'.map a = ρ'.map b → a = b := by
    intro x y a b h1 h2
    have := hδ
    exact ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback h h' Q).obj
      ⟨ρ, ρ', δ⟩).map_injective (CategoricalPullback.hom_ext h1 h2)
  have hfaith : Φ.Faithful := by
    refine ⟨fun {x y} a b hab => ?_⟩
    have h1 : π.map a = π.map b := by
      have e1 := Φ₁.hom.naturality a
      have e2 := Φ₁.hom.naturality b
      simp only [Functor.comp_map, CategoricalPullback.π₁_map] at e1 e2
      rw [hab] at e1
      exact (cancel_epi (Φ₁.hom.app x)).1 (e1.symm.trans e2)
    have h2 : L.map a = L.map b := by
      have e1 := Φ₂.hom.naturality a
      have e2 := Φ₂.hom.naturality b
      simp only [Functor.comp_map, CategoricalPullback.π₂_map] at e1 e2
      rw [hab] at e1
      exact (cancel_epi (Φ₂.hom.app x)).1 (e1.symm.trans e2)
    refine hπfaith a b h1 (hfaith' _ _ ?_ ?_)
    · have e1 := γ.hom.naturality a
      have e2 := γ.hom.naturality b
      simp only [Functor.comp_map] at e1 e2
      rw [h1] at e1
      exact (cancel_epi (γ.hom.app x)).1 (e1.symm.trans e2)
    · have e1 := e'.hom.naturality a
      have e2 := e'.hom.naturality b
      simp only [Functor.comp_map] at e1 e2
      rw [h2] at e1
      exact (cancel_epi (e'.hom.app x)).1 (e1.symm.trans e2)
  -- Name every component with its expected source and target, then forget the values.
  let q₁ : ∀ z, (Φ.obj z).fst ≅ π.obj z := fun z => Φ₁.app z
  let q₂ : ∀ z, (Φ.obj z).snd ≅ L.obj z := fun z => Φ₂.app z
  let E : ∀ z, ρ.obj (L.obj z) ≅ w.obj (π.obj z) := fun z => e.app z
  let E' : ∀ z, ρ'.obj (L.obj z) ≅ w'.obj (π'.obj z) := fun z => e'.app z
  let G : ∀ z, g.obj (π.obj z) ≅ g'.obj (π'.obj z) := fun z => γ.app z
  let I : ∀ m, f.obj (g.obj m) ≅ h.obj (w.obj m) := fun m => σ.app m
  let I' : ∀ m, f.obj (g'.obj m) ≅ h'.obj (w'.obj m) := fun m => σ'.app m
  let D : ∀ n, h.obj (ρ.obj n) ≅ h'.obj (ρ'.obj n) := fun n => δ.app n
  have nq₁ : ∀ {x y : P} (c : x ⟶ y), (Φ.map c).fst ≫ (q₁ y).hom = (q₁ x).hom ≫ π.map c :=
    fun c => Φ₁.hom.naturality c
  have nq₂ : ∀ {x y : P} (c : x ⟶ y), (Φ.map c).snd ≫ (q₂ y).hom = (q₂ x).hom ≫ L.map c :=
    fun c => Φ₂.hom.naturality c
  have nE : ∀ {x y : P} (c : x ⟶ y),
      ρ.map (L.map c) ≫ (E y).hom = (E x).hom ≫ w.map (π.map c) := fun c => e.hom.naturality c
  have nE' : ∀ {x y : P} (c : x ⟶ y),
      ρ'.map (L.map c) ≫ (E' y).hom = (E' x).hom ≫ w'.map (π'.map c) :=
    fun c => e'.hom.naturality c
  have nD : ∀ {x y : Q} (k : x ⟶ y),
      h.map (ρ.map k) ≫ (D y).hom = (D x).hom ≫ h'.map (ρ'.map k) := fun k => δ.hom.naturality k
  have nI : ∀ {x y : M} (a : x ⟶ y), h.map (w.map a) ≫ (I y).inv = (I x).inv ≫ f.map (g.map a) :=
    fun a => σ.inv.naturality a
  have nI' : ∀ {x y : M'} (b : x ⟶ y),
      f.map (g'.map b) ≫ (I' y).hom = (I' x).hom ≫ h'.map (w'.map b) :=
    fun b => σ'.hom.naturality b
  have hc : ∀ z, h.map (E z).hom ≫ (I (π.obj z)).inv ≫ f.map (G z).hom ≫ (I' (π'.obj z)).hom =
      (D (L.obj z)).hom ≫ h'.map (E' z).hom := hcomm
  have hq : ∀ z, w.map (q₁ z).hom ≫ (E z).inv = (Φ.obj z).iso.hom ≫ ρ.map (q₂ z).hom := hΦ
  have hfullM : ∀ {x y : M'} (a : g'.obj x ⟶ g'.obj y) (b : w'.obj x ⟶ w'.obj y),
      f.map a ≫ (I' y).hom = (I' x).hom ≫ h'.map b →
        ∃ c : x ⟶ y, g'.map c = a ∧ w'.map c = b := hfull'
  have hsurjM : ∀ (y : A) (n : N') (i : f.obj y ≅ h'.obj n), ∃ (x : M') (a : g'.obj x ≅ y)
      (b : w'.obj x ≅ n), f.map a.hom ≫ i.hom = (I' x).hom ≫ h'.map b.hom := hsurj'
  have hfullP : ∀ {x y : P} (a : π.obj x ⟶ π.obj y) (b : π'.obj x ⟶ π'.obj y),
      g.map a ≫ (G y).hom = (G x).hom ≫ g'.map b →
        ∃ c : x ⟶ y, π.map c = a ∧ π'.map c = b := hπfull
  have hsurjP : ∀ (m : M) (m' : M') (i : g.obj m ≅ g'.obj m'), ∃ (z : P) (a : π.obj z ≅ m)
      (b : π'.obj z ≅ m'), g.map a.hom ≫ i.hom = (G z).hom ≫ g'.map b.hom := hπsurj
  have hfullQ : ∀ {x y : Q} (a : ρ.obj x ⟶ ρ.obj y) (b : ρ'.obj x ⟶ ρ'.obj y),
      h.map a ≫ (D y).hom = (D x).hom ≫ h'.map b → ∃ c : x ⟶ y, ρ.map c = a ∧ ρ'.map c = b := by
    intro x y a b hab
    have := hδ
    let R := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback h h' Q).obj
      ⟨ρ, ρ', δ⟩
    obtain ⟨c, hc⟩ := R.map_surjective (X := x) (Y := y) ⟨a, b, hab⟩
    exact ⟨c, congrArg (fun m => m.fst) hc, congrArg (fun m => m.snd) hc⟩
  clear_value q₁ q₂ E E' G I I' D
  have key : ∀ z, (I (π.obj z)).inv ≫ f.map (G z).hom ≫ (I' (π'.obj z)).hom =
      h.map (E z).inv ≫ (D (L.obj z)).hom ≫ h'.map (E' z).hom := fun z => by
    rw [← hc z, ← h.map_comp_assoc, Iso.inv_hom_id, h.map_id, Category.id_comp]
  have hfull : Φ.Full := by
    refine ⟨fun {x y} φ => ?_⟩
    let a : π.obj x ⟶ π.obj y := (q₁ x).inv ≫ φ.fst ≫ (q₁ y).hom
    let k : L.obj x ⟶ L.obj y := (q₂ x).inv ≫ φ.snd ≫ (q₂ y).hom
    have hiso : ∀ z, (Φ.obj z).iso.hom =
        w.map (q₁ z).hom ≫ (E z).inv ≫ ρ.map (q₂ z).inv := fun z => by
      rw [← Category.assoc, hq, Category.assoc, ← ρ.map_comp, Iso.hom_inv_id, ρ.map_id,
        Category.comp_id]
    have hak : w.map a ≫ (E y).inv = (E x).inv ≫ ρ.map k := by
      have hw : w.map φ.fst ≫ (Φ.obj y).iso.hom = (Φ.obj x).iso.hom ≫ ρ.map φ.snd := φ.w
      rw [hiso, hiso] at hw
      have hw' := congrArg (fun m => w.map (q₁ x).inv ≫ m ≫ ρ.map (q₂ y).hom) hw
      simpa [a, k] using hw'
    have h1 : h.map (w.map a) ≫ h.map (E y).inv = h.map (E x).inv ≫ h.map (ρ.map k) := by
      rw [← h.map_comp, hak, h.map_comp]
    obtain ⟨b, hb1, hb2⟩ := hfullM (x := π'.obj x) (y := π'.obj y)
      ((G x).inv ≫ g.map a ≫ (G y).hom) ((E' x).inv ≫ ρ'.map k ≫ (E' y).hom) (by
        refine (cancel_epi ((I (π.obj x)).inv ≫ f.map (G x).hom)).1 ?_
        have hl : ((I (π.obj x)).inv ≫ f.map (G x).hom) ≫
              f.map ((G x).inv ≫ g.map a ≫ (G y).hom) ≫ (I' (π'.obj y)).hom =
            h.map (w.map a) ≫ (I (π.obj y)).inv ≫ f.map (G y).hom ≫ (I' (π'.obj y)).hom := by
          rw [reassoc_of% (nI a)]
          simp
        rw [hl, key y, reassoc_of% h1, reassoc_of% (nD k), Category.assoc, reassoc_of% (key x)]
        simp)
    obtain ⟨c, hc1, hc2⟩ := hfullP (x := x) (y := y) a b (by rw [hb1]; simp)
    have hLc : L.map c = k := by
      refine hQfaith _ _ ?_ ?_
      · have n1 := nE c
        rw [hc1] at n1
        refine (cancel_mono (E y).hom).1 (n1.trans ?_)
        rw [← cancel_epi (E x).inv, ← cancel_mono (E y).inv]
        simpa using hak
      · have n1 := nE' c
        rw [hc2, hb2] at n1
        refine (cancel_mono (E' y).hom).1 (n1.trans ?_)
        simp
    refine ⟨c, CategoricalPullback.hom_ext ?_ ?_⟩
    · refine (cancel_mono (q₁ y).hom).1 ((nq₁ c).trans ?_)
      rw [hc1]
      simp [a]
    · refine (cancel_mono (q₂ y).hom).1 ((nq₂ c).trans ?_)
      rw [hLc]
      simp [k]
  have hsurj : Φ.EssSurj := by
    refine ⟨fun t => ?_⟩
    obtain ⟨x, α, β, hαβ⟩ := hsurjM (g.obj t.fst) (ρ'.obj t.snd)
      (I t.fst ≪≫ h.mapIso t.iso ≪≫ D t.snd)
    obtain ⟨z, a, b, hab⟩ := hsurjP t.fst x α.symm
    have hab' : f.map (g.map a.hom) ≫ f.map α.inv = f.map (G z).hom ≫ f.map (g'.map b.hom) := by
      rw [← f.map_comp, ← f.map_comp]
      exact congrArg f.map hab
    obtain ⟨l, hl, -⟩ := hfullQ (x := L.obj z) (y := t.snd)
      ((E z).hom ≫ w.map a.hom ≫ t.iso.hom) ((E' z).hom ≫ w'.map b.hom ≫ β.hom) (by
        have hcz : (D (L.obj z)).hom ≫ h'.map (E' z).hom = h.map (E z).hom ≫
            (I (π.obj z)).inv ≫ f.map (G z).hom ≫ (I' (π'.obj z)).hom := (hc z).symm
        simp only [Functor.map_comp, Category.assoc]
        rw [reassoc_of% hcz, ← reassoc_of% (nI' b.hom), ← reassoc_of% hab', ← hαβ]
        simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.inv_hom_id_map_assoc]
        rw [← reassoc_of% (nI a.hom), Iso.inv_hom_id_assoc])
    refine ⟨z, ⟨CategoricalPullback.mkIso (q₁ z ≪≫ a) (q₂ z ≪≫ asIso l) ?_⟩⟩
    change w.map ((q₁ z).hom ≫ a.hom) ≫ t.iso.hom =
      (Φ.obj z).iso.hom ≫ ρ.map ((q₂ z).hom ≫ l)
    rw [w.map_comp, ρ.map_comp, ← Category.assoc ((Φ.obj z).iso.hom), ← hq z, Category.assoc,
      Category.assoc, hl, Iso.inv_hom_id_assoc]
  exact { faithful := hfaith, full := hfull, essSurj := hsurj }

/-- The two projections of a categorical pullback, with their structure isomorphism, form a
pullback square. -/
private theorem isEquivalence_projections {A M M' : Type*} [Category A] [Category M] [Category M']
    (g : M ⥤ A) (g' : M' ⥤ A)
    (γ : CategoricalPullback.π₁ g g' ⋙ g ≅ CategoricalPullback.π₂ g g' ⋙ g')
    (h : ∀ x, γ.hom.app x = x.iso.hom) :
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback g g'
      (CategoricalPullback g g')).obj
      ⟨CategoricalPullback.π₁ g g', CategoricalPullback.π₂ g g', γ⟩).IsEquivalence := by
  refine Functor.isEquivalence_of_iso (F := 𝟭 (CategoricalPullback g g'))
    (NatIso.ofComponents
      (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change g.map (𝟙 x.fst) ≫ γ.hom.app x = x.iso.hom ≫ g'.map (𝟙 x.snd)
        rw [h, g.map_id, g'.map_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm))
      (fun m => CategoricalPullback.hom_ext
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)))

/-- The same square with the two projections exchanged is again a pullback square. -/
private theorem isEquivalence_projections_swap {A M M' : Type*} [Category A] [Category M]
    [Category M'] (g : M ⥤ A) (g' : M' ⥤ A)
    (γ : CategoricalPullback.π₁ g g' ⋙ g ≅ CategoricalPullback.π₂ g g' ⋙ g')
    (h : ∀ x, γ.hom.app x = x.iso.hom) :
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback g' g
      (CategoricalPullback g g')).obj
      ⟨CategoricalPullback.π₂ g g', CategoricalPullback.π₁ g g', γ.symm⟩).IsEquivalence := by
  have hinv : ∀ x, γ.inv.app x = x.iso.inv := fun x =>
    congrArg Iso.inv (Iso.ext (h x) : γ.app x = x.iso)
  set D := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback g' g
    (CategoricalPullback g g')).obj
    ⟨CategoricalPullback.π₂ g g', CategoricalPullback.π₁ g g', γ.symm⟩ with hD
  have hfaith : D.Faithful := ⟨fun {x y} a b hab => CategoricalPullback.hom_ext
    (congrArg (fun m => m.snd) hab) (congrArg (fun m => m.fst) hab)⟩
  have hfull : D.Full := by
    refine ⟨fun {x y} φ => ?_⟩
    have w : g'.map φ.fst ≫ γ.inv.app y = γ.inv.app x ≫ g.map φ.snd := φ.w
    rw [hinv, hinv] at w
    have w' := (Iso.eq_inv_comp _).1 w
    refine ⟨{ fst := φ.snd, snd := φ.fst, w := ?_ }, CategoricalPullback.hom_ext rfl rfl⟩
    have w'' : g.map φ.snd = (x.iso.hom ≫ g'.map φ.fst) ≫ y.iso.inv :=
      w'.symm.trans (Category.assoc _ _ _).symm
    exact (Iso.eq_comp_inv _).1 w''
  have hsurj : D.EssSurj := ⟨fun t => ⟨{ fst := t.snd, snd := t.fst, iso := t.iso.symm },
    ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
      change g'.map (𝟙 t.fst) ≫ t.iso.hom =
        γ.inv.app { fst := t.snd, snd := t.fst, iso := t.iso.symm } ≫ g.map (𝟙 t.snd)
      rw [hinv]
      exact (by simp : g'.map (𝟙 t.fst) ≫ t.iso.hom = t.iso.hom ≫ g.map (𝟙 t.snd)))⟩⟩⟩
  exact { faithful := hfaith, full := hfull, essSurj := hsurj }

/-- Amalgamation for the pullback of two squares of stacks in groupoids along the comparison
spaces: a map `L` between the fibre products that is compatible with the two cells gives two
2-Cartesian projection squares, and the two composite cells agree. -/
private theorem amalgamate_stack_squares {F X MF MF' MX MX' : StackInGroupoids.{u}}
    (fL : StackInGroupoids.Hom F X) (qFL : StackInGroupoids.Hom MF F)
    (qFL' : StackInGroupoids.Hom MF' F) (qXL : StackInGroupoids.Hom MX X)
    (qXL' : StackInGroupoids.Hom MX' X) (waL : StackInGroupoids.Hom MF MX)
    (waL' : StackInGroupoids.Hom MF' MX')
    (a1 : Iso (C := (MF.toSchPseudofunctor ⟶ X.toSchPseudofunctor)) (qFL ≫ fL) (waL ≫ qXL))
    (a2 : Iso (C := (MF'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)) (qFL' ≫ fL) (waL' ≫ qXL'))
    (ha : ∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      fL qXL qFL waL a1).app ⟨b⟩).toFunctor.IsEquivalence)
    (ha' : ∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      fL qXL' qFL' waL' a2).app ⟨b⟩).toFunctor.IsEquivalence)
    (L : TauCeti.Stack.twoFiberProduct.{u + 1, u} qFL qFL' ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qXL qXL')
    (e₁ : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL qXL' ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qFL qFL' ≫ waL)
    (e₂ : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qXL qXL' ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qFL qFL' ≫ waL')
    (hcm : e₁.hom ▷ qXL ≫
        (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qFL qFL') waL qXL ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qFL qFL')
            a1.symm ≪≫
          (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qFL qFL') qFL fL).symm ≪≫
          Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qFL qFL') fL ≪≫
          α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qFL qFL') qFL' fL ≪≫
          Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qFL qFL') a2 ≪≫
          (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qFL qFL') waL' qXL').symm).hom =
      (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL qXL') qXL).hom ≫
        L ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qXL qXL').hom ≫
        (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qXL qXL') qXL').inv ≫
        e₂.hom ▷ qXL') :
    (∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      waL (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL qXL')
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qFL qFL') L e₁.symm).app
        ⟨b⟩).toFunctor.IsEquivalence) ∧
    (∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      waL' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qXL qXL')
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qFL qFL') L e₂.symm).app
        ⟨b⟩).toFunctor.IsEquivalence) ∧
    (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qFL qFL') qFL fL).hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qFL qFL' ◁ a1.hom ≫
        (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qFL qFL') waL qXL).inv ≫
        e₁.inv ▷ qXL ≫
        (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL qXL') qXL).hom =
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qFL qFL').hom ▷ fL ≫
        (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qFL qFL') qFL' fL).hom ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qFL qFL' ◁ a2.hom ≫
        (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qFL qFL') waL' qXL').inv ≫
        e₂.inv ▷ qXL' ≫
        (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qXL qXL') qXL').hom ≫
        L ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qXL qXL').inv := by
  let p₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qFL qFL'
  let p₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qFL qFL'
  let x₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL qXL'
  let x₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qXL qXL'
  let commF := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qFL qFL'
  let commX := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qXL qXL'
  refine ⟨fun b => ?_, fun b => ?_, ?_⟩
  rotate_left 2
  · have h2 : (α_ L x₁ qXL).hom ≫ L ◁ commX.hom =
        e₁.hom ▷ qXL ≫
          (α_ p₁ waL qXL ≪≫ Bicategory.whiskerLeftIso p₁ a1.symm ≪≫ (α_ p₁ qFL fL).symm ≪≫
            Bicategory.whiskerRightIso commF fL ≪≫ α_ p₂ qFL' fL ≪≫
            Bicategory.whiskerLeftIso p₂ a2 ≪≫ (α_ p₂ waL' qXL').symm).hom ≫
          e₂.inv ▷ qXL' ≫ (α_ L x₂ qXL').hom := by
      rw [reassoc_of% hcm, Bicategory.hom_inv_whiskerRight_assoc, Iso.inv_hom_id,
        Category.comp_id]
    dsimp only [p₁, p₂, x₁, x₂, commF, commX] at h2 ⊢
    refine (cancel_mono (L ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qXL qXL').hom)).1 ?_
    simp only [Category.assoc, Bicategory.whiskerLeft_inv_hom, Category.comp_id]
    rw [h2]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Category.assoc, Bicategory.inv_hom_whiskerRight_assoc,
      Iso.inv_hom_id_assoc, Bicategory.whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
  all_goals
    have hg : ∀ Y : StackInGroupoids.{u}, IsGroupoid (Y.toSchPseudofunctor.obj ⟨b⟩) :=
      fun Y => StackInGroupoids.isGroupoid Y b.unop
    haveI := hg F
    haveI := hg X
    haveI := hg MF
    haveI := hg MF'
    haveI := hg MX
    haveI := hg MX'
    haveI : IsGroupoid ((TauCeti.Stack.twoFiberProduct.{u + 1, u} qXL qXL').obj ⟨b⟩) :=
      inferInstanceAs (IsGroupoid (CategoricalPullback (qXL.app ⟨b⟩).toFunctor
        (qXL'.app ⟨b⟩).toFunctor))
    let σ : (qFL.app ⟨b⟩).toFunctor ⋙ (fL.app ⟨b⟩).toFunctor ≅
        (waL.app ⟨b⟩).toFunctor ⋙ (qXL.app ⟨b⟩).toFunctor :=
      { hom := (a1.hom.as.app ⟨b⟩).toNatTrans
        inv := (a1.inv.as.app ⟨b⟩).toNatTrans
        hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) a1.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) a1.inv_hom_id }
    let σ' : (qFL'.app ⟨b⟩).toFunctor ⋙ (fL.app ⟨b⟩).toFunctor ≅
        (waL'.app ⟨b⟩).toFunctor ⋙ (qXL'.app ⟨b⟩).toFunctor :=
      { hom := (a2.hom.as.app ⟨b⟩).toNatTrans
        inv := (a2.inv.as.app ⟨b⟩).toNatTrans
        hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) a2.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) a2.inv_hom_id }
    let γ : (p₁.app ⟨b⟩).toFunctor ⋙ (qFL.app ⟨b⟩).toFunctor ≅
        (p₂.app ⟨b⟩).toFunctor ⋙ (qFL'.app ⟨b⟩).toFunctor :=
      { hom := (commF.hom.as.app ⟨b⟩).toNatTrans
        inv := (commF.inv.as.app ⟨b⟩).toNatTrans
        hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) commF.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) commF.inv_hom_id }
    let δ : (x₁.app ⟨b⟩).toFunctor ⋙ (qXL.app ⟨b⟩).toFunctor ≅
        (x₂.app ⟨b⟩).toFunctor ⋙ (qXL'.app ⟨b⟩).toFunctor :=
      { hom := (commX.hom.as.app ⟨b⟩).toNatTrans
        inv := (commX.inv.as.app ⟨b⟩).toNatTrans
        hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) commX.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) commX.inv_hom_id }
    let eN : (L.app ⟨b⟩).toFunctor ⋙ (x₁.app ⟨b⟩).toFunctor ≅
        (p₁.app ⟨b⟩).toFunctor ⋙ (waL.app ⟨b⟩).toFunctor :=
      { hom := (e₁.hom.as.app ⟨b⟩).toNatTrans
        inv := (e₁.inv.as.app ⟨b⟩).toNatTrans
        hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) e₁.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) e₁.inv_hom_id }
    let eN' : (L.app ⟨b⟩).toFunctor ⋙ (x₂.app ⟨b⟩).toFunctor ≅
        (p₂.app ⟨b⟩).toFunctor ⋙ (waL'.app ⟨b⟩).toFunctor :=
      { hom := (e₂.hom.as.app ⟨b⟩).toNatTrans
        inv := (e₂.inv.as.app ⟨b⟩).toNatTrans
        hom_inv_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) e₂.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans) e₂.inv_hom_id }
    have hγ : ∀ x, γ.hom.app x = x.iso.hom := fun _ => rfl
    have hδ : ∀ x, δ.hom.app x = x.iso.hom := fun _ => rfl
    have hc : ∀ z, (qXL.app ⟨b⟩).toFunctor.map (eN.hom.app z) ≫
          σ.inv.app ((p₁.app ⟨b⟩).toFunctor.obj z) ≫
          (fL.app ⟨b⟩).toFunctor.map (γ.hom.app z) ≫
          σ'.hom.app ((p₂.app ⟨b⟩).toFunctor.obj z) =
        δ.hom.app ((L.app ⟨b⟩).toFunctor.obj z) ≫
          (qXL'.app ⟨b⟩).toFunctor.map (eN'.hom.app z) := fun z => by
      have h := congrArg (fun m => (m.as.app ⟨b⟩).toNatTrans.app z) hcm
      simp [σ, σ', γ, δ, eN, eN', Cat.whiskerLeft_app, Cat.whiskerRight_app] at h ⊢
      exact h
  · refine isEquivalence_amalgamation (fL.app ⟨b⟩).toFunctor (qFL.app ⟨b⟩).toFunctor
      (qFL'.app ⟨b⟩).toFunctor (qXL.app ⟨b⟩).toFunctor (qXL'.app ⟨b⟩).toFunctor
      (waL.app ⟨b⟩).toFunctor (waL'.app ⟨b⟩).toFunctor σ σ' (ha' b)
      (p₁.app ⟨b⟩).toFunctor (p₂.app ⟨b⟩).toFunctor γ
      (isEquivalence_projections _ _ γ hγ)
      (x₁.app ⟨b⟩).toFunctor (x₂.app ⟨b⟩).toFunctor δ
      (isEquivalence_projections _ _ δ hδ)
      (L.app ⟨b⟩).toFunctor eN eN' hc _
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun m => (Category.comp_id _).trans (Category.id_comp _).symm))
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun m => (Category.comp_id _).trans (Category.id_comp _).symm)) (fun z => by
        change (waL.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ eN.inv.app z =
          eN.inv.app z ≫ (x₁.app ⟨b⟩).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
  · refine isEquivalence_amalgamation (fL.app ⟨b⟩).toFunctor (qFL'.app ⟨b⟩).toFunctor
      (qFL.app ⟨b⟩).toFunctor (qXL'.app ⟨b⟩).toFunctor (qXL.app ⟨b⟩).toFunctor
      (waL'.app ⟨b⟩).toFunctor (waL.app ⟨b⟩).toFunctor σ' σ (ha b)
      (p₂.app ⟨b⟩).toFunctor (p₁.app ⟨b⟩).toFunctor γ.symm
      (isEquivalence_projections_swap _ _ γ hγ)
      (x₂.app ⟨b⟩).toFunctor (x₁.app ⟨b⟩).toFunctor δ.symm
      (isEquivalence_projections_swap _ _ δ hδ)
      (L.app ⟨b⟩).toFunctor eN' eN (fun z => ?_) _
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun m => (Category.comp_id _).trans (Category.id_comp _).symm))
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun m => (Category.comp_id _).trans (Category.id_comp _).symm)) (fun z => by
        change (waL'.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ eN'.inv.app z =
          eN'.inv.app z ≫ (x₂.app ⟨b⟩).toFunctor.map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
    have h' := (Iso.eq_inv_comp (δ.app ((L.app ⟨b⟩).toFunctor.obj z))).2 (hc z).symm
    change (qXL'.app ⟨b⟩).toFunctor.map (eN'.hom.app z) =
      δ.inv.app ((L.app ⟨b⟩).toFunctor.obj z) ≫
        (qXL.app ⟨b⟩).toFunctor.map (eN.hom.app z) ≫
        σ.inv.app ((p₁.app ⟨b⟩).toFunctor.obj z) ≫
        (fL.app ⟨b⟩).toFunctor.map (γ.hom.app z) ≫
        σ'.hom.app ((p₂.app ⟨b⟩).toFunctor.obj z) at h'
    change (qXL'.app ⟨b⟩).toFunctor.map (eN'.hom.app z) ≫
        σ'.inv.app ((p₂.app ⟨b⟩).toFunctor.obj z) ≫
        (fL.app ⟨b⟩).toFunctor.map (γ.inv.app z) ≫
        σ.hom.app ((p₁.app ⟨b⟩).toFunctor.obj z) =
      δ.inv.app ((L.app ⟨b⟩).toFunctor.obj z) ≫
        (qXL.app ⟨b⟩).toFunctor.map (eN.hom.app z)
    rw [h']
    simp

/-- The two mixed maps amalgamate over the common comparison spaces: there is a map of fibre
products whose two projection squares are 2-Cartesian and whose two composite cells agree. -/
theorem exists_commonMixedMap {S : Scheme.{u}}
    {Q_F Q_X MF MF' MX MX' : StackOver S}
    (qF : StackOver.Hom MF Q_F) (qF' : StackOver.Hom MF' Q_F)
    (qX : StackOver.Hom MX Q_X) (qX' : StackOver.Hom MX' Q_X)
    (f : StackInGroupoids.Hom Q_F.X Q_X.X)
    (wa : StackOver.Hom MF MX) (wa' : StackOver.Hom MF' MX')
    (cell_a : (show MF.X.toSchPseudofunctor ⟶ Q_F.X.toSchPseudofunctor from qF.left) ≫
        (show Q_F.X.toSchPseudofunctor ⟶ Q_X.X.toSchPseudofunctor from f) ≅
      (show MF.X.toSchPseudofunctor ⟶ MX.X.toSchPseudofunctor from wa.left) ≫
        (show MX.X.toSchPseudofunctor ⟶ Q_X.X.toSchPseudofunctor from qX.left))
    (cell_a' : (show MF'.X.toSchPseudofunctor ⟶ Q_F.X.toSchPseudofunctor from qF'.left) ≫
        (show Q_F.X.toSchPseudofunctor ⟶ Q_X.X.toSchPseudofunctor from f) ≅
      (show MF'.X.toSchPseudofunctor ⟶ MX'.X.toSchPseudofunctor from wa'.left) ≫
        (show MX'.X.toSchPseudofunctor ⟶ Q_X.X.toSchPseudofunctor from qX'.left))
    (ha : ∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      f qX.left qF.left wa.left cell_a).app ⟨b⟩).toFunctor.IsEquivalence)
    (ha' : ∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      f qX'.left qF'.left wa'.left cell_a').app ⟨b⟩).toFunctor.IsEquivalence) :
    ∃ (w_c : StackOver.Hom (StackOver.twoFibreProduct qF qF') (StackOver.twoFibreProduct qX qX'))
      (sF : (show (StackOver.twoFibreProduct qF qF').X.toSchPseudofunctor ⟶
            MF.X.toSchPseudofunctor from (StackOver.twoFibreProductFst qF qF').left) ≫
          (show MF.X.toSchPseudofunctor ⟶ MX.X.toSchPseudofunctor from wa.left) ≅
        (show (StackOver.twoFibreProduct qF qF').X.toSchPseudofunctor ⟶
            (StackOver.twoFibreProduct qX qX').X.toSchPseudofunctor from w_c.left) ≫
          (show (StackOver.twoFibreProduct qX qX').X.toSchPseudofunctor ⟶
            MX.X.toSchPseudofunctor from (StackOver.twoFibreProductFst qX qX').left))
      (sF' : (show (StackOver.twoFibreProduct qF qF').X.toSchPseudofunctor ⟶
            MF'.X.toSchPseudofunctor from (StackOver.twoFibreProductSnd qF qF').left) ≫
          (show MF'.X.toSchPseudofunctor ⟶ MX'.X.toSchPseudofunctor from wa'.left) ≅
        (show (StackOver.twoFibreProduct qF qF').X.toSchPseudofunctor ⟶
            (StackOver.twoFibreProduct qX qX').X.toSchPseudofunctor from w_c.left) ≫
          (show (StackOver.twoFibreProduct qX qX').X.toSchPseudofunctor ⟶
            MX'.X.toSchPseudofunctor from (StackOver.twoFibreProductSnd qX qX').left))
      (cF : (show (StackOver.twoFibreProduct qF qF').X.toSchPseudofunctor ⟶
            Q_F.X.toSchPseudofunctor from
            (StackOver.twoFibreProductSnd qF qF').left.vcomp qF'.left) ≅
        (show (StackOver.twoFibreProduct qF qF').X.toSchPseudofunctor ⟶
            Q_F.X.toSchPseudofunctor from
            (StackOver.twoFibreProductFst qF qF').left.vcomp qF.left))
      (cX : (show (StackOver.twoFibreProduct qX qX').X.toSchPseudofunctor ⟶
            Q_X.X.toSchPseudofunctor from
            (StackOver.twoFibreProductSnd qX qX').left.vcomp qX'.left) ≅
        (show (StackOver.twoFibreProduct qX qX').X.toSchPseudofunctor ⟶
            Q_X.X.toSchPseudofunctor from
            (StackOver.twoFibreProductFst qX qX').left.vcomp qX.left)),
      (∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        wa.left (StackOver.twoFibreProductFst qX qX').left
        (StackOver.twoFibreProductFst qF qF').left w_c.left sF).app
          ⟨b⟩).toFunctor.IsEquivalence) ∧
      (∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
        wa'.left (StackOver.twoFibreProductSnd qX qX').left
        (StackOver.twoFibreProductSnd qF qF').left w_c.left sF').app
          ⟨b⟩).toFunctor.IsEquivalence) ∧
      (α_ _ _ _).hom ≫
          ((show (StackOver.twoFibreProduct qF qF').X.toSchPseudofunctor ⟶
              MF.X.toSchPseudofunctor from (StackOver.twoFibreProductFst qF qF').left) ◁
            cell_a.hom) ≫
          (α_ _ _ _).inv ≫
          (sF.hom ▷ (show MX.X.toSchPseudofunctor ⟶ Q_X.X.toSchPseudofunctor from qX.left)) ≫
          (α_ _ _ _).hom =
        (cF.inv ▷ (show Q_F.X.toSchPseudofunctor ⟶ Q_X.X.toSchPseudofunctor from f)) ≫
          (α_ _ _ _).hom ≫
          ((show (StackOver.twoFibreProduct qF qF').X.toSchPseudofunctor ⟶
              MF'.X.toSchPseudofunctor from (StackOver.twoFibreProductSnd qF qF').left) ◁
            cell_a'.hom) ≫
          (α_ _ _ _).inv ≫
          (sF'.hom ▷ (show MX'.X.toSchPseudofunctor ⟶ Q_X.X.toSchPseudofunctor from qX'.left)) ≫
          (α_ _ _ _).hom ≫
          ((show (StackOver.twoFibreProduct qF qF').X.toSchPseudofunctor ⟶
              (StackOver.twoFibreProduct qX qX').X.toSchPseudofunctor from w_c.left) ◁
            cX.hom) := by
  let waL : StackInGroupoids.Hom MF.X MX.X := wa.left
  let waL' : StackInGroupoids.Hom MF'.X MX'.X := wa'.left
  let qXL : StackInGroupoids.Hom MX.X Q_X.X := qX.left
  let qXL' : StackInGroupoids.Hom MX'.X Q_X.X := qX'.left
  let qFL : StackInGroupoids.Hom MF.X Q_F.X := qF.left
  let qFL' : StackInGroupoids.Hom MF'.X Q_F.X := qF'.left
  let p₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qFL qFL'
  let p₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qFL qFL'
  let a1 : Iso (C := (MF.X.toSchPseudofunctor ⟶ Q_X.X.toSchPseudofunctor))
      (qFL ≫ f) (waL ≫ qXL) := cell_a
  let a2 : Iso (C := (MF'.X.toSchPseudofunctor ⟶ Q_X.X.toSchPseudofunctor))
      (qFL' ≫ f) (waL' ≫ qXL') := cell_a'
  let θ := α_ p₁ waL qXL ≪≫ Bicategory.whiskerLeftIso p₁ a1.symm ≪≫ (α_ p₁ qFL f).symm ≪≫
    Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qFL qFL') f ≪≫ α_ p₂ qFL' f ≪≫
    Bicategory.whiskerLeftIso p₂ a2 ≪≫ (α_ p₂ waL' qXL').symm
  let f1 : StackOver.Hom (StackOver.twoFibreProduct qF qF') MX :=
    StackOver.Hom.mk' (p₁ ≫ waL) (fun T x =>
      (wa.str_app T ((p₁.app ⟨Opposite.op T⟩).toFunctor.obj x)).trans
        ((StackOver.twoFibreProductFst qF qF').str_app T x))
  let f2 : StackOver.Hom (StackOver.twoFibreProduct qF qF') MX' :=
    StackOver.Hom.mk' (p₂ ≫ waL') (fun T x =>
      (wa'.str_app T ((p₂.app ⟨Opposite.op T⟩).toFunctor.obj x)).trans
        ((StackOver.twoFibreProductSnd qF qF').str_app T x))
  let E := StackOver.twoFibreProductLiftWithCells qX qX' f1 f2 θ
  let L : TauCeti.Stack.twoFiberProduct.{u + 1, u} qFL qFL' ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} qXL qXL' := E.1.left
  let e₁ : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL qXL' ≅ p₁ ≫ waL := E.2.1
  let e₂ : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qXL qXL' ≅ p₂ ≫ waL' := E.2.2
  have hcm : e₁.hom ▷ qXL ≫ θ.hom =
      (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} qXL qXL') qXL).hom ≫
        L ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qXL qXL').hom ≫
        (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} qXL qXL') qXL').inv ≫
        e₂.hom ▷ qXL' :=
    StackOver.twoFibreProductLiftWithCells_comm qX qX' f1 f2 θ
  have h := amalgamate_stack_squares (F := Q_F.X) (X := Q_X.X) (MF := MF.X) (MF' := MF'.X)
    (MX := MX.X) (MX' := MX'.X) f qFL qFL' qXL qXL' waL waL' a1 a2 ha ha' L e₁ e₂ hcm
  exact ⟨E.1, e₁.symm, e₂.symm, (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qFL qFL').symm,
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} qXL qXL').symm, h.1, h.2.1, h.2.2⟩

end HodgeAtoms.Stack
