module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import TauCeti.CategoryTheory.FiberedCategory.HomLift

public section

open CategoryTheory Limits Opposite Bicategory Functor Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack
universe v w

set_option backward.isDefEq.respectTransparency false

/-- Adjoin a parameter in U to a system of spans in a total category.
The common vertex is pulled back to the product with U. -/
theorem total_spans_with_parameter {B : Type*} [Category* B] [HasBinaryProducts B]
    {F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v,w}} {C : Type*} [Category* C]
    (R : C ⥤ F.CoGrothendieck) [R.Faithful] (U : B)
    (s : ∀ x, (R.obj x).base ⟶ U)
    (nat : ∀ {x y} (f : x ⟶ y), (R.map f).base ≫ s y = s x)
    (full : ∀ {x y} (f : R.obj x ⟶ R.obj y), f.base ≫ s y = s x →
      ∃ g : x ⟶ y, R.map g = f)
    (ess : ∀ (a : F.CoGrothendieck) (u : a.base ⟶ U),
      ∃ (x : C) (i : R.obj x ≅ a), i.hom.base ≫ u = s x)
    (A : F.CoGrothendieck) (D : F.CoGrothendieck → F.CoGrothendieck)
    (p : ∀ x, D x ⟶ x) (r : ∀ x, D x ⟶ A)
    (lift : ∀ {x y} (f : x ⟶ y), ∃ m : D x ⟶ D y, m ≫ p y = p x ≫ f ∧ m ≫ r y = r x) :
    ∃ (a : C) (d : C → C) (q : ∀ x, d x ⟶ x) (t : ∀ x, d x ⟶ a),
      (∀ x, ∃ i : R.obj (d x) ≅ D (R.obj x), R.map (q x) = i.hom ≫ p (R.obj x)) ∧
      ∀ {x y} (f : x ⟶ y), ∃ m : d x ⟶ d y, m ≫ q y = q x ≫ f ∧ m ≫ t y = t x := by
  let L := forget F
  let b : A.base ⨯ U ⟶ A.base := prod.fst
  let A' := domainCartesianLift (F := F) A.fiber b
  let k : A' ⟶ A := cartesianLift A.fiber b
  let u : A'.base ⟶ U := prod.snd
  have hk : L.IsStronglyCartesian b k := isStronglyCartesian_homCartesianLift A.fiber b
  obtain ⟨a, j, hj⟩ := ess A' u
  let v (x : C) := (p (R.obj x)).base ≫ s x
  choose d i hi using fun x => ess (D (R.obj x)) (v x)
  have fac (x : C) : ∃! l : D (R.obj x) ⟶ A',
      l.base = prod.lift (r (R.obj x)).base (v x) ∧ l ≫ k = r (R.obj x) := by
    let g := prod.lift (r (R.obj x)).base (v x)
    have h : L.IsHomLift (r (R.obj x)).base (r (R.obj x)) := IsHomLift.map L _
    have e := Functor.IsStronglyCartesian.universal_property L b k g
      (r (R.obj x)).base (prod.lift_fst _ _).symm (r (R.obj x))
    obtain ⟨l, ⟨hl, hlk⟩, huniq⟩ := e
    exact ⟨l, ⟨Functor.isHomLift_iff_map_eq.mp hl, hlk⟩, fun z hz =>
      huniq z ⟨Functor.isHomLift_iff_map_eq.mpr hz.1, hz.2⟩⟩
  choose l hl using fun x => (fac x).exists
  have hq (x : C) : ∃ q : d x ⟶ x, R.map q = (i x).hom ≫ p (R.obj x) := by
    apply full
    exact (Category.assoc _ _ _).trans (hi x)
  have ht (x : C) : ∃ t : d x ⟶ a, R.map t = (i x).hom ≫ l x ≫ j.inv := by
    apply full
    have hj' : j.inv.base ≫ s a = u := by
      rw [← hj]
      change L.map j.inv ≫ L.map j.hom ≫ u = _
      rw [← Category.assoc, ← L.map_comp, j.inv_hom_id, L.map_id, Category.id_comp]
    change ((i x).hom.base ≫ (l x).base ≫ j.inv.base) ≫ s a = _
    rw [Category.assoc, Category.assoc, hj', (hl x).1]
    exact (congrArg ((i x).hom.base ≫ ·) (prod.lift_snd _ _)).trans (hi x)
  choose q eq using hq
  choose t et using ht
  refine ⟨a, d, q, t, fun x => ⟨i x, eq x⟩, ?_⟩
  intro x y f
  obtain ⟨m, hp, hr⟩ := lift (R.map f)
  have hv : m.base ≫ v y = v x := by
    dsimp only [v]
    rw [← Category.assoc]
    change (m ≫ p (R.obj y)).base ≫ s y = _
    rw [hp]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (nat f))
  have hm : m ≫ l y = l x := by
    refine (fac x).unique ⟨?_, by rw [Category.assoc, (hl y).2, hr]⟩ (hl x)
    change m.base ≫ (l y).base = _
    rw [(hl y).1]
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
      exact congrArg (fun z => L.map z) hr
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, hv]
  have over : ((i x).hom ≫ m ≫ (i y).inv).base ≫ s (d y) = s (d x) := by
    change (L.map (i x).hom ≫ L.map m ≫ L.map (i y).inv) ≫ s (d y) = _
    rw [← hi y]
    change (_ ≫ _ ≫ L.map (i y).inv) ≫ L.map (i y).hom ≫ v y = _
    rw [Category.assoc, Category.assoc, ← Category.assoc (L.map (i y).inv),
      ← L.map_comp, Iso.inv_hom_id, L.map_id, Category.id_comp]
    exact (congrArg ((i x).hom.base ≫ ·) hv).trans (hi x)
  obtain ⟨n, hn⟩ := full _ over
  refine ⟨n, R.map_injective ?_, R.map_injective ?_⟩
  · rw [R.map_comp, R.map_comp, hn, eq, eq, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, hp, Category.assoc]
  · rw [R.map_comp, hn, et, et, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc m, hm]

end HodgeAtoms.Stack
