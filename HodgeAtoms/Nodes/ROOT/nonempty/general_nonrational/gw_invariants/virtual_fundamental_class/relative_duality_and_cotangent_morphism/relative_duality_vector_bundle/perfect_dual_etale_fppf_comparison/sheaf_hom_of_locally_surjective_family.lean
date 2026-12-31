module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Sheaf

@[expose] public section

open CategoryTheory Opposite

namespace HodgeAtoms

universe w v t s

/-- A family of maps of sheaves of types into `T` that is jointly locally surjective lets any
family into a sheaf `E`, constant on fibres of the family, descend uniquely to `T ⟶ E`. -/
@[blueprint "sheaf_hom_of_locally_surjective_family"]
theorem existsUnique_sheafHom_of_locallySurjective_family
    {C : Type s} [Category.{v} C] {J : GrothendieckTopology C} {ι : Type t}
    {A : ι → Sheaf J (Type w)} {T E : Sheaf J (Type w)}
    (p : ∀ i, A i ⟶ T) (e : ∀ i, A i ⟶ E)
    (hsurj : ∀ (W : C) (τ : T.obj.obj (op W)), ∃ S ∈ J W, ∀ ⦃W' : C⦄ (b : W' ⟶ W), S b →
      ∃ (i : ι) (x : (A i).obj.obj (op W')), (p i).hom.app (op W') x = T.obj.map b.op τ)
    (hfib : ∀ (W : C) (i j : ι) (x : (A i).obj.obj (op W)) (y : (A j).obj.obj (op W)),
      (p i).hom.app (op W) x = (p j).hom.app (op W) y →
        (e i).hom.app (op W) x = (e j).hom.app (op W) y) :
    ∃! h : T ⟶ E, ∀ i, p i ≫ h = e i := by
  have hE : Presieve.IsSheaf J E.obj := (isSheaf_iff_isSheaf_of_type J E.obj).1 E.property
  have hpn : ∀ {W W' : C} (b : W' ⟶ W) (i : ι) (x : (A i).obj.obj (op W)),
      (p i).hom.app (op W') ((A i).obj.map b.op x) = T.obj.map b.op ((p i).hom.app (op W) x) :=
    fun b i x => ConcreteCategory.congr_hom ((p i).hom.naturality b.op) x
  have hen : ∀ {W W' : C} (b : W' ⟶ W) (i : ι) (x : (A i).obj.obj (op W)),
      (e i).hom.app (op W') ((A i).obj.map b.op x) = E.obj.map b.op ((e i).hom.app (op W) x) :=
    fun b i x => ConcreteCategory.congr_hom ((e i).hom.naturality b.op) x
  have hTc : ∀ {a b c : C} (g : a ⟶ b) (k : b ⟶ c) (τ : T.obj.obj (op c)),
      T.obj.map g.op (T.obj.map k.op τ) = T.obj.map (g ≫ k).op τ :=
    fun g k τ => (ConcreteCategory.congr_hom (T.obj.map_comp k.op g.op) τ).symm
  have hEc : ∀ {a b c : C} (g : a ⟶ b) (k : b ⟶ c) (τ : E.obj.obj (op c)),
      E.obj.map g.op (E.obj.map k.op τ) = E.obj.map (g ≫ k).op τ :=
    fun g k τ => (ConcreteCategory.congr_hom (E.obj.map_comp k.op g.op) τ).symm
  let Sτ : ∀ (W : C) (_ : T.obj.obj (op W)), Sieve W := fun W τ =>
    { arrows := fun W' b => ∃ (i : ι) (x : (A i).obj.obj (op W')),
        (p i).hom.app (op W') x = T.obj.map b.op τ
      downward_closed := by
        rintro Y Y' f ⟨i, x, hx⟩ g
        exact ⟨i, (A i).obj.map g.op x, (hpn g i x).trans ((congrArg _ hx).trans (hTc g f τ))⟩ }
  have hcov : ∀ (W : C) (τ : T.obj.obj (op W)), Sτ W τ ∈ J W := by
    intro W τ
    obtain ⟨S, hS, h⟩ := hsurj W τ
    exact J.superset_covering (fun W' b hb => h b hb) hS
  let fam : ∀ (W : C) (τ : T.obj.obj (op W)), Presieve.FamilyOfElements E.obj (Sτ W τ).arrows :=
    fun W τ W' b hb => (e hb.choose).hom.app (op W') hb.choose_spec.choose
  have fam_spec : ∀ (W : C) (τ : T.obj.obj (op W)) (W' : C) (b : W' ⟶ W) (hb : Sτ W τ b)
      (i : ι) (x : (A i).obj.obj (op W')), (p i).hom.app (op W') x = T.obj.map b.op τ →
      fam W τ b hb = (e i).hom.app (op W') x :=
    fun W τ W' b hb i x hx => hfib W' _ i _ x (hb.choose_spec.choose_spec.trans hx.symm)
  have compat : ∀ (W : C) (τ : T.obj.obj (op W)), (fam W τ).Compatible := by
    intro W τ Y₁ Y₂ Y g₁ g₂ f₁ f₂ h₁ h₂ comm
    change E.obj.map g₁.op ((e h₁.choose).hom.app _ h₁.choose_spec.choose) =
      E.obj.map g₂.op ((e h₂.choose).hom.app _ h₂.choose_spec.choose)
    rw [← hen, ← hen]
    apply hfib
    rw [hpn, hpn, h₁.choose_spec.choose_spec, h₂.choose_spec.choose_spec, hTc, hTc, comm]
  let val : ∀ (W : C), T.obj.obj (op W) → E.obj.obj (op W) :=
    fun W τ => (hE (Sτ W τ) (hcov W τ)).amalgamate (fam W τ) (compat W τ)
  have val_spec : ∀ (W : C) (τ : T.obj.obj (op W)) (W' : C) (b : W' ⟶ W) (i : ι)
      (x : (A i).obj.obj (op W')), (p i).hom.app (op W') x = T.obj.map b.op τ →
      E.obj.map b.op (val W τ) = (e i).hom.app (op W') x := by
    intro W τ W' b i x hx
    have hb : Sτ W τ b := ⟨i, x, hx⟩
    exact ((hE (Sτ W τ) (hcov W τ)).valid_glue (compat W τ) b hb).trans
      (fam_spec W τ W' b hb i x hx)
  have val_nat : ∀ {W W' : C} (k : W' ⟶ W) (τ : T.obj.obj (op W)),
      val W' (T.obj.map k.op τ) = E.obj.map k.op (val W τ) := by
    intro W W' k τ
    apply (hE _ (hcov W' (T.obj.map k.op τ))).isSeparatedFor.ext
    rintro Y b ⟨i, x, hx⟩
    rw [val_spec W' _ Y b i x hx, hEc]
    exact (val_spec W τ Y (b ≫ k) i x (hx.trans (hTc b k τ))).symm
  let h : T ⟶ E := ObjectProperty.homMk
    { app := fun W => TypeCat.ofHom (val W.unop)
      naturality := fun W W' k => by
        ext τ
        exact val_nat k.unop τ }
  have hfac : ∀ i, p i ≫ h = e i := by
    intro i
    apply ObjectProperty.hom_ext
    ext W x
    have := val_spec W.unop ((p i).hom.app W x) W.unop (𝟙 _) i x
      (ConcreteCategory.congr_hom (T.obj.map_id W).symm _)
    exact (ConcreteCategory.congr_hom (E.obj.map_id W).symm _).trans this
  refine ⟨h, hfac, fun h' hh' => ?_⟩
  apply ObjectProperty.hom_ext
  ext W τ
  apply (hE _ (hcov W.unop τ)).isSeparatedFor.ext
  rintro Y b ⟨i, x, hx⟩
  have h1 : E.obj.map b.op (h'.hom.app W τ) = (e i).hom.app (op Y) x := by
    have hn := ConcreteCategory.congr_hom (h'.hom.naturality b.op) τ
    refine hn.symm.trans ?_
    refine (congrArg (h'.hom.app (op Y)) hx.symm).trans ?_
    have hc : (p i ≫ h').hom.app (op Y) = (e i).hom.app (op Y) := by rw [hh' i]
    exact ConcreteCategory.congr_hom hc x
  exact h1.trans (val_spec W.unop τ Y b i x hx).symm

end HodgeAtoms
