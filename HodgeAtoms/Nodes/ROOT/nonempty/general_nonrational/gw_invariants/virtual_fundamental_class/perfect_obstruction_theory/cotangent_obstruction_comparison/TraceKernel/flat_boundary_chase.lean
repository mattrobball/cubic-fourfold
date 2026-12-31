module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tensor_boundary

public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

private theorem coevaluation_chase {D : Type*} [Category* D] [MonoidalCategory D]
    {I A B V N X Y Z K : D} {e : I ⟶ A ⊗ B} {m : B ⟶ N} {v : A ⟶ V} {d : N ⟶ X}
    {c₀ : V ⊗ N ⟶ Y} {c₁ : V ⊗ X ⟶ Z} {b : Y ⟶ Z} {w : I ⟶ K} {t : K ⟶ Y}
    (h : e ≫ A ◁ m ≫ v ▷ N ≫ c₀ = w ≫ t) (hb : V ◁ d ≫ c₁ = c₀ ≫ b) :
    e ≫ (v ⊗ₘ (m ≫ d)) ≫ c₁ = w ≫ t ≫ b := by
  rw [← Category.assoc w, ← h, tensorHom_def', MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, whisker_exchange_assoc, hb]
  simp only [Category.assoc]

/-- For a flat module `V`, suppose a map into a tensor product, followed by
comparisons of its two factors with `N` and `V` in degree zero, is a given map
`w ≫ t`. Following the second factor by the boundary of a short exact sequence
ending in `N` then gives `w ≫ t` followed by the boundary of the sequence
tensored with `V`. -/
theorem flatSingle_boundary_chase.{u, w} {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (V : SheafOfModules.{u} (ringCatSheaf R)) (hV : _root_.Flat R V) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
    letI : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
    let S := DerivedCategory.singleFunctor A 0
    let c := fun j : ℤ => (flatSingleTensorComparison R V hV j).choose_spec.choose
    let sh := ((DerivedCategory.singleFunctors A).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom
    ∀ {L M N : A} (l : L ⟶ M) (q : M ⟶ N) (h₀ : l ≫ q = 0)
      (hE : (ShortComplex.mk l q h₀).ShortExact) (h₁ : V ◁ l ≫ V ◁ q = 0)
      (hN : (ShortComplex.mk (V ◁ l) (V ◁ q) h₁).ShortExact)
      {I P Q K : DerivedCategory A} (e : I ⟶ P ⊗ Q) (m : Q ⟶ S.obj N) (v : P ⟶ S.obj V)
      (w : I ⟶ K) (t : K ⟶ S.obj (V ⊗ N)),
      e ≫ P ◁ m ≫ v ▷ S.obj N ≫ (c 0).hom.app N = w ≫ t →
      e ≫ (v ⊗ₘ (m ≫ hE.singleδ ≫ sh.app L)) ≫ (c (-1)).hom.app L =
        w ≫ (t ≫ hN.singleδ) ≫ sh.app (V ⊗ L) := by
  intro A S c sh L M N l q h₀ hE h₁ hN I P Q K e m v w t h
  let : MonoidalCategory (DerivedCategory A) := derived_monoidal_structure R
  have hb := flatSingleTensorComparison_boundary R V hV hE hN
  rw [Category.assoc]
  exact coevaluation_chase h hb

end HodgeAtoms.Stack
