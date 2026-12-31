module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.SheafOfTypes

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Given a sheaf of types on the fppf site of schemes, a covering family of morphisms
`U i ⟶ S`, and a morphism `t : T ⟶ S`, a family of elements on the pullback cover that
is compatible with all refinements over `T` glues uniquely to a section over `T`. -/
theorem expansion_glue_test
    {S T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ S}
    (hf : Sieve.ofArrows U f ∈ Scheme.fppfTopology S)
    {W : Scheme.{u}ᵒᵖ ⥤ Type u}
    (hw : Presieve.IsSheaf Scheme.fppfTopology W)
    (t : T ⟶ S)
    (x : ∀ (V : Scheme.{u}) (g : V ⟶ T) (i : ι) (k : V ⟶ U i),
      g ≫ t = k ≫ f i → W.obj (op V))
    (hx : ∀ (V : Scheme.{u}) (g : V ⟶ T) (i : ι) (k : V ⟶ U i)
      (h : g ≫ t = k ≫ f i)
      (V' : Scheme.{u}) (g' : V' ⟶ T) (i' : ι) (k' : V' ⟶ U i')
      (h' : g' ≫ t = k' ≫ f i') (a : V' ⟶ V),
      a ≫ g = g' → W.map a.op (x V g i k h) = x V' g' i' k' h') :
    ∃! y : W.obj (op T), ∀ (V : Scheme.{u}) (g : V ⟶ T) (i : ι) (k : V ⟶ U i)
      (h : g ≫ t = k ≫ f i), W.map g.op y = x V g i k h := by
  classical
  let R : Sieve S := Sieve.ofArrows U f
  have hR : R.pullback t ∈ Scheme.fppfTopology T :=
    GrothendieckTopology.pullback_stable Scheme.fppfTopology t hf
  have hsheaf : Presieve.IsSheafFor W (R.pullback t : Presieve T) :=
    hw (R.pullback t) hR
  let pick : ∀ (V : Scheme.{u}) (g : V ⟶ T), (R.pullback t).arrows g →
      Σ i : ι, { k : V ⟶ U i // g ≫ t = k ≫ f i } := fun V g hg =>
    let hg' : (Sieve.ofArrows U f).arrows (g ≫ t) := by
      simpa [R, Sieve.pullback_apply] using hg
    let ex : ∃ i : ι, ∃ k : V ⟶ U i, g ≫ t = k ≫ f i :=
      Sieve.ofArrows.exists hg'
    ⟨ex.choose, ex.choose_spec.choose, ex.choose_spec.choose_spec⟩
  let fam : Presieve.FamilyOfElements W (R.pullback t : Presieve T) :=
    fun V g hg => x V g (pick V g hg).1 (pick V g hg).2.1 (pick V g hg).2.2
  have hfam : fam.Compatible := (Presieve.compatible_iff_sieveCompatible fam).2 (by
    intro Y Z f g hf
    let hg2 : (R.pullback t).arrows (g ≫ f) := (R.pullback t).downward_closed hf g
    have hstep := hx Y f (pick Y f hf).1 (pick Y f hf).2.1 (pick Y f hf).2.2
      Z (g ≫ f) (pick Z (g ≫ f) hg2).1 (pick Z (g ≫ f) hg2).2.1
      (pick Z (g ≫ f) hg2).2.2 g rfl
    simpa [fam] using hstep.symm)
  obtain ⟨y, hy, hyuniq⟩ := hsheaf fam hfam
  refine ⟨y, ?_, ?_⟩
  · intro V g i k h
    have hg : (R.pullback t).arrows g := by
      rw [Sieve.pullback_apply]
      exact (Sieve.mem_ofArrows_iff U f (g ≫ t)).2 ⟨i, k, h⟩
    have hstep := hx V g (pick V g hg).1 (pick V g hg).2.1 (pick V g hg).2.2
      V g i k h (𝟙 V) (Category.id_comp g)
    have heq : x V g (pick V g hg).1 (pick V g hg).2.1 (pick V g hg).2.2 =
        x V g i k h := by
      simpa using hstep
    rw [hy g hg]
    simpa [fam] using heq
  · intro y' hy'
    apply hyuniq y'
    intro V g hg
    have hstep := hy' V g (pick V g hg).1 (pick V g hg).2.1 (pick V g hg).2.2
    simpa [fam] using hstep

end HodgeAtoms.Stack
