module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.Adjunction
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comparison

public section
open CategoryTheory Limits
namespace HodgeAtoms

/-- If the transposes of a family of scalar actions give a coproduct in each
degree, their coefficients pass through a compatible comparison of pullbacks. -/
theorem cochainProjector_comparison
    {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms E]
    {I : Type*} [DecidableEq I] (χ : I)
    {L : C ⥤ D} {U : D ⥤ C} [L.PreservesZeroMorphisms] [U.PreservesZeroMorphisms]
    (a : L ⊣ U) (F : CochainComplex C ℤ ⥤ E) (G : CochainComplex D ℤ ⥤ B)
    [F.PreservesZeroMorphisms] [PreservesColimitsOfShape (Discrete I) F]
    {P : E ⥤ B} {R : B ⥤ E} (adj : P ⊣ R)
    (c : F ⋙ P ⟶ L.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ G)
    (X : CochainComplex C ℤ) {Y : E} (v : F.obj X ≅ Y)
    (α : ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶
      (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj X))
    (s : I → ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶
      (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj X))
    (hj : ∀ n : ℤ, IsColimit (Cofan.mk (U.obj (L.obj (X.X n)))
      (fun i : I => a.homEquiv (X.X n) (L.obj (X.X n)) ((s i).f n))))
    (p : ∀ n, U.obj (L.obj (X.X n)) ⟶ X.X n)
    (hp : ∀ i n, a.homEquiv (X.X n) (L.obj (X.X n)) ((s i).f n) ≫ p n =
      if i = χ then 𝟙 _ else 0)
    (e : X ⟶ X)
    (he : ∀ n, e.f n = a.homEquiv (X.X n) (L.obj (X.X n)) (α.f n) ≫ p n)
    (b : G.obj ((L.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ⟶ P.obj Y)
    (β : P.obj Y ⟶ P.obj Y) (z : I → (P.obj Y ⟶ P.obj Y))
    (hβ : P.map v.hom ≫ β = c.app X ≫ G.map α ≫ b)
    (hz : ∀ i, P.map v.hom ≫ z i = c.app X ≫ G.map (s i) ≫ b)
    (q : R.obj (P.obj Y) ⟶ Y)
    (hq : ∀ i, adj.homEquiv Y (P.obj Y) (z i) ≫ q = if i = χ then 𝟙 _ else 0) :
    F.map e ≫ v.hom = v.hom ≫ adj.homEquiv Y (P.obj Y) β ≫ q := by
  let M := (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj X
  let T := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj M
  let A := a.mapHomologicalComplex (ComplexShape.up ℤ)
  let j (i : I) : X ⟶ T := A.homEquiv X M (s i)
  have hjf (i : I) (n : ℤ) : (j i).f n =
      a.homEquiv (X.X n) (L.obj (X.X n)) ((s i).f n) :=
    a.mapHomologicalComplex_homEquiv_f _ X M (s i) n
  let ht : IsColimit (Cofan.mk T j) := by
    refine HomologicalComplex.isColimitOfEval _ _ fun n => ?_
    refine (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval C _ n) _ j).symm ?_
    change IsColimit (Cofan.mk (T.X n) (fun i => (j i).f n))
    simp only [hjf]
    exact hj n
  let l (i : I) : X ⟶ X := if i = χ then 𝟙 X else 0
  let π : T ⟶ X := Cofan.IsColimit.desc ht l
  have hπ (i : I) : j i ≫ π = l i := Cofan.IsColimit.fac ht l i
  have hπf (n : ℤ) : π.f n = p n := by
    refine Cofan.IsColimit.hom_ext (hj n) _ _ fun i => ?_
    change a.homEquiv (X.X n) (L.obj (X.X n)) ((s i).f n) ≫ π.f n = a.homEquiv (X.X n) (L.obj (X.X n)) ((s i).f n) ≫ p n
    rw [hp, ← hjf, ← HomologicalComplex.comp_f, hπ]
    by_cases h : i = χ <;> simp [l, h]
  have he' : e = A.homEquiv X M α ≫ π := by
    refine HomologicalComplex.hom_ext _ _ fun n => ?_
    rw [HomologicalComplex.comp_f, hπf, he]
    exact congrArg (fun f => f ≫ p n) (a.mapHomologicalComplex_homEquiv_f _ X M α n).symm
  have ht' (f : M ⟶ M) :
      (L.mapHomologicalComplex (ComplexShape.up ℤ)).map (A.homEquiv X M f) ≫
        A.counit.app M = f :=
    (A.homEquiv_counit X M (A.homEquiv X M f)).symm.trans (Equiv.symm_apply_apply _ f)
  rw [he']
  refine coactionProjector_comparison F G _ adj c v j
    (isColimitCofanMkObjOfIsColimit F _ _ ht) _ (A.counit.app M) b β z ?_ ?_ π q ?_
  · rw [ht' α]
    exact hβ
  · intro i
    rw [show j i = A.homEquiv X M (s i) from rfl, ht' (s i)]
    exact hz i
  · intro i
    rw [hπ, hq]
    by_cases h : i = χ <;> simp [l, h]

end HodgeAtoms
