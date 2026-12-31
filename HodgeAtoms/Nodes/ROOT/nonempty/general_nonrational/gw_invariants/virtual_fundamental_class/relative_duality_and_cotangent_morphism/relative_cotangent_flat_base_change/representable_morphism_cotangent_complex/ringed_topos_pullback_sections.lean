module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}


/-- For a geometric morphism from the topos of K-sheaves on D to the topos of
J-sheaves on C, evaluate a section of its direct image on a section of the inverse
image of a representable, using the geometric adjunction. -/
def evaluateDirectImageSection (g : GeometricMorphism J K) {F : Sheaf K (Type w)}
    {V : C} {U : D} (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (x : (g.R.obj F).obj.obj (op V)) : F.obj.obj (op U) :=
  ((g.adj.homEquiv _ _).symm
    (((sheafificationAdjunction J (Type w)).homEquiv _ _).symm
      (yonedaEquiv.symm x))).hom.app (op U) p

/-- For a geometric morphism from the topos of `K`-sheaves on `D` to the topos of
`J`-sheaves on `C`, let `t : A ⟶ g_* A'` be the transpose of `a : g⁻¹ A ⟶ A'`.
Evaluation of `t` at a section `p` of the inverse image of the sheafified
representable at `V` gives a ring homomorphism from `A(V)` to `A'(U)`. -/
@[blueprint "ringed_topos_pullback_sections"]
theorem cotangentPulledBackRingSections_exists (g : GeometricMorphism J K)
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    (a : (Sheaf.ringedInverseImage g).obj A ⟶ A') {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    let t : A ⟶ (Sheaf.ringedDirectImage g).obj A' :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv _ _ a
    ∃ (r : A.obj.obj (op V) →+* A'.obj.obj (op U)),
      ∀ x, r x = evaluateDirectImageSection
        (F := (sheafCompose K (forget CommRingCat)).obj A') g p (t.hom.app (op V) x) := by
  intro t
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts g.R := inferInstance
  let : g.R.Braided := Functor.Braided.ofChosenFiniteProducts g.R
  let Fs := (sheafCompose K (forget CommRingCat)).obj A'
  let Y := (presheafToSheaf J (Type w)).obj (yoneda.obj V)
  let lv : ∀ {X : Sheaf J (Type w)}, X.obj.obj (op V) → (Y ⟶ X) := fun z =>
    ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm (yonedaEquiv.symm z)
  have N : ∀ {X X' : Sheaf J (Type w)} (φ : X ⟶ X') (z : X.obj.obj (op V)),
      lv (φ.hom.app (op V) z) = lv z ≫ φ := by
    intro X X' φ z
    simp only [lv]
    rw [← yonedaEquiv_symm_naturality_right]
    exact (sheafificationAdjunction J _).homEquiv_naturality_right_symm _ _
  have NP : ∀ {X X' : Sheaf J (Type w)} (a : X.obj.obj (op V)) (b : X'.obj.obj (op V)),
      lv (X := X ⊗ X') ((a, b) : X.obj.obj (op V) × X'.obj.obj (op V)) = lift (lv a) (lv b) := by
    intro X X' a b
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]; exact (N (fst X X') _).symm
    · rw [lift_snd]; exact (N (snd X X') _).symm
  let ev : ∀ {X' : Sheaf K (Type w)}, (Y ⟶ g.R.obj X') → (g.L.obj Y ⟶ X') := fun f =>
    (g.adj.homEquiv _ _).symm f
  have E2 : ∀ (f1 f2 : Y ⟶ g.R.obj Fs) (m : Fs ⊗ Fs ⟶ Fs),
      ev (lift f1 f2 ≫ Functor.LaxMonoidal.μ g.R Fs Fs ≫ g.R.map m) =
        lift (ev f1) (ev f2) ≫ m := by
    intro f1 f2 m
    simp only [ev]
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Category.assoc]
      erw [← g.adj.counit_naturality (fst Fs Fs)]
      rw [← Category.assoc, ← Functor.map_comp, Category.assoc]
      erw [Functor.Monoidal.μ_fst]
      rw [lift_fst]
    · rw [lift_snd, Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Category.assoc]
      erw [← g.adj.counit_naturality (snd Fs Fs)]
      rw [← Category.assoc, ← Functor.map_comp, Category.assoc]
      erw [Functor.Monoidal.μ_snd]
      rw [lift_snd]
  have K2 : ∀ (m : Fs ⊗ Fs ⟶ Fs) (a b : (g.R.obj Fs).obj.obj (op V)),
      evaluateDirectImageSection (F := Fs) g p
        ((Functor.LaxMonoidal.μ g.R Fs Fs ≫ g.R.map m).hom.app (op V) (a, b)) =
      m.hom.app (op U) (evaluateDirectImageSection (F := Fs) g p a,
        evaluateDirectImageSection (F := Fs) g p b) := by
    intro m a b
    change (ev (lv _)).hom.app (op U) p = _
    erw [N (Functor.LaxMonoidal.μ g.R Fs Fs ≫ g.R.map m) ((a, b) : _ × _), NP, E2]
    rfl
  have E0 : ∀ (f : Y ⟶ 𝟙_ (Sheaf J (Type w))) (m : 𝟙_ (Sheaf K (Type w)) ⟶ Fs),
      ev (f ≫ Functor.LaxMonoidal.ε g.R ≫ g.R.map m) = toUnit _ ≫ m := by
    intro f m
    simp only [ev]
    rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
    congr 1
  have K0 : ∀ (m : 𝟙_ (Sheaf K (Type w)) ⟶ Fs) (u : (𝟙_ (Sheaf J (Type w))).obj.obj (op V)),
      evaluateDirectImageSection (F := Fs) g p
        ((Functor.LaxMonoidal.ε g.R ≫ g.R.map m).hom.app (op V) u) =
      m.hom.app (op U) ((toUnit (g.L.obj Y)).hom.app (op U) p) := by
    intro m u
    change (ev (lv _)).hom.app (op U) p = _
    erw [N (Functor.LaxMonoidal.ε g.R ≫ g.R.map m) u]
    erw [E0]
    rfl
  let e : ((Sheaf.ringedDirectImage g).obj A').obj.obj (op V) →+* A'.obj.obj (op U) :=
    { toFun := fun y => evaluateDirectImageSection (F := Fs) g p y
      map_one' := K0 _ _
      map_mul' := fun a b => K2 _ a b
      map_zero' := K0 _ _
      map_add' := fun a b => K2 _ a b }
  exact ⟨e.comp (t.hom.app (op V)).hom, fun x => rfl⟩

/-- For a geometric morphism `g` from the topos of `K`-sheaves on `D` to the
topos of `J`-sheaves on `C`, the homomorphism from sections of the `J`-ring
sheaf `A` over `V` to sections of the `K`-ring sheaf `A'` over `U`, determined
by adjunction and evaluation at `p`. The inverse image `g.L` sends the
sheafification of the presheaf represented by `V` to a `K`-sheaf. -/
def cotangentPulledBackRingSections (g : GeometricMorphism J K)
    {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    (a : (Sheaf.ringedInverseImage g).obj A ⟶ A') {V : C} {U : D}
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    A.obj.obj (op V) →+* A'.obj.obj (op U) :=
  (cotangentPulledBackRingSections_exists g a p).choose

end HodgeAtoms.Stack
