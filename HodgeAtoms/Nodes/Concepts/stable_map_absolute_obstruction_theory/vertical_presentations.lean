module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.cotangent_descent_atlas_change
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public section

open CategoryTheory Limits Pretriangulated TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Transport compatible triangles, keeping the horizontal object fixed. -/
theorem verticalTransportTriangles {C : Type*} [Category* C]
    [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {K P Q L M P' Q' L' M' : C}
    {φ : P ⟶ L} {ψ : Q ⟶ M} {φ' : P' ⟶ L'} {ψ' : Q' ⟶ M'}
    {c : L ⟶ M} {c' : L' ⟶ M'}
    (a : P' ≅ P) (b : Q' ≅ Q) (s : L' ≅ L) (t : M' ≅ M)
    (left : a.hom ≫ φ = φ' ≫ s.hom) (right : b.hom ≫ ψ = ψ' ≫ t.hom)
    (change : c' ≫ t.hom = s.hom ≫ c)
    (i : K ⟶ P) (q : P ⟶ Q) (k : M ⟶ K⟦(1 : ℤ)⟧)
    (pot : Triangle.mk i q (ψ ≫ k) ∈ distTriang C)
    (cot : Triangle.mk (i ≫ φ) c k ∈ distTriang C)
    (sq : φ ≫ c = q ≫ ψ) :
    ∃ (u : K ⟶ P') (x : P' ⟶ Q') (δ : M' ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk u x (ψ' ≫ δ) ∈ distTriang C ∧
      Triangle.mk (u ≫ φ') c' δ ∈ distTriang C ∧ x ≫ ψ' = φ' ≫ c' := by
  refine ⟨i ≫ a.inv, a.hom ≫ q ≫ b.inv, t.hom ≫ k, ?_, ?_, ?_⟩
  · refine isomorphic_distinguished _ pot _ (Triangle.isoMk _ _ (Iso.refl _) a b ?_ ?_ ?_)
    · simp
    · simp
    · simp
      rw [← Category.assoc, ← right, Category.assoc]
  · refine isomorphic_distinguished _ cot _ (Triangle.isoMk _ _ (Iso.refl _) s t ?_ change ?_)
    · simp [← left]
    · simp
  · apply (cancel_mono t.hom).mp
    simp only [Category.assoc, ← right, b.inv_hom_id_assoc, change, ← sq]
    rw [← Category.assoc, left, Category.assoc]

/-- A change of both cotangent presentations conjugates the base map and
preserves the two triangles needed for smooth change of base. -/
theorem verticalPresentationTriangles
    {X S B : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S) (hB : IsAlgebraicStack B)
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom X B)
    (j : StackInGroupoids.Hom B S)
    (e : 𝟙 X.toSchPseudofunctor ≫ f ≅ g ≫ j)
    (E : RelativePerfectObstructionTheory f hX hS)
    (F : RelativePerfectObstructionTheory g hX hB)
    (A : RelativeDmCotangentPresentation f) (D : RelativeDmCotangentPresentation g)
    {K P Q : DerivedCategory (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))}
    (φ : P ⟶ A.cotangentObject hX hS) (ψ : Q ⟶ D.cotangentObject hX hB)
    (a : DerivedCategory.Q.obj E.resolution ≅ P) (b : DerivedCategory.Q.obj F.resolution ≅ Q)
    (left : a.hom ≫ φ = E.morphism ≫ (dmCotangentIdentitySquareIso hX hS f E.presentation A).hom)
    (right : b.hom ≫ ψ = F.morphism ≫ (dmCotangentIdentitySquareIso hX hB g F.presentation D).hom) :
    let U := dmDerivedPullbackIdentityIso X hX
    let c := U.inv.app (A.cotangentObject hX hS) ≫
      (RelativeDmCotangentDescent hX hX hS hB f g (𝟙 _) j e A D).val
    let m := U.inv.app (E.presentation.cotangentObject hX hS) ≫
      (RelativeDmCotangentDescent hX hX hS hB f g (𝟙 _) j e E.presentation F.presentation).val
    ∀ (i : K ⟶ P) (q : P ⟶ Q) (k : D.cotangentObject hX hB ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk i q (ψ ≫ k) ∈ distTriang _ →
      Triangle.mk (i ≫ φ) c k ∈ distTriang _ →
      φ ≫ c = q ≫ ψ →
      ∃ (u : K ⟶ DerivedCategory.Q.obj E.resolution)
        (x : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj F.resolution)
        (δ : F.presentation.cotangentObject hX hB ⟶ K⟦(1 : ℤ)⟧),
        Triangle.mk u x (F.morphism ≫ δ) ∈ distTriang _ ∧
        Triangle.mk (u ≫ E.morphism) m δ ∈ distTriang _ ∧ x ≫ F.morphism = E.morphism ≫ m := by
  intro U c m i q k pot cot sq
  let s := dmCotangentIdentitySquareIso hX hS f E.presentation A
  let t := dmCotangentIdentitySquareIso hX hB g F.presentation D
  refine verticalTransportTriangles a b s t left right ?_ i q k pot cot sq
  have nat : s.hom ≫ U.inv.app (A.cotangentObject hX hS) =
      U.inv.app (E.presentation.cotangentObject hX hS) ≫
        (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).map s.hom :=
    U.inv.naturality s.hom
  unfold m c
  rw [Category.assoc, ← Category.assoc s.hom, nat, Category.assoc]
  exact congrArg (U.inv.app _ ≫ ·) (relativeDmCotangentDescent_atlas_change
    hX hX hS hB (𝟙 _) j e E.presentation A F.presentation D)

end HodgeAtoms.Stack
