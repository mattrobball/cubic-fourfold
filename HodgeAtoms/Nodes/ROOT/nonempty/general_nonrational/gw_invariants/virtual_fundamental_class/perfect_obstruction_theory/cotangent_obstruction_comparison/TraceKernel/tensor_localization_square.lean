module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public section
namespace HodgeAtoms.Stack
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_tensor_localization_square"]
theorem dmTraceKernel_tensor_localization_square
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    (Q : A ⥤ C) (T : B ⥤ D) (F : A ⥤ B) (L : C ⥤ D)
    [F.OplaxMonoidal] [L.OplaxMonoidal] (k : Q ⋙ L ⟶ F ⋙ T)
    {X Y M N Z : A} {M' N' Z' : B} (p : X ⟶ M) (q : Y ⟶ N)
    [IsIso (Q.map p)] [IsIso (Q.map q)]
    (a : F.obj M ⟶ M') (b : F.obj N ⟶ N') (d : F.obj Z ⟶ Z')
    (r : M ⊗ N ⟶ Z) (s : M' ⊗ N' ⟶ Z')
    (e : Q.obj M ⊗ Q.obj N ⟶ Q.obj Z) (f : T.obj M' ⊗ T.obj N' ⟶ T.obj Z')
    (i : Q.obj X ⊗ Q.obj Y ⟶ Q.obj (X ⊗ Y))
    (j : T.obj (F.obj X) ⊗ T.obj (F.obj Y) ⟶ T.obj (F.obj X ⊗ F.obj Y))
    (he : (Q.map p ⊗ₘ Q.map q) ≫ e = i ≫ Q.map (p ⊗ₘ q) ≫ Q.map r)
    (hf : (T.map (F.map p ≫ a) ⊗ₘ T.map (F.map q ≫ b)) ≫ f =
      j ≫ T.map ((F.map p ≫ a) ⊗ₘ (F.map q ≫ b)) ≫ T.map s)
    (hr : F.map r ≫ d = δ F M N ≫ (a ⊗ₘ b) ≫ s)
    (hk : δ L (Q.obj X) (Q.obj Y) ≫ (k.app X ⊗ₘ k.app Y) ≫ j =
      L.map i ≫ k.app (X ⊗ Y) ≫ T.map (δ F X Y)) :
    L.map e ≫ k.app Z ≫ T.map d =
      δ L (Q.obj M) (Q.obj N) ≫ ((k.app M ≫ T.map a) ⊗ₘ (k.app N ≫ T.map b)) ≫ f := by
  have hn {U V : A} (u : U ⟶ V) :
      L.map (Q.map u) ≫ k.app V = k.app U ≫ T.map (F.map u) := k.naturality u
  apply (cancel_epi (L.map (Q.map p ⊗ₘ Q.map q))).mp
  rw [← Category.assoc, ← L.map_comp, he, ← δ_natural_assoc,
    tensorHom_comp_tensorHom_assoc, ← Category.assoc _ (k.app M),
    ← Category.assoc _ (k.app N), hn, hn, Category.assoc, Category.assoc,
    ← T.map_comp, ← T.map_comp, ← tensorHom_comp_tensorHom_assoc, hf]
  simp only [Category.assoc, L.map_comp]
  rw [← Category.assoc _ j, ← Category.assoc _ (_ ≫ j), hk]
  simp only [Category.assoc]
  rw [← Category.assoc _ (k.app Z), hn, Category.assoc (k.app _), ← Category.assoc _ (k.app (M ⊗ N)), hn]
  simp only [Category.assoc, ← T.map_comp]
  rw [hr, ← δ_natural_assoc, tensorHom_comp_tensorHom_assoc]

end HodgeAtoms.Stack
