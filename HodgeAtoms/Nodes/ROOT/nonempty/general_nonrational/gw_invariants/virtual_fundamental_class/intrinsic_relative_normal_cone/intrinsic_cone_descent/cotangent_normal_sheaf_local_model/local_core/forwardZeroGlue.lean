module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroFactor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroComponent

public section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

def chartForwardZeroNaturality {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (P : C ⥤ D) (F V : D ⥤ E) (c : ∀ i, F.obj (P.obj i) ≅ V.obj (P.obj i)) : Prop :=
  ∀ {i j} (f : i ⟶ j), F.map (P.map f) ≫ (c j).hom = (c i).hom ≫ V.map (P.map f)

theorem chartForwardZeroGlue {C D E B : Type*} [Category* C] [Category* D]
    [Category* E] [Category* B] (P : C ⥤ D) (S : D ⥤ C) (hs : S ⋙ P = 𝟭 D)
    (F : D ⥤ E) (L : D ⥤ B) (R : B ⥤ E) (x : C → B) (b : C → E)
    (d : ∀ i, F.obj (P.obj i) ≅ b i) (h : ∀ i, R.obj (x i) = b i)
    (β : ∀ i, x i ≅ L.obj (P.obj i))
    (hn : ∀ (c : ∀ i, F.obj (P.obj i) ≅ (L ⋙ R).obj (P.obj i)),
      (∀ i, HEq (d i).hom ((c i).hom ≫ R.map (β i).inv)) →
      chartForwardZeroNaturality P F (L ⋙ R) c)
    (hf : ∀ (c : ∀ i, F.obj (P.obj i) ≅ (L ⋙ R).obj (P.obj i)),
      (∀ i, HEq (d i).hom ((c i).hom ≫ R.map (β i).inv)) →
      ∀ i j, P.obj i = P.obj j → HEq (c i) (c j)) :
    ∃ δ : F ≅ L ⋙ R, ∀ i, HEq (d i).hom (δ.hom.app (P.obj i) ≫ R.map (β i).inv) := by
  obtain ⟨c, hc⟩ := chartForwardZeroComponent R x (fun i => L.obj (P.obj i))
    (fun i => F.obj (P.obj i)) b d h β
  obtain ⟨δ, hδ⟩ := chartForwardZeroFactor P S hs F (L ⋙ R) c (hn c hc) (hf c hc)
  exact ⟨δ, fun i => (hc i).trans (heq_of_eq (congrArg
    (fun j : F.obj (P.obj i) ≅ (L ⋙ R).obj (P.obj i) => j.hom ≫ R.map (β i).inv)
    (hδ i).symm))⟩

end HodgeAtoms.Stack.CotangentLocal
