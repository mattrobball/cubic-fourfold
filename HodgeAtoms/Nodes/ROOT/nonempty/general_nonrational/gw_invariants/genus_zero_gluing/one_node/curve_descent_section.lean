module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.IsSheafFor

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
universe u

/-- Two sections of a sheaf of types on schemes that agree over the members of an fppf
covering family are equal. -/
theorem eq_of_forall_map_cover {T : Scheme.{u}} {ι : Type u} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    {s t : F.obj (op T)} (h : ∀ i, F.map (f i).op s = F.map (f i).op t) : s = t := by
  have hF' : Presieve.IsSheaf Scheme.fppfTopology F :=
    (isSheaf_iff_isSheaf_of_type _ _).1 hF
  have hsh := hF'.isSheafFor _ hcover
  have hcompat : Presieve.Arrows.PullbackCompatible F f (fun i => F.map (f i).op s) := by
    intro i j
    calc F.map (pullback.fst (f i) (f j)).op (F.map (f i).op s)
        = F.map ((pullback.fst (f i) (f j) ≫ f i).op) s := by
          have h1 := congrFun (congrArg (fun φ : F.obj (op T) ⟶
              F.obj (op (pullback (f i) (f j))) => ⇑(ConcreteCategory.hom φ))
            (F.map_comp (f i).op (pullback.fst (f i) (f j)).op)) s
          simpa only [CategoryTheory.hom_comp, Function.comp_apply, op_comp] using h1.symm
      _ = F.map ((pullback.snd (f i) (f j) ≫ f j).op) s := by rw [pullback.condition]
      _ = F.map (pullback.snd (f i) (f j)).op (F.map (f j).op s) := by
          have h2 := congrFun (congrArg (fun φ : F.obj (op T) ⟶
              F.obj (op (pullback (f i) (f j))) => ⇑(ConcreteCategory.hom φ))
            (F.map_comp (f j).op (pullback.snd (f i) (f j)).op)) s
          simpa only [CategoryTheory.hom_comp, Function.comp_apply, op_comp] using h2
  obtain ⟨t₀, -, huniq⟩ := (Presieve.isSheafFor_arrows_iff_pullbacks F f).1 hsh
    (fun i => F.map (f i).op s) hcompat
  exact (huniq s (fun i => rfl)).trans (huniq t (fun i => (h i).symm)).symm

end HodgeAtoms
