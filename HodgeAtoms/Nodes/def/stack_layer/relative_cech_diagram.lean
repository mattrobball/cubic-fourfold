module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_reindex

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}}

/-- Identity reindexing agrees with the identity transformation on every fibre. -/
def relativeCechReindexId (I : Type) (f : F ⟶ G) (t : H ⟶ G) :
    relativeCechReindex (id : I → I) f t ≅ 𝟙 (relativeCechLevel.{_, _, w, z} I f t) :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro a b k
    ext x
    let Q := ((relativeCechLevel.{_, _, w, z} I f t).map k).toFunctor
    change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) = 𝟙 _ ≫ Q.map (𝟙 x)
    rw [Q.map_id x]
    repeat erw [Category.id_comp])

/-- Consecutive changes of indices compose as functions on the lifts. -/
def relativeCechReindexComp {I J K : Type} (r : J → I) (s : K → J)
    (f : F ⟶ G) (t : H ⟶ G) :
    relativeCechReindex (r ∘ s) f t ≅ relativeCechReindex r f t ≫ relativeCechReindex s f t :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intro a b k
    ext x
    let Q := ((relativeCechLevel.{_, _, w, z} K f t).map k).toFunctor
    let y := ((relativeCechReindex (r ∘ s) f t).app a).toFunctor.obj x
    change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) = 𝟙 _ ≫ Q.map (𝟙 y)
    rw [Q.map_id y]
    repeat erw [Category.id_comp])

@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.relative_cech_diagram.0.HodgeAtoms.Stack.modificationEqToHomApp"]
private theorem modificationEqToHomApp {η θ : F ⟶ G} (e : η = θ)
    (a : LocallyDiscrete Cᵒᵖ) (x : F.obj a) :
    ((eqToHom e).as.app a).toNatTrans.app x =
      eqToHom (congrArg (fun p => (p.app a).toFunctor.obj x) e) := by
  cases e
  rfl

/-- The relative Čech levels form a pseudofunctor contravariant in the index set. -/
def relativeCechIndexedDiagram (f : F ⟶ G) (t : H ⟶ G) :
    LocallyDiscrete (Type)ᵒᵖ ⥤ᵖ (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}) :=
  LocallyDiscrete.mkPseudofunctor
    (fun I => relativeCechLevel.{_, _, w, z} I.unop f t)
    (fun r => relativeCechReindex (fun i => r.unop i) f t)
    (fun I => relativeCechReindexId I.unop f t)
    (fun r s => relativeCechReindexComp (fun i => r.unop i) (fun i => s.unop i) f t)
    (by
      intro a b c d k l m
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro v
      ext x
      rw [modificationEqToHomApp]
      change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      repeat erw [Category.id_comp])
    (by
      intro a b k
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro v
      ext x
      rw [modificationEqToHomApp]
      change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      repeat erw [Category.id_comp])
    (by
      intro a b k
      apply Pseudofunctor.StrongTrans.homCategory.ext
      intro v
      ext x
      rw [modificationEqToHomApp]
      change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _
      repeat erw [Category.id_comp])

/-- The relative Čech diagram of a pair of maps to a common target. -/
@[blueprint "relative_cech_diagram"]
def relativeCechDiagram (f : F ⟶ G) (t : H ⟶ G) :
    LocallyDiscrete SemiSimplexCategoryᵒᵖ ⥤ᵖ (LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w z}) :=
  (SemiSimplexCategory.toSimplexCategory ⋙ forget SimplexCategory).op.toPseudofunctor.comp
    (relativeCechIndexedDiagram f t)

end HodgeAtoms.Stack
