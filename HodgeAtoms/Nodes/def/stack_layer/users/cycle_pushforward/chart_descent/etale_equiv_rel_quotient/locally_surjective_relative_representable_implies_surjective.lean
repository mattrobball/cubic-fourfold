module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.EpiMono

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Local surjectivity on the fppf site gives surjective scheme base changes when the morphism
is relatively representable. -/
@[blueprint "locally_surjective_relative_representable_implies_surjective"]
theorem locallySurjective_relativeRepresentable_implies_surjective {U : Scheme.{u}}
    {F : SchemePresheaf.{u}} (q : yoneda.obj U ⟶ F)
    (hqRep : yoneda.relativelyRepresentable q)
    (hq : Presheaf.IsLocallySurjective Scheme.fppfTopology q) :
    MorphismProperty.presheaf @Surjective q := by
  apply MorphismProperty.relative.of_exists
  intro S g
  obtain ⟨T, snd, fst, hsq⟩ := hqRep g
  refine ⟨T, fst, snd, hsq, ?_⟩
  have hsurj : Surjective snd := by
    constructor
    intro x
    let s := g.app (Opposite.op S) (𝟙 S)
    have hs : Presheaf.imageSieve q s ∈ Scheme.fppfTopology S := hq.imageSieve_mem s
    obtain ⟨Y, i, hi, hy⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hs x
    obtain ⟨a, ha⟩ := hi
    have hcompat : q.app (Opposite.op Y) a = g.app (Opposite.op Y) i := by
      calc
        _ = F.map i.op (g.app (Opposite.op S) (𝟙 S)) := by simpa [s] using ha
        _ = g.app (Opposite.op Y) i := by
          simpa using (NatTrans.naturality_apply g i.op (𝟙 S)).symm
    obtain ⟨p, -, hp⟩ := Types.exists_of_isPullback
      (hsq.map ((evaluation Schemeᵒᵖ (Type u)).obj (Opposite.op Y))) a i hcompat
    obtain ⟨y, hy⟩ := hy
    let e : Y ⟶ T := p
    refine ⟨e.base y, ?_⟩
    calc
      snd.base (e.base y) = i.base y := by
        have h := congrArg (fun f : Y ⟶ S => f.base y) hp
        simpa using h
      _ = x := hy
  exact hsurj

end HodgeAtoms.Stack
