module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

public section

open CategoryTheory
open DerivedCategory (Q)

namespace HodgeAtoms.Stack

/-- A cochain representative after restriction transports through an exact functor
and an isomorphism of functors on complexes. The last comparison need only be natural. -/
theorem exists_chainMap_transport
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Abelian A] [Abelian B] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
    {F : CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    {G : CochainComplex B ℤ ⥤ CochainComplex C ℤ}
    {H : CochainComplex A ℤ ⥤ CochainComplex C ℤ}
    {LF : DerivedCategory A ⥤ DerivedCategory B}
    {LG : DerivedCategory B ⥤ DerivedCategory C}
    {LH : DerivedCategory A ⥤ DerivedCategory C}
    (α : Q ⋙ LF ≅ F ⋙ Q) (β : Q ⋙ LG ≅ G ⋙ Q) (η : Q ⋙ LH ⟶ H ⋙ Q)
    (e : H ≅ F ⋙ G)
    {K L : CochainComplex A ℤ} (χ : Q.obj K ⟶ Q.obj L)
    (u : F.obj K ⟶ F.obj L)
    (hu : LF.map χ ≫ α.hom.app L = α.hom.app K ≫ Q.map u) :
    ∃ v : H.obj K ⟶ H.obj L, LH.map χ ≫ η.app L = η.app K ≫ Q.map v := by
  obtain ⟨P, s, hs, r, hχ⟩ := DerivedCategory.right_fac χ
  have fac : Q.map s ≫ χ = Q.map r := by rw [hχ, IsIso.hom_inv_id_assoc]
  have hf : Q.map (F.map s ≫ u) = Q.map (F.map r) := by
    apply (cancel_epi (α.hom.app P)).mp
    have ns := α.hom.naturality s
    have nr := α.hom.naturality r
    dsimp only [Functor.comp_map] at ns nr
    rw [Functor.map_comp, ← Category.assoc, ← ns, Category.assoc, ← hu,
      ← Category.assoc, ← LF.map_comp, fac, nr]
  have hg : Q.map (G.map (F.map s ≫ u)) = Q.map (G.map (F.map r)) := by
    apply (cancel_epi (β.hom.app (F.obj P))).mp
    have ns := β.hom.naturality (F.map s ≫ u)
    have nr := β.hom.naturality (F.map r)
    dsimp only [Functor.comp_map] at ns nr
    rw [← ns, ← nr, hf]
  let v := e.hom.app K ≫ G.map u ≫ e.inv.app L
  have hv : Q.map (H.map s ≫ v) = Q.map (H.map r) := by
    have ns := e.hom.naturality s
    have nr := e.hom.naturality r
    dsimp only [Functor.comp_map] at ns nr
    dsimp only [v]
    rw [← Category.assoc, ns, Category.assoc, ← Category.assoc (G.map (F.map s)),
      ← G.map_comp, Q.map_comp, Q.map_comp, hg, ← Q.map_comp, ← Q.map_comp,
      ← Category.assoc, ← nr, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  refine ⟨v, ?_⟩
  apply (cancel_epi (LH.map (Q.map s))).mp
  have ns := η.naturality s
  have nr := η.naturality r
  dsimp only [Functor.comp_map] at ns nr
  rw [← Category.assoc, ← LH.map_comp, fac, nr, ← Category.assoc, ns,
    Category.assoc, ← Q.map_comp, hv]

end HodgeAtoms.Stack
