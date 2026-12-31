module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Sites.Whiskering
import StacksFrontier.CategoryTheory.Sites.InfinitaryExtensive
import StacksFrontier.CategoryTheory.Sites.UliftYonedaCoproduct

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- A sheaf over a disjoint union of schemes is the coproduct of its pieces. -/
@[blueprint "fppf_sheaf_sigma_colimit"]
theorem fppfSheaf_sigma_isColimit {I : Type v} [Small.{u} I]
    (X : I → Scheme.{u}) (F : I → Sheaf Scheme.fppfTopology.{u} (Type u))
    (q : ∀ i, (F i).obj ⟶ yoneda.obj (X i))
    (S : Sheaf Scheme.fppfTopology.{u} (Type u)) (p : S.obj ⟶ yoneda.obj (∐ X))
    (j : ∀ i, F i ⟶ S)
    (h : ∀ i, IsPullback (j i).hom (q i) p (yoneda.map (Sigma.ι X i))) :
    Nonempty (IsColimit (Cofan.mk S j)) := by
  -- Work in the value universe in which sheafification is available on the big site.
  let J := Scheme.fppfTopology.{u}
  let L := sheafCompose J uliftFunctor.{u + 1, u}
  let Y := J.uliftYoneda.{u + 1}
  have cover : Sieve.ofArrows X (Sigma.ι X) ∈ J (∐ X) :=
    Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage _
      (sigmaOpenCover X).mem_grothendieckTopology
  have hm (i : I) : Mono ((Cofan.mk (∐ X) (Sigma.ι X)).inj i) :=
    inferInstanceAs (Mono (Sigma.ι X i))
  have hbase : IsColimit (Cofan.mk (Y.obj (∐ X)) fun i => Y.map (Sigma.ι X i)) := by
    refine (Stacks.CategoryTheory.GrothendieckTopology.isColimitCofanMkUliftYoneda J) X (c := Cofan.mk (∐ X) (Sigma.ι X)) cover ?_ ?_
    · intro T hT
      have := isInitial_iff_isEmpty.mp ⟨hT⟩
      exact Scheme.bot_mem_grothendieckTopology T
    · intro i k hik V a b hab
      exact isInitial_iff_isEmpty.mpr
        (isEmpty_of_commSq_sigmaι_of_ne (g := X) (a := a) (b := b) ⟨hab⟩ hik)
  let t : S ⟶ J.yoneda.obj (∐ X) := ObjectProperty.homMk p
  let u' : ∀ i, F i ⟶ J.yoneda.obj (X i) := fun i => ObjectProperty.homMk (q i)
  have hp (i : I) :
      IsPullback (L.map (j i)) (L.map (u' i)) (L.map t) (Y.map (Sigma.ι X i)) := by
    let W := (Functor.whiskeringRight Scheme.{u}ᵒᵖ (Type u) (Type (u + 1))).obj uliftFunctor.{u + 1, u}
    have hw := (h i).map W
    exact IsPullback.of_map (sheafToPresheaf J (Type (u + 1)))
      (Sheaf.hom_ext hw.w) hw
  have : Small.{u + 1} I := by
    obtain ⟨T, ⟨e⟩⟩ := (inferInstance : Small.{u} I).equiv_small
    exact Small.mk' (e.trans Equiv.ulift.{u + 1}.symm)
  obtain ⟨hc⟩ := Stacks.CategoryTheory.Sheaf.nonempty_isColimit_cofanMk_of_isPullback J
    (fun i => Y.map (Sigma.ι X i)) hbase (L.map t)
    (fun i => L.map (j i)) (fun i => L.map (u' i)) hp
  -- The fully faithful change of universe reflects this colimit.
  exact ⟨isColimitOfReflects L ((Cofan.isColimitMapCoconeEquiv L F (Cofan.mk S j)).symm hc)⟩

end HodgeAtoms.Stack
