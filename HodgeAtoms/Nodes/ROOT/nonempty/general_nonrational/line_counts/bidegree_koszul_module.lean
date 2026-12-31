module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
public import HodgeAtoms.Nodes.def.chow.first_chern_cap_cycles_public.cap_iso
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TwistByInvertible

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The Koszul module on the fibre product `P^a × P^b` of the two standard projective spaces
over `Spec ℂ`: the direct sum of the four bidegree line bundles `O(3,0)`, `O(2,1)`, `O(1,2)`
and `O(0,3)`. The four coefficients of `F(s·Mu + t·Nv)` as a binary cubic, bihomogeneous of
bidegrees `(3,0)`, `(2,1)`, `(1,2)`, `(0,3)`, form one section of this module, and its Koszul
zero scheme is the incidence zero scheme. -/
@[blueprint "bidegree_koszul_module"]
noncomputable def bidegreeKoszulModule (a b : ℕ) :
    (pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom).Modules :=
  let bundle : ℕ → ℕ →
      InvertibleSheaf (pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) :=
    fun i j =>
      bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1
        (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 i j
  ((((bundle 3 0).obj ⊞ (bundle 2 1).obj) ⊞ (bundle 1 2).obj) ⊞ (bundle 0 3).obj)

/-- Unfolding lemma for `bidegreeKoszulModule`: it is the nested direct sum of the four
bidegree line bundles `O(3,0)`, `O(2,1)`, `O(1,2)` and `O(0,3)`. -/
theorem bidegreeKoszulModule_def (a b : ℕ) :
    bidegreeKoszulModule a b =
      let bundle : ℕ → ℕ →
          InvertibleSheaf (pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom) :=
        fun i j =>
          bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1
            (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 i j
      ((((bundle 3 0).obj ⊞ (bundle 2 1).obj) ⊞ (bundle 1 2).obj) ⊞ (bundle 0 3).obj) := by
  rfl

/-- The Koszul module is finite locally free of rank `4`: each of the four summands is a line
bundle and a biproduct of modules of ranks `r` and `s` has rank `r + s`. -/
@[blueprint "bidegree_koszul_module_rank_four"]
theorem bidegreeKoszulModule_rank_four (a b : ℕ) :
    Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank (bidegreeKoszulModule a b) 4 := by
  classical
  have hL : ∀ i j,
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
        ((bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1
          (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 i j).obj) 1 := by
    intro i j
    have hstack : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
        (pullback (standardProjectiveO1 a).1.hom
          (standardProjectiveO1 b).1.hom).sheaf.obj
        (pullback (standardProjectiveO1 a).1.hom
          (standardProjectiveO1 b).1.hom).ringCatSheaf.property
        ((bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1
          (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 i j).obj) :=
      HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible _
        (bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1
          (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 i j).property
    exact Stacks.Chow.isFiniteLocallyFreeOfRank_one_of_isInvertible _ (h := hstack)
  have hAB : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (((bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1 (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 3 0).obj ⊞ (bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1 (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 2 1).obj :
          (pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom).Modules)) 2 :=
    Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact
      (ShortComplex.mk biprod.inl biprod.snd biprod.inl_snd)
      ((ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact) 1 1 (hL 3 0) (hL 2 1)
  have hABC : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      ((((bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1 (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 3 0).obj ⊞ (bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1 (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 2 1).obj) ⊞ (bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1 (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 1 2).obj :
          (pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom).Modules)) 3 :=
    Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact
      (ShortComplex.mk biprod.inl biprod.snd biprod.inl_snd)
      ((ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact) 2 1 hAB (hL 1 2)
  exact Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact
    (ShortComplex.mk biprod.inl biprod.snd biprod.inl_snd)
    ((ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact) 3 1 hABC (hL 0 3)

end HodgeAtoms
