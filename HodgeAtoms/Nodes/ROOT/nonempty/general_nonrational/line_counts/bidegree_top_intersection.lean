module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme_public.standardProjectivePair_isProper
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

/-- The bidegree line bundle `O(i,j)` on the fibre product `X ×_S Y` of two schemes `X Y` over a
base scheme `S`: the tensor product of the `i`-th power of the pullback of `Lx` from the first
factor and the `j`-th power of the pullback of `Ly` from the second factor. -/
noncomputable def bidegreeLineBundle (S : Scheme) (X Y : Over S)
    (Lx : InvertibleSheaf X.left) (Ly : InvertibleSheaf Y.left) (i j : ℕ) :
    InvertibleSheaf (pullback X.hom Y.hom) :=
  InvertibleSheaf.tensorProduct
    (TauCeti.tensorPow ((InvertibleSheaf.pullback (pullback.fst _ _)).obj Lx) i)
    (TauCeti.tensorPow ((InvertibleSheaf.pullback (pullback.snd _ _)).obj Ly) j)

/-- The top intersection number over `ℂ` on the fourfold `P^a × P^b` of the four divisors of
bidegrees `(3,0)`, `(2,1)`, `(1,2)`, `(0,3)`, for `a b : ℕ` with `a + b = 4`: the degree over
`ℂ` of the zero-cycle class `c₁(O(3,0)) ∩ c₁(O(2,1)) ∩ c₁(O(1,2)) ∩ c₁(O(0,3)) ∩ [P^a × P^b]`.
An `abbrev`, so users unfold it directly rather than through a separate unfolding lemma. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection"]
noncomputable abbrev bidegreeTopIntersection (a b : ℕ) (h : a + b = 4) : ℤ :=
  let _ := h
  let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  letI : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
  haveI : IsProper (W ↘ Spec (.of ℂ)) := private_decl% (standardProjectivePair_isProper a b)
  haveI : IsLocallyNoetherian W :=
    LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of ℂ))
  let bundle : ℕ → ℕ → InvertibleSheaf W :=
    fun i j => bidegreeLineBundle (Spec (.of ℂ)) (standardProjectiveO1 a).1 (standardProjectiveO1 b).1
      (standardProjectiveO1 a).2 (standardProjectiveO1 b).2 i j
  let cap (i j : ℕ) {n : ℤ} : ChowGroup W (n + 1) →+ ChowGroup W n :=
    haveI := (bundle i j).property
    Chow.ChowGroup.chernCap ℂ (bundle i j).obj
  let fund : ChowGroup W ((3 : ℤ) + 1) :=
    cycleClass (Chow.closedSubschemeCycle (𝟙 W) ((3 : ℤ) + 1))
  (Chow.properDegreeOfZeroCycles ℂ W).1
    (cap 3 0 (n := 0) (cap 2 1 (n := 1) (cap 1 2 (n := 2) (cap 0 3 (n := 3) fund))))

/-- The bidegree bundle is the tensor product of the two powers of the pulled-back bundles. -/
theorem bidegreeLineBundle_def (S : Scheme) (X Y : Over S)
    (Lx : InvertibleSheaf X.left) (Ly : InvertibleSheaf Y.left) (i j : ℕ) :
    bidegreeLineBundle S X Y Lx Ly i j =
      InvertibleSheaf.tensorProduct
        (TauCeti.tensorPow ((InvertibleSheaf.pullback (pullback.fst _ _)).obj Lx) i)
        (TauCeti.tensorPow ((InvertibleSheaf.pullback (pullback.snd _ _)).obj Ly) j) := by
  rfl

end HodgeAtoms
